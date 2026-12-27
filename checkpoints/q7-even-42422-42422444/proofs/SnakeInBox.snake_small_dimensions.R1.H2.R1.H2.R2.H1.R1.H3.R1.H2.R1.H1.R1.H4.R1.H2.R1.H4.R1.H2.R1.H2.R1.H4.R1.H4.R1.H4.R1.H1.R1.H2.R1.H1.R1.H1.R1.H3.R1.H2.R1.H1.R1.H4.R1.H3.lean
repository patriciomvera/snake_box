import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s27486 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864790093561856052) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 837768490630152236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352457) (lf 1008922871877861460) (lf 5973352457) (lf 5973352457)) (node (lf 7584211047) (lf 891794094777696276) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 1116998269764829248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1117019159478976556) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 630578716770140168) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652350) (lf 972862187813208090) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626131) (lf 136347495776267) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 1116991671688364084) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 7010510420318724866056) (lf 8120967257) (lf 8120967257)) (node (lf 3490121) (lf 7305793449980110340134) (lf 3490121) (lf 3490121))) (node (node (lf 85232590831888008332066826) (lf 954846691000483864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 1035933474257207360) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (node (lf 3473789) (lf 8781695121958818873412) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335443) (lf 98965375500340) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035927976698888236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 1008923971792142422) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 8560226080294565445652) (lf 958563) (lf 958563))) (node (node (lf 1302663) (lf 963886877818667092) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 8264979113515059462196) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 7305577260705321746440) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293455) (lf 855777391849848864) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 963853888912719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 9150449851752004452406) (lf 8120623129) (lf 8120623129)) (node (lf 1117012018962530456) (lf 7010555456314998652936) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3473751) (lf 8191327237512327004198) (lf 3473751) (lf 3473751))) (node (node (lf 10478020865789331144716) (lf 9150620972045170425880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567408) (lf 105560230543424) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 7674539165976971395084) (lf 61029808136231) (lf 61029808136231)) (node (lf 864774700399067160) (lf 8191327260602071187536) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 13221666949) (lf 1035927976698888203) (lf 13221666949) (lf 13221666949)) (node (lf 860197) (lf 105560632983596) (lf 860197) (lf 860197)) (node (lf 6375989319) (lf 136347495825498) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 6494001593950499291158) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 1117010364392734806) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1008905279020564532) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 8191029983444245594120) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457315) (lf 7674593222366639472676) (lf 3457315) (lf 3457315))) (node (node (lf 7896026202252887867526) (lf 6863008534118911098904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455804051498) (lf 8486466144289054965814) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376054863) (lf 7453367386077380771848) (lf 6376054863) (lf 6376054863)) (node (lf 3424615) (lf 8560145030894435418160) (lf 3424615) (lf 3424615))) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 116555346772044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7231916387398939181068) (lf 135805726941351) (lf 135805726941351)) (lf 1116976279800709144))) (node (node (node (lf 83572078723204) (lf 105558217064459) (lf 83572078723204) (lf 83572078723204)) (node (lf 102266259726474) (lf 1117009263874179116) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192781) (lf 855760902866583564) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 123154631311456) (lf 14161207443) (lf 14161207443)) (node (lf 12148162724) (lf 963869283820683316) (lf 12148162724) (lf 12148162724)) (node (lf 9076798001593970114710) (lf 972852292208558088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359035) (lf 8560262117887677497380) (lf 3359035) (lf 3359035))) (node (node (lf 48930482233353) (lf 864774697379168280) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575901) (lf 1116992771199942710) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457250336) (lf 8560226073697495678984) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424627) (lf 8781695110963702595632) (lf 3424627) (lf 3424627))) (node (node (lf 87046201075363972919787536) (lf 837755300114546716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973270597) (lf 126450951569484) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 8191029990041315360788) (lf 8121098345) (lf 8121098345)) (lf 9328754732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375254580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 98962086723628) (lf 12148056197) (lf 12148056197)) (node (lf 12101532535098593296392) (lf 1035944470044786772) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040902862) (lf 7010510426915794632724) (lf 16040902862) (lf 16040902862))) (node (node (lf 85771571798154) (lf 9328869452) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449468971) (lf 6863008549512073887796) (lf 7449468971) (lf 7449468971)) (node (lf 963886882651390098) (lf 7231754255613330292744) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3227907) (lf 7231889373497756303386) (lf 3227907) (lf 3227907))) (node (node (lf 99516339658901) (lf 7084252369413516525592) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161174) (lf 837769592289312822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 7674593206973476683784) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391821) (lf 7674737338654227218470) (lf 3391821) (lf 3391821))) (node (node (lf 102814874558611) (lf 8265105198911463276568) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327646) (lf 8265096213702441074752) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859781) (lf 8191020978444014092300) (lf 1859781) (lf 1859781)) (node (lf 3383707) (lf 7969930297422576746566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 1116991672963498036) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 864793387331960876) (lf 2617548809) (lf 2617548809)) (node (lf 1495239061920104516) (lf 117655261233238) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974899) (lf 7305604289999667413014) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 1035944469373550603) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 864790089602433076) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 8191020976244990836744) (lf 1761367) (lf 1761367)) (node (lf 3162391) (lf 936856480001851424) (lf 3162391) (lf 3162391))) (node (node (lf 47832447000599) (lf 1116976278525018136) (lf 47832447000599) (lf 47832447000599)) (node (lf 434201) (lf 100062672289846) (lf 434201) (lf 434201)) (node (lf 52232909840411) (lf 7674638242969750470664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440987) (lf 8781695105466144456742) (lf 3440987) (lf 3440987))) (node (node (lf 10537353364) (lf 810733698323677212) (lf 10537353364) (lf 10537353364)) (node (lf 1597507) (lf 1008911876761583680) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 855760899175350284) (lf 128108608643271) (lf 128108608643271)) (node (lf 83572212580376) (lf 8781650092559614853200) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 188423) (lf 100063074762763) (lf 188423) (lf 188423)) (node (lf 7046832137) (lf 6040420396) (lf 7046832137) (lf 7046832137)) (node (lf 14966989007) (lf 123152819372128) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 8191102048734865047574) (lf 991351) (lf 991351))) (node (node (lf 936845489248239752) (lf 126450683035659) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170915) (lf 1116991671688069172) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 6272586614173472079880) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309863) (lf 8781397866791225835556) (lf 3309863) (lf 3309863))) (node (node (lf 18143619768341) (lf 7896026202248525037592) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911211163) (lf 1035927976699183158) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340878) (lf 8560172030501967134728) (lf 123160269340878) (lf 123160269340878)) (node (lf 3441003) (lf 7674737344151785357360) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 9150395794262824747036) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 1008923970718318668) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 7453340366678639755276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 864776899690758172))) (node (node (node (lf 221195) (lf 963875879145439243) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1117010363385823276) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034097870) (lf 999883787524096026) (lf 15034097870) (lf 15034097870)) (node (lf 2039929) (lf 7674755344256643710998) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 98963160776756) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 6272631650169745866760) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522875) (lf 7231916401692590342182) (lf 3522875) (lf 3522875))) (node (node (lf 119307280507029) (lf 864774698855563288) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 864793389076840506) (lf 1564735) (lf 1564735)) (node (lf 15101313240) (lf 8781623031379431981064) (lf 15101313240) (lf 15101313240)) (node (lf 3375481) (lf 7969885257028256448574) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 7047094343) (lf 136347495776332) (lf 7047094343) (lf 7047094343)) (node (lf 16712016103) (lf 7010456383720266088468) (lf 16712016103) (lf 16712016103)) (lf 123154362794028)))) (node (node (node (node (lf 1335429) (lf 98965106933812) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 98963563118636) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 1117009263874408532) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 7969849205141493235732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 9060565068) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 7896026217641687826484) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 8559919828922833928200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3482023) (lf 7453277323980437848090) (lf 3482023) (lf 3482023))) (node (node (lf 117110136316053) (lf 702645110793535512) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362526773) (lf 864791189114060854) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509721) (lf 8781397851398063046664) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375445) (lf 8781541983078813581350) (lf 3375445) (lf 3375445))) (node (node (lf 837756402512576650) (lf 1008889885857890328) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 15637979301) (lf 7453160222693544607756) (lf 15637979301) (lf 15637979301)) (node (lf 3506559) (lf 8191327255104513048646) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 864791188308672523) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 1116994970222805036) (lf 7046832167) (lf 7046832167)) (node (lf 1695823) (lf 123152416637018) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 891795194289324054) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 8265006135112823734324) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 6124994647185017716744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 999917870841004064) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 7822230218754297856024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 991297) (lf 954863182601158710) (lf 991297) (lf 991297)) (node (lf 1558297154224209946) (lf 7231979435594699227144) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 8560145027595900534826) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 954848888547016732) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1035933474928508992) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 972854491231813644) (lf 131407277777063) (lf 131407277777063)) (lf 1008889888743620632))) (node (node (node (lf 1237127) (lf 864793392365174842) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 7516815404) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1117019159479058534) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 8560081966206000955414) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 9060614234) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 8486457135990288580660) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7969687068957837836296) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391789) (lf 7969786163542802956324) (lf 3391789) (lf 3391789))) (node (node (lf 48930482233367) (lf 819738702179123224) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816283967642) (lf 8486511180285328752694) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926440472734) (lf 7969885227341442498568) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375473) (lf 7969930285327948841008) (lf 3375473) (lf 3375473))) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 6912925767) (lf 126450683035724) (lf 6912925767) (lf 6912925767)) (node (lf 9076870067985174806694) (lf 8191327223218675843084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116978478823964700))) (node (node (node (lf 1269899) (lf 1008911876090232843) (lf 1269899) (lf 1269899)) (node (lf 90671650296583557193433100) (lf 7516930092) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15034097808) (lf 1071953476190060592) (lf 15034097808) (lf 15034097808)) (node (lf 16712122600) (lf 738675003700281370) (lf 16712122600) (lf 16712122600))) (node (node (lf 46732801155093) (lf 126453166194790) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691307031) (lf 1008905279691817012) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 7453223270889304653832) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309887) (lf 8191147093527231856678) (lf 3309887) (lf 3309887))) (node (node (lf 972861642219094152) (lf 83568924131352) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148527) (lf 9150539925943575281722) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3473785) (lf 7674737355146901635140) (lf 3473785) (lf 3473785))) (node (node (lf 11476967587) (lf 1008892084881031196) (lf 11476967587) (lf 11476967587)) (node (lf 7047012361) (lf 8486466160781729382484) (lf 7047012361) (lf 7047012361)) (node (lf 1630363545429098570) (lf 7969687075554907602964) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060614188)))) (node (node (node (node (lf 1597575) (lf 1035926879402246196) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 100060658843692) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263322349706) (lf 117655261102166) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792662138928) (lf 8560181044298291658772) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695889) (lf 9060614220) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 819754095341912116) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 6051198663690790535176) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 747687700647411744) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 810731499300421656) (lf 117110136283269) (lf 117110136283269)) (node (lf 532535) (lf 8265006136212335362102) (lf 532535) (lf 532535)) (node (lf 136903762026649) (lf 7305676339897124077576) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490133) (lf 7969930279830390702118) (lf 3490133) (lf 3490133))) (node (node (lf 15944730714125) (lf 1008889886529028120) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 963875880890449984) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 6272586616372495335436) (lf 61029942616135) (lf 61029942616135)) (node (lf 810731504870522904) (lf 8781695123058330501190) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 10000375941) (lf 100061598367755) (lf 10000375941) (lf 10000375941)) (node (lf 401445) (lf 105559156588588) (lf 401445) (lf 401445)) (node (lf 7449747535) (lf 126451354222682) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1044917583901622294) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 9150449850652492824628) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215052822) (lf 7305586267904576503816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178785) (lf 6494001601647080685604) (lf 3178785) (lf 3178785))) (node (node (lf 118209782161559) (lf 8486313005409049673752) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 954863184077553718) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7969849198544423469064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490145) (lf 8560262121186212380714) (lf 3490145) (lf 3490145))) (node (node (lf 6375612447) (lf 6715425576528734748700) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1116998268758130752) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7969741114352389636108) (lf 131407143526599) (lf 131407143526599)) (lf 83569997447179))) (node (node (node (lf 204809) (lf 102263910383674) (lf 204809) (lf 204809)) (node (lf 90067113590792198824411146) (lf 1008922871206674476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 792708309060026376) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8560145016600784257046) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 1035951068658057312) (lf 12013707411) (lf 12013707411)) (node (lf 4094074901) (lf 963869282344288308) (lf 4094074901) (lf 4094074901)) (node (lf 8191327264458147414166) (lf 855758700152094728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522869) (lf 7969885242734605287460) (lf 3522869) (lf 3522869))) (node (node (lf 2214797333) (lf 7896044216647034552344) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1035927976967716918) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 7674755336560062316552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3482023) (lf 8191327243009885143088) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 819740901605031964) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 1035951066443415628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161895) (lf 7305586274501646270484) (lf 7584161895) (lf 7584161895)) (lf 105557411594251))) (node (node (node (lf 42334217707533) (lf 105562445267008) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316686594672459788) (lf 123152819290156) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5704933395) (lf 1071971068376105040) (lf 5704933395) (lf 5704933395)) (node (lf 25502318652) (lf 882790193923620890) (lf 25502318652) (lf 25502318652))) (node (node (lf 83418980840616371656237060) (lf 1117019160485757030) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642841239) (lf 1035926877858742324) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981)) (node (lf 3227975) (lf 7969849215037097885734) (lf 3227975) (lf 3227975))) (node (node (lf 118757524668552) (lf 83570400526360) (lf 118757524668552) (lf 118757524668552)) (node (lf 96111964126363120197550110) (lf 1116994970223198266) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892579) (lf 6272559594774731063308) (lf 1892579) (lf 1892579)) (node (lf 3375485) (lf 7969930296323065118788) (lf 3375485) (lf 3375485))) (node (node (lf 12013854883) (lf 9150620974244193681436) (lf 12013854883) (lf 12013854883)) (node (lf 7047159877) (lf 1035944469373599828) (lf 7047159877) (lf 7047159877)) (node (lf 13355938164155175485482) (lf 738671705165398036) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819754097288069172))))) (node (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 864790088797028396) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 1008922872280514644) (lf 7047094281) (lf 7047094281)) (node (lf 7449960551) (lf 936830091722489876) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017453136398098442) (lf 1116998268757737483) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 7517061164) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 6272523563778688778248) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 1071941381091754010) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 136348770959466) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 7084387493895012302902) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288921) (lf 7231871349203642138632) (lf 6510288921) (lf 6510288921)) (node (lf 3195211) (lf 7674728331454972461094) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897477251082) (lf 954846691403137048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 1116998268757835840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1908963) (lf 7453151215494289850380) (lf 1908963) (lf 1908963)) (node (lf 3506557) (lf 7674755370644922777670) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597587) (lf 98963563118603) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 100062672109612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 8191327227616722354196) (lf 958547) (lf 958547))) (node (node (lf 1433735) (lf 116557292978260) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 837768493851426868) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 7453151213295266594824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 972874282441244704) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957683957892) (lf 83568923869208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532533) (lf 954863182198439990) (lf 532533) (lf 532533)) (node (lf 1117015867454570648) (lf 7231916385199915925512) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135))) (node (node (lf 10478020867438799912972) (lf 83570400772120) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581246) (lf 105560633196608) (lf 1581246) (lf 1581246)) (node (lf 108203214782563847118798918) (lf 7969687071156861091852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 864774695634010123) (lf 8560262142076933308496) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 13221798021) (lf 1035927979182309430) (lf 13221798021) (lf 13221798021)) (node (lf 7046733833) (lf 1116998268757737516) (lf 7046733833) (lf 7046733833)) (node (lf 7449731143) (lf 1035951066711900256) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 7231871356900223533078) (lf 958549) (lf 958549))) (node (node (lf 11879456905) (lf 1117010364661170262) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1035926877187440692) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 8559964864919107715080) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211559) (lf 7969741127546529169444) (lf 3211559) (lf 3211559))) (node (node (lf 7896026205551489900678) (lf 7084369463003828371480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455804051482) (lf 963870383332311094) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105784551419033653416149022) (lf 7674728314962298044424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457383) (lf 7305793455477668479024) (lf 3457383) (lf 3457383))) (node (node (lf 6375596055) (lf 8486313007608072929308) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 116555749425228) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191)) (lf 810733703893778460))) (node (node (node (lf 83572548509830) (lf 105562445021248) (lf 83572548509830) (lf 83572548509830)) (node (lf 102266058326154) (lf 117653784674348) (lf 102266058326154) (lf 102266058326154)) (node (lf 7584096337) (lf 936825696159399948) (lf 7584096337) (lf 7584096337)) (node (lf 16577781975) (lf 7674737329858134196246) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 123154362925152) (lf 12013756563) (lf 12013756563)) (node (lf 12148162708) (lf 9150548929844295155764) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 999873890375434248) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 8560289139485441769508) (lf 3391803) (lf 3391803))) (node (node (lf 5972959257) (lf 8265006119719660945432) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 1116992771199991862) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 8781587002582412951560) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473779) (lf 7305793463174249873470) (lf 3473779) (lf 3473779))) (node (node (lf 87046201075363972785569808) (lf 9150422815860589019164) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047012421) (lf 126451354222668) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 8559964871516177481748) (lf 8121098345) (lf 8121098345)) (lf 9060433964)))) (node (node (node (node (lf 1106053) (lf 954862086377865268) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 1008905279020367916) (lf 98967120789636) (lf 98967120789636)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 8560036929110215540756) (lf 16040902830) (lf 16040902830))) (node (node (lf 85771370446980) (lf 123154362794060) (lf 85771370446980) (lf 85771370446980)) (node (lf 4228243495) (lf 7084369478396991160372) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7674611231267590848538) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 702645109854011416) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986125593821334) (lf 8264979114614571089974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 7969741112153366380552) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440973) (lf 7969885243834116915238) (lf 3440973) (lf 3440973))) (node (node (lf 6862900449933387776138) (lf 8486466127796380549144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 8486457142587358347328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15235326117) (lf 8559955859918876213260) (lf 15235326117) (lf 15235326117)) (node (lf 3408255) (lf 8191291226307494019142) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 837769590141796363) (lf 1409392645) (lf 1409392645)) (node (lf 7046750245) (lf 1008908577555300396) (lf 7046750245) (lf 7046750245)) (node (lf 1495239061920104460) (lf 1117010363385987158) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 7969687076654419230742) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 116555346771979) (lf 1695919) (lf 1695919)) (node (lf 7583703085) (lf 7822284277342989189172) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721043) (lf 8559955857719852957704) (lf 52232775721043) (lf 52232775721043)) (node (lf 3227927) (lf 936857579513495584) (lf 3227927) (lf 3227927))) (node (node (lf 84022336846697872777953286) (lf 6715425574329711493144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 991285) (lf 100063074943030) (lf 991285) (lf 991285)) (node (lf 50033349713947) (lf 7969786148149640167432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473755) (lf 7453340383171314171946) (lf 3473755) (lf 3473755))) (node (node (lf 10537353356) (lf 819740897712635932) (lf 10537353356) (lf 10537353356)) (node (lf 4765294659) (lf 1008911877164236864) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643239) (lf 882782497342226444) (lf 128108608643239) (lf 128108608643239)) (node (lf 1008889885857349639) (lf 8781695128555888640080) (lf 1008889885857349639) (lf 1008889885857349639)))) (node (node (node (lf 319495) (lf 1116992772206690358) (lf 319495) (lf 319495)) (node (lf 860169) (lf 123151745384492) (lf 860169) (lf 860169)) (node (lf 16040730831) (lf 1117015860944126048) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 8560036930209727168534) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 9060565082) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 7896161325630509187124) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 7010456377123196321800) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195179) (lf 7231916400593078714404) (lf 3195179) (lf 3195179))) (node (node (lf 1677910037) (lf 819738701105381400) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454634) (lf 100062672404534) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926440472734) (lf 8781532959386884407304) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457387) (lf 7969885249331675054128) (lf 3457387) (lf 3457387))) (node (node (lf 14966579355) (lf 6863008536317934354460) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 117654858416204) (lf 14295801989) (lf 14295801989)) (node (lf 8781695141208057757862) (lf 8560145011103226118156) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008892087766876188))) (node (node (node (lf 352267) (lf 105559156588555) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 123151745499180) (lf 33538124898317) (lf 33538124898317)) (node (lf 123159329751184) (lf 127551201411104) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147481) (lf 7969930271034297679894) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801122323) (lf 1117015860944044043) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309043) (lf 98963563429940) (lf 4228309043) (lf 4228309043)) (node (lf 48934106603545) (lf 6493992579054663139336) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162431) (lf 7305703377987562766374) (lf 3162431) (lf 3162431))) (node (node (lf 119307280507017) (lf 9150449835259330035736) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356244535) (lf 8265006138411358617658) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313232) (lf 8560289124092278980616) (lf 15101313232) (lf 15101313232)) (node (lf 3408249) (lf 8560181067388035842110) (lf 3408249) (lf 3408249))) (node (node (lf 3422904355) (lf 864776897476165660) (lf 3422904355) (lf 3422904355)) (node (lf 5436399625) (lf 136347495825484) (lf 5436399625) (lf 5436399625)) (node (lf 16644907238) (lf 7231817312605183361044) (lf 16644907238) (lf 16644907238)) (lf 123151745122315)))) (node (node (node (node (lf 1597573) (lf 98965375369268) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 1116991671687872556) (lf 6912663591) (lf 6912663591)) (node (lf 58829979639883) (lf 1008923970718351446) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 7453376399873705295892) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 7114162187) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 819754094268170292) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 5534689829625983565832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 7969786158045244817434) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626117) (lf 8486204919017992585240) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 7822284278442500816950) (lf 450613) (lf 450613)) (node (lf 136903762043033) (lf 6494019600652427411464) (lf 136903762043033) (lf 136903762043033)) (node (lf 3391829) (lf 7969903258232626429990) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 83569997987864) (lf 1286173) (lf 1286173)) (node (lf 4362592317) (lf 963875879414054976) (lf 4362592317) (lf 4362592317)) (node (lf 1613989) (lf 7674521151578461880332) (lf 1613989) (lf 1613989)) (node (lf 126452897726475) (lf 8560262136579375169606) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 10000343173) (lf 864791193341919286) (lf 10000343173) (lf 10000343173)) (node (lf 319497) (lf 105558217064492) (lf 319497) (lf 319497)) (node (lf 5436465227) (lf 123152819290202) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 936831191234117654) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 117656804606038) (lf 3288473613) (lf 3288473613)) (node (lf 12886352046) (lf 8486367063997741006900) (lf 12886352046) (lf 12886352046)) (node (lf 65427317907479) (lf 6493929528659879837704) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277083) (lf 1044953867785797664) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 7896017195049270280216) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120705049) (lf 8265096208204882935862) (lf 8120705049) (lf 8120705049)) (node (lf 1558295504352788506) (lf 7305766411889671651336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375457) (lf 8781505956480817807402) (lf 3375457) (lf 3375457))) (node (node (lf 2214846491) (lf 85769020866588) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150620994035402981440) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 8560027917512914272268) (lf 135805324288199) (lf 135805324288199)) (lf 1035911486239457304))) (node (node (node (lf 1368199) (lf 1008908580441292858) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 136347495530540) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 136347495825514) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 7305766419586253045782) (lf 974935) (lf 974935))) (node (node (lf 3422773267) (lf 9329049690) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 954862084163272756) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 8559982879317617229832) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457325) (lf 8560081973902582349860) (lf 3457325) (lf 3457325))) (node (node (lf 1677910025) (lf 819738702581776408) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 1008906379203444790) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609909481630) (lf 8191246156226359771144) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408241) (lf 8191291214212866113584) (lf 3408241) (lf 3408241))) (node (node (lf 35736342732825) (lf 819740900128636956) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 7114276940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8560262104693537964044) (lf 1908841) (lf 1908841)) (lf 100059182366731))) (node (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 11068316686594672508964) (lf 136347495645228) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1728595) (lf 909831586185822270) (lf 1728595) (lf 1728595)) (node (lf 16712122584) (lf 747682203089240090) (lf 16712122584) (lf 16712122584))) (node (node (lf 46732801187861) (lf 126452897808486) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1008905280094470196) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 7674584199774221926408) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 118757524684948) (lf 1008889885857775640) (lf 118757524684948) (lf 118757524684948)) (node (lf 4228341815) (lf 9150548933142830039098) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 666609712812425228) (lf 7181492323) (lf 7181492323)) (node (lf 3506553) (lf 7969885260326791331908) (lf 3506553) (lf 3506553))) (node (node (lf 12013838499) (lf 1116978477548535836) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 963886875604074580) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545429098538) (lf 8191048004439824875540) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 7516553227)))) (node (node (node (node (lf 1204363) (lf 1035926877187244043) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 954863182198259756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13826089098) (lf 1117010363385856086) (lf 13826089098) (lf 13826089098)) (node (lf 1657386792661942320) (lf 7969903248337021779988) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 7516815371) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 819754095744565300) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 6272559592575707807752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 855775192826560544) (lf 3211535) (lf 3211535))) (node (node (lf 6641530511650192507012) (lf 864774695634173976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705079) (lf 8486367065097252634678) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930329) (lf 7674611221371986198536) (lf 136904298930329) (lf 136904298930329)) (node (lf 3359063) (lf 8191291208715307974694) (lf 3359063) (lf 3359063))) (node (node (lf 18143888187405) (lf 1008889886931681304) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575905) (lf 9150548936441364922432) (lf 4362575905) (lf 4362575905)) (node (lf 61029942616103) (lf 7010456379322219577356) (lf 61029942616103) (lf 61029942616103)) (node (lf 810731505138958360) (lf 7969930299621600002122) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 11074117765) (lf 1008906381149601846) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 1008911876090232876) (lf 3288637449) (lf 3288637449)) (node (lf 5302214727) (lf 1117019159478976602) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1071939182068498454) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035945568885194763) (lf 5436219409) (lf 5436219409)) (node (lf 12886352016) (lf 954862082686812212) (lf 12886352016) (lf 12886352016)) (node (lf 122610110882003) (lf 7453160220494521352200) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553))) (node (node (lf 118209782145171) (lf 810731502924365848) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399019) (lf 9150539923744552026166) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338139) (lf 8560145008904202862600) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 7453340386469849055280) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 6862999529118679597084) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 116554273030220) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8560036924712169029644) (lf 131407143526567) (lf 131407143526567)) (lf 83572212711448))) (node (node (node (lf 684626317392527492) (lf 102262098051083) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 1035944469373550636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 1044909888193232904) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 8781505945485701529622) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1035951066443415563) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 8265105214304626065460) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 882780298318970888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424567) (lf 7969930278730879074340) (lf 3424567) (lf 3424567))) (node (node (lf 48930482233365) (lf 9150422813661565763608) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094124061) (lf 1035927977370370102) (lf 4094124061) (lf 4094124061)) (node (lf 53332287299617) (lf 8560199052099731406856) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506545) (lf 8560262124484747264048) (lf 3506545) (lf 3506545))) (node (node (lf 87045020344130017658339344) (lf 9150404801462079504412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035945575395639430) (lf 123152416637004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 7453160227091591118868) (lf 8121032807) (lf 8121032807)) (lf 105562444922924))) (node (node (node (lf 42333143932933) (lf 105560632983559) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 1117015860944044076) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 999917872384557144) (lf 6107619411) (lf 6107619411)) (node (lf 7986864223) (lf 891797393312579610) (lf 7986864223) (lf 7986864223))) (node (node (lf 86321931657363) (lf 1117019159478976523) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 9150620987438333214772) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 8781388844198808289288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260743) (lf 8191210143922015158310) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 1116976278525280280) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 963875879145537600) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859779) (lf 6493920523659648335884) (lf 1859779) (lf 1859779)) (node (lf 3391869) (lf 8191291225207982391364) (lf 3391869) (lf 3391869))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 5973254153) (lf 116555346821204) (lf 5973254153) (lf 5973254153)) (node (lf 1957999) (lf 747678904554356756) (lf 1957999) (lf 1957999)) (lf 819754091852234763))))) (node (node (node (node (node (lf 286731) (lf 864790093830291508) (lf 286731) (lf 286731)) (node (lf 3557138469) (lf 98961147199532) (lf 3557138469) (lf 3557138469)) (node (lf 7047159817) (lf 9150593983432754987092) (lf 7047159817) (lf 7047159817)) (node (lf 7449960495) (lf 972858889278324756) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 1116998270033264704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154468903) (lf 136347495776300) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 6493884492663606050824) (lf 14430134467) (lf 14430134467)) (node (lf 210014103650366) (lf 7969741122048971030554) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 136348770959472) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 7822257256844736544822) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 7305658325498614562824) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342667) (lf 7969876236634862157862) (lf 3342667) (lf 3342667))) (node (node (lf 85232590957989897410068490) (lf 9150539907251877609496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7084410014100092207262) (lf 7896161332227578953792) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638225093) (lf 7674512144379207122956) (lf 15638225093) (lf 15638225093)) (node (lf 3539325) (lf 8191264204709729747014) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597603) (lf 98965375549492) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 100063074762796) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 1035945569153761366) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 8560262109091584475156) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 1008922873824018516) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 837768494254080052) (lf 1450033) (lf 1450033)) (node (lf 117112082825364) (lf 7674512142180183867400) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195157) (lf 972881979022753824) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957885309060) (lf 1035911484024389656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362510361) (lf 1008906378532192310) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454554264) (lf 7305703361494888349704) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3359067) (lf 8781623047872106397734) (lf 3359067) (lf 3359067))) (node (node (lf 86322065875085) (lf 1116976278525526040) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1116998268757950528) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798886) (lf 738667307118886924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 864774700667502616) (lf 8781623070961850581072) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 7231862348606289805445) (lf 100063074762759) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 401417) (lf 116553870311468) (lf 401417) (lf 401417)) (node (lf 14027448523) (lf 1035951067114553440) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 7305658333195195957270) (lf 958517) (lf 958517))) (node (node (lf 14026940553) (lf 123154362794074) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 98963160662068) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 8781325793804024987656) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227943) (lf 8191102056431446442020) (lf 3227943) (lf 3227943))) (node (node (lf 7896026205551422750854) (lf 819738700165857304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455803985946) (lf 9150548930943806783542) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025162959) (lf 7969876220142187741192) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359083) (lf 7674728336952530599984) (lf 3359083) (lf 3359083))) (node (node (lf 6375858207) (lf 810733701947621404) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 1117009263874179148) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 7453277316283856453644) (lf 135805189808295) (lf 135805189808295)) (lf 819740897712504843))) (node (node (node (lf 1138699) (lf 954868679756480523) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1008923970718318636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223377) (lf 999876090942701580) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 7969885235038023893014) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 123152819290123) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 1008905279020679220) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 1044909887320227848) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473723) (lf 8560054953404329705510) (lf 3473723) (lf 3473723))) (node (node (lf 5972893705) (lf 8486367048604578218008) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 7822284280641524072506) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 8191327221019652587528) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506547) (lf 7969876249829001691198) (lf 3506547) (lf 3506547))) (node (node (lf 1335331) (lf 864776895462899740) (lf 1335331) (lf 1335331)) (node (lf 4765294601) (lf 1117019159478976588) (lf 4765294601) (lf 4765294601)) (node (lf 925801) (lf 6051225691885624573972) (lf 925801) (lf 925801)) (lf 6040158219)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1035926877187244076) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 116555749605460) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 7305676346494193844244) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 123154631229516) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 819754093328646196) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 7453115184498247565320) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 7822122132363240767512) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 8486340043499488362550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764505) (lf 8191102041038283653128) (lf 119311441764505) (lf 119311441764505)) (node (lf 3457357) (lf 8191246172719034187814) (lf 3457357) (lf 3457357))) (node (node (lf 711654513434574986) (lf 963853890255241240) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 954868681233039424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908933) (lf 8781316788803793485836) (lf 1908933) (lf 1908933)) (node (lf 3441023) (lf 8560226107782356140102) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 864791188308672519) (lf 2483134469) (lf 2483134469)) (node (lf 401447) (lf 102261695397932) (lf 401447) (lf 401447)) (node (lf 1495237412451287052) (lf 1117010363386036310) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 8781343815899115896854) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 116557293158484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 7896071253637961613364) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 5682272789415183171592) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 1044943972181000224) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 7084360455804573614104) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120606745) (lf 1116992771199696950) (lf 8120606745) (lf 8120606745)) (node (lf 1558297154224275530) (lf 8560081958509419560968) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490139) (lf 7674701312056231444522) (lf 3490139) (lf 3490139))) (node (node (lf 86321998758028) (lf 837755296490553372) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 9150593972437638709312) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 891789696731185164) (lf 135805726957799) (lf 135805726957799)) (node (lf 1008889888475185176) (lf 8560289168072744091736) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 581639) (lf 1116992772475125814) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 126450682921004) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1117015860944175200) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 8781397859094644441110) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 7114276875) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 954862083089530932) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 7305604282303086018568) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768329) (lf 8264961083723387158552) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454618) (lf 100063075057718) (lf 104466155454618) (lf 104466155454618)) (node (lf 123160269340830) (lf 7453376393276635529224) (lf 123160269340830) (lf 123160269340830)) (node (lf 3506539) (lf 8560181059691454447664) (lf 3506539) (lf 3506539))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 116561454579844) (lf 117655261069388) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 7305793435686459179020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035913683047514123))) (node (node (node (lf 614411) (lf 105562445135936) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 126450683035692) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440272) (lf 792723702222815268) (lf 14027440272) (lf 14027440272)) (node (lf 13872496543863466164312) (lf 8191327228716233981974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004497941) (lf 1117015862219309152) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309031) (lf 1116991671688183860) (lf 4228309031) (lf 4228309031)) (node (lf 6510288983) (lf 7231862342004387381256) (lf 6510288983) (lf 6510288983)) (node (lf 3244351) (lf 7674638259462424887334) (lf 3244351) (lf 3244351))) (node (node (lf 119307280490633) (lf 954846689524023320) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592315) (lf 8486367067296275890234) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062288) (lf 8781695088973470040072) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424633) (lf 8560226103384309628990) (lf 3424633) (lf 3424633))) (node (node (lf 87650737709102135901454371) (lf 864776897878818844) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159879) (lf 963886874530332756) (lf 7047159879) (lf 7047159879)) (node (lf 61030076801099) (lf 7305604288900155785236) (lf 61030076801099) (lf 61030076801099)) (lf 123154631229484)))) (node (node (node (node (lf 1204359) (lf 1008905281637974068) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 837769590141796396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1035945568885227606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913489) (lf 7969885233938512265236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 9329000524) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8264961099116549947444) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 5682263782215928414216) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 7674737332057157451802) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 702645112269930520) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421721) (lf 7896071254737473241142) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 7010528434717234380808) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424597) (lf 8560199068592405823526) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 83570400641048) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 8265105220901695832128) (lf 4362592305) (lf 4362592305)) (node (lf 127558517031076) (lf 6051225687487578062860) (lf 127558517031076) (lf 127558517031076)) (node (lf 136348770959367) (lf 8560289158177139441734) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 11074084997) (lf 954863185621057590) (lf 11074084997) (lf 11074084997)) (node (lf 860199) (lf 954868679756480556) (lf 860199) (lf 860199)) (node (lf 5436465223) (lf 1117015860944044122) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 972859988789952534) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1008923973335646294) (lf 2214731785) (lf 2214731785)) (node (lf 11879694480) (lf 864790091615698996) (lf 11879694480) (lf 11879694480)) (node (lf 103367511432038939215151174) (lf 7010438362724686807048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490077) (lf 1071984262045827104) (lf 3490077) (lf 3490077))) (node (node (lf 118207768879251) (lf 810731501850624024) (lf 118207768879251) (lf 118207768879251)) (node (lf 991257) (lf 8486457137089800208438) (lf 991257) (lf 991257)) (node (lf 12765570287405265141786) (lf 7453340364479616499720) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408225) (lf 8191291210914331230250) (lf 3408225) (lf 3408225))) (node (node (lf 2214846487) (lf 85769423519772) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 105560633327680) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 7010510422517748121612) (lf 135805324288167) (lf 135805324288167)) (lf 1035911484024225803))) (node (node (node (lf 1630343) (lf 1035930175722176523) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 963886874261880876) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 666607519493423112) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 7969849206241004863510) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 136348502523994) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 954862084565925940) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 738665108095631368) (lf 135804116066455) (lf 135804116066455)) (node (lf 3506477) (lf 7969849213937586257956) (lf 3506477) (lf 3506477))) (node (node (lf 5972893719) (lf 9150404799263056248856) (lf 5972893719) (lf 5972893719)) (node (lf 4362575931) (lf 1008906379606097974) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 8560181037701221892104) (lf 1843297) (lf 1843297)) (node (lf 3441009) (lf 8560226095687728234544) (lf 3441009) (lf 3441009))) (node (node (lf 53328528777241) (lf 8264961085922410414108) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 7516930124) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 5682272796012252938260) (lf 66528037642343) (lf 66528037642343)) (lf 102258474057739))) (node (node (node (lf 1663115) (lf 1035933474257109003) (lf 1663115) (lf 1663115)) (node (lf 11068316686594672508940) (lf 1035951066443415596) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839167571) (lf 972891876573773904) (lf 5839167571) (lf 5839167571)) (node (lf 136905708339416) (lf 765696601867157530) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83417800140907063963435012) (lf 126451354222603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 9150593965840568942644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 7969732104954111623176) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 8781442903887011250214) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 1035911484024651800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228341807) (lf 1116994970223067194) (lf 4228341807) (lf 4228341807)) (node (lf 7181459523) (lf 6051198665889813790732) (lf 7181459523) (lf 7181459523)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 15235063971) (lf 954848890426392604) (lf 15235063971) (lf 15235063971)) (node (lf 7047094341) (lf 9150548947436481200212) (lf 7047094341) (lf 7047094341)) (node (lf 1630363545428901930) (lf 8559982885914686996500) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9329049644)))) (node (node (node (node (lf 1335435) (lf 98965107064884) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 100061598367788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624688778) (lf 8486511197877514797142) (lf 13624688778) (lf 13624688778)) (node (lf 1657386792259289136) (lf 8191264177221939052564) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1433739) (lf 9329049676) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 9150404814656219037748) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 6493920521460625080328) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244303) (lf 972868784883023904) (lf 3244303) (lf 3244303))) (node (node (lf 7822122132367603810436) (lf 83567984345112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 450585) (lf 864791191127326774) (lf 450585) (lf 450585)) (node (lf 1117015867454570708) (lf 7969759126551875895304) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408215) (lf 8560226090190170095654) (lf 3408215) (lf 3408215))) (node (node (lf 33537319477261) (lf 9150593950447406153752) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362477601) (lf 1008911876090445888) (lf 4362477601) (lf 4362477601)) (node (lf 57731273252903) (lf 7231817308207136849932) (lf 57731273252903) (lf 57731273252903)) (node (lf 819738704125280280) (lf 8191291228506517274698) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 13221601413) (lf 1008906378532012043) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 1035933474257109036) (lf 7046832165) (lf 7046832165)) (node (lf 6375989323) (lf 7517061210) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 6125057705276382412822) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 117654858416139) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 963869282075770932) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 7674521149379438624776) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244321) (lf 7305658340891777351716) (lf 3244321) (lf 3244321))) (node (node (lf 6715326495144419672198) (lf 810731503327019032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 963870381855916086) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338135) (lf 8781505937789120135176) (lf 6510338135) (lf 6510338135)) (node (lf 3359079) (lf 7674701315354766327856) (lf 3359079) (lf 3359079))) (node (node (lf 4228112411) (lf 7084360458003596869660) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1008922871206674508) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631)) (lf 83571944325144))) (node (node (node (lf 684626317392527492) (lf 1116994971229945914) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 116555346772012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223437) (lf 738667312554737676) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 7305793441184017317910) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 123154362876000) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 8486466143189543338036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 891787497707929608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178809) (lf 8191291207615796346916) (lf 3178809) (lf 3178809))) (node (node (lf 1677893641) (lf 7822284261949826400280) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 9150620988537844842550) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 7969930263337716285448) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359091) (lf 8781623053369664536624) (lf 3359091) (lf 3359091))) (node (node (lf 87046200935750735069642768) (lf 7084387479601361141788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575865442438) (lf 123152819290188) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032807) (lf 7674521155976508391444) (lf 8121032807) (lf 8121032807)) (lf 9060319276))) (node (node (node (lf 42334217805837) (lf 105562176880704) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 126450951569452) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 5460866824533992112136) (lf 6107586579) (lf 6107586579)) (node (lf 7449862207) (lf 909811792090497050) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516071190675) (lf 1117019160754192486) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 98963563561012) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 6272640657369000624136) (lf 8120901717) (lf 8120901717)) (node (lf 3408201) (lf 8560145025396877279270) (lf 3408201) (lf 3408201))) (node (node (lf 50031738724379) (lf 7896161310237346398232) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405487) (lf 105559156686912) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 1116978477548830748) (lf 12013887651) (lf 12013887651)) (node (lf 7046995977) (lf 116555749474388) (lf 7046995977) (lf 7046995977)) (node (lf 62129856929895) (lf 855765297221861396) (lf 62129856929895) (lf 62129856929895)) (lf 819754097556504628))))) (node (node (node (node (node (lf 286739) (lf 98961147199499) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 954862082686615596) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593296452) (lf 1035944469642133588) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7449927727) (lf 1071938082556870676) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 9060433996) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228243499) (lf 136347495825452) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 7010393326728413020168) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 8560036932408750424090) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657349) (lf 6715317487938654404632) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220161190) (lf 7896044233139708969014) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 7453232278088559411208) (lf 8120901657) (lf 8120901657)) (node (lf 3375437) (lf 7453376409769309945894) (lf 3375437) (lf 3375437))) (node (node (lf 102815008792731) (lf 963853889181499416) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327662) (lf 954868680159297600) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15638225061) (lf 7969660049559096819724) (lf 15638225061) (lf 15638225061)) (node (lf 3359103) (lf 8781560015069509140550) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 1116991672695062580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319525) (lf 1116992771199516716) (lf 319525) (lf 319525)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 8560289130689348747284) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 7583703087) (lf 9150422829054728552500) (lf 7583703087) (lf 7583703087)) (node (lf 118761551593620) (lf 7969660047360073564168) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227925) (lf 891820483057057824) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 83570400264216) (lf 1237015) (lf 1237015)) (node (lf 8120705077) (lf 1035927976699068470) (lf 8120705077) (lf 8120705077)) (node (lf 52232909905995) (lf 7453277314084833198088) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391835) (lf 8560289140584953397286) (lf 3391835) (lf 3391835))) (node (node (lf 86321998758028) (lf 1116976278525575192) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581232) (lf 8486511185782886891584) (lf 1581232) (lf 1581232)) (node (lf 108203214755541699262988326) (lf 747674506507845644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 963853892201398296) (lf 8560289163674697580624) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 73735) (lf 100064618741814) (lf 73735) (lf 73735)) (node (lf 860209) (lf 117653516156972) (lf 860209) (lf 860209)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7969741119849947774998) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 123154631229530) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 98963563315252) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 693629111553441800) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260711) (lf 8560036937906308562980) (lf 3260711) (lf 3260711))) (node (node (lf 1253401) (lf 7822239225953552613400) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 1008906378532306998) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162911) (lf 8191237149027105013768) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391851) (lf 7969876242132420296752) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 810733702350274588) (lf 10671579287) (lf 10671579287)) (node (lf 5704818693) (lf 117653784674380) (lf 5704818693) (lf 5704818693)) (node (lf 9076870068535266394310) (lf 7674638245168773726220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 864776894657298443))) (node (node (node (lf 106507) (lf 963875882433953856) (lf 106507) (lf 106507)) (node (lf 33538393350187) (lf 117655261069356) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965201) (lf 1044912087216488460) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 8191246163922941165590) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1117015860944044039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148048020) (lf 1035926877187555380) (lf 12148048020) (lf 12148048020)) (node (lf 5973401685) (lf 6125057697579801018376) (lf 5973401685) (lf 5973401685)) (node (lf 3506491) (lf 7010555472807673069606) (lf 3506491) (lf 3506491))) (node (node (lf 84122774184073) (lf 864774698452910104) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 7896071256936496496698) (lf 4094009373) (lf 4094009373)) (node (lf 123709958062288) (lf 8560262102494514708488) (lf 123709958062288) (lf 123709958062288)) (node (lf 3252619) (lf 7674737351848366751806) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 7822284264148849655836) (lf 2617548835) (lf 2617548835)) (node (lf 5973352519) (lf 7517061196) (lf 5973352519) (lf 5973352519)) (node (lf 991337) (lf 6125012668180596998164) (lf 991337) (lf 991337)) (lf 9328869420)))) (node (node (node (node (lf 1204357) (lf 963869285632622644) (lf 1204357) (lf 1204357)) (node (lf 6912532515) (lf 98963160465452) (lf 6912532515) (lf 6912532515)) (node (lf 50032947060803) (lf 1117009263874359380) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040706222) (lf 8191120062033862934548) (lf 16040706222) (lf 16040706222))) (node (node (lf 81605370723245044590002182) (lf 126450682920971) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 7822239241346715402292) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 7674476113383164837896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3449251) (lf 8781415875692177211418) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 7895909108658213191704) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9150422830154240180278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 8560036922513145774088) (lf 136904298930391) (lf 136904298930391)) (node (lf 3490125) (lf 8560181054193896308774) (lf 3490125) (lf 3490125))) (node (node (lf 837756402579759242) (lf 9150548914451132366872) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 860289795624386718) (lf 954868681635692608) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908901) (lf 7231799293808627335180) (lf 1908901) (lf 1908901)) (node (lf 3473791) (lf 8781587036667273412678) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 4630618117) (lf 4630618117)) (node (lf 3288653833) (lf 102262098051116) (lf 3288653833) (lf 3288653833)) (node (lf 1495239061920055308) (lf 1035951066443415642) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 855766396733489174) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 864790090541957172) (lf 7583834161) (lf 7583834161)) (node (lf 47834326425623) (lf 675614713043927048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 972891874627551264) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279848181766) (lf 810731500911099928) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532505) (lf 7896161326730020814902) (lf 532505) (lf 532505)) (node (lf 1558297154224275482) (lf 8781442887394336833544) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293535) (lf 8191210146121038413866) (lf 3293535) (lf 3293535))) (node (node (lf 10537304204) (lf 864776894657429532) (lf 10537304204) (lf 10537304204)) (node (lf 13356277955) (lf 1035933474525855808) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 936825693675978764) (lf 131407277777095) (lf 131407277777095)) (node (lf 1008889885857349643) (lf 8781695132953935151192) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 1122439) (lf 864793387331960843) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 7114162220) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972619) (lf 1117019159479009382) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7969786155846221561878) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 9329000538) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8265096207105371308084) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 7453178234893030866952) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375405) (lf 7674638258362913259556) (lf 3375405) (lf 3375405))) (node (node (lf 2214797335) (lf 8486322012608304431128) (lf 2214797335) (lf 2214797335)) (node (lf 104466155389082) (lf 1116992771199811638) (lf 104466155389082) (lf 104466155389082)) (node (lf 123160269275294) (lf 7674737322161552801800) (lf 123160269275294) (lf 123160269275294)) (node (lf 3285391) (lf 7969903263730184568880) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 123151745499212) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8191291194421656813580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1116978478555529244))) (node (node (node (lf 1155211) (lf 1008911876090232839) (lf 1155211) (lf 1155211)) (node (lf 33538393350157) (lf 7114276908) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329751184) (lf 936845487368699952) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905775456473) (lf 8560262110191096102934) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190542357) (lf 126450951569419) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309015) (lf 8486511179185817124916) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769431) (lf 7305649318299359805448) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 7969786164642314584102) (lf 3277119) (lf 3277119))) (node (node (lf 84122707067016) (lf 963853888912982040) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592311) (lf 9150449853951027707962) (lf 4362592311) (lf 4362592311)) (node (lf 15101264080) (lf 5534689831825006821388) (lf 15101264080) (lf 15101264080)) (node (lf 3449251) (lf 8191327250706466537534) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 5973270537) (lf 8265105231896812109908) (lf 5973270537) (lf 5973270537)) (node (lf 61030076604459) (lf 7674539170375017906196) (lf 61030076604459) (lf 61030076604459)) (lf 126450682658827)))) (node (node (node (node (lf 1335431) (lf 1008905281906409524) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 864791188308672556) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 117654858448982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662138960) (lf 8191246162823429537812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1433745) (lf 7516815367) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8486322028001467220020) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 666607513789169672) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 8191327230915257237530) (lf 3195149) (lf 3195149))) (node (node (lf 117110136348821) (lf 9150287705672744402968) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623157) (lf 864791190053584950) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 7231889363602151653384) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473749) (lf 8781559997477323096102) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 1116976278525394968) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 8486466149786613104704) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (node (lf 83565836697611) (lf 8781650087062056714310) (lf 83565836697611) (lf 83565836697611)))) (node (node (node (lf 13221568645) (lf 963870384875814966) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 963875879145439276) (lf 7046750217) (lf 7046750217)) (node (lf 6376005711) (lf 126450951569498) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 999881586956828694) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1008923973604081750) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 864790092018352180) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 7231799291609604079624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522845) (lf 6272640672762163413028) (lf 3522845) (lf 3522845))) (node (node (lf 100615985504407) (lf 8264952076524132401176) (lf 100615985504407) (lf 100615985504407)) (node (lf 11511308769138041061400) (lf 954863183674900534) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 1826911) (lf 7674701293364533772296) (lf 1826911) (lf 1826911)) (node (lf 3440993) (lf 8191327239711350259754) (lf 3440993) (lf 3440993))) (node (node (lf 4228128799) (lf 1116978477548273692) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1116998268758081600) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7453232280287582666764) (lf 128108608413863) (lf 128108608413863)) (lf 83569997447175))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 116554273030188) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 747672312786239496) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 136348770959450) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150539922645040398388) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 747672307484590088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522861) (lf 8560145024297365651492) (lf 3522861) (lf 3522861))) (node (node (lf 18143619751945) (lf 7084387477402337886232) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124085) (lf 9150593966940080570422) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018385) (lf 8781541966586139164680) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457393) (lf 8781587024572645507120) (lf 3457393) (lf 3457393))) (node (node (lf 53330676293661) (lf 8486322014807327686684) (lf 53330676293661) (lf 53330676293661)) (node (lf 963883583311200390) (lf 136347495645260) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161895) (lf 675621310113693716) (lf 7584161895) (lf 7584161895)) (lf 105562176487468))) (node (node (node (lf 1155085) (lf 1035933476740448320) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 123152416636972) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6107603027) (lf 999913474338046032) (lf 6107603027) (lf 6107603027)) (node (lf 16712007896) (lf 855768595756744730) (lf 16712007896) (lf 16712007896))) (node (node (lf 83418980732527781374738436) (lf 126453166243942) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 1035926877456089140) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 8191093033839028895752) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211591) (lf 7305766428382346068006) (lf 3211591) (lf 3211591))) (node (node (lf 118757524684936) (lf 83569997873176) (lf 118757524684936) (lf 118757524684936)) (node (lf 4228341791) (lf 9150593969139103825978) (lf 4228341791) (lf 4228341791)) (node (lf 7181459491) (lf 6124985642184786214924) (lf 7181459491) (lf 7181459491)) (node (lf 3219847) (lf 8781560013969997512772) (lf 3219847) (lf 3219847))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 5436383241) (lf 1008922871206723668) (lf 5436383241) (lf 5436383241)) (node (lf 1630361895557480490) (lf 8781343814799604269076) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348770959404)))) (node (node (node (node (lf 1597579) (lf 98963160465419) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1008906378532012076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 1008923971389489238) (lf 113263322349706) (lf 113263322349706)) (node (lf 974965) (lf 8560199058696801173524) (lf 974965) (lf 974965))) (node (node (lf 1695883) (lf 963886877550231636) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 7084387492795500675124) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708356) (lf 7231790284410349322248) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260687) (lf 1044926379994693664) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957885309074) (lf 954846689523761176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 991287) (lf 864791191529979958) (lf 991287) (lf 991287)) (node (lf 1008925627905638552) (lf 8560054936911655288840) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3424599) (lf 8781587019075087368230) (lf 3424599) (lf 3424599))) (node (node (lf 10478020867438799962124) (lf 1035911484293300248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953567408) (lf 1035933474257322048) (lf 12953567408) (lf 12953567408)) (node (lf 61029808365639) (lf 7305604284502109274124) (lf 61029808365639) (lf 61029808365639)) (node (lf 819738698689216523) (lf 8560262138778398425162) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 11074183301) (lf 1035927978913873974) (lf 11074183301) (lf 11074183301)) (node (lf 303113) (lf 105560230330412) (lf 303113) (lf 303113)) (node (lf 7449731147) (lf 136347495776346) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 7010501420816051503126) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 117656804786262) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 98962086920244) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 7969669054559328321544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277089) (lf 7453232293481722200100) (lf 3277089) (lf 3277089))) (node (node (lf 7895918115861830975622) (lf 9150395792063801491480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 8265105215404137693238) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639)) (node (lf 3408231) (lf 7969849220534656024624) (lf 3408231) (lf 3408231))) (node (node (lf 6375596059) (lf 810733699934355484) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1035944469373550668) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 8191120057635816423436) (lf 135805726941383) (lf 135805726941383)) (lf 1116976279532273688))) (node (node (node (lf 79174032212100) (lf 1116994971498381370) (lf 79174032212100) (lf 79174032212100)) (node (lf 95668988559498) (lf 116555749425196) (lf 95668988559498) (lf 95668988559498)) (node (lf 7583965261) (lf 792710508083281932) (lf 7583965261) (lf 7583965261)) (node (lf 16712130775) (lf 7453367393773962166294) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 123152416636939) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 963869283418030132) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 936823494652723208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227961) (lf 8191327236412815376420) (lf 3227961) (lf 3227961))) (node (node (lf 2214797321) (lf 7896071238244798824472) (lf 2214797321) (lf 2214797321)) (node (lf 4362575917) (lf 100063075188790) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315872) (lf 8191291192222633558024) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391859) (lf 8560289146082511536176) (lf 3391859) (lf 3391859))) (node (node (lf 87046201075363972919820304) (lf 837755299711893532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399685) (lf 1117015860944044108) (lf 5436399685) (lf 5436399685)) (node (lf 860263) (lf 7969669061156398088212) (lf 860263) (lf 860263)) (lf 5100634123))) (node (node (node (lf 80999653353768227677749252) (lf 105560632983563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 126451354222636) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652382) (lf 936833390257373210) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108257235091) (lf 136347495776263) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 1116991671688314932) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 6494001586253917896712) (lf 5973385241) (lf 5973385241)) (node (lf 3424585) (lf 8781505954281794551846) (lf 3424585) (lf 3424585))) (node (node (lf 85231410240267290920763402) (lf 8265096191712208519192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 1008911876090331200) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (node (lf 3441021) (lf 8560262135479863541828) (lf 3441021) (lf 3441021))) (node (node (lf 15235113123) (lf 819754091852234796) (lf 15235113123) (lf 15235113123)) (node (lf 7047159889) (lf 1117009263874228308) (lf 7047159889) (lf 7047159889)) (node (lf 7584211051) (lf 882786895388737556) (lf 7584211051) (lf 7584211051)) (lf 837768495797583924))))))
set_option maxRecDepth 524288 in
private def p27486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a380c73b0e011ad639d86b483db1d640f6474b8eb21d2a3a1c7590e851c363ac870c8e8b1e243a2473d8f121cf235fc74f0d7d19e63c286788ecb1e0c33c47638ef619e2360c7810cf118c63b286308d171d8c31841ed8d8207b2004c68b00111a263448008a13f0cfc0de828706f1418e068804920c54266223909ea09b014c84c50438cbe410a807c073201d3f6602a8fd8811701bc045408780de021a10dc0530435107603a841c8447014c111421f80a6087a10ec05304390886029822084bb01cc12e425f80e6097a130c07304c13f2e0398fca84c701cc13143d980aa0f6209ec0510279050e0288142828b01440a24063809e018a042c06f010902260378088828301440a0413f80a204fa7ddc0711f750636038818c831701c40c543db80aa0f6a1eec05507b90f5e02a83d69fe30edc7f846d38eb21b4a018c031009e4132398c01500460f62378c7310de11c1629e8a628de71bcc3824fff806a3ffa02ec03300b9433603881cb2181432e01a8fe4a1932824539832714713f36061829307460ae234fc0731f9914ae295875c817b02f434f50c78bae403234fc0311fc1023e34f808ea18b2c0c18f8b6ea187031c22380aca183031c85fc449015942f62588bc6802f005c008805ea177272c1b789dca17301ac83d50b78a7a305237bc6b10ded428e2548552a13f014c84f4777a1460782381c7770e0542d603982910159106e03a841aa0d3023c834812c883f01d420f50b380a60a4c05650b1837a01a406882f320f51a8e351808ea0b7011c0a6812c8d331a64047475f8efa1d7c31846ef8e9e1bba363c08f0d8e0782343c009011e416c34350af80a2073c262813e8d371a6c047505f867e023c82f817ea15b00fc855c1ef041542a604a82b0a14f11ec29c852ea0a7014c829425980d60962852c78b0dc71df437150a38d561af2850c5e90ce13f8e02780331fc5427e2db83dca13b192484dc53b208941d603780bf20e94266149821aa12f19e43b5877d0ef5016e04a80a100b542561b483a28d271a4c38c50538526414a393c77d0e4d1db63b7876c8d431a8404750938e461cec3c847138efa1c4a848c10905c5423e329853d0d0542360e4838ea1170b0c1b983428ef31de433c47878f121e1c81d5089889602b2843c4570a9d42160198060a0e702f48395083806a0182840c56509b941fe0f485a104291b163b386c4a0fb05340ed507b8092023c83481308dc31e243704fcf81520e3a34bc7770d2d1d7631886791f9e1d7283cc68320ef19e47e787868eff1dfc33c507580760212365c7770d9541ce037803101091a7634e808e8df31d9c37c5071875a12c41e9506f806a3f7a836c0351fc1016e019805aa0d741a40475067a0ce023a355c7670d5541a635587670d39419e34f8ff702554196171820a8d531dd435446b38e9e1aca831c1bb02554186027805a8d631ddc358505f8d62416e3bb869a83bb1ae40ee505983b6023c363d0590d7101760b3805c831f01c40c746ad8d5a1d3c36340f583b603d4352c6bb0eee1a92364c07320b51a3634686c8a0bb1e2c3a3c77d0e8d416e14d8260832301c406e8190a0b31dd434c5057812e0e3a82ac053053e414e0f7821aa0a3014c14f81ef0439413e3c787578c321a463488756a09b02f402e504b8c921a047dfcfbf0cd94126009802504151a5601b8fde8d1f1e1c3c686950d1e1d443a08619045a1692823c0c305690e260388190870f0e240538386a08b140423185e12015410e285867283f707e40fd863e8d271a4c3b9504183aa157a81fc139061540f632585db0cd940ee3248682a073042481450378cae0f4425a5029858a0b8a2b0c6790ac240a43bd50358cc219ca0f9c1f3004d40ce32f85130ce540c632a8682a05f0424816c2c705c540ae2ae871320531df439a5027821606a2812c47f0a1a042c2505023858e408608882e29f1f18041e88f8e8ec31d8431847158ede1c5280fc05909ea32fa80ec65d0ce1406e38887258f121c9280cc6310e521dbc3b05017896a4056388871b8f121c6a809c34d069e0b4c12f50118cb613c409484b6a01f0a6412f500d8cfe185c3c387890ea1402e33690098aba11c63b6876f0e6d11a6234809908e1401e32184e708ea1232802c00f00460f32801c34d06a2400603981f10536097a7ffc04f0186016a030c04f00c13ff603a844d076e107a7fdcffb1aba0fa46a84ffb9ff235841f68d4e8dd71dd43754ff987fe0f9c6aa46fb8df63fde3a786ac9feb0f642d485b30c7d3fce16382e083eb027c052802683e707cc0fa863e9fe3015422683d69fdf197c2a44fed81b612227f5c6330c72136a7f4c65d0ce93f9e06a811c9fcb013c7f1c0c300bd3f86027805e89bf0a5c30844d989be18d426c441980ea0ec420c454d80aa0ebc1ec45498a9a02a42a44fdf809e031402f4fdd8892153a7edc04f018a017220cc44508313f6622383d69faf1214243863d05c23f561048207004d3f4e208852d1fa319e43928fcf8f121de27e6c29d04c13f2e0fb825c9f9310442fa4fc784e63f1633c86d30eb21e027e1c63d0c6a071c0e483089f8310442994fbf8ed23ef63c487869f7703940c64a5f971e0d7c52f4fb98902120c0134fb7855a18727dac53908f614b25cac4f30a022e527d9c4f30a022cfa336c6410cd93ec622f846317bd) (q (ReplayFast.packedGroup 6 0x12dc80a848e9cef37f473b801b013604f40a291a32066464a8d1c01b013604f40a290331099468636086910c2d1d5e3ab86c0a33f44942f95191a0ee1a021a0c359068139de6fe831f1ced366e6d48d9a9cef0cc44194dfd813602741c783a29b5346446fe81991b51366e6cd8e76a33b0b9c8cdd0cb074d466629d852ea32f01bc03881aaa32b0c44414519386322212349c693091d36860cd81951b41451e34886c0a25744ac3bf4de9a28e12326cdcde90336366a8c8c195032e35f26d8c1991b61463e1499186a31b00f4043518b827211fc24f84db09ba114c2a651898c061c243c591808683094c1a041ff83fa07fc31f518783de08728c2c0d120d1460e036843d0d3146063288680a2ff11541ee517d852207c412e517b804645ac7dc811c9a5b45ec69682331de545ee123822d048a343a3c3c7870ed145e630c91778d221dc28bac1bb01a205fa8b9c7390ec945c606680d11ae145be0718388a0d30124834516d8086009a8b5c57f22d3199431f51678132025c30751658156026400bc0170439458e0e380dd02894586260915f88a60f723f7c44d0fdd41ae0da906b025d45762f9915b86d209341a551598e5a1e44395874b0bfe17c4312867e857702fc04342b38576025c1594f3384a617fc799515786f60b341a5515588da15aa8a9c295071d23d61d188f5074d22a61cd88a8a2a33ef433f514f88c6403289fc51b0ced23ee230900c91eb43a42b748dba12a2152464c2ef1c8d22ee23a84e5091d215623a88549153139429e908f0abe21d639c879090ab1394847848f0e2a1e32420c63705c5049606b818a823f0494007811e8f6b17fc340479381ae06320d0c7931192068446d853b09c601b4034912d0e4e1cd42ae846311e906860d088fb11921ed443a806900da143c28a88bb1152194c29f91150e5a1e4484a86828f6b138c0d088fb00d201b489f88db0a36143c28a87b5117622a432984750a7e4454394872d0e3e1e4425b8683024e04a41b4836d1082215433082cd061144fe27181a111f601a4036853b225a1ca439387150e3e1cd42af855d03b21ed428c8513115222ec23b90070ca60f7c25a5135874219c41b486470d01223e1aa913e8fdf0edc1ec47938f26223c46d47938f2601943f7913506be21d48a6c56f0ad20e9c87483a2a26b019c03588f5055609d436787452269452e31a8672a2931b04348861ca28f1c643b251458cbe19ca8a1c2c706a1450629f8534a27f0db41a241a183421dac3a3913580da01ac89a513d858e0b9289dc66709c144ce16287cc91df199c184488f80da01ac44788f511de446489985f4a27311fc25141a18c9206842f3866ca26f1b043a585f68343068427184fd09e622a445d912788fe128240dc2c505c91f363338139061106860d087cd0fdd068646480e90c8201a403680670ef21d9439286b5222a068440d88a88f9b0d9c1b191270f9944d647a88ef0beb17fc2fa51338e8a1c1a898c7130a7a44be39a855c90371f3408b810b10360cb43da512d8a7614c2895c715091d44a614d838aa24f206c08483350f6944062be9100a24b1d143bc512380da01ac2fa5121855a09d284bd0970cd9447e386872aa23b0b1c1a5511b83e2097a88cc06d00ce1184215511780d2019c1b081d7033d445623b8532a11b0a6c1a4908ca227003c105468b8b4a1d0c3455111809212c43b786fb0261443e140839906f1443614083990d421bc41bc510ba2163d2c1fd8f42a2170f941f78f46a213071c06e818aa20f038c163818aa20b030c881c0371fc144062bd8026a1ff04f40a284c502f143f615a80ab08d93e1606180629f07051c03145bf8b7e10dc2208f828b7f3e7421a8f848b7316e42df863e87770eec1dc863ea0bf01ac143905ea1f70ed41e650f988fe127a87bc45507b143d616282e0a1e7073c09e41dd8d520772878c00d1fc143be0069060a1db0a5c15a50eb86fe02b2874c29503a24302873c11d024a036417050e581aa0512871c6970d7543860079060868343541a050df875e0f5a86ec30105f218fa86dc45307ad418e1789062a1b304b47fb8008a1af1cb429650d58dc21de2869c3af09820f5a868c3af0799433e2588130a1871a640ee50658042003c06f9064a163073483fc0d5027941c60608086876b0ed41d9863ea0b741dc33f4ffb8eca3fe639c855c9feb1c3c3b2478988ee0f142464785806a41823c1c14d20c50c3609f8667060d0c16182863706191b3636686ef06f11e0602a8ff48efb00cc830477b851642c23bac04d20fd1dbe21e90708ecf174c7fd405f80aa017a3b1c05521851d860da905a8eb310047fc417f80d205fa0c0c06903010616034818480ff019c03f43d3809a0f4a0c1c06903050856025821482630124098412d809204b2097c049025d04ae024812a882b01b420a408180ce0202041c06701051d3e230842885bb191416e44918c86124224ac6430929124e3218492891f190c247425b80d6096a20bc06d082d1236321848c80bb014402e47418ede1d8239dc76f0e811c7e3b7871e8dff1dbc37f46db8ede1b6a384c77d0ec51bd63be87088da31df436846898ece1a2236fc7670dbd1a9e3b386a68d331dd434c46e98dea1ba236cc6f50db11b5e37a86d68d6f1bd435b47398e761ce2396c73b0e591c8e39d87228e331cec38c470f8e76) (ReplayFast.packedGroup 6 0xfc0914db186ca0d9c5094da39b4636c4740524b90e632fc0a58ca6a493031c2b64f1b87d63dd26d6c6650af2171a3b3cdad0ecd1d666d68d610eb2359a6d6cf1b1b59491e31f83b5248b16040134fbf8c923efc33f5243875e3f62920c351071d43de2d790f6a01f07dc80741dd837605340ee8782a47f113c2a7460b839a0e32304c6090156182a91ec6330c7207ec91dc293043948e601b9060a46f018c0308099114b004c1eb489fa46e2294277889ea46f13ec27488b4a46b0d7415f875ca4670f7c6af523188ee12328b9d1730ac548be2b2854a8df71bec1e94da3833606546d15227a44e148a7bacf7507ee0ff47c64f759ee2100c7ba522d833602c4040522b8cce0c3a914c02b033203da913c47f0949337e66d8cdf07be3372912c05500a6198c2e6522387be32f26cfc3e91b3d48868bb8616a43311cc31f44918e261242901c05500a218e431984e08b9f173c20343ed87da0fe469f518ba3163dcc2028f74a3170fec1fe8f92a30b0f941f883ef1efd3c6e1f783eb07e23e8a754c66723153a9e6aa83e11a9139ee1f08d249ccf35642128c8e9c873a9c1f58ea89b5b36b420084031f2536b67c484051f1932662c88c989b3f0f8c6a147018c7218cc26e45cf8e021dca2e5c5cf0c66172a640cc811cf606646d64c81833606546cf4c7f8c9219fa479c1bb230922fe091816e915b22b464b8c7d032e3252456c8ad1902066466348ad8336065463f47bd81d205ba26cce432406136445685190f7922b626c88ad0ce23c6c91148ad8bd248640748e43240613643de85131cce22fc4528463115922fe90184e309b222fc23188f29ccf480c26c8e430f7a144c1fb8e66a02b11d481b48f3916a236423a9037202a124245fc8e311e622fc23a9037202a22ea90cc051009e05bc72187bd09b1399e26c80a50142015402783df0aa2354a721d203014a028402a805300a248843378e43061618f4733854f09c1327e65083df193d399e0a38e670a3e480a733d20309b20294050850b0aa2399c028804f07d60f7c6608d47029612746544e43a406136402a80511c8648641f583f702ba054c6ec849d1cb948669018e430a16136490c8463117e211c09492030a1602940508051009e15446605219863a20ea721d22109b2486426c805300a20064005922507ee054c1e68e42a44b014c02780511962053c66b522380aa013c90f8f950806354a910c4d9009e19c478d8e67243f0fac1f48d6a9ccf0154028804f1aa6054c73352178cbe19c23dec7ad08c61ef2901d21709b2015402792031aca0fac7c8521d88ea123290dc6612411485e26c9203242e0154027823307ce354a90cc5e9106e118c423821311e5484632f9210a42f0154029804f07ce10046825215905e0abc423521180aa014423f84dc9e370294050865f0aa120de41d821311b11e7602a8051009e359466084ad1aa513663ce805500a60144027920309b23c6c6b28cc11a1a354c17884ad206a20da78dc79d240602940498053046611bc78d5203814a02848a2855082ab05546574dd7829e324a45cccaf0296325a439c15f02ba054c6eb4835842a1ab4098479d8f3a0294049846f24051ece3008fa88f3b1e7427187b30a261eb4328855d0e663ef433f86010f791ece3ce80a1014a15442cb80a50146024c02a805308de184478d8f8b0b423ea23cec79d106a17a43d94835814a02840498053009e144c2a8846f1abe08cc78d479d8f3a144c28c84e3241640744398835107d21ce80e920b01420294289855109c6028c0298051242648441c68e5710e619641e888b890e70dbc43952118142029428985512426138c338865d24220e8a45cc0a1014a154402988b5117215743998fbd0cfe16842cc8f26a4230da490a83d1242222d290ad21111b1484e02a805300a2399c1788f0ca423191c907d20d0d051e7627187ad24161e7490883a306d2483a908c79d0f5a138c3d0836f241f40c4906cff90f21482e3308670a413014c02882c50615481e903832f06522002903c79906461e82901c051009e480c902ccbd029e337a901c15f02a638ca41ac83b106e47e441a520180aa014c8ffc5790b9947f602991fd048a08fc75c51fd80a6013c67f823919cd47ee1198d2ea3f311d481b855d0e361cca887c1b7221d47de01b8060a3eb07d41ec51f38b6e461a8f8c3b1083d41660db839720b147be0fd821a830b14a40c251ed8376034409851eb81b20044164811aa3d30a1410a51e781c2133c0a251e5838204c28f1c1ab035e035c1c451e18e961caa8efc051009e05c28eec053043a007405651db88fe4766333863ea3af14ec8eb862b0c4e17c482e867ea3af14ec8ac91cca3ab192433651d386ce01f48e8c6c10e1a10ba8e7c66709ad473629d852c8e9f3fd43a751cb8bfa15cc2f851c9807a022a8e3c3a1054a18628e2c5190ce5470e0378071034d3aee1778ebaa3831c6c25b4e5b9cb60bb472651bf81de468a8dec6590ae61d728ddc65904261a2a77dc45f0c2d364e15a83a09b1f3bec6c984211b1d3bee21184251cc1395e72b82f11df546e629e853f118d46de00e821aa36b0ad41d351b3a2e6157a8d8c50f228946be7de8680a35b03a424946318c621c6424651ab8a12449a8d4cdf9032e35d28d3c4110a59469623b848ea34711d4275848ea327196c09484eb01de))) (q (q (ReplayFast.packedGroup 6 0x4d6e505835f15610a6e1a8834d0536097a9acc45d0ab94d5e16691daa6ab085c2e850978c82425a9a9c369069d4d4628b914ca69f198c31f4c47a606311a9a6c53b0e521e3489692c3a58640ea82ec603260641748c0534b859a198431f5347959a2b3c9a38ad0a6932cd45988b33268f14ec99b5345a012475299bd30320ba4d0a980c47708ea306a4ded30113520d7c4de532f86ba0d941b189ae9fa3190c5378a77147e4a941ae8fd0a5b3190c5278bdb17a60d8c95f47498c864b645428363258d17e623b86430ae6180c32893030bf21d243c58741266e1a02996c7250e8a4cb22fcc57308ee190c39387470ebe445499785f8a687180c328867ea68311dc6f4533f862e287a99ec317168d4cee18b8a1ca5b3190c95292d91fa14ce61918ba4a66f0da415e834aa66b02ac012825ea65f0934997533382f60d3a998c65f0c7d4cbe0bd82bd06a14cb69818ae7254a2bba995c51b0acd4ca628d8568a5ff1c5497f8494a64f0b348ab837b0cc2403c183532580224132991c53d0cfd4c863308306a63f084c1e88eeaa63b15cc301928ea5470c5c599517383b245ca391c7390e461c6432984750a7a4a8a98dc2cd2633199418553178a264c5632f86749bd3190c6f453138652246a988d00f24b94c3e3018aeea60f4c1c52d530d8076022a985c3171645286e18b8a1aa61318dc33853078d821d2c9815305862e2862981c5730c0617c2980c36706c2280a97fc4e30ced4bf615f82dc8d6f0b341bd834c834719e403e86b703454bee1888b56a5f30cac5d64e079bee381c0cb8d8ca5ef111420f52f5859a45aa979c53d23654bc618c8a9ca5df075c75852ed80ea3ee424f84a107624bae0818026a5d314fc29652e781520e32238c55f08e219b24f5c5ff0a7e3efa4e2c9eb13894a4628084f3183d48a6914929111020c5c41747e58042008c3f2825ca5b7029c05492daa5cb0c8c5db52e38e4e44ba970c32317714b7e011801302414b76193832d12b9478623185e50c2d006600c91e0a4fb2c049628af4a4db19541b7868086370c6c55851e1814a107a551d26d154544de32f84d68fbf15cc328927c8c431f7c31086230bee478429947df8ef244dc39287dea5b71c2c12e52b5959a4ad456952d988ee13ec95282d90e514b5e4e1836115654b562f091d4a5a7178433652d18c02175482552cf86124b360e380dd03194b2e84d8af0a03315cc80c52c9864e2e2a18dc31b15290b6638a82d9091d4b1e95f8c3ea58b475c57652c386d205ec1a652c18bd215e45da52bf9fa24a9295ec7470ea6185a95dc4630c2d3e5e29f8f96a57317a480e52b78ca2180433f52b595aa475c56752b389f2123a958d2b118192ed632e85c6975f2ed43008bae93db0d941ae89ec9f2f0f447cb52b18c02301a957c32306262c7a956c5ff0c06311280fc129203d4aae2ff860318112fb629d853d17d94aa62ff860315f14a9e29d84631f514a9623b91cca547123425a83df0ab94a8627c84e715b51d9e243863e8eb31d9c3ac501b88ee406c88a529f863e2a5294ed1cd2037406c2464c1d8a7e307294dc0d506154a66625853b187d4a5e31b834c8e671c943995251a4a205da94ad0b507414a4e19a8936a5230c9c188884aa4fb49f42fc528f87a2168a2fcc5730c0617e2946c71925171dcc8ea52898e3219343b9866ca50f17fc825528586222d4a941c9c706c22ada940d08f15bd49fe4fe80f3182149f63a08748a4f719043218ad6a4f318048c05277864e2ea293ac31716a541ae024906aa4e716747df527189c619d2937c95f07a22592936c35706ca277a935c70924d31dac8ea5267938e0d6c55249eb86ca0d744f55265863e24aa908d211153e0d6c4de49c5938a0d8455a526389da2fca7c7cafd15ee2b7c2318f8ea47f0dcc84590a50d0148f63a285f4a45b0d5c1b2835d13b948a6400882706361fe2908c36106aa26ea551caa306b6271287fc1cf21fd417e0de905e83bb02d40ee4ea98a1a3aa2888c1c322213c6e22c8f1aa317033c9144d9f87e2367a8c2d1852315475e2ff91d6830b06fc0c2519388ea464a8a0c0c70569446623d91408eeb0a243ba476f809a1dba869c1cb247d3f2e015922c92030dbc818405f8186017a466c5ab247922f628592109157072c7dd480785323f2a3f9c74d010e0044009825f0fcb02ac20f47df8c5614ca3a6c0970132097c385c025083d09de403870b0c8a1d343f986c100ce01ac369820504ed1ee622990d28e9b0d8c3f9470b900e01a4036874d0f7214dc385853111991c2e3a687df00da019c395870d223210ac46f84590e1615ba3dcc8070e9a1f7c3dc88df22321c1c38687250c8a1f941b186c08fcb01a4036912d0fc9226e15283a48f73201c2b4870b8e9a1f7c44d88ab09c601b4033845f078a10ac3858715092a401c07888bd0a221ee244dc74d0a2a145c480832d0f711d363ef806d00ce01ac2fa874d0e1e224e22f842a8fbf1914036806b1126226c3ef8363224b44942fa525d859a0c1a411c61d103f0a941d34807900e01b4033882308be10ac383874524ba207a930c6530cfd497692e8822a4bf127c31a8674a4bb01b403585f4a4b70a4c110525983de087a92bc63b0b99495631e830aa15700d48555253858e0d32928c14321ca05e2927c0c10111493622b81d10a9d47a60f491e89d03) (ReplayFast.packedGroup 6 0x178430b87550eda475419684f3132240946094315986617fc5e7888b186a18b45328b9d264e2d1c7e484a70a320c527e4c10b062b0c544c84a6594ca311e1888b4694cb29ac1568c130ca6417c1b486810f1e1a44446c45f0c35222e5358c330bfe0d8c3228327173a1b043a5933d22ae093480785f3111615cc3328c2e91170dec92e47ed8c7215f42bd92eb09491fa603c801906563f24234888b06c61fa453c87ed14f6292c864841108be299429f8f9c91173f2403c832b0c8a404c2ff86c10ef21d2c7de872516a62f7c445888d188e43261e583c908fe4e0428591270206417432f90b7804e0b4c31f505d8afa15e48fa50138c8a2f7462684110d8216343a59303203a31127e4c079065626641b18a7914f6292c31684112231266632289990bfe1b043bc874b1f7a1c945a98bdf0c5a311e5e4853f24c12d4e2ff84111f923ed42f8824d06d218ac1a7817b1f8129fe5bf926d164926665ee8c4d082218b43bc8c210e4a491a136c411224a1b043bc824d0e963ef489b834a80f319146248a7718620d8c1df8c4b00f20f0c5ed846908be47442c6859304da3b7429f9043183d09b61b1864504da452433885d70cba310a2b8c2d50c7d01e653b83630c8a18b460f853f0ca611ec03c8ba9264e2d4c15f877920f21d747de872506d215c495b867f0a5e310c2fd817b0bd219742e4900f069d01e63168c1f0ca614fc3bc8fbd120241e403c8b528c5b11fc285849e877f312453b83630c8a17841df926a8bab18042ea861688174bec18b832716310efe9488507204a266200cc0750032113c869854f014e0744809401985ae0062132c5790bd249d203cc36920bd006603c840b1ffa006413283bf2702106c22892c10a66298c9b58a6c8a6714ec8eb933714fd0efe132801900f20efc53990c9188e4cea1dfc40b23ae2a1c1df8c47062e28921dfd1d70c8a29041ae85f684cb00647fe80790c8a102c1b183bf04ca4e0420d8451258217dc36087790e963ef49818c39169230542ff86552645099603c8019077e0d8c322840b0d8219e43a586910db217dc29985ff224a17c420e85710c5a0ef41d884a501d20b7410182650b2a174c30c45f78ef21c94360874b0a7644b48e6817b0c56189c2fb9079049a4d4a299cb4d062e31021dfc2cd06c61914205841b083a02ac01283bd077e097c97a863f26ae0d2c323836920ba41e429d90b680333ff403c840b0032311c2998a1f14d629e418b8a7b27024466532852d88f614fc8ac852c8a6701e400c8c4706c619143bc87251f7a1b043a5840b06262d542998b46a0ef0cb44a64c47a2ae106c99a841c80330064322840b223228ec53c835d083a009400983bd077e4bb43608779188e142c3a58fbd0e4a4d2c83b51198c8a102c1b186c10ef21d2c7de8725223245445ce85338bfe17d47da85f1049a0da4315834f02f614ca93ad2c10b9a1144150860ea0ef17d47da824d06d24ccc83b4c478622311a8a8c40b22320d8c32287790e4a3ff41888c47270245445a38b3f248f11ec974515186c6191436087791f7a1d2c205905f226f0da47da4c478c8a1b043a5840b083a0ef41938c4725ea2d5a88cc3630c8a1de439286c10e9630cc5d59303188a15e488c831116a94466166866526ae18fc610847325d1435e1669364a0ef0dbc5a39119167d3f4628c93729f6b17fc2f886250d013cd61bd91570cce4c42612c0e90351264e2808fb48e9f2e845d792a68e930ab430d4741982e40cc4c9459f8ba6165203cc07908163ff4612874908361074055844508a2009412f8fd122ae3cd4322907725b211843a7836314de2a1451184770a764a9496082bf0caa3e2c7d4872914fa167c3a0474f878a1d3a83bc64514ba435c1b190769e6b191454183631e693f467fe864508164dd479a93750c8a1de47de90d7258e4b047e850d7981e4b04603505f859a19849b24fd1a6ea19143bc87091f7a1c943a98c071fa24a9461b8ba12083180415684630c35301e5fd842b180d3cd660692bf18791d2603c8c251e6a102c20d841d0156009412f91570cd20c5c59b874916953ed62f0926a9e6b01e4612866908160c9c5c68749174130967fe8645081630046188a7708ee0d8c86b877f183e1c546128f351896197c26b84e30a26123c07889989e6b102c61883630c8a1de4392911502f649dc35b9274984b0ef420e48ff804e0b4c92347b38a7a410223ec37b074501e61958ffd08164dfc20d841d015610c42228451004a0ef43228079187a30fc53792c1226e0d8c61b8c170ef21944300853d22a101e612f864526f601e41b18a4f150a4ae4230853b0f6629f203cc7791f7a1c947da8079258244dc612842b8a764ada03cc7650e1e1de43928a8511fe2fa4230853b239a44b42158f350c4e11f403c807d20be41e29bdc6451506314c1b1913726f611ec614538188fe44da9bfcffd0c8a102c6188a7718960d8c20e83bd226e307c86bc47b0eca14fc86b537d82f61ada9bdc7650e5a473284ed09d15054de601c8084a6ef14ec83c537586ba0d8c51f53738216129a9b8cb53062a26629b7c36314794db61b18a3aa26f142c89b536b8a7a4cda9b4c363136d4d9e29d9342a6cb4c441a553638a7624029b0c35d06c6290a9afc6650b0218fa97dd2fb17594d7629f853b18454d5631c863526a92836559835f1419)) (q (ReplayFast.packedGroup 6 0xe9a1d2ca470ba647544f5836906960e941488abd817e0ad24f5c7691f7a1dac393928113d6423c56c49eba14e3f0455e4971894a409c0bd84a709c600644b8902313d6291e5808aff15da2b2420892c493d711cc32088970ed6268e2f391d49333178c2ee8af89327178457e4971a04623fe44e8af511c3178457948dd95fe2bb4564841124f9234e2e98641112e49a2467c523093d22765728adb15e22bd44f58af2913317fc7df48978e4e1c2444b835f156a2aa47e08aae912f283c5028fc1141122260388073069d221e169802703120a6a3fac50709e626222a5c0990a950efe1df8c3485a70b4c16a80268fe30ca418989428fcf118c7db47e386462c823f0c29104bd1f761ae936c8f532d1c59287790e4a3f02302c5ff0caa22722b8c45d2011104e2ff8c7e862b0c5c83b40798a921ea4316401980f2152481284a90a6e191400c87a9062a1f8c20985710c0a117453987e11131181632284110bee475c1b18a868ae31914529897b17d60d8c7d887dc88270f2c1e4847f0c92225c20983630c0a10448eb85330fe21fd42bc86630ae11f8e3228339213a2fa454289a508ba1f861b187dd8a063fea18ac07900321ea42a490250a6e0c543ee8c33186a26442ff85070bc23efa3eec31500f200643d483c306560efa3d4c3cb0792152423f85371fde136428584a102060f0401381f50136153a1e0c2d30afa18fa1dfc645189a2f7c53d841106c6117c7fa8428862b01e400c83cb0792152423f85370c8a0efc46e8c4914ee23847f7850b06c612843bc81031f7a23fc95b8c428033006403c854908fe12a429b862d093e130426187a9062a0f0444b8a7318820d8c79a43c18782268c1b18a53150e10448eb43c1894a0454081864908260d8c302841123ae14cc3f887f50af20f0485b43158f5201e42a4862d062a0cac4cc836314f51ea603c85490c5a0ce41df909d187e2a141b189a2877f0efc625475f8ba640722b0c2ab229101e63af807900321914195856108d21f743f0845d0f520d741b187e714721f8c5398a71264e43242ff8a1d14c6195429e88ce8f531f8422e86c10d22222427688870bfe185c2e984e30a06175c44c88d3117a40943d490c891a73fa460a4899932e409460d488791a6221a444c7e10eca1ce422e855d0a7a1f84360869107960f241e191d100ee06ac0d780710312126c24e88870bfe185c7d285d30c12222432e920111fd222646a8c1b0cc623fa443c8d11882432460c47e187960f245eb8bd5110e222486485ff08c62f1c29e84ed1f523e8430484970af219742b8c57111fd1f76322853b11320d8c88c91d70bfe104452987e10fba43242318a470ca6233e276889da41a19fa44cc53b0d821dfc3bc87650bee1d2c38f8fbd0e4a1ce420888cf20be13b444e889917d643245e648cf8a764d0c2ae8463113a22645f58be321922f34329847b0cfe12d42fd88cb879e4b02448c50322e51586195875f00f200643228561187e30f45e98a6f1196233c864846106c6305c3b2853d0f6f13b47fc456188d20f0c32281930a7630a43bc87651f7a1c9439c889108ba47442b08f9d0aba019c03b80b1081a06ac0d7817b021614bc31390790cfe0a3c0b187b720b122465f3889511222fa423190c90aba13b45e5489792e2264c1b18a710bfe11842808896932719143b2873913261174280855c932714f4322832d132626548128c1892e32f544b885ff08c6225e2f0922123a918168228a50882714ec3248645032617dc3bc876520f201b420884131f7a1ce42808c7f0aba157c19685ff0c0a02e444b9058a13b19140c98501213a30f453783631325427619386490c8a14ec84e83630ef21d9483c91b31f7a1ce418b832d036e31fc2ae828f01720de40ed86eb0d7140462b9860322ba46023afc32b00f21d7c808835d06c629bc51c8a73264e18b450e8a6314e21954524853d0bfe19fc2308791201a1ce42e9855d09c6497a808c75f065601e4322901122a217fc79a853d0ca6416a79ac64522a217fc79a862d178e298c23086c10ef21a447de86170c36174c15282ad226a2e4a79ac64514e6235c46a8bd718361b0433c846108fe1a4436c861b094a185c15680e9022a174c5d287ed0b2a3cd410192fd169d454661f8bd30c5a1de43b28461182e3ef439c853d256e157461b84e3226f17a47f450118c8a30f4620862d0ef230647de853d26864ae461c475f865601e400c86450a76268c1ae8363185244642ff91d70822294c519862d264e291c50c865308f60afc33f878b0f1a1d7c38f85732022293448e865d238930a61b18a83150a293c23092b90c1229f430084691f51268e29d86450d821de43a58fbd0e4a268c2fb9343082230a482fc5ff0cfe1a14312862706d217cc297824d266530a65f592b917c5268e32287650e721de43928fbd0efe1c7c29d89a3256e30a423085610aba138c0b1849f094e18d408589a5133e17a433a4c2997d24ae45f049a38a76314c3168c2908f6429c847817b06d2417c1a68b5f0c7a404424f8519134525c62778505178e40944b851198a762944208846921a711747ce4fc9821606ba532c6012019222e29e8b928fd3104499b407980f21fa461988c7118a17fc18a8bcf08be222c61a90c9182629943298b9d0b1a3f243a88fbd202742543404fc98c2e175c80e8c2e9117) (ReplayFast.packedGroup 6 0x2b5c5768aff08ee0b62404c00900320efc2bb88131012238418f8a9291c3205c44bc477078a1174075923108221c4c5e3912e902f0c7c546480980123ea23aec53b25c647322bbca95063e2bd2004c3bf001103ae1e2845d01d50b661e2845d082203ae24684290e1a1c5a004c01911c20024075836305b215d65398a8514a610b623b841109f20f1494e42d986c64cec216847709f614ec16c873726b110b61b1930481d703ac2168313169d10b632287791f7a1d943968887085a14ae27c83c5268110b63228be9165a17dc32a853b057e14ac0dfc5ed0cfd03ae27d86450bce49aa004c01911c2064c0048363267e29ea004c64506721d9438787190e5a20245ab8bdf11d6239c44b8c351896265c15f83c50caa3f4c3ae8411085a205c0df85770aea00ac075817f0d660022404c8090c8a1d9438c8317164a1e245a348e191c2286c598831717fd286e59b83631436298259bc645166e303c4b88bc4966f1914985831712e22cda470d2a318090efe00c83bf10263ea47db927b1f1e3fe423e88e09ff349ec7c78ff90e52221c0bd86b709ee266420892a49ff349ec7c78715246211f41e289989f1f0b343b287090e321cb43b58ff91f1e2bb27fcc4771feb221c2478fd182f630927c7cabf078a40f46f48f8f15cd3ede5608ae515e210441e2934120364df49ad4fa980323e9655d8acd1f3b2b4c20892b4877f0cac1df4c1788ba13e42ae4a4788ee14ba4cbcbdf112e30d47e08c4a877f11f400c8f9d0c8a0b349b087650e320efc523900f132e23fc801829b002200941e685950ba6305c23b81a901d24aca4cbc7650e5a1c64166817b0692221c5eb8ba508ba0f144489007132e306c09c922a948f19143b2872d059a0d441a5817b06d2221c5eb8a47078a13e47a984731bd10efe5ef8c4b078a0efa7cec64517fe30146078a61178a0d8c4b84f9b88ee3f027cbc011004a0f327c7c4731ea53e2e3138de89ea715e48b4488788ee46622bec57d0af6221a79ac3c517a5373e9b08ab906be284a63fc4ff0e6530a618f83311515305e3228c3f14e631042ff846306c64682603c5ff23c12f362318bcb86c61582523c645187e29cc61d8a0f86c64622502cc071819202618b84fb101122760c4818700e215f42bd81f5113a221a47fc63b0afa0a6a46ec501171122f609081a8912f30d423b8c04902f124c602481390262bd427c8ad69027140427e8ace901313f459947e386261f8a399c99d09f22612316c2ad22910f0623a8de884cb1ccc575407984ca13e4280807884cb0f0427e82648b1306a48b181728a5b23fc44343c197de13cc60243a580e2007414d426589ce308a03cc4ed17e900661d280790b1211a41e4841d07960064132847f204a142c45e865f0782221c3168825104220243cd881308c6140c2088f9a84cb01e42c4846907960f2400c85490a5a09944f5846309b2205c1378fa1092e12748e188870782197430483db1f5217fc7c74817821614642508635238916261d285888c5b205c40a88868b13006403c88dd0792107450290250c5a16249ab8501112d18b6523862c940b237423485490a5a27ac5028a0f08c6157439b876d25a92f1e29d8ae8948f141c49b4a058a0213b45714999940a0d7c55448e194120d7c55747ed8ae617f42f947e98c9e1934548473394122ba45578ae7055a118c2fe8f568a63157439985308c5b2bd4470899880f301e41d2c2c7022e0b8a03cc3a51fa218b400c852d00f209be28184ed126501e63f683a5003218b429689eb1fa201e42348a47094a045413284631ef6157463b83e307fa1cd47c58d5f0e123ff4018906101863e746e78f53084a09bc502426593d61fa4507865d1ffa0992523c9eb090210742f28a0f958e2bac57e841121a51fb600c83a50c5a14b44f58fd100f211a45e387ed148e118c7d347ed88d214b42f487ed0c1215ec9a587e9141e24ec18e8a988fd32b845638aeb15fa2be429c87e8978f0e9400c862d00f218d424087ed0ce1291e5708ac715d614fc22e8fa68fdb11a429685e90c120f6c7c787ed141f118c2ff8fa913d714f429d8ad88fdb2b845758af925523e5a1d2c019074a11fc812849f094a138c08b88dd0fda225e4f585e1112e24f24f5c57113311fb623f82cd0cce4d5c1e087ed00e20a6a2b8c57113d617fc8ea8fbf0ee214ec3488abf08ba185a2b8cac715d614ec2b891d493d72bf4324909b15d126665608af115e617fc8ea88d388be4882467d2f115711fb623f84a5022a040c2be857b0fda07d4050889d8a9e480a27bca0f06be2ad21d2c3a50216266427b489786422a6a27bc3a50216233c00c83a50216045c46e84f7112e234c0bd85d3069a0da444e452d95ca2b6c5608af115e6104429649998c7a233a4b8c4110bed23fe051825e91a718e444b859502f6400a27bc8d3126e13dc56d489d91ba22748ea87691f7a4a04943908f15c1225e1d284730032045c08588ff148e234c44b897123aa178c19a893c92e323fc84a89ea91a714142778932912f00641d2811708e623fc5238641112e1dac085863d0c72040c46991d50b2a26648018187027e42b498d85e3063e2a6a47fcae515b62b045788af311fe104429f915891ff2b945608fc115e10e962538523094a18f431c8473094e138c00c902702f625c481081af11fe0e942ca803b0576)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc23a2c6450e121cd43bc87251f36305c32287790e8a3ef429e86710c6e197c8088c148a57006416b8009062206b4905852b17822ca45e98a4f0caa0d8c29d864520f21de41b48725110e05ec94b87a88fbf14f495b452ba03a14ac3a4c17b0a674c242fb452ba41619142958363148a2864524888708ee195415f9019149914ae32287790e8a14ac98487de8a571914475431180120c440d685e90ba64c9c00c852b06c614cc3a448098e721d6a299c5d3101214cc2168313143914ce52b84110a65202622e8a6f1506288c53e853b0caa29923a4c645148a293c50c8a511492293423b82bf0ae617f48dd452b803217a42e993270c8a1c243a9878b069e14ac3a4846110111d26322874f09f21d223a7c97117f91d2622e86450e121cd42ae8749078a4d041898b4c8e9314ec5fe452b8c8a1c243c58a0508ba1f9c2958c3c869f0d3c3a78748901317fc30b47e78e121d4c411474997aa4d9c5f14577a55647845e1434f97c20d3c5f3442b97fa0ab452b43bf8e121d4c1df8461055e45221dfc7e7117a2932188c1ad06220d8c1ae9375147228cc20891d714810c462bb842b062215dc1df81ac8bef23fc62243bf8c8a0efc384878b0ea617dc40484690e91202661c8b49173e17fc93647498c12180c3a48ba316fa11842eb8faa8e9349b450e9041169917de2fb853b08224d0c5c08901164d0efe00c82cd188e05ec3bc87450e121d4c47587df101211741df8c3914da17fc3a448eb8eca1cb4384878b0bee14ec443841126862efa188c577035a10ac18847a98c8a1dfc38a84770cea138c612848e8857407400443118c8a23ac384878b08561ea41888ba08f5314ec3d448eb80321914623817b0bdb1c243b287530f161cb45028887187a30dc5d0904114dd15de0d680090ba617a42bb836306ba4dd45208a3d0bfe118c328900d0a7628e22bbc5770ba606b42f686450e121d4c957874f8bfe4aea2f6c0190aee00242f485d3035a1914166868102f617b2340c7650e5a1c243a986810e9e23aa340c681260e29142088a5691d7221c6038a70917b17f48f0474f8ef21d143b2872d0e121d4c1df8887187220242ff8bd88d031de43a287090ea60efc9558c0917b22e2a2bbc00908d217a42e981ad0c8a0064384878b140a15dc0bd85ed0f161a0430487a9085614dc29d836f0e9e30f22f6c8ff001200641668661053600442f647a98f5219544808baf0cfd1ea65af92b716b11a063c5868114de28fc9b18a228d031e2c3a9842b0caa40c4340853b175e1f9c61e442b96962d7c2158b588bdb0b341a8829b2696403c0108025061622f409c84888aef1c243b287530e5a221c61e8c37069f18048f041ad801217b40d693270032286c529834f06c6292c52c8a1f057e29ac32284110aee407453a434f801217b40d68a1b14a64c9c32287090eca1de43c5872d0e8a29e42ff834f16a61914384878b168e1954340867106d24a5a1a7c019001217b40d68a1b14a629e42ff86450e121e2c9938bbd164a1954475868106d20d3c5e7824d0f5214a48924a798c8a00243bc87450bda286c529901d166d294e3228a7718920d8c384878b0ce218dc32e834d18860da493c4a1b801206b499385d30bd2286c1b18a4b14ee29e453a8a1f255a084c22f86510ae6185c2d2873d8e7a1d4250dc0090bd2174c32287090ef21d4c3a28789255a2cdc30c861708be265e1558a4a8f1329dc5ed8c490556286a0d6c7dd0bda191400481ad17a21c243bf87650ef21e2c38a872d0e8a006452987890bfe311c53f8b53132d311e47f82cd188b400c14d8f970b291e266198bdd166e19743c44bd18012174c2f487090eca1de43a9878b0e5a1d145e84bd9855218625e8d2ad166e18641558a4b16a629aa59bcc3317ba311420893028daf11a41598a59177a300c155845f1ead06b63ee85ed0c8a29dc5ed8ba90cf21dfc36b871518920ab450d8a7717523124156801918021f7447f8645186211dc59b824d1f8e09d410180770b2a0f0c8d681ac966f2ea41a882cd2509286e2e9888d88be452233dc6010c3117b63228009003205ec2f693270cf6223450d8363149629ac50f8411057e15dc95c8a74943705ec32287090f161ea45a38655186617fc80947a98c8a1d94396877f0e2a11dc7e087a90a5e0afc29f91bd17922f6432f90330bd249c459b488d8c8a29641b187090eca1de43c5872d0e8a294a33dc645180230c453b847706c61d94396852f0a7e307c81993708bdb05ec322800900321f7438487650ef21d4c3c5872d0e8a286c52985ed0cf629ac5ce8c33179e0ab42ff888c8cf71984166864508ee3f041df90a117b117b63ee85ed188e2e722f6c6450eca1cb4384878b08ee44547e0852f0f522dfc53f867b0bd92cde23b8fc1091e03c44b94a5397ee2ef45a98c0294371f7432287650e5a30046188ba908ee14bc9428ba914ee19143ee8bdb18920ab43848753059a22346248c310a7e307c2fd8601188617a47a992c1097a3fa23c4c67509c61e224cbcb9d24da2d1a2f6c5ed246918963a987510e8e3ef433f86850c4a45722fac7530ea21d1c7de85f522b63ed2475c5ff0caa19fa473c3c5200d23863b887430b4920261df8b9e8fbf0efc5e845f98af216522bbc4770bf209343ef43bfa312180c2b9915c8013002400c8813077e15dc40482d99592) (ReplayFast.packedGroup 6 0x13d44c248bd89ce263a451d11b223922467308cb707d63972445c4dd21e6135a27bd37509ed221e3288c26903f2ae4197893e9013025c04a838c8fe34b9457f47dd8c6e19ca3d4c3af07b51e262ff917923a91d3e2fe928e8e4b1c943bc474b8ca61a0433f4749903e1862395c0990aa51ca628d86728e0f0ccc40047058cc618fc2bf92448daf13cc56d4681a12612da297c62f0a5d196623b876b0ed21c9c7de92c30a5d18c68e087688c5b0f8c25a46258cce40fa302d2fb15e909ce12682728853447c21445f7a35e1d422fac50b0ce917b63ee935a8bc714fc5e4457d8a16449a298c53106c627aa2bbc53b0a7a3062298c53b0e0914b629d853d130d14ae29d888a892b0c8c3f8448d8a061572239c5730cb217f410985a4885b0c74496441d804a12221dfc4e3091d0e9626d84dd08a6153a136c2a123dd09ae054846a84cb12147ea418990121572075d1770c3900660a4855e801300640758009058e0624132826b18622fec27c86490bce19b43b587131e6a1252135c265031203ac00482c7003209ac60085e708ee13f4136426b8a7614c42f3850123aa1dcc39c855d08ba2f02132c18901d600646078c3f189614ec20e418981d606241358009058e1d241d2801904ca23145fb85e70afa13f48ea876b0ed21c4c3a38fbd20220efc617442b855618621dfcbf7179e0f14803848d182611cc9a742658012006428082c70e920e941df8bbb114611742f3857d23aa1dac3b487730e8e3ef439c90110aba2fe41328bec877f140416385e723aa1dac3b887690ee61c4c3a386911f7a1c8c8088c07058e1d241d28bd511a2306461c83c50afa198c90c848c862345dc8ea426b831203ac61a801917fe29cc5eb8c4108ba0f1427c86430bfe179415591e122921d4c37a87130e8e10bc246826b0c5617ca133c4850c7d06260758267031109b68ea876b0e260c42133c009058e006413383bf14b22ef4208826d18050efe163847709fa14b43aa84fd077e0f1491887190bce4a2a1dfcbdd0bce17fc4cb861884db17fc15585e30bea1862133c649058e006429d8531208a14045e184110bce10aa132c6631fae18fa0c4c0eb00120b1c00c818917be29ec60283c50c863134208845f0bfe09b42fa84290c361c1c133923c83130b1c3a483a500320efc5e284110a5617dc0bd818904c90efe21684f9077e1cd2216c53b09f210b42ae846317d514c629d8477058e13ec29687290f1a221c81d817b06d2494a296c715062114ae2e991d718221404215d1d50eda4d3220ec1bf17d10efe23b87130e4e3fd21a7c39720f1099629d841108ba4cdc29880790a02099460543118c0a123a132c5790cc6489431f84850f5103ae07580190622174c2f48265264e11a41a78fa5077e2b045788ae515e61044987845f265a1d4430b43bf877e2f1c56281bf15d10efe30483bf157e28245758ae71526117495482ab04263d5c92d8f1e877f4aa429d853315862b1c328914e869f0b1c2c782e084cb0d3c18885e90ba603ac00c826515e22b3c9ad864317a1099623482b30c1209942958ac715522aec4cc8ac50c860efa1a7c3110bd2182400c834f083a300495586d6883b0d3c18885d30c8610745358b9d179e30cc1af845f0c591076188834f0c8610745d48a7706be1e2220ec311058e0d3c817874900c20acc2f48609255a10745258b7f17ba25cc15680591a5d10761a7801911d605ec1638749205e0c442f48609117a10441e2874b083a0f347bb434f862211a400c902f058e1d2403082b30bd218241a7852d170e2eec2158bfd17f611742ff8f568a5b0acc304852d178229745c6898108ba30341af8891055a016462c452d8a764aac3128577082211748eb8c7914be1d3a1a7c01911d605ec16383110bd2174c321834f0d0217b21a7c3110ba617a4475817b069e14b45be835f149114b618885d30bd20b1c475817b069e061c0c48749074a0f1422e87410c621d2c296434f857e221c395872d0d221e441a748ff81d240a2475c2c720063fca296cff3040e14b47ea47258e4a14ba45ec477078a227480d8de908222ea41af8a76913b139c27f89888a5b486c296489789da140c4be47a9879a3f542ca474b890a1d2a296c2c7074a009c29680a3071a44723a5c65f113a18fa3a4c11304120b923a2c5e51ea91d0627c9131200d18c65c9835f14c5125624a860581d20b8a295c5331f390c460758019062214ac5608acf15ca0f1430284e3262a4a82302caf124621c5c388874b1f7a1c945a98af28a57482c2958a8d157e2aec562853b09f22b1c23186048a5714ac2998ad3082240749a3453389f2225a295cacd078a117427c921715b227ac8159006862340bc0d6c6710cee197c28f40eb8a56006416b81ad0a660d8c0758a6f14ba0afe29d81bf878a117427c902b246103ae299852b00320b5c0048311035a0d8c0758a570a76104499b901d14b503ae21683632416191450e8655057e03ac90b8a6281d713e41e284750e4614f431880eb0f2206fa299c52b00320b5c0048311035a14cc3a486450e822fec3bc87090a7611743928735214e15745f984e326291d063a08887078a13e4394871524611d063228f3509f21dfc3b292ff0e4603c43a0453380320b5c00483110a66006416b80090a560c4490581ad02f640743a287a908220c4c9a447a98626)) (q (ReplayFast.packedGroup 6 0x13642914505801602940508551095e16b402980510a0a1e7407488b309b2209c3d3884b060a0c2c1b482cd211e215442e878b115e1b8c085883b0f9e05f446a47a78ca603a4271804f24261e9c457849d11b2483c1f583df1a8d1e9e46c88548f3b1414028804f02dd14163ff85ac801702940508551095e16b4028804f001605d4282879d0f4e1ffe3df8c3109b11e9e278924a8f3b19cc460450580a2013c0ba879d0f4e1414925479d80a2013c0ba805309de492c618879d0f8708cc790400b802a002c3e181210ff3014402781768f8722cc26c87c3101a2304028804f065a05dc3d347c39166136405280a10aa216b4028804f0f3a1f0c3fc81770f7d1fe627881531cd91f0e195879d0ca613642d6805300a2209c40884ef08f63c847368e4d0ff21ffc3e1810b1e191ffe40885ad014200540c9818d1d2e05f43ff86b725de2002383c32d0e0d238e0be90a690770b041ab8342895f12bc19588e8895f16b441d880d014a02842a8853d11c616b441d880d0a7a0294050855111d213bc0298051009e12bc68683f10f0e3c461b488d9060a1fe2786c1530f3112be3238051009e3c3440c86650ff239342578cc107e21fe446c87869e1b16849394e4d91b240ec178868091d320ec2d688e9104e203429e84d89c930bbc77b4cc587ca3df2459c8b30b5930c629e87a691d320ec47448e380aa014c02788e291d316b405280a10aa223a4522c5ad09b222ce29e853b116523a602a8053009e230429e83131096199447c83d111c7354c1198f0c91b3014c02888b585de0bb4724483b8cce197c41d88270626212a41dc667065620de18f87f8902b014c028863b0c660c2a349c6930cd916b62d68815106e0cac44f88e88f5b199490445ad906e1eb444f88e9116a16b418f9209107522d641b889f11d215e402a805318620c7c41d489f8af201540298a44906f1eb405280a30c211eb6471805300a220dc474832b066a0c7c40a87ad10760b1481083050c4a482444f83690cca4b4446c483780aa4b0426c805500a6014402788d90c0220dc6888e4d1e22054c25887ad206622d241bc4d90a6e01540298051009e20dc1198661061633146ab863d096244ec45a4c7f8cbe31fa2dfc5370b7d26f699789bc9dc319843944ea5804a45ea730c04920cd39760db910c91e701a44794d2d806a07ca65bc041200a047263fc50f0ce931e62b2867298df1c4c4734c5980820f32625c2cb05c5312628b84a0988f145c2b44c4589fa140460047878f0e4752621c335065624c261ec53b206130e605380a90c1d0f8e8c28d4507c6359a26dc13b09ba2e3426d4a8394de2a0a61bc6350c6e039a61ac7c1110a0c94414498986660c9c3cd440b93123cfc1ce8ea48637102c18d47b18a02141c3d848878c92221a2e0c5c10c7d25061b68940986319942e64c2989060e22612c0410241306e16883888e674d743998c3484cf199c1334c199dc2359c1148f22982f14f47fd4abf84122afa609c323159130361958aa898134ce45764c07841630160f7862497ff0cc45c94bf7835e06ac0808bf697fb0b148b54bfb86aa28024b8c4fd12e11a9601f820a81ef1a9407b4bf98792120425247678cc61d9a5fbc071004d2f2603a8bc897e707441a648eb8122027415845cb8b9623ac7f84bed85220982135c09504d52fa60e3813e97cf029c8544be383e2098a5efc31d17bb0ca454e4bdb875e1d625eac1c701ba04f25e9c1c907112f46010911297930ec40134a2b86c60d5c51545bf887a16fa5e1c649212d2f061de841e977f12945dec63d05c52eee1858307039a04fa132cb8115060992395c0950e552ebe322927a910f194c44348ef827218944778ba9853e087240fc81f17430cc4195833512592e3622983d897030b148ec430d861a0c125bfcb170a762c625becd291e8a0f947a443e387c6354255fcfd514fe2afa526c66514de18fa50dca4d14352d961d791f496bf0ebc53f47f58a021fd25accae306462e6a5a9c33106562ab25a5c32b06622aaa59bc30b160f038431f4acd812e02541c54abf82020b8a55dcf95243e3e9a541c6670ecd29fe16482cb004d29be1678a6e919f014c05188ce94fb00f48384a7994f613e45304a75839e05da265c4cb14e312fc31f4a6f85a2009a536cd25096232ca535ccc30962355250dcb6f06e62c82399c53d18351a0e63f87330a0630121a2c36d06aa1a0c8528344940b286c5024a6588f614fc81b4a639f72009c08184a094bf204c19388dc949f293c5c84a5b82120b9a52cc63d060d295e1b6836f160d237646e8b9109f22eb246ec4fd11b9264649a853f126526261ca83971d4514b629689910a7e262244bc4f9112d25ae02083cd02420b141da481f903e0c8c194896a94a7294c18c832f12a9294e590831d12d529465b283731625293e1918ad6949b0dbc1b68b0e947f025451f46db8db61e32525cd2d0496091c11a8cfe9493036406d863e948b17a432e85cc947f0e240d34a3d8a7206fa519c0d70355286e19192f8940b2bd41988ab093332ac45578aa9057e2aaa4cbcc6f2291233e02880a107160c123f1c9870fc6233a4c3c32b18510df61be90ea920317fc80648d189e62b82462c90111a122f646284ff117925f627e850712f925c62798b84920313fc273898c91d7198c2e448d197e613d44c048c597ea) (ReplayFast.packedGroup 6 0x46ac1c885550916145481a8569115629146568cbf0366033c0ad80f6805b122c2aa8391016200040a4802b1076256403b81af235604b40ab81e30d7a1a9c8c580f90656245c28a856f206a15a44559243148a375a000c83b12b246ac09680010ade14540168077035e057c040856f09c615ac29b890f122e179c32689a30ed21c6c25c858d07d63882040c56b0ade1ee40a689170bce163403fce2107d63862016c83b025a46ac4ac80010ade15ac2aa802d0102324a016cca50f7232841f48cab086a0134058806707221a8c52290af0c521adc01080cb0366077c35d86b90d621a5c34c817f01a601fc0168c9881a709ec1288bc8810320ec0968959000201dc0d780d312163294040856a81a7049c46c40818846328c22791f0800320ec4ac8077035e46ac0968555000205ec35188ab09c614542b280811c9a378c6498ca909622fa448740818d46490c22c83c31942376470b814d121e245c2f384b303d500068d59243016220ec4ac8077035e04b403383910aaa06740d981df0d7a1aec35c86b10d2e00046508029010201fc0698e170832325470940d3808e06cc2b284490906128470a8dd9178205848ba80d11c26244419c840f081a1a2434c81e5049e09ec12e8e0c80030e44058812d0aaa20ec8d58959033a06cc0ef86bb0d2e1c0c3588077035e0dc41b481dd000215942418ca68003315465484190882328c1d68529082e06040c1800101a60d0403f41dd86e20e44058812d0aaa20ec8d58959033a06cc0ef86bb0d2e1ac435e86ab00ee06bc014807f1bbe15a428a841903ba376c18081cd1be604fc06581809bb7378464a8dda83bb0fc41f7917501a207740a683590ec2196c84b89169bbf46ac22488e183a2154a1b8c04d072202c40968555107646ac4ac819d0366077c35d86b10d7201dc0d780671bea23842b28419194e0fbc7088e1b1bbe10ec8ba81dd06e21a62653cca719260544256890e9beb04b441d91ab12b2067424188e09be737cc1f88ca90a52328a6f9ce270a52387a241d1ab0aca073c2508483027d23860268391016204b42aa81b303be1ae403384191be6387421d88e09be701341c880b10366077c35c80670882238647086989bab07dc2d8821c992b14a40af891091c309ec8a0839e833b490c03b81af192a37b41f783f11be237d42b28df3033a0c041d1419d91c23754258890e825b064c0cb819b033a38f48d59243025a38a44558df107de37b2714c12d033a38f48d59243107625641d1819703360e442aa85150aca38a46f68df307e206e46fa83011baa12c47244301839a175409f82fd05f20c042c28b369c53066c3518e291c9b06e40da8de09c53066c6f1c6a3248639346f1858d1cda0fc47144e6d9c4e12c470c4e4d8d46490c1c88e491bc737641f8858d1bc53926058814d03c2263c35e86ab063e04ba096c19d1c7a46ac92180b1107625641d18193032e066c1c885551942325435181c9192606d44558565195212c45f481e10d7a1aac09680cb031938f624e8569033a38ae2248c9b99360e9a455c56911561282714cca1049638626ebccad1c560fbc7144c9b818e11b2618c095015211b24acc51702f1067641d856f093a142428a8517033a25640cb819b17d125664bd807d125106762b78517093a1424271883b033918a66f68def07d632520cec19b032e2fa41d183690c8206743bc8c310dc218a4327864d068625241bd8958986306742f39096980b0b0c1a14be982be23643518c949793097464d4a45839e050a474c15911b123866ea814d192923664398dd691670f24013489b85fa0e7a42ec06b00d236620a4c0cd029120ee41d885581860e9a0a4c1b50292066c01580f781ee07823bbc1b50eee04aa41dd2390a2e1a542b7483785da38f23ffc2f11c911d2606280628e7f00d4105472f86320c4c55846f383ee0a6410d405b81aa016c09e46cd85260ae2351c0dd17d11a3e0a18141012a4382345c2c5007e0b8a2f9c0d5028117560e681428b9f0df494a911c8b4704e40bb457f82220b9a248c71d078612422abd30905c1150e53f802701fa0b8a293c57f07aa1732255c47509d24a342474467858a3014477443d822e40a2209c3690ea6471a19ec63705c10cee7dc849e854f1d0c3c7425986d2226a107c45f0ba907ae2e7866c838b165c30485730bfe19243348641063e0cc434786a30f6a104c0e281eb0c321d4c3aa87470e76448c8e585f30b46169421e8287009a08cc107825904a60de4377808f07c2119c2f58fab1f021a546b64259850e0714384833b04b107ae32485ff0ae61a3c3da8413038a1a8c198831f0c820aac153822d0b4a1cfc39d87470eaa472c2f985d5087a155c0f5868b0956149c2a1872f0de20de419d870883d70cf40f582598d9a0962351c5730bfe19243c4866d045a238233fc5ff0c920e8c1b487b50f1e1a443a445f1a57a17c230ac0431791105639a878b0aba185433f4083875a10ec026806d03761a8c34d86f30d961a5c20a825902fa020a2a6c5b70a991e9e0f7821a8f3b031402781d1217d14160e190ce81431c4c37e400b8f3a141400580a50142154425785ad065614f43ff84e30f4e205441b47ff80a6014478847a78a7a0154029908f0f0e1e342e9876d0b9a40f440c479d8a0a0cac40645058a0a291446045058b5a14f40058505028e))) (q (q (ReplayFast.packedGroup 6 0x2fce8c786fb847e35d21d5c29f018a35cc0da8bf30d2a3f843ce8d7f002236241d5821d0962165c37d4d979aae35f46b9814f036a089c11c8bf31aee35ec882829f018622847f08d7f11120ba400883ab043a165c6cb8d850f3a362425886fb8df604ba6cbd10507be35fa6abcca306d235367e68d3d847235ea69ac2ef1add34668368d749a2b0a846c680ab014e19f441ac5531b11001e0e0804905e6001434e907b0d8a001c10a40058006001441a4d1184f60a4c14a8d771afa07a41798cfd842a1ab48f64ccb9b1a110c21f8d811ffa360a65fc1b5036e35bc17e8d7c960f037c5834cbb818631f406383eb1b09218e062906d10c532b601a8862995341b47f08d750026329e6508ca3844e35da650c5b722ca0f6264cc04f018602b264ac339190f064c0c54c81818e3614377c3f71afd0a1e1cb81b700d60a1c04790590dde064c84f83791ae20ce40c54be9848a35ea17dc1e307ae19941dd82fb179308cc6bb4bc185420a5c6bb8b0d845a35ea507c245049635ec4668d8a93130ed48b6494187be35fc8828d7b047216446ba48fd9b0e05ac85748f785fa35da478c06d07d2362c1ef8d7f220a35ec1418d73017210d402681b90d3223c2141c27b04fa09fc1418d791aee37546c648f19ae615640dc83df1afe44146bd803701721ae403088e9828e22e61ce81e0911311044448d8890e70f8443948b7845a35da45acf851af5229e4368d7691434c947f04889887610d46c18d8500ea1e7243cc24518f921de11d8d7490e71a546bf486da196218e1138d7490af215c6a283eb1ef1215e1ef83e51ab91a0e34184fd0a0e14044bf485185c240a401f811c898f210c1ac835f153d07960f2836f06da2c320b2c4c7097a18fa0aac15519c2054c71a415582ca0552426c0b520f9210e1ae836306ae28a2405c04102451f6e3ed8ec70496339a3edc23f0482343a3e4c8b51cad0d461a881c906951e964a089428f2b038c0c5475f90e623a445c46b387d60f7c6a446878a36144c2a440658bce01922cec47f269d166e08b91c286d70dac3ed45998b32202a274c59b09d213ec45b459b914213bc453459989d2203a217c47509d2123a1d6c0f31c0d0dae3e4887910da218c428825300ea01bc039807100fa36f46cc841102fa21620adcda302b50cb64c487a5065a20121a9c76f1bf9020e09f830880cb020c032801f0036003400e875f23e9095e31b863b0b8d095603e842e833b174c1f88f74830346a46f241499b4a39c40cc8df880cb092c03240b38332369a032c0650ba6482c041c5e5120901ee4148323110901962e98065010602cc00e8889209a01ea059cdfd11d5020e0418c9917e6027c04e86130b3206745e040838106174c5f9807300e202cc2ce930906a502ce04e81490107174c5f9807300e237f4059835080cb027404d807300e2174c0328369010632643b792410c6e19c448188290fee23f43228a0e8293026c1c640d199020522059c5990c6e215a041c065013a00742e9821b00f7027404d807300e23254920406580ea01bc032807300e22fa45f9859b0f2a21344818885108639dc42f8bc906d6332c68a8c871a6a348465a825504a6095c059843b075a06ec0688083011e1a1c20886b300f60602421cbe9110a210c426459d910a213404e801d11fa088c2ce885f10871dbc8ca459d97920dac2ce8d008b372fcc5f485d30b3640742cc88768b372fcc2e9901d1086166604e809f0c26007411185990b35210e04e809f0c2623dc42188f10bfe0dbc69e419d833a16644784bc980e601c468c8bc9199916662ce85989933027404d8dfd0709325631b9256992702448774bf3812243c242bc67111f9166604e809f0c26027400e822300ea341c0398c551a221664478419d9cee027400e8223013e01cc309819d17e631542ce884306e6215a62accfd0bde34425f9cd150bde34f20cec09d003a088c03a8d351976341c0ce82f310852fa64448dfc8edf01cc03891428def1dbc37b818497930cfc699459b9aae166c6824bc180e6346403a8d4d1aae17bc48192c111e1021605f808495070d9c3844a59817a05ba4fbcfff074d268e495894701e6241a4acc32b253d23664fb80f1139122ae05e8178861f1994187483b8ba21d3c17b863e8f73086c0fc82e08e9f0a7c8f747038072022a35dc2c905c11a9e22f861c8d2f0fdc7a346899506009a340c1cb17e518a62eb874e8973011c024804d197112ce333813909b9122e32685392015120e23a8653211e14f42728680882f46ac284840f8082127a206d21d08ea405a1b8c47b234d034e22b80d28603190c322893084a31804328900c849f066c0ca8d9683d718d452c41e596da0dcc58d41e3888e0f720efc1df048e090411a8eb883bf077c11382391de5077e769822d1d8d07763218708833b067478385991e2d06762ce859b1f0d060e0c18199032a36aa0c1cd9d033639e20a4c1491b0104b60968d7682ff03140b0cfd900263f820adcd871be2065c70241579bd6065c6ff41499c02065c6f6412d9bce065c6fd40f98162066c7e590e303c503de8db80ac81a70a8c3074081829e057c0b18cbe80ef008408d402d87de3bba000c001093a15bc7158568800300040ac80b1107604b403b81af000200ac245855507220524016808112b2078c48b86bd0d4e0cac07c408192b2) (ReplayFast.packedGroup 6 0x23e02680e302f6174c11882a1060635bc0dd8069009209f4065808f1fee096c0954231986e095c2e3863901cd054602682f11add038e071804d1ade05442268c7d0462038c17480210b6e41346c582491af5113607182e9009a35bc00780211fc2025c10d8150888f01346b780150036005c2234231804608c41ec4447a1d2031c6be90b305e635da118c0e305d201346b780210156088c0a8c2f11aed038e07184531b1201346b784310386111c6c28dd5019609f42268d8300da39840a38099001e41846ab40e3801e038c6c281511fbe31f20a8c1511af6008c1ec822f1aee16dc1248d8a82a3038c6c280150036005c36180c70462332a071c02307ae01346b780e31b1213046c38151080231f20a8c16102a235ca071cdd500460f642cb83d7090e12a40268d6f04fa032c0e1843720f601a40028d711aee038c2e2454d87ee09246bf854d1b151b0e0268d6f0196008c3618293052a0a446bb8d7d1af20f5c1ec84a90b2e4794356c6ad23d11b0e0268d6f04fa032c01180150036005c0568763193202bc6c28c7d1ae605340da8e6100d235c407180e508061e046c5425b9a6a0136026825b1782363212dc04d0dee35ec14a8291052635f46bc8d7704b61b0c365859705da47a2365c25b0d86013437b8d7b052635dc14a8d7d052235e43658d8105da1dd2365c04d01561cc212dc0dd1ae2013437b8d7b052a35f41488d79067e0a4c6bb81e9015609f401186cb04b617bc41ac41f1b051bde43c804d012e003c7f046f1993234620c2c0cb0042115c2288d891b0609740c245c1845e31f2181c0150036005c0578dd5015a112c6c2404d809a0b4e6bb81bd844e08b41198d751af603868658c7c809b03746b8806901c2037c13e86f705d20c0c09982fd0c7e35f40de88351b02013414485c11b1a0b4c40384431af2218c35086f1213e0e5c6b94863801e02bc8308a0f18f920d637b80df01c20c0c31f80210b7a08722e2c5bd0b8a18fa37bc0210435097619c825c8257353409544559b0a031c0628da51af50a26010821c84fb218c13e8d8d0512403c6bc427d84fa112c22a845708a236146c08d891b06184e1f588f118f90b4e16880dd05fa0d3213ec86304f6006c010801705a609746bc827d1af6326463e821d0b62092c6c542d3803609ec00a88630046003c16986f70c2617062dd85c08def008c19c886304f6032c00b80e101ca121c6b7841f1ae2360c30985970b86360437b883490c709ec0108d77050a097c6bc46bf859e4d549af428d851a12c42d08cfc8b53012402588f71add10fe21c8443087e36146c08d8300ea1d8a266c3eb1b010eae1fb8d7f076a0fac20184011b02362c6c388cd0b6e05941ed427f818e3f8413f8cad1aed09fe0638fe1002641bc6ba88a1194236646c0823d9b2e35ba118c297211108ae836823d1ae9089685981cb1aed058600b8225002608c46c5805f018a3f6c115816102e5017e009805f1af60ebc6bf8d8504fe0fcc6c3427fa2c216dc45b4231844a004c7f28dd882c313440b0422b88a61304917422588a62e341eb84c11b0e08946bb85b71b160ffc6c280c50d2a41b42fc422588a60f5c2688d6f099a12a45c68597009e005c4318d85044a37540e58d8b0b5216bc3c08d8d051a23cc0038d711afa32b403883471fc2293482b422590c6361421c8d8d21ee362c0e5c22b046235d48658d7a83631a348f440178362005c6bb8ca31b0a37546b982251b12073c0e881cb1ade35f46b8917105160bcc03483ab1cc2116c6f342259bc231f400b8d77012a09fc0a387851aea089445a427f994636146b98559086e375400b8d77009606c413f8d6f039a071c6be8d71051601a404786bf10db0e5c0f0427f9946361421b8de118fa35cc6ea88a71b02005c6bb80a904fe07246be828b05e622942cb83dd0fde12a46c1806d20d509fe00b8d771bc231f46f6827f10d937b66b8806922e2328c6c284371baa005c6bb81b105e239826f3c3970eed21b64368d7a914b005c6bb8ca31b0a375414588a71b02001c25488a49bab02e46b948a7802e35dc4538d19846631f2453c8a71ade34640b58dd49a33328c6c283e71b0d229e6518d85086a005c6bb81b11ae602e445384b11b1207440e58d7d1ae245c414582f300d239840a3814d1baa31f2453cca31b0a35cc05c84351a3235f40e48d71114e053c47948a7802e35dc13f8d7b194636141f58c7d002e229a68ccca31b0a0fac63e80951a31379600990609bc7025405382b49947378463e906f1aea005c65143b7876e43da6f0c0171791377e05b8d729bab02540314dab8b6e08726abc15318f935360a78d729a33355c68c48a5815202544528fe0802f025405380171ade36ac6a6822104361e9c0088d7520c205ac6c382411b16440c2db8d7f07c236026a6cdab002e35bc04a813720c200d46ba82391b3235ea1d5c095028e375463e9061006a35d411c88b4802f0eac00b8daa8757029c10d8011012a3f846d54017802e02546ef85b10b6e36346c08f83088602548818d7f05d20f7c6c2906f1aea0eac6a64ddf842e376e6c58d9d1bb3091c6bd4017812a029c00b4dd7888636326eac15f1ae536ae63e86fb1b4e362c63e80a723e636041f285911afd369e1258c7c9b4b092463e4da3839a05126cec0c3052608747f08035006e17e26ccc2fd1f99)) (q (ReplayFast.packedGroup 6 0x38e6ef88b881c3038c6b980e10372362426880e681c325040708d8081c7001400b813f01ca361407180e792823602072c0e31b0205ac4398d8681c7051c6b981611b1206e4070817f1b0903860708d7b018632a2070c0e105060a946b98dd508b2001400b89411b020e74071814702d605840f08d890ada1ae421b80e51fe205146c191830b520e7c43740e59ae60e740a381e10d720a0c152813909aa133c0728699009621bc6bb874f073d0396035806910e235e46b8908d073d038e6b98dd508b2001400b813f099213446c38d890ada058c21b87af0f561b1a070cd73000a15642ad88fd1b11032e5f984530a9a35ea046c15f016a0ba40238005002e02346bd8293050e10fc047cd8d049608fc6c58d750b62463a046c2a517d101360268d7b1b1602340628878811b112c6bd88b7002e0a842d891dc809b362c026827f0b622f2463e404d8896137a00ac01507ca360200ac2931b56362c6ce8da6800f31f400a804d002e001c14b90c0809b001400e800d003e01d40328d831b1610ec6c085af23e900560298bc8800f21e46bd40058046038c6c08005086210ec41a4005800a362400380e701c2023c6b880e31b0201346b7827d0196003c00a801b002e02346bd90cd1b0a35cc0da83eb18fa3264061844f20c2360c0a3806d20d1023607288b6800f03840728d7701c636040268d6f04fa02340a88d8d0b42001c6be82951619023605580e101ca35dc0028d8901c636040268d6f019602346ea8ddf1b0a35ec2238297052204c46c68d790d5e16840d8415181c203946bb804d1ade09f406582a3053a35f46bc81c105e642e2070c0051b12038c6c0804d1ade005c25484ad1b0e03846ea80e71b0a02ac91740e1809a35bc0bd804d1ade03946bb82f1009a35bc254827d019605446c680e104b905460a880e51aee00146c4808f1ae2038c6c0804d1ade012413e80cb002a16840c2869d1cc21b140a3822d042a35ec0f390cd1aea36141f58fff18f906160028d89002a006c00b806d1b06113c0f44151800a362400b80ab0aa503966b980e5000a362414c8d7900d609f41498d7b1bbe01346b78049053e35f40e0869d0d5602ac065800f002e428c8348761028e018463e412b87d631f2072c12b18fa023c6b880e50046003c00a801b0042086c10e8a4d0b56376a095c151025505ee0da8d7282a3038c266412b800a362407380e31b0201346b780150036005c6c284491ae602b40da80c518fa053409584a9095a48bc6c3412b81c636040268d6f04fa032c834806d07ca360c20c8d7e81cf005400d8017015e375405684491b09001601080051aee04ac14f80e705d2086a073c0051aee04ac14f804d1ade070c0718d810962023c6b8827d0196039c83d806b1af20d2440340e78042039a095c0051aee00846be825b0256377c6bd829301cf039c2cb821c825735f40718d81019601346b7825b038612c413e907b01c219f46c6400582a208b46bd80e31b0204ac6c685a102f601346b781c3096209f406580e7000a41ea0bdc0e31b0201346b780cb05220a546bc8d7d05e61ab4282412b81c204ac6b940e1804601b40708d82825708b46bd8297060601346b781c301c63604258827d0196053c83440e188a2107a047c12b01c236340478d770036005c14b86f101c236340718d8108a2115c2258d831b12184c6c2412b809a35bc0478d7705e235ec095808f1aee038c6c0817b1afa061444485c0830b35ec0bd8d7d1bbe03846c6804d1ade06ec03480e31b0209f4065907b095212c46c4845711c105ee0958ddf01c236340478d77009a35bc0dd806901c63604024827d002a006c00b817b0d361dec11886b1095212c46bc8d89030a07a639580ac82f7038c6c080150036005c2188435015a361406285c08257377c0708d8d011e35dc026817b186e35bc0718d81002e02ac151829d1afa35e41798231088210d46c48d850aa6421c243908081c3023c6bb8b0d025602ac0718d81011e35dc2d0804d1ade005c14882951af235f40f48d1105e60a3425484ad01c236246c38dd5089904ae0718d81011e35dc2d0804d1ade04ac17880e6825701346b7808f1aee0bc4070c0e31b02110c0268d6f037609f403480490d421a340478d770b42032c7308215045a079c6bd8d7500b20382073c0e31b0201346b780cb002a006c00b80af1baa02b46c28449088a36248888d82811f008404780e71bbe48ec6bd40e782f6023c073804d1ade04ac14c829f052635e46be8d7b05de08c2095c08f0511039e0718d81009a005400d8021002e10c422184411b1a36241508223015a0b4407384870e55023e0bd80e31b02013400a801b0042005c047829f0256086c17482d101ce121c22a8431088202b43958d8888ab01346b781bb00d209f4065825d9a9a3982095c59701c636040268d6f0196005400d8021002e02bc6ea8ddf015a36146bd8449088a41346c48d8305d24442047c04d02f630dc010808f1bbe04aa047c04d02f630dc010808f025735ec82682d10611023e0268d6f1afa023c6c585b11b1a096c0718d81088606ec13e8069019641ec2548d15004208c46bc825d025511362a885651b0904ae0268d6f00d201240954231809a35bc0348049067e04ae72e8d72811f35f40bd80e31b02013400a801b002e174c11882a1011e10c421a84550159) (ReplayFast.packedGroup 6 0xe6429b8993212a1e1a20fc81d1042453220cc6310cd910260be87248757115c30743998732106457f43998ad2138c28a850f15a62b7c23a8399158a0f1427b8de882ff190c0bf43998ad2143c56f84e3073224ec1d5841f15fa179432987550ea21bfc7de84092025107e57e85690bca143c56f851515a6138c1cc893b0756107c37e871311ce2b1220fc617081317ec3008af700b2232c204441987320cd449d4399958a311c2b4839915a50eae562845f15f90e662718afd0a36144457f8adf0bc24a2447340e181c23e221b8c5e924150d263f8832b06622ad21a1c34318a2180c62943438bfe1804627431b8a86043481443038ae6180c2d2427986ce01f47e2827885ff17dc30b42fb89e625f217bc897113a25fc27a8bee85e72f4474042dd8bb211ca169c041093a401409042c185820d5c16e40cb859a0dec06586b685630c24185829f00910a8e3ee82e0853b145433b42998c020a22132c2c504c90a3e1bd82cd0f99072e09c9049039629bc603422589f215542808a7909da29542819033123d005e00b85c884470894111428d863210b2144d04f0d090a1e3c586e30e4e14bc1a14283850626bc1aa89ac85070d7c1ac89dc84ff0d9c1ad8a3084fb01545af425d9a86108c6a0425b9b1e397a124c3bb07ad090e0088021023908f60d58039035108ee12987ec846f0eec1ed423194ae2c52115c31b0c09089611a87da84471f6c119822719f1086e27d9096842b44042ca41fb99ca15646b541f78b2a18ec17241e98d1643d20f3c6272255072e01f803502e906f61628624836319043ab418588be46820bfc0ef225505ee01180130235058e0b180ef01e2271a0b1c9f501da2b520b0c1611bba057465e41618296054c6524155982a14f461741518aee30ca0a6c2cd183504c60988e3702a6338a098c15f029e3302095c32b127903de31a863d0611038e053821c81c3215c1fb8d5081971984905903526420c241d088cd14e21a8a064c41108520dc2040c08102a9023e8b1834c80bf094c79c404d86b22a82023c1d10aa1005e31d8633060d00563d2836f06e6255a003c52921790016838801325ed000e0018c7d1792001c0018c7d000a35f4140828f011e35ea002c00318fa017c00286fa800f001c6bd800318fa08bc6bb80071af6011c0018c7d002a21da003c047009a000c63e80c71b0a2f240038d81000631f421b84391b1236342e180ca800f000c21a8443088236146c680071b1100560f7804d012e000c63e821d002a35ec1248d8b23e616c46eb8d80802b013404b8017018e10fc6c28d8d086a170c6c04005809a025c0f7821d0cca024c048800318fa001417b8989048a35fc00a8d7a808f01340498091000631f40028047037a35dc02f82f705fe091411f8d7b1aea07bc07b80151afd017e0268097000631f411090551aea08ec1218d7b1b16031c2db84cd1b09011e0018c7d00be35ec0238d77046e08a46c580e11ae9011e02f8d7b008e000c63e90531aea01345f980c71b0a090c8268d8b03f216d41d5405f808e000c63e823b045e017c6ba81ef1aed023604b821a80bf013404b800318fa08bc10d8d76808f35f40648d77008e017c6bf800500d635e40fb806d1b06013404986151aea000c11f8c7c80bf01340018c7d00be35ec06383f71b09011e174808d1ade070402680af000631f402386990d3a1ae435580e3011a35bc0e0804d015e000c63e8047000a005c6c280c71ae635ec3c183991cba35c464a884c81c7000c63e80e317d103de0f7898881c70134057800318fa011c0468d6f03821a7435582e9000a005c5f98d730cca05343c183ab1ae20b34643905881c301340638d850006038c63e40c9811a0834182408d85a6032417480f70dd603846b9800318fa0bf465f8d7d072e023419c8379051e023a046c00318fa03846b980c905fa35f40468d7922fa1bea064c017000a04f406480030256013465d80e0825705e42648d8081ef0384064800318fa06f46bb8bf30cc603dc6c384bf03f6413402680e1018e36146b980c901ee361c2628d890ab206f46bb86b9015e000c63e82fd02be32fc4368d7c81ef01340018c7d01c2031c2008d848193000c63e80c917d1038e2c886ee819301340648cbb1b0103260268099000631f486f80e319020322071c005002e0514026809900060bec63e40e180be35ea026c04d00bf000c43c404d800631f46bd805f1b1601340de8d770b6e2fca026c2d30256017c071804d1b1a0384001801700a60a4c07b90b3216a455c03880751af235c46c185ef10b20cfc6be82fd02de1d7c3dd412b837a1b346bb40e381c63602073c2910569039614882b081c73614001812a81c302ac15a405f8006369a024c1fb0439000e00180490132017c6bd80e10092000c6c581cb22ca35da070d0cb220617e202fc0490132000c1158d8a8093000c6c58dd90006362c032801701860892001c0e51b0a37546b980e11ade06d402480e71af60a0c0018d8d01c636042d790f70fde004c02f8d8300c236248c185590d7223a2001c0031b02038e07289411b09000e0728d850872039c6bd82831baa35cc0708d6f036a01240a7839d02c236242ac80e30d721a640358003045a35e43bb8d7705d21bca073c0c321963f846ba801301ce329c6c040e7847a03860708d8501cb41bc6ba827f1a79))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc43d688f900a2014c2298815170223041e8902d01d2191c2719023077e22ba237c0a5005a002c029805108de114c40a8b810f5a1fe4198805500a2013c3df88c111f213d41e88d5102a63992237c00b05730cc4016800b0632212a052c0a50572013c028802d104e1c1c0bb879885730c8c00540a580a2014c0169229060a0da400584e3119e4c6c166830b0c8e199c25782b9064a0c9c3df88f91182145c1e888af014a0efe1df87110e3612d446a43bf88ea0efa15cc4e3104e206440685db0f0e14fc40840a580a2013c3de402d80a601440168453102a4d2c467402d805a0c64005402d8146002c052809300a6013c44f82b9005a20fc3088601242a47ec77a402d8632211a005c02d1002481c1958313110220bc7709033001500b643e80a50146024c02a805300a2013c15c85cd005a1abc377882f063e0c7444087a10a26146c43385ad08de13642318a6d0e4708b468446efa4361eb42f546af8b9a028c04982b900aa014c11982451dd647f41f285911dd100b605180930572015402986af046609140168eea8d5f17340518093057221f402a804f0d5e16443eb82ab0d67348c73d8d2a8d5f013c8fe82270d0b08b46754617829e336a2fec2ef1cb51736051809300a6013c15c8a4a8b770bbc1768e4a8b631abc77e44c58ffe394c1768e44863717f430b426d936a0d94508426786b20d6c4db4181830235846628f8c82cf04441738167074640a4810850d0a9a0e9c865816e84af3b941198d1e833318ec31b863d0b9a09b412b4167822240a4173902323be059c0488e7720da05d20b3c11105ce408431e84a300860b2c0b388b283033c6c2628d5482cf0b24810408d811a06020a4c1490332065c7014149800606546d7408d8292066c0ca8d9480eb27ac3598ae4806b313427e8c02800f00d40f78fe1011a420c04b9187000e1994048804f0e7e0b141dd831a800f07bc01a808d1fc2025c8c386652106031404a80912196013c39285b10b761c8c85582c52072099c31f8fbb02ce1cac8cd86ef205a1a1403a816d000e091c3a846ef806a3f8456686ee8ea33dfc7c983df1f45001e0038e4e82cf00d40f7808d2156059c841474f9f223e841f48fac8e4700d40f7808d1fc2025c8c387250b7616c439f84e30cca0314048804f058a099c31f8fe90e45059e0b390288e4b00d47f08097230e07bc046858f1b591c8e7dc80790e031cac2b646ff9f861e4a37ec09b0ede0e2a003cf4b1e8e3d647a78f511d26108400344dd8cce1374380863d04cd1bee15482af150d1a26035806700da36f2133c2670d111bde37b8319063e2e6a37bcb4506622c52378c33116251bbe33283bd858a0c2203ac075077a0c6a375c36106b643121dec3bd17f9096e6c7825b1b22109c734467d8cfa272236dcc1317050bd636d82f48dc7126c7f646cd8cc24712365c6cb06ba0d944f246cb95520d844df46c594d635aa0ddc1bb1c7606cc71641bb837606d4741434783920d1c3ca46c3812e02ac8aa46b996a20f4459f46b38a7e2b6a358c2f11d75184e3098fea838706e40e18e38811b02347f046af85e23962356c35713591a860b1891501e624f234ec1cd07462f9a34dc1cd02791a360c881a68d172f4c0d346858c7e0b8c06d8988880f031c23740a189ce401c05084068cfb0c8c4f7463184921742230c4610c39189601180130245184e5c687008c0b03dc14f84528b9342ec1b685c88beb401440545c986e627322e3c5c711b203bc0768ad68b8f261448b80f3127d170e3218645155517069708b008b6b16d455b832912d116d6191832f127916a61988c0c8b4b499c1ab836513c1156e2808a948a9b037c6d144b588f614fc25a452f86e640c2294cb4f06262bb2293c46308be2f3a282c0ff021e009a181c651060513562738722851b0c4c14644cd8ca64c8a262c3e90d6512c60b6877c80b7059c02d44ad8cc6149a252c06710b9105e23f84168323071c0c8448d803e3a92243d00512d511ce0278d2c85a30b4459b40b7816e3972196c32d18690bee17d88bc88af15ec82e43b9875e0ee425244558c82191457641f3807e07ca229c63524a90386070885707de0f9c1f08d4281c3038422983fb07e6353a229cf71080234fa070c0e11ee5111e14f822088873e2c10d443f8a7a483a21dc65f0be90e6657e839908862bfa1ccc43b15be0e64578853d088e2bf221dc43b087d110e574864907324b2a21fcac508a62bfc22a8537087e110a22acac508a62bfc1cc8af115fa1184574853b08d206fc7d0850b15a5114e1cc8af115fa118422987730e722f1c2ae443f8ca2195421f8af688a74b5457e443b87322bc4280850308762bfa227c60105fd110e1cc8443089b12a42a4444787322bc423184470f221f7c95c8af6888f0e643db8af088872b7c2218aff15fa0e648228af0888740cc57e839915e224ec2218af7256e1e4439c84630919110e32f85e9088613047f444438af217a48ff8bb505420eaa21dd0331275080610b8200883f3e141d3439988762bdc20f8aff0cba0e6463c841f15fe10ec57b856f0a3624ec18e843f86e22a6221dc41f15fe0e6429b8afd256e1e3438f843b08b215bc27185150a1e2b4c80a8ade88772bf41cc85370ca210c630090c6885b190c89544298a2a128220fc669083e138c2148348883f19a420f83488853) (ReplayFast.packedGroup 6 0xb84171803f1fcd16f62de830a916703a4450c167085a303a44fc89f09f2139c60f489fa4c63002386c70d08be0f1412a487387ca3a52421c5e518a51b864fd8c0f0c860a6c4538b790dc230fa40cc8b305cd1bc61d383a322a60a5440c40a188be0f140504621a31a41c438046198c9619345cb41e783ce425a2c4c64d09de425a01dc31f00760cc458e422b872a186201dc03b063e179c3098bc30c420c7c27e86f08077261c11587af00760c7c42186131142179c33485889087261c45a87ae8c4308ac18f87af0bce19a42218613130e21cc3248589a12e13cc37b4443a04a1622115c31f04560cc458c422b8456210c198831f0bce2c4458983c508862c4a115c31f0f5e179c421822b005a408c44f850113aa2c9450f8b47161610440be82530c41228632686690ded227e42185e7178508ae334822b0a022f0a421c31f1086184a30fc61f113d184e30988a09087002442148a386e649e2092d107024905c627e90968077144408481af035202f40b88191227a00ec04380971012228a45cc58b212d22de27e84f3159522d608481af0352458c52c45ad8bfe16b22c4c10b0a2e162243cc4f312dd2146279890e8f5f0c7c19a8331128509ce7f9911d040609ca371c2a914cd166e1558a36805b00b42cd83c90ec51a860189085035d0a6e3c082c71fe640b414d82090f5d058e350816313050c6e231831a8caf0d841af89b08c3f0d841aa89ca8c270d841af89aa8b1721e44de454d8af2184a00bc293002d12d632984b4891713bc24544fb86b2162a1d9c3b30dc50be617c854c888713ec22141e78c3e079a2eec2c510a1173e3b785ce838b17740e244538cae114a3b1c76310b122ce02090e6915f17cc6258140914f229c1b3835913bd229e516835b136522962bc859c8f1b045c3c684a0914327341b38a16913f2c0c1ad89cc913b28d41b389e6912f198c31d88970ead126e31f83b50936316201ac66900691e963b782c7205a04143d246fd813a1bf244bc3d50ba122260888bbd1891220622c914890ef0c7c43b487d946606ba3ffc7ff26de283243cc009098d2076004881d154a0d645084781840e1e0243bc32b153521ce08891aa881311ec29f840890df0e8c436d251039a05da42bc85713520d644dd435da5ae0d941ae89e890cf05e406a81768897112c307424f838e06940b7412da45a4842059c12d049e02cc739415582aa14ec60e4347868e0724092c12505c5218e253918d035d217642e835906ae27fa42eca1506c62a2242cc2e105ce044c3ab484390860d7c1aa8a1490872c0c1ac8a16898f210c2638bfb14051e06164878090af0d9c1ad8a00909b21341af835d142121365208363156d212e395856a908f0f2416487bc833b06746cf8d3f07ea353a41fc7570f7a0b8a41bc3c30bf1208e288877c84db09b44118367138d162e1b383631375125e2c58496906b02f40d7482f94920472413c63b05611f6e1e487da90470b5c1b1826c90430b34808481d86c60d5c1368009145d002e1d7800a8a0b1bbc2824725874615a4392856e9037165431c849e9033025415a412b866a04aa3edc57907961f6a01ac50100690cce96e83328a0b1414624433392620ccc55548159ba23a5c0cb8eb0902304ec158480d87060e8a26dc66709b5125e24b863e900f1c8c2bd82649003463c1d046138af6184a3ffc35d14191fe61b280f308591fc61938adc8f9f0e5c2af428385061f3c1ad836714511a8e35183048fdb11fc27047df82e605dc0198fde8fbb145c2b7454b812a152a01ec03d035d1f6e377877a891b004c24647d786160b1409f80d505c51ef608c87bc8f9f0d84141440f881e12823e6c2cd06f64b3c35b47c3824e120a3dfc851048604ec00547bd820a009a3ddc47502fd005e3328295052e005a20ac53d0c821c2420a47b785a22eea382c4850e091ebe06b811c850f0d6c1b98c3d0a7605f414347ad8a1243e2370c17d0ef21b84845477da32e1df42b441ff83fe098a3d5c10b035e06a405e819102dd1e9623f8704884f044440d4421822240a212dc25b02a6097612e8e670842109c64647a19ace054c7374799a0e215ba3cac10b0a2e06bc2b78a7d094d1e3608b8bbc8c6318e431e86308f0700c40d7478184860b9226ec0bf0111002e00584dc83e7002c0f94505801614120e5c00b03951df600588f4842b002c10a470580161c1230ac00b0c291dee0058a4c8eef002c880433b80160cea2e7c00b0b9d150e00585428eeb002c5fb476380162afa132c00b04c90df6005837c8ec3002c5314757801629fa3a8c00b14dd1236005848c8e7f002c9a84725801643a2391c00b1fa91c1e0058fd6815b002c05640278016009a377c00b1f711ac6618856a8d5f1dc4314c691104517861228d028bb70b1412445cd8a3615ba20ec02108390ade05f82b68b5b4b4c2f088d289b3035409f44af960e04fa12ec25d191111be1f28f0288a715cc31443bf8c3a45dc33642b99986057c71c40a38d6220dc71f409382a6053c672400b80160e9c05180930569029611f82331d8901563e18d6480a70914391405187ca3aaa027c117094d00b608b8bbe8017002c15c846f014a00b4005805500a601440278453102a2e043d688cf205a0cc446088f907a20efc29087bf022e1f3c0e98cdd02a638c21dfc00b005a0294904846f119e)) (q (ReplayFast.packedGroup 6 0x149e0a8852708c6178a3c9cd0507c2340a3c3c7871a120fec781478788020fcc68147819ad608cc793474f844e3432370c53f12211b1e9118cb88d53351c9198d528d3b3dfc7bc84031a891a5e67a8edb07d63b622eec01b0bb9183634b8f5085f30be41d14285850a16fe4ef860c850b2aec2df89dd0509183611a8d0507d23422142cd0f1a3e33946488cc30d8a0a1405882f120d511be2378d0a8bdf08cc1138cf48b9718fc2bd81f288df3c141fb8f18884b02c436342e991820f7215cc2b9045a08cc69542b99a16091477741e183c2342a14dc29b05e20bb472a429b91923be20ddcee907ca3baa092d19b1275005e00b893b2336005a049c093057103e623789a8802f0ba400b90f501f220647f982e7137e439c00980e107ae02ac04c88c11b25005e00b80f9118a0ba409286770b9619dc0dd89a5131a260423a864d063e1a4c47f8950824b005c07c88c50ba610942f5858711a60a6c09286e116c1172e2f38842837706ec3d0442581f20ba481a860c81f30ba400b85cb0bde227c07c90f505c20b9c7f9863b059204346fe869d084a09f42ca469d802e3fcc45382e701d2174c5e18c2b181e11d445045ef874e0e8c437829507060ad404c8553249103e6174886f0b1e005c44f85cb05d217bc234869d0bce03e43d487588d3b23c462945efa05203f416281e90b1e0ba4332820708d209243ac45cb85d240d443742e985d214842e585ee8c1b0a6c37845cb85d214842f4829b07460ba43eb852084b7254412d8b28884b066410f822285d326ec2c984e305d219a428e8409874e0e8c14a8369056a031c2f383b18ad614dc3c3434786b61022174c4e3002e0ba44fd8c2b181e2a1423a83a306ce22cc17c42e98b1e146c905901d0ce218dc17183a3074e0a5415a879301320f740c04125914e2f0a02fd05320aa0e8200bc01711d2017a07ccf7f1ace0f8c1fb81e31f45036e1e6846917b5017e00b878100be19a417d85e70a42049406d90f5103217e410f8c1881b7005c02f86690a42049410480db079a0ebc4df875881b7082402f8669002e0bec2f38521024a0e4406d82e911aa15540458dd31efe359c1f183f71fe23e8c7cf8fd9084a008c08e8e251d66492c07c42e980be19a400b82fb0bce14840928f7f1ace0fdc2348fa281b7049402f8669002e148417d9029058a047401180db1ea60f6c1f141e19e0a0f94785412580be005c14d86690bd615e446986f0802f005c09282e7021a2152092d19b002f26ec1d383a3052a0ad417c900105be005c04a8988802f0e8c17c80fd074e0a5415a80910b1e082439180c70132400410380170c122ea41ee81810762095a073cda30745017e4e5805f05c20b9c31d80e721ce01042ca40e780be0b9c170863b1fe643d44e580e7021a16546fe827d024a05b41d383a3052a07842b7879d0ad1078623480790a921ccc3a74125874e0b8416490f5209a088a02fc9cb01ce049429082fb03760a6c4748be30102269c494895b0bca017a0ddc8af058a22d2092c9cb01ce0d1c2aa83a70746466c14a82f920020ad416f8095013202bc2e5918f0c1a04940b4819d8e564922092c2f9068626240a3839105ae0ba423e819d066e049436e86df03761aa435e81e1049623f22e5c9cb074e0e8c14a82b50122466c17c80fd04121ddc8008207002e414c8b385ca868f466c073851d00f2272c1a345cb8b96095a1a3c177068e0e7c436889b14950d1e4338209040e1a7400b8343231e182479282331ad1005e3328017119a0ad48b38dac833b051c1c882d705d211f419b83430c120d1c36f81bb1d6a35b435e819c92770b9c019885590aa3f822d9c5b304930eec0fa8248919b0b142ed83bb03e91a760bb869d24a1039e4e580e70bdf19c431b82e105c600fc08e80d72006482c378425784ae24ea073c957139619c431b82e105c6482c80e92590c12233407e83a3074e0a543c985ef01ce185488d893a8c2b081c30a493b927608d44bf40e783023fc41ee809901ce24ec4a083f512f917be30490010bde1ea44efc24b13bb08cc78783eb1e3917be0c08ff104af092c11982571e5217bc78a49d584663ca23c9c26b22a61e4c801495791d2466c4ab49cb8b1e26ea4e3c245047e08cc75c49bf91ea0e9a4ddd0f5136b3fcc37849b399e233ec2f78ce8935f33bc67983df19d926a64d48d08935b08fc1198ec91d6e17bc75f49a99a060f7c68242f985c60be40b7499d9a5e17bc68947d78fae1bc24c9c23308df11bc1fb83eb1e0111be2378f08931f322464783df191526263c99240930b348c1ef8d2492ff3154683419d816a07820c0c19d030125f668b8d4b0bde3502448c15312fa224230bc617112125f61fb83e51cc525ae020804305cd255e151816d05cd25066b18d590bde346a49dcd5b1a3e17bc6b648fd995e335c8318cc691f3118c0c448f7a30a3a9a47ac0c721f923ce1f58faa800333940008c9085ff17fc17f44f589ea140c276898e89eb267427a8c2291e30d0c30485eb0bca3eba474d08521060b9a46cc0ab013246d22bbd053209a0b848f582e682a315dc0a847d7a1ea0b1433083810706461c3eb48d58286175405380951b25234e81485dd0cca2922467c253233d23361d38ee10a360a8c865886e9197101c1d34151984214fc0a848c181563f3a0c4c1890c3922f6069883a916b) (ReplayFast.packedGroup 6 0x2fc2b581af10fa12ec261805f05be172a08ec353004a1d8c2bd80130046005c383802d0de240bc16387050c7e197c08e41bd88c62caa08ec5250bd611a41144025874e04740128017037a095c28885a284af199c16281e9205243d441788b5061615e48c741f79122178a08ec11d074d076e2f58a4a823b047481686f0823b26d41a98025002e0b7c01f83f907460a5415a80c703b61c1c1fa811d0a2203f40bb924909a6172a08eccb70239076e2848724823b46c42f587ad03021cc408e41bd8a1211020ccc855074d0466133827f13c504161fc840680873e644798d6c804b005c01290f5205207a41628667008640cc821920b105e22d418585ab1001010e00b80250cce0b140f4902921ea010c1dd81050232119c5c68525105e22d47f54119802e11a4012902903d2010c08282c50cce04640de85c5097a16dc1144119858a20bc45a85bc820b0b148ed810508ad010e234802521ea005c08c8467205217ac0214119802e009433382c503d240a4234811902ce43ec0c0802502cb163c87a411982320b144524119823a006c2d94117852e08fc1198ec0804b00944da80170cbe034e2c78670808706041ff8758804b0e9c00b80d324b60094173902d05c637f48be82cb008609f41fc84df0fde17ac234811709c6130412b88a70232179c2ef8c4e82331e045e19298808745f483a925b07f2066430a84df0bd611a42df89df04ae35846ad8d55192235b468784230b422f82012c3a701a617ac0128469002e010c01f82df0232076c07e88550eee059411441db823a008c1fc83d8823341d416f803f24b6046407e820710aa1ddc383863f033218543f08689028e17ac23487590996130c14241998bd611a40c0411988d2149465b80e0808717ac02140d3804a0e9c00b866301a60b9c171863d05960b240fb8119033205e400b84c902dd046617382e30c7a005c33182cb059207dc0a3907520a6165c23484a907220b5c2c8820910aa225c2a185af21da0ea404a80af220e05bc87f8118816722b411980b28233096c4c98cdf05ee1aa44c781b903b60bec01586bd01ea1be406783d31999034e1d380170af2034c01f82df040e21541e640d3802e198c1d382e10c7a0ff47f980250232043406983d51bfa1d5a069c3a7002e009433182e10c7a0ff408c857901a61742237cfb117d61174626429799e6089c68440d385c218f42bc80d30745046623485250d0632dc2f7846e80870b8411182c92099009601282e7205a0b8c6fe82cb0b71009601285eb074e005c08c810510aa1ddc14b82df108e010a14bc5eb10aa11fc23482e10e460f2424f8165030100961d381670aee0a5c17182e7002e059c1048855004a0e8a14bc3a7002e04643d2829705be229214bc2e10592005c14b83d51bfa1ef214bc2e10c76005c33181670aee174414b83f90c1d07de00b852511160f541048353004d034e33180d303ee05a426b40258eae0b2c34d80248b732fe439145b3858a14943df427d92d609f2237c78708dd1386240822d0f0d120624084e107f610047a244e19a520fcc69144818c1a34aa220c56f0ad2031c224846c880b45bc0d343ff893a32da1fec29323dd0fe6055809905690fb606780f4811b023445642298eb2434408bc117045210141fc83ff1a850f8e1f1918507da23da1fac2070af20f3212dc0d1115a0f940c1800304b6065c6f543cd8ece1c1401343af84d63f7217dc441086e353a17cc3f707d63d0a17bcc9f1949096e6ff83e51c0107de33188bd09c1045e114811707f60fcc6b041179a9210047be40db87ee21ca012c637112e0f5492687ec802f005c8ce8024802f009400b81092109017e87a8ff3071d01560e886b0804b0094027c3a707460a544df884b0569009600b81f7004a00b428f4025802e096c01282a3206a19cc3be88af0c6e0b8c08b82f700be3fbc040852d00a9009601280170f1a013c3be896b01b5013e012896b002e1e341e683af04b616443be846909ea013c34b81f5047e3572027c017004a16443c6900504b643d40a08080804b009400b804f04b60bec3be84690451009600b82f9004a43d481481e9058a081c08088430bd5009600b83530ec60be40708013004600942f585b3058e1bc217cc0170efa11a212dc10902f108a634e822907ea0fdc6b342299aba0ff47d141f782120be2046c08d045202ca021c1f70232085200bc01702ce23a402141f58f3a266c22f897283df26b40f782390f41010e02189ba83df267469340438b26005c0218bbf020a096c24f848103de0d4c39141ef893e18d42408639177e0b7c082811902ce1edc1d181ef070607d42a9856884b726fc00b883f0b1e010c5df84990a2a185c16f805f040e20642e7801702ce22bc0c08ff10b72096a2e7c25f04c6025c05380ab0b9d096e12b825b063e0c744d2483f8b1e005c5df849905be26fc7a98801103306041ee80ab01320ad45254801a0a22002363c2950569185e83a83a68bc7337c2f186168087010c4dd40f981f2264c11389ae8bc7053c36340438b26010c46c83dd1196163c0c04043874e005c42a85e30086081c1e4883e8bc7005c42a88190bc60464103833a90ab024404e82b4908716cc0704819802e059c95c85228faf03e411689931a4a2df41ef8d228f4326b44d9479d88ba118c4bc44f58fea13d22f1cbbd0945))) (q (q (ReplayFast.packedGroup 6 0xde01e84c70786083c17f800b9f2e144409c85a302e600dc62c801f001500f6166804103d6199c1da90fb18b200f2020c12d008200f2096c2cd0c8243ec323866d0ed604b438442ff8362425a107c36506650536083803c825b1da47de876b0e8e13dc80887fe822b008c2928669103e0454011803b029a14942f38ea903620f64096414d8046149401d81150796179c211814d03622714365835d0676117c301857309e60bfc2f8839308222e4a0a6c1b10c821b043bc86911f7a083c193839911a205341ca87b48847008c01d8525022a0f2c0d885e7025b19b43b587690e8e3ef40969096881319a45a9858914090f665ca83270b650f4e198832b10090f2e75484da841f13cc5cc8b97041e2dea1e4c32b156d0e9627e833286cb1904384876b1f1619b219dc9ed250504b64e2812d10420d7208ac115004614944de85e7066613f45e141b18c9a192c3f8861882eb19a452f4115822a0da40118525137a179c5e181750cd619048c8417589fa0f4a08ac0230a4a00ec2f3866902ea06c41908a5f02290c8622485a082eb008c29289bd0076179c2fa8f97200a06c409c80f702ea138c5e142f78656280a0ffc0230a4a2e820d8c1eb022b19244de9096820718e441340eb84021c2201ac573119d008e01184e3074e03ac33484410076179c01a80870f621fd42118667224e0f2c1e481030ea21ddc24d4035806a19fc62240eb874e008c271803b0cd203ac08a81b10f621fd417b8bed0cce11fc6f183f9074a153c09d91cf064215e40ff83d5093e0f2c01343218bd60f641e4881a85630f2424f41b18046045401d80eb064220342a64115874e008c271844081d7008c29280eb0a4a008c2dc83a7054a179c08a8c45006a05362ff81b0822b008c292803b074e0dec19588b6810f042c4558fc8804719a41b2840908860e9c01d800910aa1eac01180bf231a021c0088115244e0cea011cde310aa00240d58191185205341c48f530042003c01182b10ec2199c291444386ca0e9c15285250bce10245e18009103a1e24324839906c617121bdc139088614447f1817685ef0b341bd90d705ee18cc8ed42f7859a0dec8ab900f05ed0d96292803b0bce0d94182c37b22ae1adc807830486cb192410090968677218c08a833a83fb15e43ed81fd03fd0c3e2b5856f0a121caa167c51d0571080642b84fb06ca1ab20ffc2cf040107f633286c9201e098c130869f03fe07f405586bf061e133c318454d88fe143433381390749046e23f9127081e046a26dd1ab082e11fc284811b82f6136c08d450782da20d2259c01100423e5c10a4175827205d4259803716c9112609c85110a99110e288813902e50c86292832b0b650c5e27186830b4601e2182d2cd06090c5628388508437141c43c40eb89fa310a01dc4490a4a179c01d831f043603ac004885d1785086e2f3852500761124004831f0656217454a8a8f0c92086a075c55b1f66409428083148077179c2928449007603ac3be84e300760c842e783170b950c8654d8a25062f0d8c5e140eb80761df427183a7054a193c19083170b56110c49e892f0cda117c07545ab862e193c01d877d09c619b43b587130e4e172c2d545cf8cfe288a2e5c67f073116ae5758ac715aa16ac1cc45c594ba29dc5168357043516ae7cd8fd1234901360268a0a8893149443b832b0bce14942d58449063e2a34547845f09fa1924357866c8b7b0d941b189aa8b7313f42dc4449889214942de85bf86560c7c2ad45bd865614942de831f13fd16f629285e7063e26e41b38bc2889311242928876889316ac2de87dd188e112423680910e7d16f62de85250656141c93245bd8a4a0cac1cc85bd0c9216b22dec32b066a24ba2dcc5b906ca0d8c4d845b9940e0d9c4e04183830605422d9c5010dad16ae292898683d725c419388b6826f085c100931903d604dc89441c5866a0cc44b38965038a25a2292d0f50a4916862f585948b2f13c43d94577978a01f4530448986620c7c58944198c9a106222bc01b003e1222045c08b0112003c22b45618f5e294a26bc6fb17721bec26b454396ee2dc42728b728a4b005c01d44f586322d72274c4630ac1135e1558a4289a7087c92c86ba899701f45eb44c392960c644b0446788ce27bc1ad8b6e873b1c648d2405189760e7402844bd8a2a40d225dcb7d05f30be44c2448597ea0f44605418388c6117c4f841578306055c001446786c20d544f14457812a062a17bc6a3069909f613e8a4304fa0bda028ccdf1c860fdc028435186960d441c6442389c643e427a422988ae108c11444579ec634c41f78f64889f29d4928442da296127a211c3fb07c234ca1fec1a907fa06ba203ce2f05e23a6a1ffc60113410ff6043809507110fd605592e687d7121499843d3a5564ac21e6c63721210eee153927886a7025c04c8610846308c41b98a5716cd0bde1b089b6859334ec7b683eb1ed50a5e28d82a2850b29441b6836f160909fe32b889c84fb0d9c1af89ee84d33cc47a082691b95099e0a5801484af00ec50d415382a6057c0a78cb482a738bc0a98cd8845334e41f28f6883334c04216412589d222c447684e511850476328844e802f049400b405f9e4608b47ad40259eaa08b478e4017804a017c8148101002e43d40cc880680bf009400b811d074601548cb83a707460a543be82b5018e) (ReplayFast.packedGroup 6 0x13a430e833b06c61d6c1478ae309aa2b5a0b1c57514c1023623185e50d0605541558189011a14ec576415594260ca449440a58bca02940228af50c8a054653d82ab06c611bc8a440a58bca011423180a50566135c6e7811788d2265a07cc4db14250296052880d0a9a01142f28463014a2034399854901f2199408b80870a0e11a42718d5f048a23e208bc7cd031e0cec08b864508aa31a4553817d1391045e23185e51ff613b42748a6881f317ac2348fa6814b01142f2808d14262bb449f82ab0a76140c47c408d8c8a12fa023c12702e5011602280f90892011407c8047011a0dc40a89033022e1104191849b014a2be20a8c045008e03e40468371028e2ec45c78ab710fe21ec0989033173104c627c8130814b1354052830a826314f426a830b23f21e4438e871f08ca116c266908f0e261cdc30388bb0abe03cc82c40f9808a03e41b8808d0886190c2f681310e121794191822b15dd04c65d38a3b0bca1804090d147085503e60239033011a01141b880f9022f13e4276845281f303e423185e506460abc03a818881f3170c07c41058aba21d495b40f988c604142eb87ff01f1041608287ff0a620942082c33301f305547fd40a58f221c7c39b8326811b1b34023c045011a410c2048047082a16d42c58418811b01142c5840904de16d42318469077a152429d8c771ff5011e321843e808b0dc4022858f241500865d482fd0022008445f40458cc220340229033238a0e9c1d183f90702154464c8105043a045c052815108be149a022c045101a032c02383a3074e0e0415a80bf011a0e0415a80bf1f0a0fe42a7841b020a03e40248117014a07d42ac832902be097456040f997520044010812107f902363308487200a1a2a024c3bb044e08fc66b40478196011440690350cc2142c1d383f91f0a04141ee83a307020ad405f81af0772127424c8049022e07dc0fa4045a06a19840229033238a203423e83a707f204141d18381056a326405f855107ba19840c7804702de189462c821d01f1011e0b482fd01190116905903509c6032c46c83a307020e0c05683a7054a3e1405f80470a3e047c022875f060208042e981f50efe452438a8163130646944ca404791b20e8c81a850b008e0f741d381051f0a060c1d2875f026212741b243a583ea14b41e5823f1abd060e1d183830196063c46c90350a16011c1c080ad074e02fc0828f8505fa1364046c0a5022e02340c1413b855619ea022c13b074a16140228776814b0ed4052874e843b087420e8048868f19141a34509845a3d7a27dcbb9065e269a27bc60909ed07fe33281fe89ef0d0c7b0432196ee150c5b7832116e513ae381817889b70c8c52144cf9b624da2263cb010652269a25fc329134e2f34494443f887e0ca4191895c89673b84065880d07460e9c8f1838115790ef61de8329064625821decaaf065e24d20fec67302d20b140fe83bc872713941c9449b97320c8c570445395960c8c5c2444997560c8c5794443959e0c8c5c4444195aa0c8c5c7439386420e4c454443f95560cbc498442f86120cbc49c43d992660cbc556426f84de0ca419183d88847118c3f3430992ca0ca4559413f977641448c38309014e04fa20cc5e509d1105620a832f0646246220ad31314051026204832f064624da204cab10652258a1ecc4ed12bd090e12180e381c62ea494d8bba81c70c2418380e309b10b463308021043a0b421e5c5490a5a0f2a1dac0a519ed0ec61d883b4879707d476e43bb9d3208cc66a43b989b21a321dac9c70d0a339a1d8c239044e08fc67f43a5897e43721c6c17b07710c0e1dd830286f711f419d4103927e27240818ae286cb07dc296435d8a121df426d422b8ea61e2c115434f8c02416a1a4c5f717b10cee19d8a1306b22a9a19dc36306ae28c218dc4750ff100f6231803c861f0c3c18d43338c024682193c53d0f9e423a115c60104550c86329853d069e4bca187c73d08a50c2e27c84750a7a40da115c22b24f10bfe195880e85ab13bc42988c7068e1f2a136c5e7074e0e8c1b4838122820ec212fc32b066a2462107c0750cb107fe98c80d51775020e162801b01361bf404141fda0a20c2a0f7d1a5085e2ffa07bc38b01ed07ae1c686810ad506c616a834c82eb1ce41cd8562829b0cac40b413386f60e9a096c32b066a4992026ca2b009904563298414820713ac3dd4089903a09b2020c5a90db500f6329843e80770aac13c4037a49e0c3c04440238c023bea005c525004600ec005803707a619a42f3803d008214042798a0516a607f43d64041898e2f0a01ec03b0046002c01b85250cd2207c2bc85e70c824d5c5a984f323aa1db43bf89bd0b16042c28b84a7029a18840d7403780461494334881f0076008c2928669069216a42f3803709c607ac0ba81390fbe15ba01bc649212e16b4426400b83fe002c08a9025004614942f387950b161022005c037004614941d280370016008c01d85250cd207ac1908174806f008c2928669103e1494011800b0076179c3348b4b0bd60f4c2d084b30c7623bc0d88b5308ea22e433481150a4a008c1e985eb0076168431981030266085408381af017a18ec4778b53024e0acc1a485e70c12106429b856b0d86001412f821d03dd002e29280230786045401d85e70016162c0ba90970c960d949648ad0801700dc0f5800b0749)) (q (ReplayFast.packedGroup 6 0x7c307808323863fb41d183d71075020e00e803706e2000403c8125175e01c435b806501064754075876a810720a446187d1063622c203cc00100e21adc032806f1f9201e432082ff0c9a46e416a90971f7e16942ff8aa280f3217c41488c30fa20d1c46b404f8b4a19fc5514037800202440068fe1006d011604d854c803b000400f8045009e01bc006801d0ee9013e000804f008a01e41628665010622942ee4079858a000404f809d0136024400d91dd0dfa0c32022c04f00020cb433090a10089013e000807906e2005c0274079802e0112027c04f066a0cac3cd404f8f820ca44144045800202440069061006f024404f809d01364774006801d056a082c1d84001808a00dc000857904ca43d2022c001006e43d40f48207009e099201bc0370cca0004162811b020603ec7a98137021a40e437f811101fa03a415990a1049204ac8ff8dad21ea086461c844b0756403c801804507160a0c0b4856700f2038c2f38138826f15e416282071fe604da09cc40b03322e4208dc0370cca15e400082c5020607fc10b812b21ea00fc08d90851ea6292412483b307c504ae0b280008237000401b82c5020607fc10b83710a4210f424687bc81c701e45e1812a806f038c000803701f640e40e240e3800200dc81c90f5058a40a4080813f0cc203ec09d40378002040c0748017029200dc2f386490272038c336876b0e2607ba071c27f178500de00080170236080c07185eb0566135c27b8609068631c42f280368293000400b810301c604440e28111002e04ee2f582b309ae13ec2f284f682730cc44b8412b8a921ccc63d8f371d2e3dbc19f832081c70004081866101c60b1412181fd21e9038e33082c5084240a4071820721e9046e87a8000820740a400040fb802e000207cc191035103de1ab842281a3183c96040cb8272144c0b9408d82ae03441ef8149011a39fa052c46323f102360a48da11bdd01fe1ee87d6809f18e42bd86670ea2204401340458c0a03da021c3c5078100ee29e803588c60412000c045000200d401d85110396002a01dc0010076058c0468b530c9a179c27992d30ee21a442d4845f05561872020c5170a0a1bbc158403b806a010c022403580022e840008045006a1df4271826c806b000412f812b0c92179c1828201212e00ec2718001008a13f46218035023500ee320800b0406086c01d83148003013c0008045008246c46e7881f0a2204e40e5902509ae17042d18c0902e62ebc527803308ee03a407d87650e32124c1e182150ba622042b74041809e0004022807f1dc2373c5ac879500822ebc52787650e32239a03fc001103e105433086710ba617a42da802100fe029429f83bc814b0f64194832312bd01fe30092b70f1e1a44215404f80fe0004022804f1dc219f407c89bd0566135c2e0804100fa15e422f80a5249e317c13c888d23a6080c2e98836814b371c4cb91c9261a167a03fc001008a013c770867d01f226f415984d70b8201fc22c8041249e01f462f87090ea60d0c30d407f89ae0acc02085c10bd6117c3a2404f937a207c20a86610ce212f42e985e9087e16d40ee8753027600861848323085d00060228001074e0e8c406847d070245042b580210a8a478c05f80ac8003011400080438266008201bca8713fa09e45f54001808a0004010803501962ebc1bd83a7054a131c2f2914908be029201ac5792356105c23f817b0ef5008602780448007154c2b54001808a0004099804500021cfc0658021074e000c15a40218bd60e9c061803505e60e8c0108222806b00d426e83a6806b02641ee837b175e11f401a81bf074e23d4061856b02de14dc88480d1090a063c443834e80070e041d14001808a00041ae811f0196171c5d7837b08fa000a000c0cb06f600042e38155006e24fc4d382050556060a01bc32902062b5a000c04501960e8c1c083830bd600dc26385e5074e0fe426f914119320f7439281810086000416983ff02ba01fa065c0450966011477084bd023e482c2e98371019646c433083a7054a378c1fc8f8509ba23d41d183dd06d20e042c1858d0ad612bc16885370ebe062c0fa825b122907d614c82890bfe267a0c7ca81031e2f944fc870d0e2d061627387f882ff12d4045d093256d000e001803593f227f44f985d70c020612001c17f0006022c1a18609006a07d46fb417f8aee05fc23b84cb14e505fe107807d02fe25ea107c92902ff13fc0bf4035868630fc61d8a73006a2dd20fac17d12b62dc43b284ff073906fe5438c2d160227f4628927f17d630441e8807d078a000c2fa8dcc831f309c60588e717c9008e2eb802283070d8c32286791f8e1b6412682c122ae256a044d07309d501361268fc6808b0134022808906562bca0b1c33105ed023619883c88113011402685e70a0219240449096808b0114046804d189905463299343054e4c72046c045009a2c042638c4125c214ec0468c11037e2faa046c80d16022a1c1b186450a9a30b4276846f182d013602285e5011a0cac0a88a0525262b940b18acf10262f0c8ea804d059a0a3c1074163901a153403a85b311320e620a8c08d0a02118c19585e502a20aac188861c82a3282429d9344814b25ec1948ac8811b179402280a5175e02340a88af4811b0114052808d08c62ebc2f2816309ae373c8a4416388c62ebc2f281630556) (ReplayFast.packedGroup 6 0x20602883a3074e1df48cb8295010215ac0e880ad193202fc0d7887d11c2005c260812303010156000812d00aa24fa040c3a3074e465c0288001018e0df4378405586262552028c0510ce21974000809901560fe402a867709621e0a039c00100ab0884525405191b20272001c00100a2000c1c383a700aa454a001c0510d4219c431b8c7f00e60dfc0014073800207ac14a829f14950146338863718fe01441a68187000501461d186a10ce219dc14e813f18fe0f74000807301020054028408198fe0a7433b84e30ce204fc1ee86a10101014616480511ece0fc469b4081874600042b5875f02a614dc074823103ca0a1423a813b0922060202fc00110ed00fe1548fc6805f03ac0088ef9005e035c11390cb1da9009e008805f007e0044075805f005e02dc01380b90212040404e8015010245140a040b98572172405c8d0b047e057c761801520ea05dc6dc9109032e3a1205cc22705da08cc5818cf522fa347419f8cd1221202040bb894280bf00cc7f280b701d6004402d829b106220b40138b03006603a416b818b00be3f7c06b837506ee02e47778f191d3a391c05d814f12860444589812f086610d421c8f1302f63c2a05cc18b00be20c441680e905ae08b47518e4f1ea2053c05c894302222c4c0978433086a10e47a78f4b02f70edc0bd412f829e41ac34c84ab0dba0cda06bcef9045a3cfa05bc0eb08163f8c0758011005e0e5c01fce9d04663382017cef9046634e2013c2b301d6009c79f80111dde0a2c176902d01d20ce416b82b90316016c2058ea31c9e06dc0a7837912861bb481186ab0dbe2c4c09784ab066d009e816833905ae03ac0088027007e00bc15c818b045a016c0628e9d0536391c78c910f029e20c441686ed016e1b7c21c84371f7e0cda017c01101d600ba01fc395005f08b477c4027845a40b47f9803f01d6494c19c82d700223be41ca8281005e009c1238f22805f19a401780eb00223be414d8e4703820ae41bc90610dda051c36f8336805f071c8a290e4804f40b40758011004e2c8415c805b0535009e3b7902d1fe603ac88e81f1007e494c07485d3013a408c1639091031e12a40a380d7004e0ea4101824d002212248ea876b0ee24de42c887131b723c142478067005e18ac317847903da4b3477c829b1c8e20b40e090d8831f03ac00891630dee0a6c59084ab162503ae0088809070e03ac7f9804520da0ae20c5c247046a3bba072c9d90c02275a022c0e5008903ae40480b301d6060e8a28fe100c6003c0198da302e505ee792822d1eb903ae00880eb052a0ae2075c60b02ee03aa008c0110fc605ec82986bb209905ee37980110fc6059488e817b031608e40c1800704ae34e20c1c7e303063b520c5c6f30fc6059488e8d2b1e7e001c0c1c525143505ee37980110fc6059488e824504ae3cfa008c1830022091411f817b1da1060e89b925a8023060c89b821f0442004404b8fe0830734ac11c8cf502f744dc92c4165870e41547f940eb8102125407541638002058c0b28b3282c7058c5c44165802e0c4c567416386322cca0aec7530855055e1d386c70745055616f8e8082930004244413f8cba198c290413b89ce405209cc13b02722eca09dc01715f600041898b5c8273000427a4133800225240998319002e257a05ac0b5218501161638044805300a40158caa826f14f490684cc82670c4c18e893282570cac548412586260c7c5714123893a309203bc01100ed04862dd85b08237133c6d889c88207190c1c940fb9dce08cc69040f780020e1a075c92b063224b2071cb5706262bd2068cac906262cb2059c0010fc5027e11a824b1a01006654a8a8f15220064495409d8002158204dc06300c20254007813c81070024130407b86ce048200cc4e50a7a11d4266874b0f161e4438987390032468a03cc5e50d4d01ce522856a80df16bc8bf406580ca246c15782a9124d019615582a912d1007600e859b1731014620183e91a65013e8af81e30ad901161a88295223900de842803100c644f417280950809007e03180c50add007615786e280370f741ed80991bc900361c683da8003000400e801b003e003437e9132801b000400d82c5008a003422b8f52801b000400f801d006e3b8404f809b012202748ee800d1fc223ac0ed4045803e006c000801d006e3b8447586fd20721dbc21381110a2e0dac253859106620194037807310be1fdc1b68268806f006c162803700023d4c332809f0bb6115c00d8001001a02447f0801f11d6007481c876f058a027c213811102f211ac1b5849700a100de000809f0136006c00f86fd003a40e4162809d01224774183866111d6027c04e809b012247740068fe1006e049416740378ede01bc038811101660dac19887d0803f005c00dc01d0036007c00090330089007e00d8001013e027400f804507ae034401b404587a601ea00dc01d006e0dc400d8133008a2ebc00080710d6e0194048800d1fc20c5c1d183a706d20a9402791d520961dc434880790656209203cc0650bfe187422f8894809f019442f8829120a03dc4764045808a000200dc001003a00dc03c919701060dc403886b700ca006c0278bc30656166200dc09f013a183c00d800d024601bc0388829120624143e888b10bfe0eb2041c09f012211b43ee4079803a00dc1b880790af21994000809f013a)))) (q (q (q (ReplayFast.packedGroup 6 0x91475e8d0520da026c0b68097012a1314816838482532d6c1e88b42803b00741558129142d062e0c5831d065e2c7a0c5c953063225a20c3c187045a08cc6594187996209147204161830e05846914187845a17820c0c00106262c9a08ac35b022a14f40bd83730002118c01d84ed0aba1cd439388e316924ae45a7417b89da00f208ac1150b1100ee276803a801b46c400684810ce619740f1910b0d6500362aa851b001a146c8d8866f02f606040c38ecb1d9e0f9476690990761061e0c384bb0002062c1198eec831716dc92c4187a362000411982072572087c0f181ba8303163c675417ba3620be40bd8ceb0bd2000400b823707ba0b7c16582c707ea32740a08d2104ce32ca0bdc00107ee3b2c2f4925902c308cc774412b800204ac5a2415d855e11820acc50309fe058a0aac2310451054e00b8092829f00043754071864601c204dc16b0135052e1af912081cf0354073414381b2055209fc00114a504ee02f8b00826f019c212412f89c6138208ac4ef0229003e8d8851b1dc215bc2b4844f1fbe1f7c00781cf028904b63ee8c47081e3f7c22741238bd217e204fc09f1a7608cc77e4101863a024a075c0eb01ae4ae457a40eb81d6282c579839915de176408080b504761d1c0ae410195e62bbc2ec8101156203ac1cc8a0b08fa2a5416e873b0eaa10aa080c391010903ae57985ff0731035e0008958810b00043978b1906462a5201cc039010902ee32283630ec902e6000831316c502de8368ff2816b02dc05a8b6a816f000418c8b0a816b000400b8aa106262c2a056c5f3203d029e24a832f063a2a2a04ec5ff026d024e00d809d125e024c49e408b8116299204ed2b91271024e22f86510862024c8d88990812724dc29d893480e70004039839881030b5c059407386262d8202ac09d002e006e00d805480e30c6401f4043874e02ca01fc0010036255454e8a27007e0b1c7f990232122080c59d89db0c86005c59082a904f22cb201fc001144e2c3c1ac804305c60b8408882031676190c5b08253002e00fc5904043802e00045878b2114360e1c0008a2705522cb40218b3b005a15fc4ed8203261a01f463082788087000451382bd0c860d045b0401b828e027400b80708007001c189800d0006001c18e8936801b001c001800d0632005c4b1400d863a001e00180010036001c0068021865e2c62006c0070002000c00d801706522a52003c007002e001c00d8003000201cc3388677035a10ec31984e301020084006868f008627dc2ca400d8002001c039801b004219dc00181ad0876020480e8001074617540b082d30302003400482e88103000c234407380e2006a021c04305a601cc719814b1c0501ce0a781591bb9010e735814f1d5d008622e81bc800f006c0038001065e2c42003c01b00e6076400380010085001e010802d000d01ce010809d003601cc0408325000e000421d802d1521001e003809c810302740018001162a10ec0d640738042006c278853d0abe1cd4389800111ce0cbc589802d0085008600d832f013a008421d801b00022c444e68b1503aa165c278853d0ca6117439a87370dea1c7c50b8a8304aa188c3168c6a8063000424a4021803600040108b111626273432180ef03aa00c2021c495151500c64e686130346285a010c32f003700c400089450002006c33b84e30006253421d894908ba04dc4a880010bfe254a00dc031000f06b4001c00100360084001895518fe19dc14e86710cba252427189470c8e253c1e88007081a14fc4a54007878a2512001c01b0006001c01089170ce219744898c7f121e0f44323829d121a19dc271890b078a1b8420640078036001c0218c7f053a19c432e897512de25b43218475123a0d9c4bb918905d646f2021c01b0063027400b8054800f008400d8007125231fc33b829d0ce2197449084e3123e191c49283d1078a103429f8922800f0d9c003820300360c4c0188c7f0cee0a74338813309c60cf402189308063008400d809d002e24fa003c07d000e000c000803100e613746338c5d046a092c8298fff18ad01ce62f930d18d900c6123824518ce41cc62d400780fa000c13c82a5048e09141168031000e41cc9868cf8800f36cc0038c908063292c0188dba804319a404e80170cd2015400dc01b18fe0084038c001025a2f7a010c01b18fe005c04e401b863a006c0008021025a2f72010c0170041006e01080030002005c18e801b065226e200dc001053a008400b831d00a24074001811f06522a5c54885df07a2016470c801b1955014607780ed151d0086001809d0cee0a74338865d09c60c74000832f162a2c4c4e68b1b237e0f44388871b096a2c5a001c081013a01c404b80210f0a31fc00080a7028609ec02886710cba0f7433b80030aca064c2aa807301260c7419785df16350266548853f1525024e2aa81930102027463f86710cba014400186770aca0f74038827b0002029c0a1809700421e1403980010bbe259418c894e80e700040498099063212e43cf894900e6253a04cc4b912be1e8c4b2807387a21b147ca8ead0386150405a40218102027463f800100e2029c0a180970ce218dc32e82e1092a0084031828d0bbe024c495407180a2020404e80030ce2197403880c7018a01ca038c051010202740018677013201c42b286b1015902660d5823d20e1) (ReplayFast.packedGroup 6 0x2443f800900a2001436a870f00b22182002c051001200143ec836700ce01ac15582748013002418c80010fa50026002836100ce01ac154800900d209d2004c06d040a080c00080050012075c0e98319107a1fec14b879e80db0aa4002836100ce01ac138806903a601b2034c0050daa1ad41b0806900ce067a036c00100da0c64424406d800a0aa41b0806700d609c436a86b5222e1b3c7de800100120c641cb883d0f3e49e4394865d0341001602880050f8e000418c87c480b301b4033889280130144004400580a20014004c07111050016028805900120004002806d00ce01ac1c3807701061f54415836f1e56372442d82ad1e760a4415b4083800a01dc1c3806d06da31cc034806b111e1ba41aa867880ef01a403687d9109e21c4418835921161b9c396912d10d5001603480050a6e000403b87d9109e20c41ac908b214a14ba03bc001000a14dc034806d00d601dc44783450dce189c32a872d0a6a20e2002c06b0106029c002884f00020e1c415836f1e5d0016053806b010601a40028653068a000403580c0800b01ac0538083000a019c6df81a51c1e02ac434857d10ca02ec060c38710620dcc79740bba052032c40180f10f4502ae053806b01060db407b8f2e814f034c04180a700d600041c384691d42156479640a78156000405340ab86de0dcc42740a790620db44154083814e0016002808304c602ac385400580d201ac74680c100d601a4747800511be17fc472400580d201ac252800501763a2a060c06900d63a3422884a500d201ac73a80d30ab23a2c060846a81a701a4033806b10e202d43f5888f0dca1b4c0a588e48177156473a40a7a5b61f941c4405980a2016413b82e705c618dc069405980b209dc2c685930aad016613b81090d42029c0d28059056602ea02cc0db01ca01643d182a90f2d0396036806700d6263c6468c83088a1d3423640db80da019c0358ffd1b7a3234807822f1b6d02ee03680671b82371464283e51ffa370a053c1ab04ee0424350811320e20aec3cc850f00d201ac05387f31fe23a2406d8cc8814f01a40368e7d199e3a440af806480ef213c18c882a80a3005c13b4049802e007e0a38051083e007c02481470036014400f83a700ee029c063815700a1029e02c83a3028e0004858831d0652006490280a701d6143c28a856b10fa4b7c86d8c2503ed029e2318a9a80ef02fc0ab40498002051c3af8bd50351007e18e8329028e006c0288019000226e4024875f00b22354285850f003e03ac0ea8c968093051c00d80510032012408f40518002051c0534049828e421424e80770a2a1a940008329063a03ac4dc81d50246087c024401f934601444e780f11371006600b8019003e19dc2e99145206a03b454880bb02a20e6205dc019228a40d404c40198626047407280f3017640d459c91451686006446d8b5481e703cc216412982520fec1f98d5e82533dec2008d46823b40d405d83130652254a079c313017644dc33b9145206a2d0c51285910f5204a41028ed9065213b44a98b55228a40d499480f3089d02ee00f83130c8a40d405d803b025a007c30086770ba619cc323811c825b0d8c2de877d143d04768c88709082502ee189801f0cee174c8a29035065204cc0078b3f08c6425408e40ad874e3e1425183a7021e3f9201ec1e10f260fec1f78f00803f44dc81a801f007a056c81a9137003e04b481a9145226e007c0568463206a44dc00f853d09da157439c80bb062628820adc31316a100f63398635007a127c2c6867681cb451481a80e4825b0c4c5ad403d8efa007c89b9145206a00f41898b34807b00f4056c313168100f623a8313030a275a00fc017007a056c89b8ad10ce618d42149035152e060c8a2812d003e02b4049403d830619dc2e99137002e03ac29e8ac315f213b422e803d04b206220c1c15b226e451481a8b4115ba2fc40b3831d1315056e89b914502b6005c56e415b802e00640ad9035228a44dc0c1819101cb4ca42279145206a03920c8c9c3152e024c8c9853f15cd060e00c877d02b7236c075410182e605e48b181ac81e744141d340efa2c6056a00cc0190ce618dc07482e301db068c1898100808f111c02340e587460e9c0ce8182808f496c1d04019a06a011c00c80ed01e645144e8847501e2241c89b80e501d205cc09384e70e9614fc4e940ed808e065c0778019228a40d459789cf032203b40078946808f065c0779145206a1df40238191165d011e3be81a3032e00648a2903501e22524023894c832f03bc00c9137206a2cd407881a3129d03be339863501d2128200cc6730c6e03a417186770ba6191c31a9137228a40d454b8a9b0c02006421480eb151a01d447d4019a06a19cc31b80e905c64514547801901de065c0499163206a19cc31b82e3228a2a442738179035b02f40ad41a3a28a40d41d1886d074e066614a9046808f03c407490350076254c1d183690f8605ca00cc6730c6e0b8c89b9145206a2a3c54889b9152e11d43be80eb0a7a139454d86010e96011c00c41978ce618dc07482e3206a01440cb81730125065e81a86730c6e03a4171805101e605cc4a3419182c600ec59c418f889e1a54253810f1fbd026e2c882e6812f4ae400b82b30a26025c04d83d106322e6204dd2b9002e026a04bc017012e084c04dc3191761025e00b8eeb0472)) (q (ReplayFast.packedGroup 6 0x17e0008313064600c42f48b1f163600ec8198b1480470c8c000805f06260b5c04291b1162a01b429f80310e52197458d8b1f256e1e3c34880231621017e189832905ae00040368005129a0c4c19480010032146c8d889490a7e138c95c89530116253a01cc00106260204194895505ae002a019c5d9061d002628c8018800b01b4002801900160c4c18f800900b200e456b803301d614e426a8791212a40c2019c0050032002402c800b06260c7c01c8ad709ce01b402f89c90cb611ec000810101d24694388871b0a7e12dc0938177074e00cc0ce8fe080730024002800100de01b4002801900160c7c189805f00120164075853909da00644e48001007202f403380ef02e5019e05e810f01fe3f8404a854b031a205201cc01913920004227886d24a205dc0bc839f038e00e440a405f8016001400c8009063e0c4c3be805f010e2b5a02fc05900da2b2451e80ea8013001400c800b06260c7c0368009139240943be80aa8013001403e800b063e001400c8069062603ac22e806d0326195429d80090112046c02f8c63075e319202fd09526ed002e002801900ea016404180a70002019c19585bf00be179c3fe846300e611fc00584691f4617ac2c888a50cc644e405680d901c20f540f940738106019c00085bf00e5019e00280190106029c000803f00ce19140674083800a006403a805900fb208c2b485470a8a01f40bc817710ce134464d87dd1016038203ec3a3074e0a5406190f1193101d6002801900da0004254807500fa1df404189db020202742b680e70fbd027603e800500ea12a4000877d003201b404189db0202113c019872b1fc1020e3be847b0952000419587e90bce1ff44dc810101d21a4c39f8a8e80fb001400c806d014e01f42f380c080fb01b40028019014e14e403a8001007e113403e80831aca091411f82331eb23b7c8298f20810703147f0906d00663b7c16d8e2280fb14e400c80011f42118c5b140758032000403a84f309da038a03ac4a90032000427984e7167601be623818f0fb90016041851b00de40cc2e984e300da001418980eb00fa2b8403a92b9006a2b7203ec313257211ec29c865b00fa2be4231855d0e6e1c7c25b82ef02f501f632d853908f6084c1e890370e421d0c2d385730731001604192b90a36146481984e300da00040028a8f01d62a4454d8a970a720292002d2b92066051c0368001000a1ae459f8b5516a201f40bf4005a57200040028b43168201f401a4005a57214e423d8001000a118c2ae87370e3e40dc59a82bf030100160008b3916b62114002408389c601b4000808306260cac05c80a7017601645b18463013a2d8205dc50d062600041958b3b057e2cb205cc0830626000419585171676144402c806f0ba602ec033408380de174c00080830a2e144402c80c9063e2a3c05c805e819301b4041851100b201bc2e9803f0cb6019c064853f12020e62064c06708be2b22041c06d00de174c07580c900b20304271806d08f6020a060c0010181032603780eb0192174c27185708193138c075850d05b101be271800100de144c2868511175e01cc07180c906262d8c067c5e508c62f2c51340cb8bca04ea064c06d00de144c286851109c601cc055cad70002038c299806880e7035c18f80010656179c547839100da14ec0a386490cda11c43b587730e261c9c39c9231234a291c2ae83c7032a033c0d9846501e901be036800100de016403980ab0656179c0648517151e04ec05cc0b90299032602c800101ae0306245845d029902ae039806f00b20004055851716762d8c2f280bb965a02e6473845f0c521c5a055c00100da11ec2718b57165a11743ae841116c101ce036806f00b211ec271800106260c7c03980e3010701a422e875d08220e62039c31300de0c7c02c808300da145c56b813b00d201cc22f83c50191029e00080a6810701bc04140a781ae2d5a041c0590a7e01b2037c06d0002146c343806f00e201d4189807d8a7614fc59f407180e208d411380a71dc501c679382410496091c7628d0d21963bc2037d01d0002011a036c049062601c4037831d063e054c036903315b24ae457380190a3603ac01d8aea80e3005c0374049800201c45a7806f00fa01244a5407d80024ae45a48019169a40cc28d8b3d00762d1a038c00100de0cac00b8a92800b0014098406f800201bc58b833100e202e4055807d0cba44dc39491c50a262d1c5988103167901f60378001010628745a6800100de2c5c154835f06462a4c32885d90c020d24115836906da1b441398b0880df0c64189831f174a2abc0378ff316d22e8c2f292b90106228c300878f0d2210ac51c406f817202ac18f8319174a02ec39491c5170e2e7427c8ba30bca01f403788f9226e144c295406f863202ec5d180b901560c7c5d28729173a47145c3807d056613e400092590106084c03785131ddd02ee18c831f174a000432f865d24b2020c037c5df04262e4c5d182b30c0201f498f8ef500de3bca05cc001065e0c7458b40ab8002130a053c7811e4e432c284408380022e7c18c8b4880fb0aac1578a3880ef0b9442c910680db0004294406b80022c3c1898aa680d300040684067817204ea02cc1250255014632a923e8037006c00b813e80132b244e4807d14250016004833100090026028800500020c7c418400580a2) (ReplayFast.packedGroup 6 0x1c18f831d0632002c06f80d5004a0b940498135007200dc01e8ab9153e2ab439491c506e60084075403d81aa009406f82e5004500de003800b00060c6401b403981ba06c201bc019006100d63948031874602ca017c00501650066323866f0cba006455b8ab3153e084c014c8a305860dcc17a402581aa4192006c2b3000e0c7c0008a1b09ae03ea001c007000608d4116822705da00bc006809f21963d02006c003046a089c00382ed005e0bc41168001001a292c728805b20ca000c11a8007001a089c176802f149641b40068003046a292c0628025012208b400382f11ca2073411382ed005e084c18f8001027a368c0b593171eb604e41f38663095a3d348f38472801b000c11a800705e208cc00082950566378c1fc8855056a326405780bf018e330c6488029001a41fa014c003046608d46728007063a0c640058cab0052066c0188cd303660fb2018c003046a08cc6b08ce5000e0bc4661821100960c7418c800122c603745ea90ff02f21e040fd84c903720bec09b402f83be088c0cc8ed68043120c555400380060e8c0174003805e008402b8a4b0496002c14a80310ce2000c01a91411e3900d62aa8e9f0ab23fbc7934003800644fc00b80ea806300bc00b800b0276008402b8a4b052a092c00582b50732459c2ff89d4805f008402b82b314950086003831d0632002c0108013005e024c0599317227e2ab4075853d0a923c9a017c0130042343c0038001005e00c400980211a1e001c18f800100b62f548b1902d262e0e1c50d8efc8063004c0108d0f000e0c7c18e80011d0e00c402d8e9f205a382c1c381951dfa005450d85c902d60f3433a4031802600846878007000200be0908387101202da015c1b5019a02c40cd802b01e9008e003831d001600e2010c00b004600840658021002e001c18f83190bca2ee2010c0070632002c010802f00420904003800100623fcc0ef83870186028c02e82e680630084003831921064c5c89f906d0bca152c5cc8bab0a7a01c2011ca4b00460084159402f8bca2ada011ca4b0566005c00580ca8043002c80e80170bbe179457c401f807a0bb4114401d850e01b2009c007063a002c0a9800d802e0012005c32b0061001e00080210aaa001c00f800b2362008c049913f0e52174c32e8a9715220e6404c81508017001c02a800b0165001e01082d7000e015401f83310bce19240068013021242440d781a9017a093c8b74013802e0004419861f0a4a0824103804102e20522006c2d7007e015400b8001205a40bc81180e9029213f430981e6800f001c01780212362005c00080bd00c6324c8fb8061210a420c91b8749012a004c01b8077011a241c19789cc800f00d400383b1002e0aca003c049004200bc01a8007002e46c40338591040614fc8d8801700020acc00e800d148a08b41228d0c803b005c000818b23620acc0068187055e00740324035a57201ba017c0212362005c00087290a3601a432e807316822cd401a84e7002201140f2802e80e7008402f87290c6e197428d913f2362005c0008073079e0f440378045070e05542c882e0808b017c28d913f002e00048168ff300ea009c40483e1008a16440b040738042017c394865d0a3646c400b8001006a01bc039886d00eb1ca431b851b236200041a6916302ed01ce000802123622c54394865d070e295c039915f03c64caa039cd3304663bda037c00109a500d6010805f0e52197400084d30069017e14b906f0a3646c4151870120d900d601087290cba18dc28d91b1002e000401a915f0f52078c171806d004e14fc09440358042146c89f8035047e08cc75e8591007900d601080690a3646c400b80011aa23414273822d1a4a00d40ce8044806b0e1c1428d328043017c0108001006a062a033c00102660cbc58a4035804200045aa80010042019c036803500d22ce415f8b2a80cf00d433480310042000454d405f806a19a40188017003e00e60028092806b015401a8017001500d601a803f00020cc40108b1e806b0cac01c4021804200d400b800b00a900d601085e50002020401f83310c922c6450b84630a020aac1df4021800219a4018806f00be008428c8069226e021454b803b20862a42010c06f0002001c01085e900ce0cbc2818b1b16fe00d2033c06f0042001c2f4805f0002253c01d90430265017e037800100e6001c01085e908c6017c03a894f00ce041203ac06f00e60004010805f08c6001c2f4832f16362dfc082405f82b2017a039c00100e6138c03a84f909ce451459f407580e6138c000816309da4514597407380de01d42f2800108d201cc0b18b131646118c0ae82af0eb623e439c853d0ac62cbc1cd851318ea4522039c5e508d201bc0008073164a2c4423182af056628641af899680e71794234806f0002117c1e2807d01060abc0398079167e31bc3a9408396321d0458a407d8002144c98b802701363de203ac06f0cd200c42f2800115160214547846309f22a34039c15d0ea61d6c0ba81dc80df19a401885e500024ae400b8a97003e024c819800915222a3c1e880a1151901a68e281111081017e27c894680430004010894c806300e495c802306520004189805f12a600c400c84e3129e00d4033c53b0091017e01882d7000900c6011800106260c8c018805f262e2c7c58a86530a7a179423189011639))) (q (q (ReplayFast.packedGroup 5 0x5400180b3177200b45c886430caa006c006800102e605dc14d87df021a03f47f088dd012a15b429b827d031a41e49298a1a802b004c0068003000e0c640058021002a1464034817302ee2adc0878fe10bd22acc1a982130c0217f477f40158026003400180070632002c2f4801515560094337865f0536139c5564015800617a40108013001a001c18c80010566005402f802717562e3c27c829b0a262e6404b853d22c21f22013c0130042000c2f482b3002a00340038319005204342f4816d00be3f8414d80c306a6009c155802b0426180477a402b971613e45d3402980420064009800d000e0c640b78173205a02f402f8513005227a45b68ba7022a2e5a014d02d000e1954009800d063a0c64005821300620dcc01484071c1200ac6da4031816a00ec5b340218032004c00185d3000e0c7418c8001031624242f489650c0200844ae864300f6246a010c00706320c7400980030bd22594000818b0042258c01d904312bd008600185e900260034003831d063246c428a804f24de131200cc0070026006414688e9003d00660098019003f0acc00a4019801a001c00980190632002c00f810b0212041c0b68aab1fbe0a6c2e684f901d5007e001800d000e004c00c85e9017a0c640058173034e144c28d801f20da296c55b8aad156603ac0198398803f152c3e4801f155a14f4075401f812a4244817916e8033001c18f801b0166042452d9091205e05bc16580bd147e41b200ac00d000e061c17882ef0061003600c8017001a00640108007063a0c64000801f03162f5409e814124a62f9c8d8801512c60254031826b08c6014c79e40319a0209147734027844a28ea00fc2b30032007c17380190566007c00682e30c6e1ca400680210566000c2f48591206600040a28095015209ac836807e803f003400185e9003201a401080070002016c08681690212009c1d881430b22161c103801f025e47d41f581e2801b000c2f58007063e006418c800d002e2ee2006c019002e001c18f8003003200b418c8b910c86006c01080010062016c084803505c2080c521800d09ae09f4026911c806b001c18c831f003604244f7810d0002016c44282c705be2dbc23383b117ce051444b85fb00da05f40284031803240b407c800706320c7c4f78019205a44240008a1b001a41cc6cd402d800e0c7c00d8889000e0c7c00d81672046174c18c8bad08c600b408c82b309ae045a00cc0350c6e049c00180070632002c00080310cbe023c00c4035800e0c740058093000a002c0038003063e0c6455c85e9004b001c18c800b063a024c01a80eb156e0c7c55c8ab3007640cc5564021824e) (ReplayFast.packedGroup 3 0x1c18e809300060c6400080090a3200448a284ed15590036003831d0016024c0078007063a002c0178092800b008c003831900162adc00080030de608342f28005088e087c55981f906960e6454f837306050016005800706320c7c55c831d0126197439489988007001c18e800b001a024c0028002801b005c001c013001a00041c38ff30b1e000a009c0070632002c0098ab304262adc00683690006174c18183988027002c0038319063e2ae42f48002801b004c0018019002a003400f800706320c7c4f780b3177200b45c886430036000405e816d205a286c5b7814f1b524354602400d8032004c0038319063e)) (q (ReplayFast.packedGroup 2 0x265dc8a1b16de290c7998bb6800b004400480b307460024003831f001e004c03580030526002c00680eb000a0c740498001071e0724813801d1391004e0018001209a07e42c0800b001204ec00680eb000a1bcc1a5859d06d205ec02c40118012010a007c0090166000402380028013002c00680eb000a) (ReplayFast.packedGroup 1 0x28017000e0c7c18c800d0016000c1508001000a1bcc0b2911d00110036002800300021e9c3dc400b8006000400292b909a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27486 : (runProg 6 (evenMask 217) (s27486,get4 s27486 0) p27486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h109 h114 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27486 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4262,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5194 u86 86),Z859,Z859⟩,⟨(R u36 Z1836 36),(R Z5770 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2830 63),(R Z7075 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z269,Z4462,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5305 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z6716 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7303 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R Z4715 u117 117),Z472,Z472⟩,⟨Z1386,(R Z5415 u120 120),Z1386,Z1386⟩,⟨(R u36 Z2259 36),Z6809,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3658,Z7605,Z3658,Z3658⟩⟩,⟨⟨Z621,(R Z4864 u117 117),Z621,Z621⟩,⟨Z1584,(R Z5603 u102 102),Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3877,Z7817,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4300 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5217 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,(R Z5799 u120 120),Z1925,Z1925⟩,⟨(R u57 Z2935 57),Z7165,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4556,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5333,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6741,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3388,(R Z7425 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z490,(R Z4775 u86 86),Z490,Z490⟩,⟨(R u28 Z1404 28),Z5441,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2292 u100 100),Z6830,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3721,Z7627,Z3721,Z3721⟩⟩,⟨⟨(R Z677 u46 46),Z4896,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5628 u109 109) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6927,Z2632,Z2632⟩,⟨Z3998,Z7843,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z5244 u86 86) u120 120),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1995 7),(R (R Z5835 u109 109) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7216,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4614,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5366 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6761,Z2220,Z2220⟩,⟨Z3483,Z7496,Z3483,Z3483⟩⟩,⟨⟨Z543,Z4799,Z543,Z543⟩,⟨(R Z1469 u61 61),Z5476,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2418 63),Z6857,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3787,Z7703,Z3787,Z3787⟩⟩,⟨⟨(R u7 Z722 7),Z4942,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5713 u102 102) u117 117),Z1706,Z1706⟩,⟨Z2657,Z6984,Z2657,Z2657⟩,Z4044⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4427 u102 102),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5275 u86 86),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z2044,Z6065,Z2044,Z2044⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4660 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5387 u120 120),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2241,(R Z6789 u80 80),Z2241,Z2241⟩,⟨Z3589,Z7562,Z3589,Z3589⟩⟩,⟨⟨Z564,(R Z4830 u109 109),Z564,Z564⟩,⟨(R u62 Z1516 62),(R Z5504 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6876,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3837,Z7732,Z3837,Z3837⟩⟩,⟨⟨Z783,(R Z4976 u120 120),Z783,Z783⟩,⟨(R u36 Z1820 36),(R (R Z5743 u102 102) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z7050,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R (R Z4212 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4272 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z910 114),(R (R Z5200 u86 86) u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1843 36),(R Z5780 u120 120),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7098,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4524 u102 102) u109 109),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1145 7),Z5313,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u109 109),Z6723,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨Z478,Z4738,Z478,Z478⟩,⟨(R Z1390 u92 92),(R Z5423 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2269,Z6813,Z2269,Z2269⟩,⟨Z3672,Z7613,Z3672,Z3672⟩⟩,⟨⟨Z631,Z4869,Z631,Z631⟩,⟨(R Z1602 u127 127),Z5610,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u118 (R u114 Z2592 114) 118),Z6898,(R u118 (R u114 Z2592 114) 118),(R u118 (R u114 Z2592 114) 118)⟩,⟨Z3881,Z7823,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R Z5222 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5811 u117 117) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7181,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4571,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),(R Z5341 u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2189,Z6745,Z2189,Z2189⟩,⟨Z3422,(R Z7463 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z503,(R Z4782 u86 86),Z503,Z503⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5460 u102 102) u117 117),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2310,Z6834,Z2310,Z2310⟩,⟨Z3737,Z7632,Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4921 u86 86),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1659,(R Z5634 u117 117),Z1659,Z1659⟩,⟨Z2642,(R Z6937 u80 80),Z2642,Z2642⟩,⟨(R Z4020 u109 109),Z7847,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4359 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),(R (R (R Z5260 u86 86) u102 102) u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2012 71),(R (R Z5847 u117 117) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7224,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4631 u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1270 121),(R Z5371 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6767,Z2224,Z2224⟩,⟨Z3505,Z7500,Z3505,Z3505⟩⟩,⟨⟨Z547,Z4804,Z547,Z547⟩,⟨Z1487,(R Z5483 u109 109),Z1487,Z1487⟩,⟨(R (R Z2448 u109 109) u127 127),Z6861,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3805,Z7713,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),Z4950,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1746 114),(R Z5718 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4435,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5283 u86 86),Z1079,Z1079⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6281,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z3071,Z7278,Z3071,Z3071⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨Z1341,(R (R Z5393 u109 109) u117 117),Z1341,Z1341⟩,⟨Z2245,Z6794,Z2245,Z2245⟩,⟨Z3596,Z7580,Z3596,Z3596⟩⟩,⟨⟨Z576,(R Z4835 u120 120),Z576,Z576⟩,⟨Z1553,(R Z5513 u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6880,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3858,Z7778,Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1824 36),(R (R Z5748 u102 102) u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u114 Z2694 114),Z7059,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R Z4226 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4282 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R (R Z5205 u86 86) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,(R Z5786 u120 120),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),Z7141,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4538 u102 102) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5318,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z6729,Z2160,Z2160⟩,⟨Z3335,Z7347,Z3335,Z3335⟩⟩,⟨⟨Z482,(R Z4743 u109 109),Z482,Z482⟩,⟨(R u28 Z1395 28),(R Z5432 u102 102),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2275,Z6817,Z2275,Z2275⟩,⟨Z3707,Z7617,Z3707,Z3707⟩⟩,⟨⟨(R Z651 u109 109),(R Z4876 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u114 Z2602 114),Z6911,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3885,Z7827,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),(R Z5233 u86 86),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1977,(R (R Z5819 u109 109) u117 117),Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7195 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5345,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,⟨Z3443,(R Z7483 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z519,Z4789,Z519,Z519⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5465 u109 109),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6848,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3756,Z7658,Z3756,Z3756⟩⟩,⟨⟨Z705,(R Z4927 u86 86),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z5644 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6942 u80 80),Z2646,Z2646⟩,Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R (R (R Z5265 u86 86) u102 102) u120 120),Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z5866 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7246,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4638 u109 109) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5377,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6775,Z2233,Z2233⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩,⟨⟨Z553,(R Z4809 u117 117),Z553,Z553⟩,⟨(R (R Z1498 u94 94) u125 125),Z5489,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),Z6865,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3826,Z7723,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1773 36),(R (R Z5727 u102 102) u109 109),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2665,Z7031,Z2665,Z2665⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4443,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1097,(R (R (R Z5289 u86 86) u109 109) u120 120),Z1097,Z1097⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6529,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z7293 u80 80),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z456,(R Z4696 u117 117),Z456,Z456⟩,⟨(R u28 Z1349 28),(R Z5399 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,Z6800,Z2249,Z2249⟩,⟨Z3611,Z7585,Z3611,Z3611⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4851 u102 102) u109 109),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1564,Z5549,Z1564,Z1564⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3862,Z7798,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z843 65),(R Z5005 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1828 36),Z5756,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7064,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4242 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5211 u86 86) u102 102),Z961,Z961⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5793 u109 109) u120 120),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7156,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4542 u102 102) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5323 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z6734,Z2166,Z2166⟩,⟨Z3382,(R Z7398 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z486,(R Z4768 u86 86),Z486,Z486⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5436,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2284,Z6822,Z2284,Z2284⟩,⟨Z3713,Z7623,Z3713,Z3713⟩⟩,⟨⟨Z657,(R Z4885 u117 117),Z657,Z657⟩,⟨Z1614,(R Z5622 u120 120),Z1614,Z1614⟩,⟨Z2619,Z6920,Z2619,Z2619⟩,⟨Z3986,Z7832,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4339 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5239 u86 86) u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1987 7),(R (R Z5829 u109 109) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7200 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4602,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5350,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2214,Z6757,Z2214,Z2214⟩,⟨Z3469,Z7490,Z3469,Z3469⟩⟩,⟨⟨Z529,Z4794,Z529,Z529⟩,⟨Z1447,(R Z5470 u120 120),Z1447,Z1447⟩,⟨Z2402,Z6852,Z2402,Z2402⟩,⟨Z3762,Z7683,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z714 7),Z4937,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5650 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6967,Z2651,Z2651⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z4408 u117 117),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1044,(R Z5270 u86 86),Z1044,Z1044⟩,⟨Z2030,Z5985,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7263,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4654,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1300 28),(R Z5382 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2237,(R Z6784 u80 80),Z2237,Z2237⟩,⟨Z3570,Z7548,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z558 28),Z4817,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),(R Z5499 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6869,Z2463,Z2463⟩,⟨Z3830,Z7727,Z3830,Z3830⟩⟩,⟨⟨Z777,(R Z4963 u120 120),Z777,Z777⟩,⟨(R Z1814 u100 100),(R Z5733 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2673 20),Z7046,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4203 u86 86)⟩⟩,⟨⟨⟨Z263,(R Z4456 u117 117),Z263,Z263⟩,⟨(R Z1102 u54 54),(R (R Z5295 u86 86) u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2093 57),Z6685,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7299 u80 80),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z466,Z4702,Z466,Z466⟩,⟨Z1379,(R Z5409 u120 120),Z1379,Z1379⟩,⟨(R u36 Z2253 36),Z6804,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3645,Z7601,Z3645,Z3645⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4856 u102 102) u120 120),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1574,(R Z5582 u117 117),Z1574,Z1574⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6889,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z851 65),Z5049,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1832 36),(R Z5763 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2745 u61 61),(R Z7068 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5195 u86 86),Z864,Z864⟩,⟨(R u36 Z1837 36),(R Z5771 u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2836 63),(R Z7077 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z271,Z4463,Z271,Z271⟩,⟨(R u7 Z1139 7),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7306 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4716 u117 117),Z473,Z473⟩,⟨Z1387,Z5418,Z1387,Z1387⟩,⟨(R u36 Z2260 36),Z6810,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3663,Z7607,Z3663,Z3663⟩⟩,⟨⟨Z623,(R Z4865 u120 120),Z623,Z623⟩,⟨Z1585,(R Z5606 u102 102),Z1585,Z1585⟩,⟨(R u118 (R u114 Z2587 114) 118),Z6895,(R u118 (R u114 Z2587 114) 118),(R u118 (R u114 Z2587 114) 118)⟩,⟨Z3878,Z7818,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4303 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5218 u86 86) u117 117),Z969,Z969⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R u57 Z2936 57),Z7167,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4558 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5336 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),Z6742,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,(R Z7440 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z491,(R (R Z4776 u86 86) u109 109),Z491,Z491⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z5454 u102 102),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R Z2293 u100 100),Z6831,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3722,Z7628,Z3722,Z3722⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4898 u117 117) u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5629 u109 109) u120 120),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2634,Z6928,Z2634,Z2634⟩,⟨Z3999,Z7844,Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z986 20),(R Z5245 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1996 7),(R Z5843 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7219,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4616,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5368 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,Z6762,Z2221,Z2221⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩,⟨⟨Z544,Z4800,Z544,Z544⟩,⟨(R Z1470 u61 61),(R Z5478 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2423,Z6858,Z2423,Z2423⟩,⟨Z3789,Z7705,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z723 7),Z4947,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5714 u102 102) u120 120),Z1712,Z1712⟩,⟨Z2658,Z6985,Z2658,Z2658⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4428 u102 102),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5277 u86 86) u109 109),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u36 Z2047 36),Z6081,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3058 121),Z7273,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4662 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5388,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,(R Z6790 u80 80),Z2242,Z2242⟩,⟨Z3591,Z7564,Z3591,Z3591⟩⟩,⟨⟨(R u28 Z565 28),Z4831,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1518 62),(R Z5506 u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6877,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3839,Z7769,Z3839,Z3839⟩⟩,⟨⟨Z784,Z4977,Z784,Z784⟩,⟨(R u36 Z1821 36),(R (R Z5744 u102 102) u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u20 Z2684 20),Z7051,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R (R Z4222 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5201 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7105,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4526 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u7 Z1146 7),Z5314,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨Z3323,Z7338,Z3323,Z3323⟩⟩,⟨⟨Z479,(R Z4740 u102 102),Z479,Z479⟩,⟨(R Z1391 u92 92),Z5424,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2271,Z6814,Z2271,Z2271⟩,⟨Z3674,Z7614,Z3674,Z3674⟩⟩,⟨⟨Z646,Z4871,Z646,Z646⟩,⟨(R Z1603 u127 127),Z5612,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u114 Z2596 114),Z6899,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3882,Z7824,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4315,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z974 20),(R Z5228 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5812 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7184,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1195 20),Z5342,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2190,Z6746,Z2190,Z2190⟩,⟨Z3425,(R Z7469 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z514,Z4784,Z514,Z514⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5461 u102 102) u120 120),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2313,Z6835,Z2313,Z2313⟩,⟨Z3738,Z7654,Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4922 u86 86),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5635 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2643,(R Z6938 u80 80),Z2643,Z2643⟩,⟨Z4021,Z7848,Z4021,Z4021⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4362,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z5261 u86 86) u102 102),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u71 Z2013 71),(R Z5848 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z7225,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R Z4634 u109 109) u117 117),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5373,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6770,Z2225,Z2225⟩,⟨Z3519,Z7514,Z3519,Z3519⟩⟩,⟨⟨(R u28 Z549 28),(R Z4805 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5484 u109 109) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2449 u109 109),Z6862,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3806,Z7714,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z746 71),Z4952,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1758 114),(R (R Z5721 u102 102) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2662,Z7007,Z2662,Z2662⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,(R (R Z5285 u86 86) u109 109),Z1084,Z1084⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6341 u80 80),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u28 Z3081 28),Z7283,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z450,Z4667,Z450,Z450⟩,⟨(R u28 Z1342 28),(R (R Z5394 u109 109) u120 120),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2246,Z6795,Z2246,Z2246⟩,⟨Z3606,Z7581,Z3606,Z3606⟩⟩,⟨⟨Z581,Z4836,Z581,Z581⟩,⟨Z1554,Z5514,Z1554,Z1554⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6881,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3859,Z7780,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z828 1),(R Z4987 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1825 36),(R (R Z5750 u102 102) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7060,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R Z4227 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4284 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z5206 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1885,(R Z5789 u109 109),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),Z7152,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4539 u102 102) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5319 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),Z6731,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z7349,Z3337,Z3337⟩⟩,⟨⟨Z483,Z4746,Z483,Z483⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5433,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2278,Z6818,Z2278,Z2278⟩,⟨Z3708,Z7619,Z3708,Z3708⟩⟩,⟨⟨Z652,(R (R Z4879 u109 109) u117 117),Z652,Z652⟩,⟨(R u28 Z1607 28),(R Z5617 u109 109),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u118 (R u114 Z2605 114) 118),Z6912,(R u118 (R u114 Z2605 114) 118),(R u118 (R u114 Z2605 114) 118)⟩,⟨Z3955,Z7828,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R Z5236 u86 86) u102 102),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u7 Z1981 7),(R (R Z5820 u109 109) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7197 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4590 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5347,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2208,Z6753,Z2208,Z2208⟩,⟨Z3446,(R Z7484 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z522,Z4790,Z522,Z522⟩,⟨(R u28 Z1413 28),Z5466,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6849,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3758,Z7659,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4933 u86 86) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5645,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z6957,Z2647,Z2647⟩,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z5266 u86 86) u102 102),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R (R Z5869 u117 117) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7258,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4640 u109 109) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z5378 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,Z6777,Z2234,Z2234⟩,⟨Z3531,Z7520,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z554 28),(R Z4810 u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1499 u125 125),(R Z5490 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6866,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3827,Z7724,Z3827,Z3827⟩⟩,⟨⟨Z770,(R Z4958 u109 109),Z770,Z770⟩,⟨Z1791,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1791,Z1791⟩,⟨Z2666,Z7032,Z2666,Z2666⟩,(R Z4195 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u54 54),(R (R Z5290 u86 86) u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2083,Z6577,Z2083,Z2083⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7294 u80 80),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z459,(R Z4698 u120 120),Z459,Z459⟩,⟨Z1358,(R Z5400 u120 120),Z1358,Z1358⟩,⟨(R u36 Z2250 36),Z6801,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3613,Z7586,Z3613,Z3613⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4852 u102 102),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u63 Z1566 63),Z5557,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),(R Z6886 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3863,Z7799,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z845 65),(R Z5010 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),(R Z5757 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7065,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4243 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4295,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5212 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5794 u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7159,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4543 u102 102) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5324 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6736,Z2171,Z2171⟩,⟨Z3384,(R Z7414 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z487,(R Z4771 u86 86),Z487,Z487⟩,⟨(R u28 Z1401 28),Z5438,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2287,Z6824,Z2287,Z2287⟩,⟨Z3716,Z7624,Z3716,Z3716⟩⟩,⟨⟨Z663,(R Z4886 u120 120),Z663,Z663⟩,⟨(R u28 Z1618 28),Z5623,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2620,Z6923,Z2620,Z2620⟩,⟨Z3988,Z7833,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4342,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R Z5240 u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1990 7),(R Z5830 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7201 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4603,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5363 u102 102),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2216,Z6758,Z2216,Z2216⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩,⟨⟨Z535,(R Z4795 u117 117),Z535,Z535⟩,⟨Z1449,Z5471,Z1449,Z1449⟩,⟨(R u63 Z2404 63),Z6854,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3763,Z7699,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),Z4938,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5709 u102 102) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6969,Z2652,Z2652⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4411 u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1049,(R Z5272 u86 86),Z1049,Z1049⟩,⟨(R u36 Z2035 36),Z6021,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3034 57),Z7264,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4655,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1302 28),Z5383,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2238,(R Z6785 u80 80),Z2238,Z2238⟩,⟨Z3575,Z7557,Z3575,Z3575⟩⟩,⟨⟨Z559,Z4824,Z559,Z559⟩,⟨(R u62 Z1510 62),(R Z5500 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2472,Z6872,Z2472,Z2472⟩,⟨Z3831,Z7728,Z3831,Z3831⟩⟩,⟨⟨Z779,Z4964,Z779,Z779⟩,⟨(R Z1815 u100 100),(R (R Z5734 u102 102) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2674 36),Z7047,(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4204 u86 86)⟩⟩,⟨⟨⟨Z265,(R Z4457 u120 120),Z265,Z265⟩,⟨Z1129,(R Z5296 u86 86),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3228 63),(R Z7300 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z467,Z4703,Z467,Z467⟩,⟨Z1381,Z5410,Z1381,Z1381⟩,⟨Z2254,Z6805,Z2254,Z2254⟩,⟨Z3647,Z7602,Z3647,Z3647⟩⟩,⟨⟨Z599,(R Z4857 u102 102),Z599,Z599⟩,⟨Z1580,(R Z5599 u102 102),Z1580,Z1580⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6890,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3874,Z7809,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1833 36),(R (R Z5764 u109 109) u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2825,(R Z7069 u80 80),Z2825,Z2825⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4264,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z875 20),(R (R Z5197 u86 86) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u36 Z1838 36),Z5772,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2840 63),(R Z7078 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4464,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1141 7),(R (R Z5308 u86 86) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7328,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R Z4724 u120 120),Z476,Z476⟩,⟨(R Z1388 u92 92),Z5421,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2261,Z6811,Z2261,Z2261⟩,⟨Z3670,Z7608,Z3670,Z3670⟩⟩,⟨⟨Z625,Z4866,Z625,Z625⟩,⟨Z1600,Z5608,Z1600,Z1600⟩,⟨(R u114 Z2589 114),Z6896,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3879,Z7820,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4304 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R (R Z5219 u86 86) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1931,(R Z5807 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7168,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4562,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5337 u120 120),Z1182,Z1182⟩,⟨(R (R Z2187 u110 110) u122 122),Z6743,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3413,(R Z7457 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z492,(R Z4779 u86 86),Z492,Z492⟩,⟨(R u28 Z1406 28),(R Z5457 u102 102),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2294 u100 100),Z6832,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3733,Z7629,Z3733,Z3733⟩⟩,⟨⟨Z683,(R Z4899 u117 117),Z683,Z683⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5630 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2635,(R Z6932 u80 80),Z2635,Z2635⟩,⟨Z4000,Z7845,Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z87,(R Z4357 u120 120),Z87,Z87⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z5258 u86 86) u102 102),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u71 Z2007 71),(R Z5844 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7220,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4622 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R (R Z5369 u102 102) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6763,Z2222,Z2222⟩,⟨Z3501,Z7498,Z3501,Z3501⟩⟩,⟨⟨Z545,(R Z4802 u102 102),Z545,Z545⟩,⟨(R Z1471 u61 61),Z5479,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2432,Z6859,Z2432,Z2432⟩,⟨Z3801,Z7707,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z725 7),(R Z4948 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R Z5715 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,Z6986,Z2659,Z2659⟩,Z4063⟩⟩,⟨⟨⟨Z194,Z4431,Z194,Z194⟩,⟨Z1077,(R Z5278 u86 86),Z1077,Z1077⟩,⟨(R u36 Z2048 36),Z6089,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3059 121),Z7274,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4663 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5390 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2243,(R Z6791 u80 80),Z2243,Z2243⟩,⟨Z3594,Z7576,Z3594,Z3594⟩⟩,⟨⟨(R u28 Z566 28),Z4833,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1519 62),Z5511,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2485,Z6878,Z2485,Z2485⟩,⟨Z3840,Z7772,Z3840,Z3840⟩⟩,⟨⟨Z811,(R Z4980 u102 102),Z811,Z811⟩,⟨(R u36 Z1822 36),(R Z5745 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z7054,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩,(R (R Z4223 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5203 u86 86),Z917,Z917⟩,⟨Z1873,(R (R Z5783 u117 117) u120 120),Z1873,Z1873⟩,⟨(R (R Z2874 u117 117) u120 120),Z7111,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4528 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5316 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),Z6725,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩,⟨⟨Z480,Z4741,Z480,Z480⟩,⟨(R Z1392 u92 92),Z5426,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2272,Z6815,Z2272,Z2272⟩,⟨Z3675,Z7615,Z3675,Z3675⟩⟩,⟨⟨(R Z647 u109 109),(R Z4872 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1604 u127 127),(R Z5613 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u118 (R u114 Z2598 114) 118),Z6900,(R u118 (R u114 Z2598 114) 118),(R u118 (R u114 Z2598 114) 118)⟩,⟨Z3883,Z7825,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4317,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z5231 u86 86) u117 117),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5814 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7187,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4578 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5343,Z1197,Z1197⟩,⟨Z2198,Z6748,Z2198,Z2198⟩,⟨Z3427,(R Z7472 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z515,Z4786,Z515,Z515⟩,⟨(R u28 Z1410 28),(R Z5462 u102 102),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6837,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3739,Z7655,Z3739,Z3739⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4923 u86 86),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5636,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R Z6939 u80 80),Z2644,Z2644⟩,⟨Z4022,Z7849,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4364,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5263 u86 86) u102 102),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5850 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z7226,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4635 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5374 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6772,Z2226,Z2226⟩,⟨Z3522,Z7515,Z3522,Z3522⟩⟩,⟨⟨Z551,Z4806,Z551,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5485 u109 109) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6863,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3808,Z7716,Z3808,Z3808⟩⟩,⟨⟨(R u71 Z748 71),Z4953,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5722 u102 102) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2663,Z7009,Z2663,Z2663⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5287 u86 86) u109 109),Z1088,Z1088⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6357,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R Z3092 u64 64),Z7287,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z452,Z4668,Z452,Z452⟩,⟨(R u28 Z1346 28),(R Z5395 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2247 36),Z6798,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3609,Z7583,Z3609,Z3609⟩⟩,⟨⟨Z587,(R Z4849 u102 102),Z587,Z587⟩,⟨(R u63 Z1557 63),Z5516,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6883,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3860,Z7789,Z3860,Z3860⟩⟩,⟨⟨Z833,(R Z4988 u120 120),Z833,Z833⟩,⟨(R u36 Z1826 36),(R Z5753 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2731,Z7061,Z2731,Z2731⟩,(R Z4228 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4286,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5208 u86 86),Z943,Z943⟩,⟨Z1893,(R Z5791 u109 109),Z1893,Z1893⟩,⟨Z2884,Z7154,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4540 u102 102) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5320,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),Z6732,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,Z7378,Z3341,Z3341⟩⟩,⟨⟨Z484,(R Z4748 u120 120),Z484,Z484⟩,⟨(R u28 Z1397 28),Z5434,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,Z6820,Z2280,Z2280⟩,⟨Z3710,Z7621,Z3710,Z3710⟩⟩,⟨⟨Z653,(R (R Z4880 u109 109) u120 120),Z653,Z653⟩,⟨(R u28 Z1611 28),Z5618,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6918,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3966,Z7830,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5237 u86 86),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1984 7),(R Z5821 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7198 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4594,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5348 u117 117),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2210,Z6755,Z2210,Z2210⟩,⟨Z3456,(R Z7488 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z523,(R Z4791 u109 109),Z523,Z523⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5468,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R Z2321 u61 61),Z6850,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3759,Z7679,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4934 u86 86) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5647 u117 117) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z6962,Z2648,Z2648⟩,Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4403,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R Z5268 u86 86),Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z5957,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7261,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4642 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5379 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6779 u80 80),Z2235,Z2235⟩,⟨Z3533,Z7535,Z3533,Z3533⟩⟩,⟨⟨(R u28 Z556 28),Z4811,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1504 62),(R Z5491 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2454,Z6867,Z2454,Z2454⟩,⟨Z3828,Z7725,Z3828,Z3828⟩⟩,⟨⟨Z771,Z4959,Z771,Z771⟩,⟨Z1805,(R (R (R Z5729 u102 102) u109 109) u120 120),Z1805,Z1805⟩,⟨Z2671,Z7037,Z2671,Z2671⟩,(R Z4199 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4451,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u54 54),(R Z5293 u86 86),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2086 57),Z6673,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7295 u80 80),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z461,(R Z4699 u120 120),Z461,Z461⟩,⟨Z1367,Z5401,Z1367,Z1367⟩,⟨(R u36 Z2251 36),Z6802,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3620,Z7587,Z3620,Z3620⟩⟩,⟨⟨(R Z596 u92 92),(R Z4854 u102 102),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1568 63),(R Z5564 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2524 57),Z6887,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3866,Z7801,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z847 65),(R Z5018 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1830 36),Z5759,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7066,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4244 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4298 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5214 u86 86) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5797,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7160,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4544 u102 102) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5325,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6737,Z2177,Z2177⟩,⟨Z3385,(R Z7419 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z488,(R (R Z4773 u86 86) u102 102),Z488,Z488⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5439 u117 117),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R Z2289 u100 100),Z6825,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3718,Z7625,Z3718,Z3718⟩⟩,⟨⟨Z666,Z4887,Z666,Z666⟩,⟨(R u28 Z1623 28),(R Z5625 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2623,Z6924,Z2623,Z2623⟩,⟨Z3990,Z7834,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z983 20),(R Z5242 u86 86),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7202,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4607 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5364 u102 102),Z1235,Z1235⟩,⟨Z2217,Z6759,Z2217,Z2217⟩,⟨Z3471,Z7494,Z3471,Z3471⟩⟩,⟨⟨Z540,(R Z4796 u120 120),Z540,Z540⟩,⟨Z1458,(R Z5473 u109 109),Z1458,Z1458⟩,⟨(R u63 Z2407 63),Z6855,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3784,Z7700,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z719 7),Z4939,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5710 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6976,Z2655,Z2655⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4414,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1070 u86 86),(R (R Z5273 u86 86) u117 117),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2041 36),Z6045,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3046 121),Z7265,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4658 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z5385,Z1313,Z1313⟩,⟨Z2239,(R Z6786 u80 80),Z2239,Z2239⟩,⟨Z3581,Z7558,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z560 28),Z4828,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1513 62),Z5501,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6874,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3833,Z7729,Z3833,Z3833⟩⟩,⟨⟨Z780,Z4966,Z780,Z780⟩,⟨(R Z1816 u100 100),(R (R Z5735 u102 102) u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2675 20),Z7048,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z4210 u86 86) u102 102)⟩⟩,⟨⟨⟨Z267,(R Z4458 u120 120),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5303 u86 86) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z6713,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 Z3231 63),(R Z7301 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z469,Z4704,Z469,Z469⟩,⟨Z1384,(R (R Z5412 u117 117) u120 120),Z1384,Z1384⟩,⟨(R u36 Z2256 36),Z6806,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3653,Z7603,Z3653,Z3653⟩⟩,⟨⟨Z609,Z4859,Z609,Z609⟩,⟨Z1581,(R (R Z5600 u102 102) u109 109),Z1581,Z1581⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6892,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3875,Z7810,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z854 65),(R Z5054 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1834 36),(R (R Z5765 u109 109) u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2826,(R Z7073 u80 80),Z2826,Z2826⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4271 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z899 114),(R Z5198 u86 86),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1839 36),(R Z5779 u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u63 Z2843 63),(R Z7081 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4522 u102 102) u109 109),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z5310 u86 86) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6722,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,Z7330,Z3319,Z3319⟩⟩,⟨⟨Z477,Z4736,Z477,Z477⟩,⟨(R Z1389 u92 92),Z5422,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2262 36),Z6812,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3671,Z7612,Z3671,Z3671⟩⟩,⟨⟨Z628,(R Z4868 u109 109),Z628,Z628⟩,⟨(R Z1601 u127 127),(R Z5609 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u114 Z2590 114),Z6897,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3880,Z7822,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5220 u86 86),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z7170,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1189 20),Z5338,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6744,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3415,(R Z7461 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z493,(R (R Z4781 u86 86) u120 120),Z493,Z493⟩,⟨(R u28 Z1407 28),(R Z5459 u102 102),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2306,Z6833,Z2306,Z2306⟩,⟨Z3735,Z7630,Z3735,Z3735⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4901 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5633,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2637,(R Z6933 u80 80),Z2637,Z2637⟩,⟨Z4014,Z7846,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4358 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R (R Z5259 u86 86) u102 102),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7223,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4624 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R (R Z5370 u102 102) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z6764 u80 80),Z2223,Z2223⟩,⟨Z3503,Z7499,Z3503,Z3503⟩⟩,⟨⟨Z546,Z4803,Z546,Z546⟩,⟨Z1485,(R Z5481 u109 109),Z1485,Z1485⟩,⟨Z2434,Z6860,Z2434,Z2434⟩,⟨Z3803,Z7708,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),(R Z4949 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1727 36),(R (R Z5717 u102 102) u109 109),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2660,Z6987,Z2660,Z2660⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4434,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1078,(R (R Z5282 u86 86) u120 120),Z1078,Z1078⟩,⟨(R u36 Z2049 36),Z6093,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3060 121),Z7275,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,Z4665,Z436,Z436⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5392 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2244 36),Z6793,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3595,Z7579,Z3595,Z3595⟩⟩,⟨⟨Z574,(R Z4834 u117 117),Z574,Z574⟩,⟨(R u62 Z1520 62),Z5512,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6879,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3854,Z7777,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),Z4981,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1823 36),(R (R (R Z5747 u102 102) u117 117) u120 120),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z7055,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩,(R (R Z4224 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z921 20),(R (R Z5204 u86 86) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1876,(R Z5784 u117 117),Z1876,Z1876⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7115,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4535 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5317,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),Z6726,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3333,Z7342,Z3333,Z3333⟩⟩,⟨⟨Z481,Z4742,Z481,Z481⟩,⟨Z1393,Z5429,Z1393,Z1393⟩,⟨Z2274,Z6816,Z2274,Z2274⟩,⟨Z3677,Z7616,Z3677,Z3677⟩⟩,⟨⟨(R Z649 u109 109),Z4874,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1605 u127 127),(R Z5614 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u118 (R u114 Z2599 114) 118),Z6909,(R u118 (R u114 Z2599 114) 118),(R u118 (R u114 Z2599 114) 118)⟩,⟨Z3884,Z7826,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R (R Z5232 u86 86) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5818 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7193 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R u20 Z1200 20),(R Z5344 u109 109),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2204,(R Z6749 u80 80),Z2204,Z2204⟩,⟨Z3428,(R Z7479 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z518,(R Z4788 u102 102),Z518,Z518⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5464,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6838,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3755,Z7657,Z3755,Z3755⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4924 u86 86),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5643 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6941 u80 80),Z2645,Z2645⟩,⟨Z4023,Z7851,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4371,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,(R (R (R Z5264 u86 86) u102 102) u117 117),Z1024,Z1024⟩,⟨(R u71 Z2018 71),(R Z5864 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7244,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4636 u109 109) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5375,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z6773,Z2230,Z2230⟩,⟨Z3527,Z7517,Z3527,Z3527⟩⟩,⟨⟨(R u28 Z552 28),Z4808,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5486 u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6864,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3823,Z7719,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5725 u102 102) u109 109),Z1765,Z1765⟩,⟨Z2664,Z7028,Z2664,Z2664⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4441,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1090,(R (R (R Z5288 u86 86) u109 109) u117 117),Z1090,Z1090⟩,⟨(R (R Z2081 u100 100) u120 120),Z6513,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3105,Z7288,Z3105,Z3105⟩⟩,⟨⟨Z453,(R Z4695 u117 117),Z453,Z453⟩,⟨(R u28 Z1347 28),Z5398,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2248,Z6799,Z2248,Z2248⟩,⟨Z3610,Z7584,Z3610,Z3610⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4850 u102 102),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u63 Z1560 63),Z5519,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6884,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3861,Z7791,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1827 36),Z5754,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2735,Z7063,Z2735,Z2735⟩,(R Z4235 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4288,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z5209 u86 86),Z958,Z958⟩,⟨Z1897,(R (R Z5792 u109 109) u117 117),Z1897,Z1897⟩,⟨(R (R Z2899 u54 54) u64 64),Z7155,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4541 u102 102) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5322,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z6733 u80 80),Z2164,Z2164⟩,⟨Z3373,Z7392,Z3373,Z3373⟩⟩,⟨⟨Z485,Z4749,Z485,Z485⟩,⟨(R u28 Z1398 28),(R Z5435 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z6821,Z2281,Z2281⟩,⟨Z3712,Z7622,Z3712,Z3712⟩⟩,⟨⟨Z654,(R Z4881 u109 109),Z654,Z654⟩,⟨(R u28 Z1612 28),Z5620,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,⟨(R Z3983 u86 86),Z7831,(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z980 20),(R Z5238 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1986 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7199 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4596,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5349 u120 120),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2212,Z6756,Z2212,Z2212⟩,⟨Z3458,Z7489,Z3458,Z3458⟩⟩,⟨⟨Z525,Z4792,Z525,Z525⟩,⟨(R u28 Z1417 28),(R Z5469 u117 117),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2401,Z6851,Z2401,Z2401⟩,⟨Z3760,Z7682,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z713 7),(R Z4935 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5648 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6965,Z2649,Z2649⟩,(R Z4033 u117 117)⟩⟩,⟨⟨⟨Z141,Z4404,Z141,Z141⟩,⟨Z1041,(R (R Z5269 u86 86) u109 109),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z5977,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7262,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5380,Z1288,Z1288⟩,⟨Z2236,(R Z6780 u80 80),Z2236,Z2236⟩,⟨Z3534,Z7537,Z3534,Z3534⟩⟩,⟨⟨Z557,Z4813,Z557,Z557⟩,⟨(R u62 Z1507 62),Z5492,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2459,Z6868,Z2459,Z2459⟩,⟨Z3829,Z7726,Z3829,Z3829⟩⟩,⟨⟨Z774,Z4961,Z774,Z774⟩,⟨(R Z1813 u100 100),(R (R Z5730 u102 102) u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2672 36),(R Z7038 u80 80),(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4202 u86 86)⟩⟩,⟨⟨⟨Z247,Z4452,Z247,Z247⟩,⟨(R Z1101 u54 54),(R (R Z5294 u86 86) u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2089 57),Z6677,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7298 u80 80),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z462,(R Z4700 u120 120),Z462,Z462⟩,⟨Z1378,(R Z5408 u117 117),Z1378,Z1378⟩,⟨Z2252,Z6803,Z2252,Z2252⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4855 u102 102) u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u63 Z1569 63),Z5570,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2525 57),Z6888,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3868,Z7807,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1831 36),(R Z5761 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7067,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4299 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5215 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5798 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2933 57),Z7161,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4554,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5327,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6740,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3386,(R Z7421 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z489,(R Z4774 u86 86),Z489,Z489⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5440 u120 120),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R Z2290 u100 100),Z6827,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3719,Z7626,Z3719,Z3719⟩⟩,⟨⟨(R Z676 u46 46),(R Z4894 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5627 u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2625,Z6925,Z2625,Z2625⟩,⟨Z3991,Z7838,Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5243 u86 86) u117 117),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1993 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7206,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4610 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5365 u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z6760,Z2219,Z2219⟩,⟨Z3472,Z7495,Z3472,Z3472⟩⟩,⟨⟨Z541,Z4797,Z541,Z541⟩,⟨Z1461,Z5474,Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z6856,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3786,Z7701,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z720 7),(R Z4941 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5712 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6979,Z2656,Z2656⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4416,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5274 u86 86) u120 120),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u36 Z2042 36),Z6057,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3047 121),Z7266,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4659 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z5386 u117 117),Z1322,Z1322⟩,⟨Z2240,(R Z6788 u80 80),Z2240,Z2240⟩,⟨Z3583,Z7561,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z563 28),Z4829,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1515 62),(R (R Z5503 u117 117) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6875,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3835,Z7730,Z3835,Z3835⟩⟩,⟨⟨Z782,(R Z4975 u117 117),Z782,Z782⟩,⟨(R u36 Z1819 36),(R Z5736 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 (R u20 Z2676 20) 36),Z7049,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩,(R (R Z4211 u86 86) u102 102)⟩⟩,⟨⟨⟨Z268,(R Z4459 u120 120),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5304 u86 86) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7302 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z470,(R Z4713 u117 117),Z470,Z470⟩,⟨Z1385,(R Z5413 u117 117),Z1385,Z1385⟩,⟨(R u36 Z2257 36),Z6807,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3654,Z7604,Z3654,Z3654⟩⟩,⟨⟨Z620,Z4861,Z620,Z620⟩,⟨Z1582,(R Z5601 u102 102),Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3876,Z7813,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z856 65),(R Z5193 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1835 36),(R Z5766 u109 109),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2827 63),(R Z7074 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27486 ok27486)
