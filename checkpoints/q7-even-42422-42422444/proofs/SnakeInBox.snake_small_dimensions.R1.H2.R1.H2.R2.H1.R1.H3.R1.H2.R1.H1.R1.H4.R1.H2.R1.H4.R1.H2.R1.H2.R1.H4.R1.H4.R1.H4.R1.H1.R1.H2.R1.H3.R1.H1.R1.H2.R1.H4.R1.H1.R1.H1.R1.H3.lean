import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s16684 : Store4 := (node (node (node (node (node (lf 548869) (lf 12550824099) (lf 1108016365720846534) (lf 131953475846196)) (node (lf 5436219409) (lf 8338874188302428700867) (lf 1153054011731837104) (lf 17047568570)) (node (lf 88521223397525) (lf 13893198023) (lf 3187075) (lf 1144050659022012500)) (node (lf 11879637157) (lf 14161633435) (lf 3506553) (lf 972854492306014220))) (node (node (lf 13221601413) (lf 105015642841239) (lf 1071986469458690250) (lf 139653681676340)) (node (lf 1220629) (lf 125907840311429) (lf 2007269) (lf 15705210964)) (node (lf 12819095703) (lf 1728707) (lf 3522861) (lf 1117024664687673456)) (node (lf 129205167055019) (lf 14967038159) (lf 16644104312) (lf 8781650069469870669862))) (node (node (lf 42334217805837) (lf 855787295844221082) (lf 1957999) (lf 8855392018564662329398)) (node (lf 117110136348821) (lf 1769670) (lf 1153058410315284696) (lf 136354743648356)) (node (lf 12013838499) (lf 1540282755513507862) (lf 3490125) (lf 1103478675124649996)) (node (lf 8707709976289488486540) (lf 140752589668512) (lf 139653681479708) (lf 8707709976289488486540))) (node (node (lf 1187975) (lf 140200551833775) (lf 140203773485231) (lf 139651668459596)) (node (lf 14496743572) (lf 1495239061920104516) (lf 140204310388959) (lf 9150621000632472748108)) (node (lf 11611185285) (lf 14564384981) (lf 3424613) (lf 1103512762401538096)) (node (lf 1450033) (lf 1603338648727093284) (lf 1144037462197927980) (lf 1450033)))) (node (node (node (lf 1335429) (lf 3557072917) (lf 1108016365720617126) (lf 1144026467618357300)) (node (lf 96767761850508) (lf 55531042021381) (lf 2023669) (lf 117661435084876)) (node (lf 720662262378037388) (lf 16040714439) (lf 3178761) (lf 1144040763551432790)) (node (lf 1360036) (lf 14094516378) (lf 3383707) (lf 7453340372176197894166))) (node (node (lf 73735) (lf 1107989974220161190) (lf 1071985919098699946) (lf 116560447045686)) (node (lf 12147925139) (lf 13893165251) (lf 16712130791) (lf 123159664394326)) (node (lf 10805829789) (lf 186922882998292) (lf 3506485) (lf 16442900502)) (node (lf 1053944579064430763) (lf 17114587295) (lf 128655343976476) (lf 999907975907491910))) (node (node (lf 112710479126669) (lf 12685107373) (lf 140203907735787) (lf 13691732044)) (node (lf 12282224791) (lf 13893214411) (lf 140754200461528) (lf 136354877866086)) (node (lf 15235080355) (lf 9076798002144061571270) (lf 3473749) (lf 134700912672800)) (node (lf 7449485359) (lf 15369789635) (lf 100067101294636) (lf 7449485359))) (node (node (lf 1302663) (lf 1144019320927797406) (lf 9372026984762366017710) (lf 1117009268303659092)) (node (lf 87421711769747) (lf 130305886871693) (lf 1153061708850118878) (lf 8412679184486756958292)) (node (lf 15369281669) (lf 16711885015) (lf 3359079) (lf 16442523728)) (node (lf 16174686383) (lf 1099004218327990436) (lf 1144050656337657900) (lf 16174686383)))) (node (node (node (lf 1335443) (lf 1098981675319574676) (lf 66528037642343) (lf 1144030865664933940)) (node (lf 12013707411) (lf 117111747289283) (lf 2023651) (lf 15705145420)) (node (lf 846764701413179532) (lf 12396716465226540220432) (lf 3293449) (lf 1144050659156230230)) (node (lf 10994466657705893576714) (lf 15101321431) (lf 12214919222) (lf 7969786163542802956324))) (node (node (lf 1630343) (lf 9076653868811560468630) (lf 15906726061) (lf 126456051843126)) (node (lf 10537312389) (lf 15503843527) (lf 17114783959) (lf 17047404630)) (node (lf 15100813469) (lf 119311307415701) (lf 3350935) (lf 16443490398)) (node (lf 26941055131685) (lf 53332689952801) (lf 125354795368476) (lf 26941055131685))) (node (node (lf 112711552835717) (lf 12684992669) (lf 132507192058063) (lf 15302344804)) (node (lf 118209782145171) (lf 15772262603) (lf 2007277) (lf 2081002)) (node (lf 1351717) (lf 9076798002144061472918) (lf 3424599) (lf 134701315325990)) (node (lf 12819243183) (lf 15504007331) (lf 116559775957036) (lf 12819243183))) (node (node (lf 1695903) (lf 13624713411) (lf 9372022478413690945710) (lf 1117015865373425760)) (node (lf 12550643867) (lf 1062962225558880396) (lf 1148553160883421374) (lf 9150593983432754987092)) (node (lf 1368103) (lf 1777877) (lf 3457393) (lf 134705073422430)) (node (lf 1080961229026328720) (lf 61029942616135) (lf 139650460450868) (lf 1080961229026328720)))) (node (node (node (lf 872488965) (lf 1499191) (lf 131407546245291) (lf 9150593965840568942644)) (node (lf 14161207443) (lf 13758931077) (lf 1859763) (lf 117661971955796)) (node (lf 14966595743) (lf 14295916691) (lf 3440925) (lf 1144050659827318880)) (node (lf 129204227498147) (lf 123710025162959) (lf 15301640199) (lf 8191210143922015158310))) (node (node (lf 106507) (lf 105016045559963) (lf 15906676941) (lf 17047142454)) (node (lf 14295408773) (lf 14497136836) (lf 16577650871) (lf 17047486560)) (node (lf 2885984291) (lf 1098995421161226388) (lf 3244363) (lf 16442327048)) (node (lf 1351104630041640972) (lf 141302345490593) (lf 9150503880653881835548) (lf 1351104630041640972))) (node (node (lf 918828891648401540) (lf 105015911309471) (lf 140203773485287) (lf 16644522104)) (node (lf 14563860629) (lf 15772246211) (lf 141304358953199) (lf 1144030867275546700)) (node (lf 12148056227) (lf 66526426882133) (lf 3490145) (lf 1103492971191943216)) (node (lf 16040452267) (lf 1876069) (lf 9150503889449974857772) (lf 16040452267))) (node (node (lf 1140957193) (lf 14161600707) (lf 62129454063665) (lf 128658297012326)) (node (lf 837756402579759250) (lf 7449747535) (lf 17249018097) (lf 9150621005030519259220)) (node (lf 15503581351) (lf 16711950553) (lf 3408249) (lf 7969732107153134878732)) (node (lf 12148170899) (lf 1612349146718330918) (lf 123157382692916) (lf 12148170899))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12550824083) (lf 1108016365720846502) (lf 136351522422836)) (node (lf 10805715085) (lf 1613893) (lf 132507124990128) (lf 1117024661466447984)) (node (lf 88521223397517) (lf 14966972619) (lf 3195139) (lf 8412724221582542372950)) (node (lf 11812520100) (lf 14899888330) (lf 3187075) (lf 7453232285785140805654))) (node (node (lf 11074183301) (lf 105015642742935) (lf 1071986469458690218) (lf 9150666023434607001652)) (node (lf 46731190509587) (lf 8412670172895966150788) (lf 2007253) (lf 131955623329876)) (node (lf 14966579351) (lf 1728659) (lf 3178801) (lf 139654084771952)) (node (lf 129205167022243) (lf 17114587351) (lf 2080903) (lf 7969786166841337839658))) (node (node (lf 81000834017446539126980612) (lf 855787295844155546) (lf 62129856897103) (lf 9150539923744552026166)) (node (lf 7822230220957683957892) (lf 1769668) (lf 140754200477940) (lf 17047519332)) (node (lf 15235063971) (lf 122610110881991) (lf 3342673) (lf 134699570298892)) (node (lf 8707709974640019669132) (lf 140752589619360) (lf 9150666010240467468316) (lf 8707709974640019669132))) (node (node (lf 1302673) (lf 140200551833759) (lf 140203773452495) (lf 963886880972783700)) (node (lf 14496825494) (lf 1495239061920104460) (lf 140204310388927) (lf 1117021364139524172)) (node (lf 15369347237) (lf 14564384981) (lf 3457381) (lf 134703462613062)) (node (lf 1369121227842879504) (lf 125909316706469) (lf 9150620983040286703660) (lf 1369121227842879504)))) (node (node (node (lf 1597573) (lf 169328347742228) (lf 9076870067985174806694) (lf 7896161325630509187124)) (node (lf 1543675923) (lf 13758931139) (lf 2007267) (lf 123158993305676)) (node (lf 846764701413228692) (lf 16040845519) (lf 3211529) (lf 1117021364810612822)) (node (lf 1441958) (lf 122059885199514) (lf 12080021511) (lf 8191210135125922136086))) (node (node (lf 581639) (lf 1107989974220161174) (lf 16175177963) (lf 117659958689846)) (node (lf 14295408787) (lf 14430036163) (lf 16712130775) (lf 125358687682646)) (node (lf 123705863954589) (lf 186922681532436) (lf 3522869) (lf 16443015204)) (node (lf 1053944578930204834) (lf 140202699579599) (lf 139650460254236) (lf 8781650087062056714310))) (node (node (lf 112711552868493) (lf 12685107357) (lf 132507192090831) (lf 14228602964)) (node (lf 14429708439) (lf 129206509478091) (lf 2105589) (lf 17047535718)) (node (lf 12013887651) (lf 8191327264458147414166) (lf 3490133) (lf 11006509092)) (node (lf 7449468971) (lf 15369789603) (lf 128655344107564) (lf 7449468971))) (node (node (lf 1433735) (lf 1597507) (lf 8855513644349823500462) (lf 139652205330516)) (node (lf 10671595675) (lf 129756131049668) (lf 1153061708850118846) (lf 8855401042256591503444)) (node (lf 99517413499013) (lf 1777879) (lf 3309929) (lf 852048)) (node (lf 11879686289) (lf 9003074083391570215076) (lf 12483723316) (lf 11879686289)))) (node (node (node (lf 1597587) (lf 1098977826827436180) (lf 66528037642341) (lf 8265105214304626065460)) (node (lf 14161191059) (lf 125907840311491) (lf 2023635) (lf 131955086458956)) (node (lf 10805829787) (lf 14430150867) (lf 3195149) (lf 9150621011627589025888)) (node (lf 102816082665643) (lf 15101321423) (lf 1523847) (lf 972867686445547556))) (node (node (lf 1188959098322862084) (lf 8120623157) (lf 16175177957) (lf 15704965174)) (node (lf 12147990677) (lf 15503909063) (lf 17114783927) (lf 125359358771296)) (node (lf 123705863938193) (lf 1098997070630109380) (lf 3547567) (lf 2007144)) (node (lf 26941055131661) (lf 1585320401457315920) (lf 15704752156) (lf 26941055131661))) (node (node (lf 112711552966797) (lf 851282596235411612) (lf 132507192058031) (lf 15436562534)) (node (lf 118209782210711) (lf 13893198019) (lf 2007229) (lf 136355548954736)) (node (lf 55528357404707) (lf 9076798001593970114710) (lf 3318163) (lf 11409162282)) (node (lf 16040468655) (lf 15772442819) (lf 125355869110316) (lf 16040468655))) (node (node (lf 1695919) (lf 14161584323) (lf 62129856913489) (lf 1035953271103864932)) (node (lf 10671579283) (lf 129756131000460) (lf 17249067257) (lf 1144037464882282580)) (node (lf 12282290339) (lf 16711885013) (lf 3482023) (lf 134706147213416)) (node (lf 12282405043) (lf 61029942616103) (lf 112162266251316) (lf 12282405043)))) (node (node (node (lf 2483200005) (lf 4228309031) (lf 131407411962059) (lf 1144037462734798900)) (node (lf 12013756563) (lf 15369674949) (lf 1728691) (lf 123159530176596)) (node (lf 10671579287) (lf 1761491) (lf 3490077) (lf 9150666049822886068324)) (node (lf 129205167038635) (lf 140202833862871) (lf 15301927012) (lf 855775195645329446))) (node (node (lf 352267) (lf 105015911276699) (lf 15906676909) (lf 7896161326730020814902)) (node (lf 14295670933) (lf 14497136836) (lf 9372063017957162926262) (lf 126459138850916)) (node (lf 2886000675) (lf 1098997070629994644) (lf 3391821) (lf 16442523656)) (node (lf 97318390292645) (lf 140752589668568) (lf 9150548916650155622428) (lf 97318390292645))) (node (node (lf 918828892453732493) (lf 140200551866551) (lf 131407411994831) (lf 2080954)) (node (lf 14563942551) (lf 1053955576194228418) (lf 141304358887647) (lf 9150548943038434689100)) (node (lf 15369281699) (lf 66526963769431) (lf 3514795) (lf 134701986218032)) (node (lf 12819226791) (lf 195720049893444) (lf 1144026467081486380) (lf 12819226791))) (node (node (lf 3288473609) (lf 15235342531) (lf 1657386792662138960) (lf 1117019163908309094)) (node (lf 1279039888305635348) (lf 5302214727) (lf 17249018081) (lf 1117021364676395092)) (node (lf 15503646887) (lf 2040025) (lf 3424633) (lf 738667311682322444)) (node (lf 12550856883) (lf 131407143526599) (lf 125356405981236) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 6863008549520194945170) (lf 1071983720075411622) (lf 17047126068)) (node (lf 11879456909) (lf 55531042021443) (lf 140753663541424) (lf 139654621249656)) (node (lf 86322065875085) (lf 16040714443) (lf 3482023) (lf 8855446079352376918102)) (node (lf 11812520100) (lf 14899888282) (lf 3219847) (lf 8191102048734865047574))) (node (node (lf 13221666949) (lf 135802505322647) (lf 1071986469458493610) (lf 12483739702)) (node (lf 46732801187861) (lf 1630279) (lf 2007221) (lf 136353669906516)) (node (lf 14966841503) (lf 1744981) (lf 3326257) (lf 139654621642872)) (node (lf 837765199746654370) (lf 14967038111) (lf 98966515908636) (lf 909835981749305414))) (node (node (lf 112709673787525) (lf 846779546229620890) (lf 62129856897071) (lf 8265105215404137693238)) (node (lf 12282159251) (lf 1663051) (lf 1153058410315284696) (lf 15705358438)) (node (lf 11476983971) (lf 122610110881943) (lf 3391829) (lf 9395896332)) (node (lf 8707709976289488437388) (lf 15504023779) (lf 1144050655263916060) (lf 8707709976289488437388))) (node (node (lf 1433745) (lf 860289795624386718) (lf 140203773452463) (lf 1008922877246570580)) (node (lf 14496825492) (lf 1495239061920055308) (lf 140204310257855) (lf 139653681872972)) (node (lf 12148056197) (lf 15101272279) (lf 3506533) (lf 134703462809670)) (node (lf 11216124826914795126800) (lf 1099008066820260036) (lf 1117021361992040492) (lf 11216124826914795126800)))) (node (node (node (lf 1335431) (lf 103915996881045) (lf 62129454243941) (lf 8265096207105371308084)) (node (lf 10134659219) (lf 14295802051) (lf 2007251) (lf 125358016593996)) (node (lf 846764701413228684) (lf 1071978770998051014) (lf 3227913) (lf 139653681954902)) (node (lf 1441956) (lf 1826911) (lf 12080701492) (lf 855766399552307222))) (node (node (lf 1237127) (lf 1107986125593821334) (lf 15906726117) (lf 123157516910646)) (node (lf 99516339626131) (lf 15503777987) (lf 16712130743) (lf 15705227350)) (node (lf 15100813471) (lf 1531272257522401300) (lf 3211577) (lf 16443228222)) (node (lf 1053944579064422562) (lf 140202699579551) (lf 112160655638556) (lf 999910174259544138))) (node (node (lf 95118293049477) (lf 12685058221) (lf 132507192090799) (lf 14362820694)) (node (lf 14429905047) (lf 13758980291) (lf 2105581) (lf 16108044400)) (node (lf 15235113123) (lf 9076798002144061571222) (lf 3539285) (lf 134701181108260)) (node (lf 11879702699) (lf 15772475619) (lf 139650460385324) (lf 11879702699))) (node (node (lf 1695879) (lf 5033746499) (lf 9372026984762365821102) (lf 1008923976758198358)) (node (lf 102814874558611) (lf 112713499443340) (lf 1153061708849987774) (lf 8412724220483030745172)) (node (lf 125905692565637) (lf 15101272277) (lf 3285391) (lf 134706147213392)) (node (lf 16174686381) (lf 1099008066820014244) (lf 918836590645182516) (lf 16174686381)))) (node (node (node (lf 1597603) (lf 9002857884217955877012) (lf 1621361844068098150) (lf 9150548929844295155764)) (node (lf 10403111059) (lf 14295867589) (lf 2023603) (lf 136353133035596)) (node (lf 10805829783) (lf 1745107) (lf 3244301) (lf 1117021365481701472)) (node (lf 129204361732267) (lf 17114603743) (lf 13691314252) (lf 7305766428382346068006))) (node (node (lf 145136138895364) (lf 20938407988) (lf 16175177933) (lf 131953610063926)) (node (lf 14295474325) (lf 127008023044291) (lf 16577781975) (lf 15705309280)) (node (lf 15100813457) (lf 1098997070630109332) (lf 3162439) (lf 16443621486)) (node (lf 24741897609229) (lf 1585320401457315872) (lf 136349911810076) (lf 24741897609229))) (node (node (lf 774704907479523460) (lf 1564735) (lf 140203907735759) (lf 1917114)) (node (lf 7896026205551422750854) (lf 129206509461699) (lf 1941693) (lf 17047617648)) (node (lf 55528894341157) (lf 1777753) (lf 3408225) (lf 134701583761450)) (node (lf 11745452199) (lf 15772442787) (lf 15704883244) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 15235326147) (lf 62129856913457) (lf 128658162794596)) (node (lf 12550660251) (lf 5436465223) (lf 17249067249) (lf 9150611997831264501844)) (node (lf 15503515811) (lf 16711950553) (lf 3252619) (lf 891795194289242120)) (node (lf 12550840499) (lf 57731273252903) (lf 116560312827956) (lf 12550840499)))) (node (node (node (lf 10000375941) (lf 4228309015) (lf 131407411962027) (lf 9150611980239078457396)) (node (lf 14161240211) (lf 14295801989) (lf 1108019663920054450) (lf 125358553464916)) (node (lf 12819095707) (lf 14430134467) (lf 3522845) (lf 1117021365884354662)) (node (lf 102816082649251) (lf 140202833862863) (lf 15436144742) (lf 8191246172719034187814))) (node (node (lf 614411) (lf 105015911211163) (lf 15906480301) (lf 8265096208204882935862)) (node (lf 99516339626117) (lf 1622212) (lf 2039929) (lf 15705342052)) (node (lf 11208532131) (lf 1761367) (lf 3440973) (lf 851976)) (node (lf 97318390243469) (lf 123709958062240) (lf 1144040759659118620) (lf 97318390243469))) (node (node (lf 918828892453707908) (lf 140200551866543) (lf 131407411994799) (lf 128656552181836)) (node (lf 14563942549) (lf 1679437) (lf 141304358887615) (lf 9150593979034708475980)) (node (lf 125905692565667) (lf 66526963769429) (lf 3375461) (lf 11811815472)) (node (lf 16040452263) (lf 195720049893412) (lf 9150539918246993887276) (lf 16040452263))) (node (node (lf 5435957257) (lf 14161633475) (lf 1657386792259289136) (lf 139653413290086)) (node (lf 1279038238836817932) (lf 6375989323) (lf 17248952545) (lf 139653681938516)) (node (lf 127005875364007) (lf 14967005387) (lf 3449251) (lf 7969759128750899150860)) (node (lf 12282388643) (lf 135805726941351) (lf 126455917625396) (lf 12282388643))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 1108012517094375590) (lf 9150503893848021368884)) (node (lf 11879587985) (lf 55531042086981) (lf 140753663525040) (lf 116561923440716)) (node (lf 88521223348365) (lf 14966972615) (lf 3514795) (lf 9150621006130030886998)) (node (lf 11812520100) (lf 14899822746) (lf 3416479) (lf 747680008495218710))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 1062978719843958954) (lf 112162400469046)) (node (lf 10537312403) (lf 12027736546106338197510) (lf 17114800375) (lf 17047388244)) (node (lf 1318945) (lf 186922882998340) (lf 3424565) (lf 1144050660901060720)) (node (lf 1053937981860438178) (lf 17114587343) (lf 100066027552796) (lf 8191264204709729747014))) (node (node (lf 95118293082253) (lf 12685107381) (lf 132507192090855) (lf 1144039661892304950)) (node (lf 14429642899) (lf 1486230763019452426) (lf 136905708437720) (lf 131956831289446)) (node (lf 12013854883) (lf 122609976533143) (lf 3424597) (lf 9396092940)) (node (lf 3288719403) (lf 15772459235) (lf 98967589650476) (lf 3288719403))) (node (node (lf 1695889) (lf 1144019321196232862) (lf 9372026984762366017742) (lf 128657089052756)) (node (lf 1269787) (lf 112713566560397) (lf 140203773386943) (lf 9150666036628746534988)) (node (lf 15369412773) (lf 15101272279) (lf 3539301) (lf 134703731048522)) (node (lf 11879702701) (lf 1099008066820260004) (lf 9150666019036560490540) (lf 11879702701)))) (node (node (node (lf 1597575) (lf 1098981675319574692) (lf 66527500755045) (lf 9150539922645040398388)) (node (lf 10403094675) (lf 15369543875) (lf 2007219) (lf 126457528238156)) (node (lf 846763051944411276) (lf 62128917192781) (lf 3260681) (lf 9150666042126304673878)) (node (lf 1400875) (lf 53332690001951) (lf 12080021515) (lf 7969759141945038684196))) (node (node (lf 1368199) (lf 1107989974220062870) (lf 15906726093) (lf 125356540198966)) (node (lf 117108525670547) (lf 14430101703) (lf 17114783975) (lf 136353804124246)) (node (lf 10805813393) (lf 117112149942421) (lf 3277113) (lf 2007120)) (node (lf 1417261) (lf 9371954918370892693662) (lf 117658213859356) (lf 1071978764487688286))) (node (node (lf 112710479093893) (lf 12685058205) (lf 140203907735783) (lf 15033909344)) (node (lf 100615985488019) (lf 129206375243971) (lf 2105533) (lf 16644915320)) (node (lf 8338730055520019054755) (lf 9076770979996205891734) (lf 3359063) (lf 11140726822)) (node (lf 11879702695) (lf 15504007363) (lf 112161729380396) (lf 11879702695))) (node (node (lf 1433759) (lf 13356277955) (lf 9372026984762097385646) (lf 1117010367815286870)) (node (lf 10537361555) (lf 129756131049612) (lf 1153061708313116862) (lf 8855446078252865290324)) (node (lf 8412526040113556504708) (lf 15101272277) (lf 3408241) (lf 134704670769240)) (node (lf 16174686353) (lf 1892455) (lf 954865387664212020) (lf 16174686353)))) (node (node (node (lf 873787397950718084) (lf 1098981675319459988) (lf 131407546245323) (lf 1144031965176578100)) (node (lf 12013723795) (lf 15369609413) (lf 1859795) (lf 17047322700)) (node (lf 12819112095) (lf 14295916739) (lf 3162383) (lf 9150666047623862812768)) (node (lf 102815948431523) (lf 15101321375) (lf 14228185172) (lf 7453340380972290916390))) (node (node (lf 145136608681990) (lf 20938948662) (lf 16175177901) (lf 136351656640566)) (node (lf 12147925125) (lf 8486466157489704943750) (lf 16577781943) (lf 136354475212896)) (node (lf 1008894837821505680) (lf 9002984002601856041108) (lf 3227975) (lf 134701985955848)) (node (lf 26941055082509) (lf 1585320401054597152) (lf 17046929436) (lf 26941055082509))) (node (node (lf 918820095555379332) (lf 105015911309487) (lf 140203907735727) (lf 16107651184)) (node (lf 10805764245) (lf 15772278987) (lf 140753864851644) (lf 17047683192)) (node (lf 11611185315) (lf 53332287348821) (lf 3440993) (lf 1103490772168654896)) (node (lf 12819226795) (lf 8634112179769926238370) (lf 136350985551916) (lf 12819226795))) (node (node (lf 1187857) (lf 13624729795) (lf 62129856716849) (lf 139653279072356)) (node (lf 12550627475) (lf 6376005711) (lf 17249067233) (lf 1144039663905570900)) (node (lf 12282355879) (lf 1843417) (lf 3375481) (lf 118754235842568)) (node (lf 12148170915) (lf 61029808136231) (lf 117659824472116) (lf 12148170915)))) (node (node (node (lf 11074117765) (lf 3691307031) (lf 131407411765419) (lf 9150620987438333214772)) (node (lf 7748434236364146507923) (lf 15369543813) (lf 2040053) (lf 126458065109076)) (node (lf 14966579355) (lf 14430134419) (lf 3162411) (lf 1144050660229972070)) (node (lf 129204361715875) (lf 140202833862815) (lf 1917063) (lf 999890383721447462))) (node (node (lf 1155085) (lf 855787295844221098) (lf 8855504637150434525356) (lf 8412670160794827784246)) (node (lf 117108525670533) (lf 14497136836) (lf 206716307046488) (lf 131956697071716)) (node (lf 11476967587) (lf 1540282755513507910) (lf 3457357) (lf 90169349013516)) (node (lf 8707709976289488486564) (lf 1153045214564909216) (lf 1117021360918298652) (lf 8707709976289488486564))) (node (node (lf 81605370723245044590002182) (lf 140200551866527) (lf 140203773485263) (lf 1117004870257147980)) (node (lf 10738647188) (lf 44535388872717) (lf 141304358756543) (lf 9150611993433217990732)) (node (lf 12148121765) (lf 123709622509781) (lf 3391845) (lf 134701986414640)) (node (lf 16040583343) (lf 195719848296484) (lf 1144030865128063020) (lf 16040583343))) (node (node (lf 3288604689) (lf 15235375299) (lf 140753663541484) (lf 136355146842232)) (node (lf 1279039888305586188) (lf 6375989319) (lf 1157564758855909600) (lf 9150666041026793046100)) (node (lf 8486322024707295297670) (lf 14966939803) (lf 3473785) (lf 7969786150348663422988)) (node (lf 12282388627) (lf 131407143297191) (lf 15704948788) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p16684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1002465c4b309d5121612584d68663009415183310581120e24184cd090920ee164883a91930e6c27b83650775231e182841b04fe0b6a1afc39b09ee0d7c1dd48c590e615e22a3c0410a8d230e22788c1895e13a245fc4b90939226608b8898917b1354086810b003a0162178c2d105e122ee1e283e48a8315042b248b989720d2245bc28f053e005a2a3c0ff0a8e0caa40bc007102d22d61b788768fdf008402e4799895e1fba3c5c78b043e1e621bac375098122ce2a5832691630dc419a451586d60acc15f40338a56153200cc0190066145415345078a0e0ca2457c4bf0af222b62af83dc9157052c0a6849c915302dc10b4087810e229e08b8074914b021c451c11900e906ee0e681bb114304fc0d2489f8556005a44ec31b1099226e18484e89133075c03a4897804e005a44ac4f709d1046e08d809501a9224e0f9824f0421224608e823d03ae0992264c23d0fa90de61bc84c8911f0d5c194488d81660842445c4ad09f2130a444c31b0709221e04780f8910b0a6c1f2488383ae09a2440c315066521fe21584d690fb13e426b487b8866121a43cc4ab098121de18a833490eb03c40fa824490e7157c1ed4871862a0ce2437c1f5042121b6078810e90d712e41a9486983e6216a433c4b90455219604383bb02321efa431c4fd09ad218627e83c290bf0c4c19a485d83e6084a42dc4b9019a08aa42cc19b0f8d215e1e3842090ab0b441c1485386d60b0a428c4b9019a0dac1a6484f897203341b1834c909b03c41c2484b8796005a424c4d5099e11fa423c3cb0792005a3f3c35d0fce0c9a422c3150705210e12484d68267115c03a412b826604ac03a4417882e13a23cbc19b08451e260cd823e807b04fc0d34039807a00e418782e289cb139412047838f121e0c10f879690830c14235483f810601d241ec3cd08411e263c1878890770e8441cc31b070520de08d809501f1207e21e82f08f5b0ddc1de47a786360e441c147a581f202741c142ff87aa207a17bc7a705ee0bfc3d247a78f5a0bd43d3483587ae1272419c2b7057920c60e881f0905f09ec13c849c905b093c107482b88aa13a2414c1f3041d209e18382b6904b00b40908074904712c427b839b09d9201621784268f7b0f1c1f24589885611242124587824a09922b9c1250ae516161b083130fd915f6225807489cf023406a42258616139a110c225044212722b9c1df0f7915b6215842689cf139c0ef846e8ac7158c132456b84de0ada2b4c7c102dd158e0ef84e889bb077c26e8266838f10bc26b413b89ce077c134403b827600ec0e34561886207022adc27504e61272262c1df09ba09a2117c4f30989089e27b84b1073613a20f1c4f90f6d00de1138495045d00a60148036838f071c0f142a78072201201ac0290069010e01c8042832300ec0c8402b80560a9a170c30f05c10b1e01e82c68aa315f42a8453b8afa1582299c5870a7514ae299852a8a4314cc290451d8a6614722acc55b0ab1152e2ad854a8a83156c2a0451b8ab6146a29fc5730a7d154e2b985628a8716242b445318a62150a297c5530ad5140e2b6852e8007161428180028fbb091c3ee47cf893e1f3a264c49f09911ee624f87b887cf12841f34213894a084a10ac4a5042905fe017817e866b128c19a40d5805a03521f2c4a107c90fb625083ec87d312841f443eb89420faa19dc4a306750cde25183368667128c199433989460ce2108c4a50421085e2528216841f129410744c3893e130a263c49f098d1f1625287c48f6300bc3d8482189ee135a0f1c1e30321207e1e98016903b10f4175403780f600da15bc031056d206e1d7831b0711206622484f509dd1e0e10d821d0f05205e00982a2902b0054151481385660d3a408c3770785203e2918508901b073403a480b8042015a404c02f039e01d2403c01f00b9201600c8042835b07640d6480380420152400c029006d00ce01480328fff074c23847fd83a611fa28ac50d0a291fee05286a08fef02140de87f68a8b05140ea81ac8a0f141c2a5451f8b0e15120f1c1e30a3d1fe60bb8228820f020c08345838242099a2bac5830a3d14362ba850c8a27161428947f7803e015229bc5750a6d1fd60eb81ac8ae3045c1334107820e15c23f9c11d04cd14d603187f28a47160c29a451783a2099a280c1db0459078e280852303c5017e0f1805f0a46160c28b4571803a0152282c5050ae11fce03282668fe30c1c1dd47ef89ea113c27547ed89460a541994147828e052424e45078a0e16023f5c0cd04591fa602482f28fcf0a0c17947e5849e02cc3f1c4a503e608423f0c7c1002d1f7e251831306c602d419a47dd894607d405d82108a8f14642be85468fb7127c25484c28983127c260454f8b12153a3ecc241048608040d345278afa149a3ebc01100260f5a3eac1d703491f4e0ea81a68fa310bc16882ea8af715ec2be85568f9f13cc26147cd828204fc12247cb8482091409f87c983ae069a264c4fb09911f1e12482448f8b091c0fa820e8f8701b400b47c18282050c24e47bf88fe121c0e987bd861601d23ddc491092e0d323dcc4a9098d1ede24f84c8898b127c25384c48f6b01bc09b4351810e07c21a5c35109260d2a382c4a502ce0fb2377c1450349157e2c3855e8dd71bac37783590e091bae1ad835d0dd51ece18b8319002d1ec60a281d502fd) (ReplayFast.packedGroup 6 0x18042fb830f076615542ab851f0aa20c9c19f8283054a0dec15f4971849603c44b844ef81e213bc1c3497183ea25c24e0c4af09d526fe0b387c4863b0c744a049b583ea22324d8c16707d1266e18e849c92e31f2c3e2496f840e01b43e783f09203008408743f180da092c0788901071a26541f88971110612544b7497181e2092c03681fb095a266c4da4883848a220c120496f933626fa47fc43904960a5c4b7462186d2131a13ec29705d501b64e386031356092c07889711382271c4d889cb0c4217d41ae806d071a18042f9830f0766155428f8329064e028414189b7021e007c1f4406d849603c447f838704fa13bc03689be8c43271c31049cb8bf2271e4e386ce8fb309a43ec49c181e2092c4e049c986060b6a4e3c0f104961b444c88914938b0dac15d49c3814226da4e0c9b108660fd44da829f051e126c10082030f860b6c1c4490181e224041c349bf936a25bc1008203116d26f622a847e937312dc4dc49bb88661e7a4dcc2b3080d26de085810f010601624dac9b10f960f9a4d9c16907d925c614b8970936312641e587c8935f12741f989a492e310e44b849ad86060eba0cec9a5047d0036006814f033a01d24d5c29b11ed26a61568404934f09044d2c2010406005a4d1c1fb04b612cc48f49a182d20fa24cfc4cd09d523be18988ee933b12dc0bd83c50805266e26684c2933310cc43e4997895a0dcc263496f87ca25bc1f6462d8d6e08cc31649838536260a4cac06f024a1f62497c439125d264e2508439090926460fd825b0481263e0fd825b047d25ce1bd87b885c70c3c02082e2920324040a5843912e51cfe020873e931b1f3c36745278a32149c105498b853623ca4c4c43307d9247e48f823e8f9309143e48240927f01cc49f4987893208fa4bfc5270a76082c4bf83de930b0f2c0ad83e6930710cc45d4981896a12724bfc28301420ce243cc4b710f125f618a897b804e008c19c4979893e07ec256849c8bbb05542ee48b3916615924bbc28710e525860bd896089830a0c260497581060152481c48909161002277c90304fa0c14277495592aa15924a5c2330b91245e36885ff09ea252c48b84a70985212e0f7848685430fb41f382a110951ff63fe84868fff1ffc243497384960b240788901070a125c24d87cb04820fac0eb82e7034e04344b4800d113125c61f283ed049603c44b7c4990f9525b625b822c92d70c6c45c4969809204bc08649678636259625c80cd0699258e0f781e900e9247e0a288f09203092c480490982aa0a1c294820a920f1e7c47ec4050302120a381c35906ba1c0a0a5c907121223f40a2827d049603c4086807300e20b4c3e18385021e1f640a5849301ae247a4b0c4b711e1241e0088013120d257e00f80568c531a9431485f492bb159c295820a924324842d2495b8c0617e42fd85f30bfa0d74143840f12b3231425f495789fa25224aac54b065918e6119863892a707b40c6492b83da24aa4a8c16307cd253e45b83e4929b0c8c07b83849257058c0c64529925614a24a5c25b096613b24a4c1ed090d251e27e83ba928b09dc18082da809b01344a1c0b1021d2506258849c927f01c413443b5876a15ee2bd84be8fdb0c541b887ec927b075c3f94629846618a249dc31d002d24e60948074926f05ec20247e78af2147c3f3432b865624d62a58564926712dc1144931882212fa497c297117524b611986349257152c195492982c60fb2493c2590455249618f849c92470c7c068886a90fb127c43e46738ce6195a471c8e301c5248611985a6923f08b4134491d852e0af248dc579097d24663608771846618ba3a4c08f01850ec63a4877107621da248bc6cf122b08cc319461586ba0d5c30a4913863621423d5c4310f55021e0e88086922313f4243490f886a121a446c24f1119243620683dc8277049409d48ed83ea23b242bc42d10ad230e27a88c28ddf075437748fd91fa242402c490b85b60c54138833884fb0b6c00a827d109a06aa484c0090016241e0d3807305b513be26684e909de124c11e8384920b03c41c3490389aa240607888ff870a126c12248fd80ca019c0d3801505b523ee18588f983b201d247bc315016a0ce247ac30f076523ce18a8371066523c60fd822891df0d84199436d86da2202476c247047d23ae24c840691d30f1c21683e691cf126c11648e583ea091c12048e389ce0392470c30503b2107c23548df89620c6c1d1834891bb0e8c44448db89ee13b246cc023018519ce20984110ce506f604281bd03e11b8637c82870dc1235e18a838491ab047c4434879893a156c3e9c3d1002d1ede1ae88ae828b05143e947af885e0f4c167842088d304f40bf446788ce01cc23447ab833606fa153c2dd054d1ea607881fb04811e8625988d48f3f0f141f34409892e12441a7440588121244202479d85a21082260c43d00a60bca254c15507c10fd621983e487e701b40348031005a0fd41d743f186f6131c1bd83f3094e12a43db84f907e216721f9c06d00d200c401683f309e60ebc25583f586360d3a1f9c06d00d2130443c84a7075d0fc6036806b006200bc1f7846f07e61e7c3ce83f10f410fce1fa87a907e61eaa1fac3f507ee1eba46ac02f005a096c0fd82308f9f129c3e748d3806200bc468c3c5080d233e005800f002a1ecc19b482b89ea20aa466c45b079a)) (q (ReplayFast.packedGroup 6 0x47411e87a485f709b417d802a942b026406a4a13858a0e0a508c11f01f1283e1f189fe8f2b087c3ca4a0d860209dc15b49f7885a27da505c2d1071128261ca8384940f0e4c1dd46278c4e08cc2f94a05819a038a501c1dd08d12056013881502dd280615a8583001927fe013816e880f25c400b80a9042108561238214856b0f3c15a84068e0b104c45742758866059c4c2870507ce084c13a80250152005a4fec4b1074613a24fdc3cd080527e60b3882890730b641c14531804e0bf2292c3a310710c4601689a7012a005a0f2c1a103260022040c08103ca0c44298852483ab075403a495188620f1c4a849f7878e108a4fac4490901221621683c7110927ce224842286e70dcc2c685a30b4208cc3d0c5910b271e842c943738f9e168a117c373045d21361e6879689cb125424980f1109a092c27243418b42129c2d1408b81160d024f8c37110ed1e5610e879493df0a6c1fa4785843a086c3c245078a0e12fa4f6c4f511951e2612487888f2f10c43cb42f7871a0bda3e9c4f50fa5207e029881e925b093c49649eb887624a23d5c2490f550bc621782f082bb10ec0ae486f848e21ba4f4c2b306d60b024f3c1ed02be06321e0c4f707812796126815f041d278e257846509d527861f28985116d277e1b783348267115409949dd82be1f124edc1d311490f061ca83c08fff1ffc23f49a1819a0dac07048d383fe07f425b88d3078a155445b89a10b0527660688408924b160c49249d7818a08b24b2c0cd12ca126c43349d58926125404f462d8c5a17e24e9c03703020f9c4e8c499092208aa4cdc173029d22760928266815f269405747a38196038a057c7b3015e005a0aec3cb02ba0f9a3c8c3cb036d1e3e00b80ed134d1dfe0fd800c8efb12e44cd4779816a22d20dbc43307cd06d64b784828367049412041b183621e8c3bf81b50f2106c60d981b1036e1df20d9c77903661e3a087c0ef021d0736077889c835307340d448bf863622fa4e7c1cd03a6108a4e6c13f03550bf6138801685ef0bf417b49cb893608424d6c9ad0711271e1e3843310ae109c09f899892b70c8c077895b13920e224adc383070a0b6c07787c281b703ac1c240af92b602bc12580ed013e036c08549b584de25c24d7c22d1357026424e4925897224924ccc427089a06924cac0ad002d25c60fb81f9002d160e0fe858292df019403384708b0707fc00b4109845a08a40eb858281d303a40538129021125a625c831f03fe12724adc7b3002e02bc19a494380a60bba49cc0cd006d24b60598216923f04c41de491589761272485c0d310d502460488093093923fe097893891ef043406e810e913b0c8c1c2400f86420b6a002c005001e00c415182be91070c1c160487d85560b0242fc0f10711178e032806304d10e5e2f181550c3d0ba609883c2828b05141cb82e902891fae48a85fe8fb3155c107448586ee21821cbc009091e092c27e84d7090a126c3f5885e85d3123c12582e9087e135c00484f703f6126c12580f1109a0e241cb839307720b6c08687d90016019402c42e989361fac0fd849b0012092c078884d07120e5c3ec806b05d11fae3f5800890bf07ec24d8009049603c442683970fb2019409888bc8fd70e5442645e78bce055431144fb86ee0b0a1bac4ad09f60dd23e9c25d08ae13aa3dbc13110211ba61ad86e88ee31dc42fd44a9816a22c2004c14509521f7c00444a9828a126c12580f1001212a44268389074e02d419c810f05ce242a31cc3cf0fa50f461e88175080d18be07882408c430d6c2fb4145849603c43e58245028a06222eac36110bd155e0ac8165002d155625b817b079e0ab420344ef8c7218121d0c2690297077c0ed840480db10d423f400981e20024125849b092a07ec254884d07120e841d287d900d6019417482db128a002c4db8059021a03740a5400d89721faa004c00900da00344da824b0bf608cc4d1862e8013003403680090d81053627a814c801b003435a414d889e11fa006c24b01e22644350814d12e2002403684ef001a24542c6895b0f32113c461825f04ba0e9c03a852183de120a277c24b01e226442ff85d502aa24b420987b6829b0024367400d89ea121424780f109de092c3e5824504821f240a2825f029a25a40064485886a1212255c1fb123d0ba6078824b059a0ba44d2436989561882164c37b098d052e06b834e801303c43e782c90012227418d836907420e244a282db04e20aea004c0f100da092c254849b062a0c843e4824500120dec151814b132a0ebc18382ba829703c40a58386895303c4125884d071226544d641b982aa12a40dc85210acd0b261bd82c907e712b426342c9849603c43e782e906f60b24255889d06360e941f9838911060b344d242e98162013c08742c98f9e092c24f837b05d221f407882c90926125c24d82450482220c0a281d700e204a44ca846d021a0e1c20182e7067e0ae2174c0f10496155424d849509320e2442682cd05d2250c4d7455581e2092c4418129132a1552164c0f104960e2442682c9132a0eba2aac38705d204322a8c29511ed13be1d382c9070d0fc61d582af06950ece15e833f905e0ada036c06d12de26ac4b885f480db01b44b8896f0bf10a9603383ae80db03c447f897100da25bc1f882a506aa08ba152c24b133203c425088dd09e6135c277838d0be6) (ReplayFast.packedGroup 6 0x255614389551561200e177880305d52bd60cc83d513352bce259839511b52bc60b98188852b0dc414a4ae983da133c43d447d861e11f2530c2970f7927f618985d506c6288c43c826f0665034e06680d2929f116441e4487899e135424348e7852e0faa46ec1ed10f5030e009800b0185076e25c834f153a076c47345018b0614022f8c5f10b56029433548c782ae058400b45018972140453b456384a2092432d84cf0746237425884ed04fe158a41bc49903fe253a1fdc2d105dd09fe25c831b09a6133c1d189fd11ba13b4574826104c60e0c182883704fe231c20d80f910d600441fd83d714c211aa577c31b0746237425888370699158e08e856295db189c34a4aeb918e0e0a019c03304152ba618d83a311ba12c42768941023a026a573c44913f921e605580b9002d204e0628878896b12d44094a5b859a296a4adc01112b505161ec8144866f0dc419b4a4b89ea292a513c3cd144d283e0a18a0e94470d8c5114a4186ee29024f9c42b13e5075601781d4917313dc45c47bd885a1ef21d5c4b107551e3e125878e935f07fc4d74999885626624adc00712b526f627a89bc91f31084213830911f11f8601187e095cb073c45248e78926239a483c43308a20ac44834ae39186161c3cc4ae1850e0d744ac4adf8176175256eca9b081a24d4558482b874e20aa56dc2c30ad60b0250ac31509510cde05c829d066d139e50a84e706692b66146833295af0ddc0724ad584ba090a569c30b08d92b460b18a1e959f2b143d8823e959b029419646358c0218d411986d289df13bc36b45b7880e02dc3f142058d4e02942db4097812e08121fac29707e92b2e213842103b211ba521ca43090d2b260d1814e958f092c07887c8958b076c0bf4ac3823a09a2560c0b301c9259e1d1896687d710b41f549138746244a55fc3a3157b0c6c42a4abb951e100a54dc357153515b617f856c94eb12640ff81fd116e0fd245cc4af073a118c274489f94ea22e4068889e936b00c44da458783b6161a2b1c56309d92ae6086801d021524ee049893a828f0aac25c831309460a742c180c7001a051c00b4ab789fa21fa409c36b10251e76217879c835700540d281ab03b21eba55ac3d51529070e218819b0492070a559c30f08f5218e21a8862949711242754095812a08aa4f0c4f503d2292a4d9c9e1130a211c45b89b2924f03240fd89268afb11342be4ab1850e0f6a557c1f3016e084a556c25102152aae0bd8aa49553008c0704aa787ce13544144aa583e60032551c1350f592a860f989e4953f0d9406683f086970d941a548a38606228a54ec493093608aa545c02f15150a5614a833a95370a1c1934a99824a0eba54bc4310336109a54ac2d110092a4e217843d00112a4626682ea928710f44a14a8f8932124411448a78876058c3cf41df83be229a546c46708de0c14213421583ea0852545c13d112d2a261ad835d0d31107e0ec840487d70f1c1f541ad883e06b20e5c323013d06460e58190950f0ffc542c309056d2a0e184846a901f00ac4078800912f156c44b4a81819208aa53fc251008e0442444c1ef0319044e25984f504b6091c27584490955032e1ff81dd0612032c08982b7141a005413d817f0ada098c23841138196048408b80d386d6038a065c3ff01a628341b580cb01c60464089888894fb1a9c35c835d0dad29ee234818c94f31a942da80a50c0529de2c1886694eb12e41a64a2b89ea28aa069c3ff03ba0c2406982b704f615b423884f501a60ffc0ee8309056e00540bf8471096605261d484ec81a70ffc0ee830901a613342158a2b08e1034e1ff81dd0612052427a80d282930ffc0ee83091456034e2388427093205240bf80d310cd29ce1ab86a480f3009c151401980f20062173c0210942128c1734a71804a030a173c27105cd29be06280e091cb03d4472478b888e27ea3c2c7850f150efe09683be8137026c07c4239847214d2536c13109092996532818a943f0a5c50f4a6b861e0eda534c3590651299e14d88ee80db13d40364a2989ea28a2532c15f03e1100624a84990801298e0bd818a85cb010417243f386f60fca475c49511d528d625783cd14690a8621c82a094c3133c26a87f7852e0bcc1f687f7121d297e21c83e494bb057c49640c78156031c1b180e094b7004c1908a11871228441c141978492269c0cb819c934f005c07b89a694b3066c12487ab00af070c042805694af077c21146078c0e183a52ac3910775294e26584d1090d18ae119862a8c0f0a1c3034a51855e0d3a03dc07d00f61d6a527c30306161082173c2e7054516ee05285ba87570eac41547bf80e2132c26887be949b12242468119022a0d32525c4570901212e26584d11095292615782c0948f0c241604a4583d205dc0c54865899613444324a4393b611fa432c91110ca2182520c4cb147f04d41e14a3d88620f342114a3b879a11642114a3984b6258246ac38911aa0e0a51bc1970f8d28d622c84009467234c1144a3182c628be21d83e6924b249400b49db8616276a516c2d1120928ae25883ad09d928a6219847e8367047c0d94a27895e116420148798b0621e2512c4d50219288e1898a21897203341a7484f8626213a50fc43907d92876047809307090f46252849c856b12d41e882b5002d286e233846b061613b250cc1df08d922ae45581a4942f))) (q (q (ReplayFast.packedGroup 6 0x258448589b90736103c36249b9885626e254ac7d712d126e627a8a94928f0dc443b8b1b1101242e48586c2926b07b43d54803854a200a491c93507bd242e207839b0d95235e50b838a919f02ec4dc828d119d0cde25c80cd066e0dac4d08a050ae221a45878a9d069e0abc16188ff14e1218646b83030ddb0c5446a42a580c60a92374c4a3062a1272228c377147d0e9637486ec86c3032401b42b584c201d212bc25704b201d2159c4fd086a251c4fa8860830f05ec2288187074a0d820c3c329092e05ec22882b31246242c15a8963030e009c15e439b92c20e6c551445188a20ac42024b218a4201d258fc0f10f8d2a8e4b084b702f61e2c368497d862a25f21cdc9370f32098c1b0c96314c5077e1b280cd163e208c1cd822707e2281455181de866f0d841898a230fbe213c0638337140a0abc15580170f6a22940b9818a8d8f103c36344b5819a0c6c25a496192c2103c2098b210d8d2c9e50682bc964b0394161832f0fc12c864b084130daa2c844b04b2382f60622590c7ef08261b3258fc365019a281409a812d163e05dc01b877f0a2e062a58fc365149201d258ec365026228124b5c39112d526e65858aaf1372005c05480e094ef0ddc27b83bf14ed2c6e1468878957712dc0e881d31575275e0ff89d6839703bc0e5497d894625f42b4496192c21afa255c4b304b612aa4b0c9610ca12c6631c8a4292c3104435d8961162f096c36149378562118c49b4b118aaa12dc0bd81f3045a26e65578b0b018a005a194c17b137100ce052803306512c2e0b9815903112abe0b28aae930324ec4c04afb87222bea584c2d90841233605d88b488bb116c22e8074907b116c466830110790efe1cf83be95cb225c1094a95889211fa50dca1b09d529de51f807494eb07843d544ab898612aa0f3c1e703d601d23dac0650f6913c6257845909e1278e13089e294cb0394070812901a90ba61b782e880b7021402d4005800a2c42492c005124923ee00288fa881300142044a43800a2c2a50bc00516111df6002877c93fb00144fe47e1800a1f824edc00513b528060028ae4918f00144634879800a21e2280c0050a01204e002881291f3001447c4837800a20da2dbc0050b6d27d60028a4292c700144b1456d800a15b20a3c005028d272e0028a7491470014451493b800a24ea31cc0050c71227e002889e93830014500457d800a15f244bc005112d14c6002853083bf00140ef49b3800a29da0cbc005032d269e00289a6908f001442347bf800a1efa15ac00505690676002819c90cb00144324275800a09d2203c005080d04ce0028132934b00144d9478f800a1e3a47fc00511fd02be00280ae85fb001417e4971800a25c22c1c0050b05155e0028556932b00144d242a1800a0a8245bc005116d22660028898901b001440648a5800a2292043c005010d20fe002883e825700140954075800a01d200bc005002d1ece00287b28b13112427a87970336126424885890f8e0dfc274498784b60182431c4a510c5255e215814c863b0f4c18e48c1871a2bea44ac1fb04b6216a448c39510a9003e1ca8a09001e0e1a436c449072a16342cd8819092612cc4f9889114111e963d28386909b25dc48d4839814221723f7c17b144d03f602080fc8fb30f3422c84288ae712bc22c899f129d01160028a0b01ee2154168842b047a15b42128573008a0bba3d4c19b130e2a5a1f5c05d0fde007419c401f80ba1fbc00f83ea8f43273c04281f08f371e6c11e8a0a8f3710bc1688a95084a0f34112478790aa28b424b859e8b47141c10ac151014208522cfc2d1152a285c1c3459d800a2c2441c80168b370e5424b84910706106c2c64597849621b217fc00505fd16561ca8afe8b2702a427c43c1826a0f022c8c459109916361ca889489f300143ec44c3800a05642ab83d316150dce21589f48683116446042918862135a12ac3cd08b2108c26688c0843f0a44199421b800a02f44ca406b89fa11fa034c49b0669018612587a88063059c474402f89ee2702016c0c1049e272c19c400586e600140358061005e29940164005800a16740178031080a111c2cf402d805e0622002c593005a0d040358069005e08640c482550436087c134826500da1654119858d02ce21bc3ee859b0142165c002835512a9095627c8340805b0d04017802d0986095401b85910312086c27cc40f09f1086e017802d043a086c3c345a1886e255a2c9c5910b26168a261c5a30f420d0401784c3081e062427cc59b02ce08cc2c644c3843201ac034821f04d211242cf421f805e00b410f879a8683168427c834109852c5620683da90c7091c4314b1383460912480c025120122ae210842703b222aa04ec09d136d2c462518091065e1f82587c1ff10b528ae1318a2a961b096c52542f3822213541794acd959a0294019440989720d3c204849b0ef924963d983388efb1df449246a98d520d6434d49e389ee278a585c49d16130c8c5844aad82622ab2584c321002d2c1e21e82f2960b045c09b4b0381262362580c3c302320eea57fc4f707751bae37587170e1e0d5c37f4afd82e6060a0ccc43107aa066421145618492066c2b0478d849a057c10b423b81ee072a04dc11d0476026a10fc21f0f192bee18d834c95f30f4c16c842893b713ac4ed84ec95ef133417449f589ea27d2293c52701fd) (ReplayFast.packedGroup 6 0x30625e81d1012613bc365840f0d8610cc4d281f904e9026e04d811d110e0842016c0c1049e00b4108829d051a25c205ac0b506e212a418c8a6484371c240b2815904351c26127882d042e02f44b8421b849e25c410d8210889f0a2c15682bc83a3024c38488c30f3204942278521095e07443e9882b00e907464618799024a2b8c13281d103151c260e280930d0207d412387c510de1a7c3e5808f08a605e44d485568d3f07d412387c5007a2b0c3e5403d83ea091c3e2803d047d19f605d89f08c672aa40b741c58bfe08cc0498632810b10dc0f68ae91252058c46e81c509ea021231cc95f037d0d1e248834689db1bb443b4363872a026c46d421f86c60c4c10f88790ba9047e08f83ae8737091c47687cb023a0e8219bc4a503ea1f14437815902ca02a431c898084e718e4201422385360cda049c0930736088c0ffc3c7085a23a43de8a31130a05a41e384a1096609cc0ff8a4284e710b41e384a104e50d1e24b839515d61632067c0cf045508c603381f08447024c11181ff0966031433e822a84470e6c0498347044605a40ad8231134a133433e84b3143613ac0bb845783a6062a118c4b3086613d452889d7030221ea111c39b012612cc111823108ae0d1c0c6818902ee05cc1e484ed018a274433ec25b0ca913b64d288b7087607c4033883288af06240b9884909420fa424e829f142d0a4e1498a5e87db07ac0c64231886608c422a83cb096606dc444849900ea0f8e1318a80868f2c8c049839b09660d160bd83c509420d0e4d785550b99044647f8110857329dc1ce8afe846313d423f4223873619f422b82310446059c3fe42238cfa115c1cd809304460a7c1478583057227e43e2882d04fd0ae6118867d08ae1ff2118c39b14ce0d0a111c2310572088c0c443438736024c10383e2857308c413087c907d20fb424b84cd05720d0c15e42b9896613a4541886a846312cc11880d1134a13342768347068a0ae2118c7c9096608c40ad822b106e13341d184ec84630fa41f68499099a08c21f1c4a1019a26841b580e307e2214c14f828f1366140404388ff031a29c41f1896888d7208c1138261153e11aa1a1c343058519f6049839b09ea28ac1d583cb0c0301d42dec1ef10f5115e1cd8329878a0ca2118c4b3046205dc50d4439911201d21a5c0cd06950f2e130845713d9024e049898b07350cde1f4849707920f2c43c8338847722741c24093866e22fc049841107360cdc4748167047617f2049c39b066e23a40b380930476180219bc39b066e08ec21c87f10e450cde0b38aaf10ba2a9c0548846847723dc2088093073608ec34f88ab11a108ee47b8411066e0e6c47c842d11d21ef44c28151050622fc384867d134a20dc062835904762b3405385bc91f323dc20884390d95072e05381ca91a3267425b817b11a20c2450c8a3291ef024c36a48bf873622ae3de88e902d210b44c283c7094212dc0bd88d104de160c521489789aa2692391c0930e45212624c81ff116e0fa23d3c2bd141a0baa21cc093073612dc0bd899d11a20c2450c839b096e05ec51943658f920d943d384b9087226940688afa8f4f1e9c4a2896a8ffb18043f8c4110bf91f2625c84a1078e10b447487bd0b5628c44c282738b9a14c444b827303f622aa19bc0cd0736128419b816902b60dac20482ab0b0622fc2f8c3e305850cde06680930736128425e81df06d606340c480e309fe05dc1a883370876210a2e6c16902b6005a2a3c7b30a8d0fd61c68a1281270e6c219809309fa1ff448889cb0fe207bc21989a5096e241c0bd83f500e9151e43c89de87eb033c1164093873610cc4d280c50736024c4f784910536262421989a51306004c4e588ef045a06042418a850579024e1cd8433134a004c1fa80930a8e25444ad45ab89420f1c4b4454781260e6c21989a5000e0fd44e580c5014e291406f80e1025e01642a3824b01da23da2a3c571153a2c6a049c39b12562ca41cd8433134a001c4c289cb0942024c1e3877d0a8e0d5456d807111f1151e1cd89cb0866269400384a1130a024c1e3877d018a004c3e48b0f0906062c54382c101ba08ec3e4839b0126049c3de828313920fd42f886a70b9a19842a385aa8f93196c1cd8433134a031406f80a101261ef414189cb0f9205444e486a715321534295820b0c09024e3e4839b0866269406289c916520fd44e58849122e024c06f4917961e2582049c013011e024c544891707112a265228013151210cc4e98483165611c2424c00d01a606044b047c98736291421989a5018a0fd4009898513960f9c474818d13a207bc58780df01a6023c54487c904ae2124595c30b14392a26133807105b62a22594c39b0866269400389851396128425b83c5148523e656d82c100ce0b5c47c4a51916e211c1f2480b8026256a0dac36b14a10216405808503692a6619680a1047525864b084828ccb032412c80368cc7198c1ad866482fb12dc229817d08052a2654c87f3070d1aa654486a887eb10cc1fa89a4923b0d0c0e643f587ea0f242488a1f052e0b0c48e89d706d606045438482963703bc04f49c983e609d248bc9c9122d25863da896f12c211c24afc95f03812c3e21989d303de2c12551c06712c301c409b490b8966098c1cf84ec8fe3077c2b5c4fd06ee0b0416187f10ad50e6e1cd896112161b164dc86bc8737)) (q (ReplayFast.packedGroup 6 0xac10d801500160f3c50b828081fb00ac02e82cd043503d61c183890616047a034c06500ce11ba02ec02b111a126452e805d03ee01a444b868080d30b04015888d0936297402e836b00d223ac0bc80f515a60e0a07ac02b111a02cc52e88a701ea046c4db40f580d2037c475817908b623fa060c3d3112d01c60e981f080d301a40ee845680d311bc11880c080bb00ac10d8271057900ae25288a700d227742c9802b00ba01c41378a91038e1a7c032805505d901c601580690b2601c437640f3826a038a038c37700ba00ac0348593002a27740fa88a700e203cc0d980f481e70c841c183af00e60c2c3d7869e80e300ac03487090b25017601587ad00d100ae034859303ea1294015837900ba18c4015c06913ba078c034859303ea1294015805d855609e43e3402b858201a42c981f5094a0dac01584bb00b900ae034802b0f8a277447e844708a61a7a015c06913ba078c034859303ea00ac25286cb097620bc02ec55b057900ae03489dd03c601a42c98015114e0f3c2c68321055a26fc3ee833713ba017443780a10f8a054413581f503d20af41aa80dd01b20a0c13880f3058e00ac0c5808902f20ff434f80b700e2214c07386a7065a153428e85490aa60f7c07e402b87de018c0c083a1080a08fc0ec81f100ee0a9401542c7858e0cb42a4855307be191a163c3ad0c8500ae3c2878305ee0b1c29c85370a1a00ac40082da81e701a42c982ad057a0a0c43789bf114e1f740f4835501421f140a887eb0d4a0cb42a4855307c21b0205bc32115f20684079807480d301a44f28495059202da02bc057037d101e215844700d501a603488a70d9901a63208681114e101c03488a9841e07dc4124069915201a445381e884230634108818880d302ec03448a986ee078c05b48a782ca22a20f1c97306f60da40f188a711c6230e5518ada904b06344128188816f22fc05b8165080f056420388b980260b6450b8a10816f083c10b80b7015222e245fc2150e4922e6342849b042a284416c841e8def22bc37b48ab850e1a92453c06f00c6030237bc5070ded08460e781f080d301a4108489788562664210406380de018c0f84401855a10023f5c4bf0af2157c28f83e10fd522260d286b4910f0b64508487d80ea0ac4160486b95f208942ce4861859e2012214c3d30851214e4d6838490930a1c37f47eb865a1bda3e3c2ad04f624521a4c35301b20d223cac2cf083d1dd603e88008d6b2a3421146ad83b20692350c2ff0845163625281f514850b6e3ca8774825710344aa40f982562ae2007c7f709661a441ca858d0f4a0c1416d800f002603e2348c25b15e5168e259858c87831fdc45c89e3078201d20eac9a1019a12e40fd877f0f8e05cc0ea893b03690a560ee84ea842b1fac32086bd0d221fac2d18655052a1a8401e82150d5a0d9c2ca86d0842b0d642838215115d168e35e87eb007a1ad442486a106ba12fc2bc85a30ca9212635e86910fd60a5605d82948d231a443f5803d10922334350884d06aa0d6435686550b260aac46f86d0909300f435a8ae10d421f7432a45a386ba168c45643b786ba0eda41bc35910991eb616685928d9b296c20f460d850623ca305c3c50d991316262860b06b618321b1c36309390cd650682ba86330dbc19a80e501c20c6409680d4824704c41bb80e311c6048c3d642e9899e0ba2419c28313d51a6634489770d3120ae24988da81fb16c42e980fd0d1920960e7817e8b2707d42c94823839e2aea1dfc4f7077d0a8614982a086c712541b147a984921ea23fec4f515cd1efe03387be8fef13dc485429387920a4a3f8c4b913811f4e2188a588f3309d436447238d6a1a8444786ac8e130a2c4e246ed85160afa1cdc39b13ba195233cc6ed05b601c4443886086c7126c1b18a088cbb156c012c02505450c5e47f80de8427126c18c83170aae084a2e5c51703050e6e588839b0ca916a612f825d00e90e6e0fa85930f8a005400583cf055a0e6c0fa84a50d99107e4b8867887371a7c1cd8179083d07162e587470b52010432e409d893a024404e403d838a190401e470386ee04c456046cd895e290a363c36b05860b0436589b50cf3101c00884f88c770ddc31d464182ce1904109820f0152225a322c28b0435190624c81f703f222dc4d8463d8d8e1afa2c9c2470b2621ba01ec03d08261af201ec03d0d9918ee14b82c284fb18ec13e863c8c770d741ad863a8c7f0ddc2ca4613814a29a2262c35d06b2184a254c0e5011a038a1d6c0930c82104c31f438b823a131219dc29d00460cea1c3c16102ae0c363d98371066a0dc456c887884fb0d6432241e985820b0c15682a2810b229c568808481eb03d446b41d181ea03cc1c3849b036503ce07a8388807b00f404989e70fd503a635883590d4d01662588058818329ec0c5405980ea20941d6834c807b030401e8433137a13d40e880f3134a278400381e90b7a01d402c80e883d310cc14b827d057a0b0c48e8a0c81e7030427a803d086626f40f489a513c2004c16d860106460ea4079838a83d310cc3fb403d8952074406080930cf2091c0fa886f0f8a02a40ac84f9159e062c0f481ef007a097c4b18133074e0b4e16982a9061919e60e886bd081e19e21d2c70307491b2e1b5887c8c630ddc16044a983a212a22fec96f0a4112a60498771081e09d631882330bf9) (ReplayFast.packedGroup 6 0x42442e80a9019102ee10680bb018221a403483ab09ea034c043890e829f1fdc09940c181121a041068069161602ec5578435011207cc25284b3137a0cfc15e828b07ae290a05dc0bb01121a0205dc20d0966030404481f3155e02ec42e8159042504260ac84a510d22a9406681770ae2037c54a80c881bb09ec1a440c1841a1f94044820d0126030440381c4818302240608680819312e40f984a5155e21a4066889d0efa24ec00b827b06a503061068069079603041d58a2b087103060c4820d00d205cc25281f310ba02a441484b3155e017432e84d5031a26f415f885d096607cc06c822b04c6258a044c089056e0834064816500d210ac06082470b261e540ec40c182ca056406080dd08561f8c0a780c513ae275401b849104720474264857d084503060b281590302030406ec0a9029d03063f184cf121d022610682b7013e03240b28159011202ec3d988b0813f07cc4348aa5019a04240bb801301520c7c04f85930fe50226064820d02ca01a40bc80a9011203042c9866501ba112c4b1818a81bb0bfc332842b0d4210840d082d516410306064816502b201a40cf80dd01820af206ec20d02f202a4064816500d210ac3508a45114102260bc80a9019208343f2880700d206040d5823108962b6c22580dd0112095c472857c8547095c120423b84b22392118c16502b201a4215831c835703240bc80a902ca056403486ef065903065428a0d018105e615b820d019205940ac8069085621bc3f184cf02f208c40cfc817054614c4060417980d208343f184cf085611fa064c20d10ba07cc41687c5056e01a42528aaf015203220a7c2ff02f2005a084caaf03e61294552817304dd032617f81090926235416c82d7002e05cc0a7819f047600dc06481aa84771fcc11d432d802e0b642b6431d85fe2c2400b42b7937201a2106c069005626e410a41ab92c6060a0d4c23d10d501a60d58069072a0d54467406983562c441ca8355035607cc2528aaf03521f142c98159142e01a425c882f144101a61068069072a09fe38683590df906a610681a902b206ac3f28aaf072a0d5450b827f0aae296c5088531128a0afa13fc355056d06a60d58069041a2abc3f2839503e62174054827f02e6060c03181a90a2e2a3c0a7427f942e005c5088a5b128a09c413f406983560e541aa8aaf056e0e840344311896609843fc406983561f94106839506aa0c744b386a880ab1ebc034805505160bb2106c20d0f8a05944378159072a12940d581f3048e0c442c983d30efa03a2188c4b304b62644478822b011e2a2c188882f04fd09be17f877c841b06ac1ca835504de0564196820d155e1f9445c85b6865b2abc3f28a6f02b2285c443855684df06ac137832d0fca2abc1ca81f3094a217441480a905fe04242498a1105b2005c0b9814f033e1aa40f481f10305042652181730212053a137c39504de06aa13fc355057d09be55787e509660d540f984a504fe09bc26182b7815229ba137caaf03e6129442e88290152135417f8a43002a05cc0c187a103c6019c15b82bb07f60a8a109c213124a0f443eb826e872b19f40d587e507290ff61858aca872b06ac55783950f8a21bc05483a10142054404986f687431f1412381f3094a12aa090c4b702f624cc4b6839b0a6a04841e6845d08050e561ca81ab012612fc2bc83a10cee19ac1fe884d0cc10e560d5839502f6289c1cd439583562abc1ca830986120c721cac3950356024c48d83a18126157c33a83dd0cce054441c8506872b06ac049840501260cd632786490ca22b84325432d90d22a9418d8177113a214218ecaf30fee0e542d1826110821e9213fcaaf03e6129413f831d083d0c2625981f3094a1fdc1ca85a30b361e9452188e102b2266a175c395039a086c00a800b0b390b1e19a82ea835706ac13bc3770b2a00aa0d5c21500560b1c33e8309035609dc196821b0d520b642924277805612bc22c83cd0742086c205801504ee10a43ea857286130854163802b061210462578459079a100c1d0c3cd08b212bc37782550846161c4cf4309842a0b1c33e802b061208543398abf0742101632883fd897e23141d6c2830fa10e86331835906ba19b2184c215058e19f40158309066f0dac577432d8ce6192c324884d0ca10c2632986570c961934324865115ba193a17bc3950b3622442cf882a85b70e544a6859c858f00ac4dc82c6859326e401542c790de02843e2815103ea00ac25285930fba0c7435482c90e0a22bc163863c85931afc34e850708221aec163c2ad1469069e17f86e880df01bc0d38278854b0a1c1958ab085030a641614269847e09a413cc23f023a0912118c231057900ae01582470cb509be2528ae4846328345428309002a09ec44b87fe822b02ec2ea837101ca038408a84e683d30ddc2678a3e83c7273c0f8405d905e1f0c19f402b80ba1c0c01541b3823e086a02ec02b00ba07d410d89e50012047e07880f586420b641c4405d8056086c340800b00ba004c1e982d9084210c42148015034a01cc037859d0d8e0eba02ec02b0436017413c802b01fa0aac07a40fd84ee086a02ec02b00ba03f408f84350c8a0baa08fc02b043600ac02e80fd023e06cc23387db099a076614582ea8367191440f81ab84360f4c0bcc1ab10c1047e07e805d094a13fc0e38467023e00ac322805c823f)))) (q (q (q (ReplayFast.packedGroup 6 0x211c1f34165801e23a40b280090ca905961bb800f11d20a7c405884715ee0f9a0acc09b0c0104161308177127103de1c982d71089003e111800e80d7096c0cb405782e62b22007c0df005603dc03588e900ae04140078a2f09320c440e286a8801f003c089410580d6015c07b88e904fe056437e405781be244c035856311d2037c0b2843b13d60a7c082805682cb03dc06f806b02ca0d5421d89a5145e063406889d903d6274c157825682cb1a9c0acc833029f246c090c51f064d045610286048223053c113406b91d200ac07b811100d61aa4089c4bf0af217fc28f85b30ff61c8a035c8e900d6003c06f411180d6244c06f406b81be01ac08981110d520424069411181ee23a40c6805b02221dac3a382df0dc9044e03588e901be03dc0db89890f220f24141829f02220d5400b818d018a12a44e88aa3010d044625f85790a3e0c9c37e406b91d200ac1bb806b021203942548a71058504260c68189039e0d42035c377086613f40358a470ffd041e2768877110209c433c41058a8a28bc0ae87f5151d03f62bf85050af214cc07e40218fa600840e140fd85c22acc16280fc8207117418e40fd8882215a07bc8e90079037e474821481bb041c50240c1879a030424e40d980ce0eca060c25506fa1f6205dc45913ed02de3e08834815b19c433483570cdd027e230845f00e900be0178214805b00b436e4095892e1082005c00b104d0236385871506ae1bea034c5310f79015614187bc805b0d5c36d402b805a015412381f5005605ec4b687e3011a155427c402b80d200aa044c6f1050e1b72034c02d095e01541238593114e00541e7858c80ab01a402a8aab005901a6015802d00aa0e8c18d8069111a07341c1892d03ee14c428a406980560cdc02a405d8faa13aa02ac02d00aa1f6c3dc84cf09e600ac0f9817b12da03643f14055805a015401581f30241015602a81f3005a05ec25789d7155e129402e815916310176591802c80ab015452e8055049e086c00983210112035401683cf001612942578015148602cc200844f01be119423189b70206044202ac02d00aa09344f2878d093607dc0fc88a7002e0ab402e82bc80ab01a402a867e80bb0bf446a4055882200b2017c4f708b228f41a0802f032a0422016c02d04621f3c016c05d048e02b4414816502b212940fa802d0efa1f8c49d84b913f2030402e80ad012a027c016c05d048e02b43f18aa103ea00b402a8863086a02dc10d80090f5e0b3c22582ef020a012415140b7815a01745508055022600b421a8863048e20a40b281590fc607d405b87cb142e023c27c82cd017502de056805d15420154089802d10c6091c414816502b2164c3d7844b0476285c1d7885480ab01740fa888d00d21b3c02e80ad012a091c550882902ca00b42c9879500a90256123882902ca2a840fa84b304b6264404a83a0815b02b4016842f005601740fa8247094a164c4538795041e004c0e380fd098502b603486ce81532bf400b409b89660f8a037c44900d901760348658805b00b40fa89e50f8a01bc0ac8ac700de06cc016c02d00561f94037403191062b6a016c7cf00d219fc037824f094a00b4018802b03e6224c41480bd015a0564137403180de00b429282d9043500b6037824f00d212940168031005607cc4fc8893105202f405681590d0a12b432e805d057900c6037824f094a026c01880a9005a01a43e781a0815301bc05487e5005502a6175806e805b00b4037c4a5022a07d43e2815902ce059450b806f005602a425c877d016e03061eb882f018102de037802b013e02a6054806f005601a41f9872481530454037802b04761f140b2815910de091c25280b708562adc054831d08960ebc2ce40b780de00ac08a87c502ca056450b81f5048e129405b80dd095a25e426183d301ee269c12c885281bb08e405bc06f022a1f140b28159142e21bc2c980a907a60b642ce8389072606a456588ed099a106422880b680df04543e2816502b2285c0b3886f03ea1294037894109620e8c11580dd07ad08ae1d184b102ca07d4252894d098501be3e7811504561f140ac81f5048e2794132806f13462b3c3e580f70aae1294034816704ee062c4b183a708aa0b4a13bc43f10420682132c11503ea279413281130591099608a87c502ca056416d8239845601a408a87c502ce0682115c7dd022b0454115823187e600aa115c11500d21a12109c17302ee222208ac3370229083618881c483b3212437341c586ee0ae208ac7cf022a01a433f41ab91561a5208ac9b90f9e045455781ab006219f403481a0835721b418441158f9e01a408a803104ee0b240d0c6d30d821b2434a86af0d6e2b74352419f8e0e1be41ab871282ff109c2108461114105e60bf8ac50529057e20686c882130e7c13240fd89221364210409b89ea21fa034c069049a057c107849b15420854218802b0212253c2578591144e28d441e80fd031a07ac40483a909e2026c1c2410980d22a84126815f1151036e00b893b011a0d32044c3a901b500763e9801d038501a6320806901120e6c215814d0056032625b817b0f1503061b58a208177200c1c1408981761f7410680690176044c04481f3048e1f140ac806f10de1f2c0478165002e02840a880930bfa291403a82a905820af41aa82830fd502ee0608089041a2a940b981770176) (ReplayFast.packedGroup 6 0x66089814f038206d4049816105ba03340d7836b107626840ed877701862c0c00c89b30f02012c02c41c1829e10f408981b5019a158c25c83551076034c4d081830f6a030c0b981c9031a058446c89b301b6049403a883f0382070c4898a53090617f420e809083870f6408981b51342030c25c8355029e20ec0c1817301a607240c6816101b603344d987b501260b740e182250101072650081d48103030c0d7816111b206043a489b30b0615c442c8a950ebe1da43b981c905f202020eac08712c9070e4898112829f0f6408981b50126070c0a7802e83870d544d080c3004a0b0a0dac585005e055c4fe414f82a222ba089c113036a1aa404984bf03d6070a089c1b50126053c0498112836b28543f68387005d01460288299160d04be3f384be8253098c1b041019342034c0588101025204bc1b580cd03b612e40ea807507e206d41338a9c83b7140415581da83d715e42af84c107b5074e4c385ec839f22bc10485068387024c35484bf0af20f6434c8335130e1a9c41b869682cb05943bf85cb1271060e06981651272021c0c1419d833a05dc0e2419d8fee13dc259843d06ee275c40884fb077604d4145839d118e074c451883f05dd066612d88f082271aa425f85790abe0f6c1d6811282cf059c34b4165897200ac4d089d711b1053e0178151029b1aa445740cf80ea098c0674115800e03bc05389b6809310bc1778421100a012447d410b892e0bfc0778a0a82130ff421040df839a1672063c0ed014e042a02dc2d110bd015e02d878e807b00ac06f803d081e104c02b84bd0c6a031c3cc40df80ae12f401581090c5a04541ae835b01be18a208ac0570fda12f40158629042a015c1d6814e8213015c10a82f701ff12f401584ee81bf16140fa40c7879a111c3ce409f885e09240cd81c300a2012c0b28995033a09e42d4809f05961092054c6b90d4e045444786b080b7068c0ce402185a22a5c3d484970041015e0158627097a015c02d803c80af00bc0a884bd09de015c3168ae1115e18a41ad84a3018d015e02b8233124212f4277821509ee02a421881a10c52128c42186248153248402b802f0466201c0e785c880af12f4277802f02a2015c31680a90c6a066425184bd0c5a13bc0a8870506b6031e0fa84b106261f044a340a9842a0f742a9857f097e1ff43104057897a13bc10a802f00ae05840ab82db0bd5015e490802f100e07aa017c00f005e1a340158057005e003c06380a9012616c435585fb0d660d6c25f86c30af2160432886bd096614cc28f855903f6096c52586130f121afc34e85d311ea0c541fa82e2818f00bc00780a90d7a003c01781f70d8502a6007802f0ee100360b9800c80af00ac007802f00ae1dc40fd8b1710b5015e0078651005f00ac063802f00ae2c8c05480930b5a1a2c2f986890d1e0d6c25f85790abe147c309868706e2037c349860d1629037e0c681ed0f2605542e740c7805e042402b802f01a6049c1b580cd097202a404986870d160d7446083b48153015c017869709ee07e202bc02b005e024c02b80a9018e037c0a6835b0d6212cc07f864c829b1ae4259864f01ff251c12d817311e1037e017809300ae02a4063860d12b1031e3548199109a22bc34d8155097e044c2bf80ff0a0a037a054c02f00ae034c4d087b515460534511884f018e02e415588a501510536017805706d612f40a6896714f906662fc8ae10be90536017805701a6049c049884d115e1a6c2fa8155035217444a986a280af00bc0cc814d00ad07e60e281d384c205dc46581d3030507de27b81c500ca07ca02bc6d106de220414e828d0b06151c1ea80570cb50536259814c8333066401741f38fee12cc04f84e911960e7415a419983be059e015809302ce18fc3534167909a0d642fb81a10b5d05362518315068e0d8a017c215097a00ac017805b8826103c31a827508560534277402f897a00ac576802f0c5a08545708629033208cc02d801d0c49016e25e802b15da08cc02d8635061e17240aa874a80b7169c0c681ed00b6059c2e44199805612f4017862d15da2b84314821503e606642e3801d0bd5066625e802b0c5a18d418785a515c2066414183db0a820b920f9c4bd00562bb42d2818d03da016c0f5c5c7039f01043a340df8d46192c06f85d0833323cc2fa40ff8c9624d42e8402f8056085425e81cf15da07cc1b7802f0466169c277835f077e139c079809f0632238c05080b9024e0c340cc85c902aa0104293402f897a00ac0f9836f0c6a2bb4277835f077e139c079831911c6028405c812701fe09d4017821081ff0dbc1df8325042a169404f830d0332171c02080ff0a3214ec58a828303d507ce01584bd0c6a2bb40f9862883eb18ac2fb41f3882621341aa802b097a1654277402f842a007401741eb86da17d20e7c215080e13f41bb8a550ad5071e119827c8213042447741b782aa1cfa0d9c155115d06a62bd8a6a8343029415240d9915e055406c4197918a18441438608810311dc040419586ee21f20b3c15500821dea060c4af018105961e98860828f159c1ef4109828e288a022c02b0ad10086022879b0f0d0076010801d10e1037e53a847c81b317842ed8ae10bbd003e0078b2301bd003e00789eb001e262406f84a10212034c0c483e9031a05dc24c849101b207c2007c00f02ca23a414f843b1016)) (q (ReplayFast.packedGroup 6 0xb4487806d03de04cc094809b124e1bbc06582bd05160a642c1402d911600ac001808d050e181c2ec802d02aa197c01989870b71023600186030966000c04f80fb011a2c34056409f800605544dc85e48113000c045803511161a92025c0351116022c001804b00a21a9438c808905060a1c34a8b27103902260f6818d02a203ec1ab8710809700d444580030e32000c04580350056222c04f804b0192022430140c991160a0c14380c9086a1e9a064c0030d29022638885e906ae055407d404b800600d444580c90e4900fe0f6817b0fe205840c2403587e6012c001808b007e02243528289043208dc3648503081a143c01a873c8113000c369403f87e612dc0bd89d700960a0c01f808b00a2298c591855510460d440de81f102a20b0c1aa809f0112000c071802b0173180c01985c481130bb404487e8813f000c352408985e6134451283810fc1012e1f980030d6e022c01f80890006039435280b9013e002c4d0800d0142012c0a8832b07bd027e001809f162a15942a5832706ae02b404680b10e21027e0cf80fb02a21c7c33d809f0e3902e6015808b00061a9405c89a1014203a430f840d01cd02e60018101081a2c5407385650a960c9c05c8357015a096c03085bb01ed04061cb819f01f503960288a631646208c1a88151096a1a9401581470a5603ec1aa80f701ca028410540fb91660f7a044c03f011600ac00186230dfe0224074c9a10142002c00685290096054410540e786560f6a044c0030dfe1bac19385490aa6000c1ef80890bcd00fe045800307e606ac1f9808b007e014401583d901ce03a44d0836b004903a600186a501d2103458a85650a960c9c07b802d011a02b40d080b1033607ec58f85c481d3000c36440e780060fcc044402585861b2c01240898e4e1a0c0588720807f022c06c891300060fcc01f81d90112039c37086af0d4a2b7434a403f92260fcc001802b01ce03a40cf86eb081a2c542ae85670a8614ac056825b014605c41fc84411196133c4c785d7031e03dc0aa820b0372028401f859714f103de30c86150c1d03a607480f707be15942a583270d4903de1cb8b150aca152c19385dd0c1d03a638b870f0dce1bfc2f389231535039e1f980e394721fbc33f40b981721c4206cc00307e61b5a05cc3570e01028e25981988117028c45a80b9011608340fe830c80d70dc44a38107002a01aa051c0a3128e055c57840b183f6096c3c440ab82ae2bd2051ca150006022c05180b1017202ac11784b3128e07f40b981a7045202de12d867e81630dc44d080b681470dc4251817b126e155453181291046258c1a882c301ca038c197829d1025022e4cb80030dad02060aa8602805f05ec4b6401b896e05ec4fd401983e611aa001c02b07b200640018005005e006c4648037819a0d9c07980d3025a05940bb807507320abc1a5401b8032000c1ec8005012626840508913097a29f4283801a805f000c011c00b0019006e2fa81b30ba1003606684b913420dac05380b1002e24ec155834e801707f400640058b0a1f7c56f84b912fa00ba001c02b0046001400c809304320204001800b05060a641458583041a03a44ac400b86ee0b1c15d84cd15ee283440883bb05da002c4ba40038d5212fc2bc85770abe147c2a780370bf2163c2fb85c70b1608d42fa888f0a5a21cc1ee801b0bd60a140a980030146022c2d2838d145a051201bc6a9097e15e42af803707b9020601180931646054404083c10299020600c8b2302a2008c00283d90102035e5318823096e05ec4eb8b2306ee13ec15982c1050227fc1588273027e2ad423640238fda00160158093000a008c00c83770b2a03a425f85790abe0f7401b85f512ee17ca011c02b00460544040c6a9012622ba011c02f00321aa404984bf0af2157c1ee803701261aa400c802312b2074c14389870bdd00de0aa81cf0ba1008e35484bf032e1aa406c4005800a2334002836f0ef200bc19d830d0286008c242856b025a04d40be81948047001401b8779005e0dbc19d830d03fa04f4040813f028605442518093116a028418a88f300460a0c122823f07c2039c110856501e6038c28d8257024e03dc07d85c08047001400c8779005e0dbc19d830d116a008c00a831511e6235450683d9066100de002801905d2094c0f484cf005e0dbc19d830d027a22d45038257006e035c1e140058cfa001205bc8c301c9008e1b884b7094605ec2aa8a6313ae208c1a88b24800b00140a880b6800b02dc1b88877012600641ec83710142008c0b78015028622bc161800509660f742b3852b0416186c1ad8616803300ac00c40b7942a00ba00cc01900a312dc0bd89d70aaa231c59140198032077c028408f821a247c1bf894280a3006402883770062247a040c4b3038a09841144051803202041bb805109f600c456d828b016e06240b9808f0f8502de040801906ee00c427d828b118e023e0628a1d01c10206017816102ae006418681670c7e006202cc03115b6226c160401982260404089809307b206d40a781c10032244c0f684b906d620ec06989a1031a1dbc0618b0311b20584241858310a202dc04789690836046440d4019829e044c0da804b0126044c1ec81b5029e00640b082dd019a0dac41d80d31342060c0ed846f010100660a78113036a0064025c36b1076034c0c181c90319) (ReplayFast.packedGroup 6 0x2b410a40a18006085401584bd081e104c050895700d902b601580130bd5023e015808e8137016404d861c815700f402c40a9802e265451b4087810e276a053c4130d91029612882908147092c06340a1800609d204fc00309dd027600186268137000c48c4099800603fa04bc4d50139024e250860a800b058c002800e811f12f4042c0030c59020e0018aec80ff12f4036c0030c6901ae09c819080d3131407b4061800600ac3144053800600ac31640058526014c1288005014e043a02fc46703ba1ec435a405b800618a202cc0030ee1014600181f50d5d01262978414807f050404b4039800600f201bc003042900be0018798804f04fc0d281bb139a11342158480804704fc015816e8033216424c8a968027092c168805b145a074424b8048801b0044003816e800700ac001400b94e61aba002c15d002e05b41504003800a000c2d0800b00460032005c0050006002c0b188e90109002e0028003086e07b400684b9019a002c01f836b1342034c0c680370186058446c89b301b6009c08b89f51096148404184dd0ac22a52001c00d003200140178013005e024c0068003001600e44d080d30d7e1acc3468037024e1a741ae81a880730034005802f0126000c10f89a10d661a74050835d0a0d00be002800d005e033421d8163134a0dac1f6818d004e274a01bca23055621e2017c0030d820da4006c02f000a0034009c16300250036001800d0d8a1b0a017c02f001a24ac002402f801a222c04f4013943e003a006c005001a10ec0b183f315a225444d2800f1462031400989d0804f12a40708117014e04da009c0b70dad00360028003001a1b0c0288058801b000c35f83f3004e0034002800300a2004c3558003000a06bc01786bb0d3a027c04984bf0d1a15e42bf8581061e14cc2828559007211ec23e88f5076e1114221807f071e166402f402f874a0d5c37a4027942a003400280030d8623cc4a3829d00da01aa006c005000600340ce86c2801b001421e8003001a014c2a886b30156024c354812f0d3900361f980030fda1b0404985b10d521a7428380a50bf5001600680cd000a0d9c00580f313fa009c0888036804f00140068019801627f4066836701e627a401b84f700310036006800500c200bc013800f02b605a41bb8a17058200c456d83010705018600283770b2a02e2013c005000618ec27d82990516160c10686c2801b009c00283650019009e00684a1004e12dc0bd8b23078a0d0a013c00500b200141ba86d6801b001400183790d810016001800500c2023c25c86b30652002c06680d306d600342508433139601a4433822d1546009c06481c90f7617f429084db10f5023e030800500061acc21989cb148a023c27a89bd02b1023e047800500061acc4c5869b0d52024c25f85790a3e0c9c14187bd0da1018603084a10136023c0308005131600bc04980990d521b4425f85790f7a0a0c09086f280c30014009c0030d650016009800500c20eac51589631372121c4d1865480c3004c00284f5079612cc05f8060800b004c05180050942002c066810501a60dac1a8818d02d2102415585cd0586283c4b440058146004c04780030ba6001400580cd020a034c1b589a1112a0d740d283510c6603740d840a3811e01840178061002602660ff80990ca90186009808f000617ec00180930d560d6c25f85790a3e000c328825b014605cc4a380610d3a184c2d840138172032c2198985015202b40348012815302e40658433011e024c35889cb134a262c062835b097e15e428f81cb0151032e06580b90f921b42065c08f0172024c35886d506b612fc36885790a3e1ef4141829705360c9c07e86d8805f128425b8555125e234c0bd83c5005e003a05cc0030d85023e04783f30d6d023e04780b901960f2c27a83ab145601d42de80aa819702e404780ab086602b40348985002726942fe8007002603444d980c981a6003458240b9811e02e425983cb09ea02ac05fc433139616f44d289bd019d02e604783f3015610cc4d2898b0e4a23a43de8151052e1c4405c8684811f023c1f9809f0942026e25c80d3001603341b589a1001a1ed41a8818d02d2102449d82ab0fc217c44b4408f815602fc259808f017e02ac0ff83f30cfe0266259809a805f00bc11485cd0132088205fc0ab017e0fcc35783f30e4a02ac4c583f30f7a23a41e3842d051e0a5c0a8815b0b9a032405cc70106ae02e412581148193222410989cf031502fe25b808f868a2c8a034c433130a12841e3808f00d102b605689ba80d310cc4c288e90b5601a44e340ad82f605a43f840058006001434e40ab87e6027e00186c0813707ec12d89a30622133c50d408f83f6009e1f283e7004e1df2046c43105b2042406f403584a200d2045c5bf014a1bea044c95d121901b60fe80aa809f02fc480833880970a6402782f08043057c36940038042000c34880d8806b0ddc02540038042022c1ec80350006077c02cc4f709660ddc02c400380420dd40018684809704c4029808e806f2c7401b40358056014459184fb102a0f0406b402d82aa00ca010c035011600ac1ec8a45005a033400581871342034c1b5800d01862a8c0c181c9031a2aa45818633113e26cc21b811913ea137c133802509060084238402d806a012c27a802d086e2522016c08b006a012c27a84b30112))) (q (q (ReplayFast.packedGroup 6 0x1b2003c007007d01860a8815511d20112005c4930666002a02fc7cf1372005202ec02b0079016601b85890029001600286c880ab001453c4051800a1962025c0050da500f60028602807300142eb4037800a1b5a01ac0050b6900960a289930089005600286ce802708f449e40058006004c25e8045042a22140024013806e000c0098215007a000427b8251004a22340598015042d00960018037007a004c25e8a6d02620ddc1ec807f15ae104c3bc8061006a027441b802500a100de01b808f00721de4002c005013100de01585c70006252a00ac13114fe2ab40b5824f006e00544b8404982620ddc0248003024501261c883bc808b00ac04d40438d621f3c05b40018002029201fc001012d00de0008ab6805f00044214029800220ba010c00109ad00460158082801b00044bd8044800300040068a52800300340c580110002000c3d88021001a134c26881bf0942132c24f84a50136023401e87b700250086008800300520084395402989a200043d8848b0946001402f842304290086250849f094a0082008c003027a000424584890996127c26887b1140605e421188be80031ccc008800d00521d6c239876107fe003401487370eb60af43ab82f500fa0fbc407880104d60004136850b0eb2144c1738741001a128425184a502ea06344ff8079035e0b74021402987de003425084a3094a00bc03d803708ea11e43b683ff0ec60af40ba818d13fe06bc01485090a16148c28982fb0ece09c41738079054e1d0a01bc02f07de1294014807f00921442017c73908f20042016c40d014d008604086c0801b1234006802106020c1c1c14021804200dc016800c80430034010802d805a122c2688a4e805b123416b83828043003424484cb00420c1418184e900d10086006806700e6127c01687bf061607c448181af0d920084481873b0ed21dcc3b2877507ee14243a885750302012c3a6806b0ea90086250849f00421b02016c48d0705008624f8020801b122c244848f09a20034520837710ca00b401780631062078c4048054805f00341bb84cb005d00b6006837710ca2904265802d005f2c040f3402d89161224265849f09a220c403881e30115003624484cb093e12940488963001a017402c808700220214252849f071a12841d8809b071a132c24f84a3081a1b241a0802c8023127c252806c801b127c25084a5007e127c0488963094a024c006800300da1cc409d87330e5e11cc39a400d800602440f38489099613ac25284a3005e128424784d3091a02ac08d80d504820e24008800d035a2094037802c8157127c3968729043a18da049c49f0dad024624484cb0122052402c4091824a123408e8384811b127c2eb402f93d200ba045c4eb0e4901a624f8724805f127c25084a501361ccc24f84a500ba1b24017840d00d90176251800500b3127c252809e80ab08a410a403f8026026a017c36b005e29244b1402f949a1e8a016c98d000b00dc002803f097a18fc046802b005a021402d806d005e0d7449880550af2147c1ae8326805b00b401b80bb085a000c3cf88bb027e0a7c45b8163012500fe0158003015500160018215000a18fc009802b14c20162007c201162500160138003042a0014007803f04961f3401684a1078e05a408f89951485003e31f80130056003c02c403f8006085400280ed005a10b44d24005805618fc0098059000608541e3842d000a00fc168817f11cd00fe0138003000a085421683c70942003c0bf82d905ae17340ad816901de024401f89b7099e01a4356805c80d308544fb8461062d00b631f80130115009e31f800b894e018401580270026016401584a7095e002c0138069005a15e4259821500aa048204ec02b013901a6013801309660854253802b00d2022e015805880d30234036402d926200ba013c027016a00b2013c4a70d6e009c016c4a70d9d009e01684f5095e12cc248844913e610ac21087b105ae14841b981ed101a0ea440c85a9004e0622016c0b9015a129c25786c9001602fc060802d018a1394034808b0e36030c36f408b81161b8c0958720805b129c25786c9005a031632f80c30d0500b625384af0d9200ac27280c501861b7c2ec802d0b71031638d85c30bce00ca061cadd0d810306253806080d3124424a8068817f028405f80ad0016129c47481510182139432c40c1806616d205fc00b017e0c9c2a4853f094e1244518867f09ca1b8c39085e50b7e0c3c17240bf850602b400587bd094e12441f48151006616fc272867e817312c425380b78056014205ac49109261e742708854815b00ac253860280d31e2427187968017129c00584b1094e00ac03484b3038d002e258800b094e1ada01fc02b007e26aa02bc24b00ad024e208820301250286353802b0f9e016a046c449145101be51d84d10181005621880ef05fe03ac00a81030119012e00187b08033066c21887a900320e2c2124013897a000c01e8215013200ac0508085002601443ef805b15c22afc04e4013813200ac25e80850006028410a803d067a0d6c25f85790a3e02d402d832715c20a0c04e842f0096004c16882f10216207c0bf818d00de1e82047c02b097a027c056808f005612f400180a1007a02dc02d87df00a20d6c0d940b786ba06ca056c4bd00560284001803d011e02b404e8ae1142a016a056c003007a) (ReplayFast.packedGroup 4 0xe8c55e8014800b00142168020800b00840028007017a21ba003c00100920024002824b013e03c401f8ab9009a009c00383a711fd001e266841712090016125800f00020124004801700ae001c0108005009e03c412284190036004a00bc00f000a001c0008021009e092c2aa82ad002e18bc009c93f0bc6004c44c88bc802f08fc0a58268800f003c00080490012008400283cd009e01bc25781a3000e005c0148a34801f00040248009023e2652002c001049600140118875000a01240008009049605bc078800e800b01240008009000a10ac01040058f8a01b40008005009e0114023803d0496055407889c30111013e0248a93004100962668001085e0092010c0f10496008402c8063002a003c07a804f09360c8c1208245002e075c07c404f849603d400783850772013a031c393120a0b5c00a405980020024031805905ae24141c4830b0129018e12581e5048a090c24c8a5680b3000400480f50496003c47f804f9572028c00b404d8496079456a4047800200e201fc24b01e20c541c4800f009e0b640574001800200fc026825f04ba092c07883a7008d013612580f1070a0734190804d015100fe01f81930002092c078824109360e141d383a9008f01d402388ff021900fe12580f10485000602480150002016427f402d805a)) (q (ReplayFast.packedGroup 3 0xe4002863f0086014c1ab80610065000e00a8003086200dc028800105a20064017400780a200840128001006d0016003800180a200ac01e863f0056021431f8001006a001401c8005002218fc0008009008a055431f805f0096003c187831512fe0fac29e81b705ca003414183710015002600880410c7e0004002801500be007c025830f0e89001600a895100a2011431f843100be00ac0108591005a01142c8802b0162017c0368083010a0c3c00281e108fa15bc2af88ad1562054400e805a800b066c1248431035e18e43d5806500ee11a43ae874f00761d4a000c00500020022007c2070072015448480a0800f) (ReplayFast.packedGroup 1 0x41bd800106d21ee426382c10062124c5068382800300dc00187ed0001000e003801500ba028401a8003006e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16684 : (runProg 6 (evenMask 217) (s16684,get4 s16684 0) p16684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h54 h61 h64 h69 h76 h84 h96 h100 h104 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u61 Z3182 61) 62)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16684 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z1279 121),(R Z2660 u116 116),(R (R Z5349 u32 32) u96 96)⟩,⟨(R u7 Z344 7),Z1706,(R Z2926 u116 116),(R (R (R Z5583 u29 29) u53 53) u63 63)⟩,⟨Z679,(R u71 Z2016 71),Z3318,(R Z5788 u63 63)⟩,⟨(R u84 Z997 84),(R u109 Z2339 109),Z3863,(R Z7032 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1379,(R Z2766 u125 125),(R (R Z5414 u53 53) u63 63)⟩,⟨Z440,Z1757,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5613 u32 32) u53 53) u96 96)⟩,⟨(R u71 Z748 71),(R u121 (R u109 Z2126 109) 121),Z3534,(R Z5869 u53 53)⟩,⟨Z1064,(R u109 Z2438 109),(R (R Z4462 u32 32) u96 96),Z7631⟩⟩,⟨⟨Z267,(R Z1496 u125 125),Z2825,Z5470⟩,⟨Z485,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R Z3118 u116 116),(R (R Z5641 u32 32) u96 96)⟩,⟨(R u65 Z845 65),(R (R Z2212 u41 41) u59 59),Z3677,Z6058⟩,⟨Z1126,(R (R Z2504 u104 104) u110 110),(R (R Z5053 u53 53) u63 63),Z1126⟩⟩,⟨⟨(R u71 Z319 71),Z1597,Z2866,(R (R Z5541 u29 29) u63 63)⟩,⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R Z1945 u46 46) u54 54),Z3254,Z5745⟩,⟨(R u84 Z902 84),(R u100 Z2270 100),Z3778,Z6530⟩,⟨Z1182,(R (R Z2586 u54 54) u58 58),(R Z5297 u63 63),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u28 Z1302 28),(R Z2664 u116 116),(R Z5372 u63 63)⟩,⟨(R (R Z386 u68 68) u104 104),Z1732,(R u121 Z2949 121),(R (R Z5599 u32 32) u96 96)⟩,⟨(R Z700 u110 110),(R u71 Z2022 71),Z3351,(R Z5810 u63 63)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),Z3881,Z7259⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1389 u92 92),(R Z2771 u125 125),(R (R Z5433 u32 32) u96 96)⟩,⟨(R u76 Z469 76),(R u100 Z1792 100),(R u121 Z3046 121),(R (R Z5618 u32 32) u96 96)⟩,⟨(R u76 Z785 76),(R (R (R Z2159 u41 41) u46 46) u58 58),Z3569,(R u61 Z5887 61)⟩,⟨(R Z1073 u69 69),(R u109 Z2443 109),(R (R Z4975 u29 29) u53 53),(R Z7830 u116 116)⟩⟩,⟨⟨Z288,(R u126 Z1535 126),Z2853,(R (R (R Z5510 u29 29) u32 32) u96 96)⟩,⟨(R u76 Z525 76),(R u109 Z1899 109),(R (R Z3123 u92 92) u116 116),(R (R Z5645 u32 32) u96 96)⟩,⟨(R u65 Z853 65),Z2236,Z3712,(R Z6342 u116 116)⟩,⟨(R u7 Z1139 7),(R u121 Z2541 121),(R (R Z5209 u32 32) u96 96),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1604 u96 96),Z2873,(R Z5549 u29 29)⟩,⟨Z626,Z1960,(R Z3258 u125 125),Z5755⟩,⟨(R u84 Z906 84),(R u100 Z2276 100),Z3784,(R (R Z6682 u104 104) u116 116)⟩,⟨(R u84 Z1215 84),(R Z2610 u116 116),(R Z5312 u63 63),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1337 u92 92),Z2671,(R Z5381 u63 63)⟩,⟨(R u65 Z421 65),Z1743,(R u121 Z2955 121),(R (R (R Z5604 u32 32) u53 53) u96 96)⟩,⟨(R Z704 u110 110),(R Z2053 u36 36),Z3357,(R Z5816 u63 63)⟩,⟨(R Z1046 u53 53),(R u109 Z2428 109),(R (R Z4318 u32 32) u96 96),Z7518⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1393,(R u126 Z2807 126),(R (R Z5438 u32 32) u96 96)⟩,⟨(R u76 Z477 76),(R u100 Z1797 100),(R u121 Z3056 121),(R (R (R Z5624 u32 32) u63 63) u96 96)⟩,⟨(R u76 Z797 76),Z2177,Z3613,(R u61 Z5943 61)⟩,⟨Z1077,Z2463,(R (R Z4985 u32 32) u96 96),Z1077⟩⟩,⟨⟨Z292,(R u126 Z1546 126),Z2857,(R (R (R Z5515 u29 29) u32 32) u96 96)⟩,⟨Z535,(R u109 Z1905 109),(R u126 Z3204 126),(R (R (R (R Z5649 u32 32) u53 53) u63 63) u96 96)⟩,⟨Z864,Z2240,Z3719,(R Z6442 u116 116)⟩,⟨(R u71 Z1163 71),(R u121 Z2548 121),(R (R Z5237 u32 32) u96 96),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u65 Z1692 65),Z2877,(R Z5570 u29 29)⟩,⟨(R u109 Z635 109),(R Z1975 u110 110),(R Z3263 u125 125),Z5772⟩,⟨Z917,(R u100 (R u76 Z2283 76) 100),Z3829,(R Z6702 u116 116)⟩,⟨(R Z1232 u96 96),Z2619,(R (R Z5339 u29 29) u63 63),(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1341,Z2749,Z5401⟩,⟨(R u65 Z428 65),(R u100 Z1751 100),(R u121 Z2962 121),(R (R Z5608 u32 32) u96 96)⟩,⟨(R u71 Z740 71),(R u121 Z2119 121),Z3454,(R Z5852 u63 63)⟩,⟨Z1056,Z2432,(R (R Z4445 u32 32) u96 96),Z7602⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1476,(R u126 Z2815 126),(R (R (R Z5442 u32 32) u63 63) u96 96)⟩,⟨(R u76 Z481 76),(R (R (R u100 Z1865 100) u104 104) u116 116),(R u121 Z3060 121),(R (R (R Z5637 u32 32) u63 63) u96 96)⟩,⟨(R u1 Z817 1),(R Z2187 u110 110),Z3665,(R (R Z6010 u68 68) u104 104)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2490,Z5010,(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨(R Z296 u69 69),Z1591,Z2862,(R (R (R Z5519 u29 29) u32 32) u96 96)⟩,⟨(R u76 Z576 76),(R u109 Z1914 109),Z3242,(R Z5716 u63 63)⟩,⟨(R u84 Z892 84),Z2245,Z3762,Z6510⟩,⟨(R u71 Z1171 71),Z2560,Z5266,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u65 Z1700 65),Z2897,(R (R Z5577 u29 29) u53 53)⟩,⟨(R Z646 u69 69),(R u7 Z1987 7),(R u126 Z3301 126),Z5781⟩,⟨(R u84 Z950 84),(R u76 Z2287 76),Z3859,Z6955⟩,⟨(R u121 Z1271 121),(R (R Z2635 u49 49) u59 59),(R (R Z5345 u32 32) u96 96),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z1280 121),(R Z2661 u116 116),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u71 Z362 71),Z1712,(R (R Z2927 u104 104) u116 116),(R Z5584 u29 29)⟩,⟨Z680,(R u71 Z2018 71),Z3319,Z5796⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R (R u109 Z2342 109) u110 110) u125 125),Z3866,Z7221⟩⟩,⟨⟨(R u65 Z69 65),Z1384,(R Z2767 u125 125),Z5415⟩,⟨Z447,Z1763,(R u126 (R u121 Z2997 121) 126),(R (R Z5614 u32 32) u96 96)⟩,⟨(R u71 Z749 71),(R u121 (R u109 Z2128 109) 121),Z3545,(R (R Z5870 u53 53) u63 63)⟩,⟨Z1067,(R u109 Z2439 109),(R (R (R Z4466 u32 32) u63 63) u96 96),Z7639⟩⟩,⟨⟨Z270,(R Z1497 u125 125),Z2831,Z5471⟩,⟨Z491,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R Z3119 u92 92) u116 116),(R (R (R Z5642 u32 32) u63 63) u96 96)⟩,⟨(R u65 Z847 65),Z2220,Z3696,(R Z6082 u104 104)⟩,⟨Z1127,(R (R Z2506 u104 104) u110 110),Z5054,Z1127⟩⟩,⟨⟨(R u71 Z320 71),Z1598,Z2868,(R Z5542 u29 29)⟩,⟨(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R Z1948 u46 46) u54 54),Z3255,(R Z5748 u53 53)⟩,⟨(R u84 Z903 84),(R u76 Z2272 76),Z3780,(R Z6634 u104 104)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2596,Z5305,(R (R Z1203 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1313 u25 25) u30 30) u58 58),Z2665,Z5373⟩,⟨(R u1 Z389 1),(R u100 Z1739 100),(R u121 Z2951 121),(R (R Z5601 u32 32) u96 96)⟩,⟨(R Z701 u110 110),(R u71 Z2023 71),Z3352,(R Z5812 u53 53)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R u109 Z2347 109) u125 125),(R (R Z4261 u32 32) u96 96),Z7262⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1390 u92 92),(R u126 Z2800 126),(R (R Z5434 u32 32) u96 96)⟩,⟨(R u76 Z470 76),(R u100 Z1793 100),(R u121 Z3047 121),(R (R Z5619 u32 32) u96 96)⟩,⟨Z788,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3570,(R u61 Z5899 61)⟩,⟨(R Z1074 u69 69),Z2444,(R (R Z4978 u29 29) u63 63),Z7831⟩⟩,⟨⟨Z289,(R u126 Z1536 126),Z2854,(R (R (R Z5511 u29 29) u32 32) u96 96)⟩,⟨(R u76 Z526 76),Z1900,(R u126 Z3200 126),(R (R (R Z5646 u32 32) u63 63) u96 96)⟩,⟨(R u65 Z854 65),Z2237,Z3713,(R (R u61 Z6383 61) u104 104)⟩,⟨(R u7 Z1145 7),(R u121 Z2542 121),(R (R Z5231 u29 29) u53 53),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1659,Z2874,(R (R Z5550 u29 29) u63 63)⟩,⟨(R u109 Z629 109),(R (R Z1971 u104 104) u110 110),(R Z3259 u125 125),Z5758⟩,⟨Z907,(R u100 (R u76 Z2277 76) 100),Z3799,(R (R (R u61 Z6683 61) u104 104) u116 116)⟩,⟨(R u84 Z1220 84),Z2611,(R (R (R Z5327 u29 29) u32 32) u96 96),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1338 u92 92),Z2677,Z5383⟩,⟨(R u65 Z422 65),Z1744,(R u121 Z2956 121),(R (R Z5605 u32 32) u96 96)⟩,⟨(R u71 Z733 71),(R u121 Z2112 121),Z3373,Z5845⟩,⟨Z1051,(R u109 Z2429 109),(R (R (R Z4370 u29 29) u32 32) u96 96),(R Z7562 u116 116)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u28 Z1398 28),(R u126 Z2809 126),(R (R (R Z5439 u32 32) u53 53) u96 96)⟩,⟨(R u76 Z478 76),(R u100 Z1799 100),(R u121 Z3057 121),(R (R Z5632 u32 32) u96 96)⟩,⟨Z799,(R Z2183 u110 110),Z3620,(R (R u61 Z5947 61) u116 116)⟩,⟨Z1079,(R (R Z2475 u46 46) u64 64),(R (R (R Z4987 u32 32) u53 53) u96 96),Z1079⟩⟩,⟨⟨Z293,(R Z1547 u96 96),Z2858,(R (R (R Z5516 u29 29) u32 32) u96 96)⟩,⟨Z538,(R u109 Z1908 109),(R u126 Z3206 126),(R (R Z5650 u32 32) u96 96)⟩,⟨Z871,Z2241,Z3756,(R (R u61 Z6475 61) u104 104)⟩,⟨(R u71 Z1165 71),(R u121 Z2550 121),(R (R Z5241 u32 32) u96 96),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u65 Z1694 65),Z2884,(R Z5572 u29 29)⟩,⟨(R u109 Z638 109),(R (R Z1976 u104 104) u110 110),(R u126 Z3291 126),(R Z5773 u63 63)⟩,⟨(R u84 Z945 84),(R u76 Z2284 76),Z3830,(R Z6710 u116 116)⟩,⟨(R u121 Z1265 121),Z2620,(R (R Z5341 u32 32) u96 96),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u28 Z1346 28),Z2757,(R Z5402 u63 63)⟩,⟨(R u65 Z430 65),(R u100 Z1752 100),(R u121 Z2963 121),(R (R Z5610 u32 32) u96 96)⟩,⟨(R u71 Z742 71),(R u121 (R u109 Z2121 109) 121),Z3456,Z5860⟩,⟨Z1058,Z2433,(R (R Z4446 u32 32) u96 96),(R Z7603 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1485,(R u126 Z2816 126),Z5464⟩,⟨(R u76 Z482 76),(R (R u100 (R Z1866 u68 68) 100) u104 104),Z3069,(R (R Z5638 u32 32) u96 96)⟩,⟨(R u1 Z823 1),(R Z2188 u110 110),Z3672,(R (R Z6022 u68 68) u116 116)⟩,⟨Z1103,(R (R Z2501 u104 104) u110 110),Z5027,Z1103⟩⟩,⟨⟨(R Z297 u69 69),Z1592,Z2863,(R (R (R (R Z5520 u29 29) u32 32) u63 63) u96 96)⟩,⟨(R u76 Z579 76),(R Z1920 u69 69),Z3245,Z5723⟩,⟨(R u84 Z894 84),Z2248,Z3763,(R Z6514 u104 104)⟩,⟨(R u71 Z1172 71),(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z5267 u63 63),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u65 Z1701 65),(R (R Z2899 u54 54) u64 64),(R Z5579 u29 29)⟩,⟨(R (R Z675 u30 30) u46 46),(R u7 Z1990 7),(R u126 Z3302 126),(R Z5784 u53 53)⟩,⟨(R u84 Z952 84),(R u100 (R u76 Z2288 76) 100),Z3860,(R Z6957 u116 116)⟩,⟨(R u121 Z1274 121),Z2651,(R (R Z5346 u32 32) u96 96),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1282,(R Z2662 u116 116),(R (R (R Z5351 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z363 71),Z1720,(R (R Z2929 u104 104) u116 116),(R (R Z5586 u29 29) u63 63)⟩,⟨Z683,(R u71 Z2019 71),Z3335,Z5799⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u109 Z2344 109) u110 110) u125 125),Z3868,Z7224⟩⟩,⟨⟨(R u65 Z70 65),Z1386,(R Z2769 u125 125),(R (R (R Z5418 u29 29) u32 32) u96 96)⟩,⟨Z459,Z1765,(R u126 (R u121 Z2998 121) 126),(R (R Z5615 u32 32) u96 96)⟩,⟨(R u71 Z751 71),Z2136,Z3551,(R (R Z5871 u53 53) u63 63)⟩,⟨(R Z1070 u69 69),(R u109 Z2440 109),(R (R Z4939 u32 32) u96 96),(R Z7818 u104 104)⟩⟩,⟨⟨Z286,(R Z1498 u125 125),Z2832,Z5474⟩,⟨(R u76 Z522 76),Z1871,(R Z3120 u92 92),(R (R (R Z5643 u32 32) u53 53) u96 96)⟩,⟨(R u65 Z849 65),Z2222,Z3708,(R (R u61 Z6083 61) u104 104)⟩,⟨Z1128,(R u121 Z2535 121),(R Z5056 u63 63),Z1128⟩⟩,⟨⟨(R u71 Z321 71),(R Z1600 u96 96),Z2869,(R Z5544 u29 29)⟩,⟨(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R Z1950 u46 46) u54 54),Z3256,(R (R Z5749 u53 53) u63 63)⟩,⟨(R u84 Z904 84),(R u100 Z2273 100),Z3782,(R Z6646 u116 116)⟩,⟨(R Z1205 u20 20),(R Z2607 u116 116),(R Z5308 u53 53),(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1331,Z2667,Z5375⟩,⟨(R u65 Z415 65),(R u100 Z1740 100),(R u121 Z2952 121),(R (R Z5602 u32 32) u96 96)⟩,⟨(R Z702 u110 110),(R Z2024 u104 104),Z3353,(R (R Z5813 u53 53) u63 63)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z2401,(R (R Z4262 u32 32) u96 96),(R Z7263 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1391 u92 92),(R u126 Z2803 126),(R (R Z5436 u32 32) u96 96)⟩,⟨Z472,(R u100 Z1794 100),(R u121 Z3048 121),(R (R (R Z5621 u32 32) u53 53) u96 96)⟩,⟨(R u76 Z791 76),(R (R Z2162 u46 46) u58 58),Z3582,(R u61 Z5919 61)⟩,⟨(R Z1075 u69 69),Z2446,(R (R Z4980 u32 32) u96 96),(R Z7834 u104 104)⟩⟩,⟨⟨Z290,(R u126 Z1544 126),Z2855,(R (R (R Z5512 u29 29) u32 32) u96 96)⟩,⟨(R u76 Z529 76),(R u109 Z1902 109),(R u126 Z3201 126),(R (R (R Z5647 u32 32) u53 53) u96 96)⟩,⟨(R u65 Z856 65),Z2238,Z3715,(R Z6394 u116 116)⟩,⟨(R u71 Z1158 71),(R u121 Z2544 121),(R (R Z5234 u29 29) u63 63),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z329 71),(R u1 Z1672 1),Z2875,(R Z5552 u29 29)⟩,⟨Z631,(R (R Z1972 u104 104) u110 110),(R Z3260 u125 125),Z5768⟩,⟨Z909,(R u100 Z2279 100),Z3823,(R Z6686 u104 104)⟩,⟨(R u84 Z1221 84),(R Z2612 u116 116),(R Z5329 u29 29),(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1339,(R (R Z2691 u20 20) u36 36),Z5388⟩,⟨(R u65 Z424 65),(R u100 Z1749 100),(R u121 Z2957 121),(R (R Z5606 u32 32) u96 96)⟩,⟨(R u71 Z736 71),(R u121 (R u109 Z2115 109) 121),Z3375,(R Z5848 u53 53)⟩,⟨Z1053,(R u109 Z2430 109),(R (R Z4426 u32 32) u96 96),Z7598⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R u126 Z2812 126),(R (R Z5440 u32 32) u96 96)⟩,⟨(R u76 Z479 76),Z1805,(R u121 Z3058 121),(R (R (R Z5634 u32 32) u53 53) u96 96)⟩,⟨(R u76 Z802 76),(R Z2185 u110 110),Z3642,(R u61 Z5951 61)⟩,⟨Z1082,(R (R Z2477 u46 46) u64 64),(R (R Z4989 u32 32) u96 96),Z1082⟩⟩,⟨⟨(R Z294 u69 69),Z1553,Z2859,(R (R (R (R Z5517 u29 29) u32 32) u53 53) u96 96)⟩,⟨Z545,Z1909,(R u126 Z3208 126),(R (R (R Z5651 u32 32) u63 63) u96 96)⟩,⟨Z882,Z2242,Z3759,(R Z6486 u116 116)⟩,⟨(R u71 Z1167 71),(R u121 Z2551 121),(R (R (R Z5243 u32 32) u53 53) u96 96),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u65 Z1695 65),Z2885,(R (R Z5573 u29 29) u53 53)⟩,⟨(R u109 Z641 109),(R u7 Z1984 7),(R u126 Z3292 126),Z5777⟩,⟨(R u84 Z947 84),(R u100 Z2285 100),Z3854,(R Z6757 u68 68)⟩,⟨(R u121 Z1268 121),Z2623,(R (R Z5342 u32 32) u96 96),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u28 Z1347 28),Z2758,Z5406⟩,⟨(R u65 Z431 65),(R u100 Z1753 100),(R (R u121 Z2964 121) u125 125),(R (R Z5611 u32 32) u96 96)⟩,⟨(R u71 Z745 71),(R u121 Z2123 121),Z3458,(R Z5864 u53 53)⟩,⟨Z1060,Z2435,(R (R Z4450 u32 32) u96 96),Z7615⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1487,(R u126 Z2818 126),Z5466⟩,⟨Z483,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z3071,(R (R (R Z5639 u32 32) u53 53) u96 96)⟩,⟨(R u65 Z840 65),Z2189,Z3674,(R (R (R u61 Z6023 61) u68 68) u116 116)⟩,⟨Z1114,(R (R Z2502 u104 104) u110 110),(R Z5050 u63 63),Z1114⟩⟩,⟨⟨(R Z298 u69 69),Z1594,Z2864,(R (R Z5538 u29 29) u53 53)⟩,⟨(R u76 Z585 76),Z1924,Z3246,Z5736⟩,⟨Z897,Z2254,Z3775,(R (R u61 Z6515 61) u104 104)⟩,⟨(R u71 Z1174 71),(R (R (R Z2582 u49 49) u54 54) u58 58),Z5275,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u65 Z1703 65),(R (R Z2904 u54 54) u64 64),(R (R Z5580 u29 29) u63 63)⟩,⟨(R (R Z677 u30 30) u46 46),(R u7 Z1992 7),(R u126 Z3304 126),(R (R Z5785 u53 53) u63 63)⟩,⟨Z961,(R u109 Z2332 109),Z3861,Z6978⟩,⟨(R u121 Z1276 121),Z2657,(R (R Z5347 u32 32) u96 96),(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R Z2663 u116 116),Z5371⟩,⟨(R u71 Z368 71),Z1729,(R (R Z2930 u104 104) u116 116),(R (R Z5598 u32 32) u96 96)⟩,⟨Z689,(R u71 Z2021 71),Z3337,Z5809⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R (R u109 Z2345 109) u110 110) u125 125),Z3875,(R Z7225 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1388 u92 92),(R Z2770 u125 125),(R (R Z5432 u32 32) u96 96)⟩,⟨(R u76 Z467 76),(R Z1788 u36 36),(R u121 Z3045 121),(R (R (R Z5616 u32 32) u63 63) u96 96)⟩,⟨Z758,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3566,(R Z5872 u63 63)⟩,⟨(R Z1072 u69 69),(R u109 Z2441 109),(R (R Z4953 u32 32) u96 96),Z7820⟩⟩,⟨⟨Z287,(R u126 Z1533 126),Z2852,(R Z5498 u63 63)⟩,⟨(R u76 Z523 76),(R (R Z1897 u45 45) u53 53),(R (R Z3121 u92 92) u116 116),(R (R Z5644 u32 32) u96 96)⟩,⟨(R u65 Z851 65),Z2233,Z3710,(R (R u61 Z6095 61) u116 116)⟩,⟨(R u7 Z1132 7),(R u121 Z2538 121),(R (R Z5195 u32 32) u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1603 u96 96),Z2872,(R (R Z5547 u29 29) u53 53)⟩,⟨Z599,Z1957,Z3257,Z5750⟩,⟨(R u84 Z905 84),(R u76 Z2275 76),Z3783,(R Z6654 u104 104)⟩,⟨(R u84 Z1209 84),(R Z2608 u116 116),Z5310,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1336 u92 92),Z2668,Z5380⟩,⟨(R u65 Z418 65),(R u100 Z1741 100),(R u121 Z2953 121),(R (R Z5603 u32 32) u96 96)⟩,⟨(R Z703 u110 110),Z2044,Z3355,Z5814⟩,⟨Z1023,Z2408,(R (R Z4263 u32 32) u96 96),Z7508⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1392 u92 92),(R u126 Z2806 126),(R (R Z5437 u32 32) u96 96)⟩,⟨Z473,(R u100 Z1796 100),(R u121 Z3055 121),(R (R Z5623 u32 32) u96 96)⟩,⟨(R u76 Z795 76),Z2171,Z3585,(R (R u61 Z5935 61) u104 104)⟩,⟨Z1076,Z2452,(R (R Z4982 u32 32) u96 96),(R Z7852 u116 116)⟩⟩,⟨⟨Z291,(R u126 Z1545 126),Z2856,(R (R (R Z5514 u29 29) u32 32) u96 96)⟩,⟨Z531,Z1903,(R u126 Z3203 126),(R (R (R Z5648 u32 32) u53 53) u96 96)⟩,⟨Z859,Z2239,Z3716,(R (R u61 Z6431 61) u104 104)⟩,⟨(R u71 Z1161 71),(R u121 Z2547 121),(R (R Z5236 u32 32) u96 96),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u65 Z1689 65),Z2876,(R Z5557 u29 29)⟩,⟨(R u109 Z632 109),(R (R Z1974 u104 104) u110 110),(R Z3261 u125 125),Z5771⟩,⟨Z915,(R u76 Z2281 76),Z3827,(R Z6694 u116 116)⟩,⟨(R u84 Z1227 84),Z2613,(R Z5330 u29 29),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1340 u92 92),Z2748,(R Z5389 u63 63)⟩,⟨(R u65 Z427 65),(R u100 Z1750 100),(R u121 Z2961 121),(R (R (R Z5607 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z739 71),(R u121 Z2117 121),Z3382,Z5850⟩,⟨Z1054,(R u109 Z2431 109),(R (R Z4430 u32 32) u96 96),Z7599⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R u126 Z2813 126),(R (R Z5441 u32 32) u96 96)⟩,⟨(R u76 Z480 76),Z1817,(R u121 Z3059 121),(R (R Z5636 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2186,Z3645,(R Z5986 u68 68)⟩,⟨Z1088,(R (R Z2480 u46 46) u64 64),(R (R (R Z4990 u32 32) u63 63) u96 96),Z1088⟩⟩,⟨⟨(R Z295 u69 69),Z1590,Z2860,(R (R (R Z5518 u29 29) u32 32) u96 96)⟩,⟨(R u76 Z573 76),(R u109 Z1911 109),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R (R Z5652 u32 32) u63 63) u96 96)⟩,⟨(R u84 Z891 84),Z2243,Z3760,Z6506⟩,⟨(R u71 Z1169 71),Z2556,(R (R Z5245 u32 32) u96 96),(R u71 Z1169 71)⟩⟩,⟨⟨Z334,(R u65 Z1698 65),Z2888,(R (R Z5576 u29 29) u63 63)⟩,⟨(R u109 Z644 109),(R u7 Z1986 7),(R u126 Z3293 126),(R Z5778 u63 63)⟩,⟨(R u84 Z948 84),(R u100 (R u76 Z2286 76) 100),Z3858,(R (R Z6879 u68 68) u116 116)⟩,⟨(R u121 Z1270 121),Z2632,(R (R Z5343 u32 32) u96 96),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 Z1349 28),Z2761,Z5410⟩,⟨Z436,(R u100 Z1754 100),(R u126 (R u121 Z2992 121) 126),(R (R Z5612 u32 32) u96 96)⟩,⟨(R u71 Z746 71),(R u121 Z2125 121),Z3517,(R Z5868 u63 63)⟩,⟨Z1062,Z2437,(R (R (R Z4454 u32 32) u53 53) u96 96),(R Z7630 u116 116)⟩⟩,⟨⟨Z247,(R Z1495 u125 125),Z2821,Z5467⟩,⟨Z484,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u65 Z843 65),(R (R Z2210 u41 41) u59 59),Z3675,(R u61 Z6047 61)⟩,⟨Z1124,(R Z2503 u110 110),(R Z5052 u53 53),Z1124⟩⟩,⟨⟨(R u7 Z317 7),Z1595,Z2865,(R Z5540 u29 29)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1937,Z3247,Z5741⟩,⟨(R u84 Z901 84),Z2269,Z3776,(R Z6526 u116 116)⟩,⟨(R u71 Z1175 71),(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5276 u63 63),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u65 Z1704 65),(R (R Z2925 u104 104) u116 116),(R (R Z5582 u29 29) u53 53)⟩,⟨(R (R Z678 u30 30) u46 46),(R u7 Z1995 7),(R Z3315 u96 96),Z5786⟩,⟨Z969,(R u109 Z2336 109),Z3862,Z6988⟩,⟨(R u121 Z1277 121),Z2658,(R (R (R Z5348 u32 32) u53 53) u96 96),(R u121 Z1277 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16684 ok16684)
