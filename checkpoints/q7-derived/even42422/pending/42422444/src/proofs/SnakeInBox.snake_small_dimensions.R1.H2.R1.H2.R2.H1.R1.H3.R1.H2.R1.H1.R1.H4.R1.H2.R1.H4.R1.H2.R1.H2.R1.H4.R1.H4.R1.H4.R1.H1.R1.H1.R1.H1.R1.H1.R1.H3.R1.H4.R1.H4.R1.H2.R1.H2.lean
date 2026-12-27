import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s22658 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043600157037493141532) (lf 155653) (lf 155653)) (node (lf 12215181446) (lf 954868679756546112) (lf 12215181446) (lf 12215181446)) (node (lf 53332287348809) (lf 7453151215494289850380) (lf 53332287348809) (lf 53332287348809)) (lf 3342663)) (node (node (lf 614411) (lf 11543560236) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1026937270387376212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 828753600833699860) (lf 1876069) (lf 1876069)) (lf 3391869)) (node (node (lf 14563860617) (lf 16643981414) (lf 14563860617) (lf 14563860617)) (node (lf 106115557171361) (lf 1103500666968145956) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712130743) (lf 7453376403172240179226) (lf 16712130743) (lf 16712130743)) (lf 835595)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 12175256455500754599946) (lf 8191075019440519381000) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3162395) (lf 972885277557686320) (lf 3162395) (lf 3162395)) (lf 116557293076564))) (node (node (node (lf 1204359) (lf 864776896133988380) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 105559962157120) (lf 59926672416811) (lf 59926672416811)) (node (lf 104576584825608357357895706) (lf 720652909414711308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424599)) (node (node (lf 385055) (lf 12482953274) (lf 385055) (lf 385055)) (node (lf 34638576050203) (lf 1026940568519573594) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 891794097059708948) (lf 57731273252903) (lf 57731273252903)) (lf 819740903416971292)) (node (node (lf 972878685320429704) (lf 837764095804915756) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235326147) (lf 6124949611188743929864) (lf 15235326147) (lf 15235326147)) (node (lf 893021) (lf 7305793446681575456800) (lf 893021) (lf 893021)) (lf 954863185889493046)) (node (node (lf 1318945) (lf 8412670160794827784246) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 765686706665242632) (lf 6375989319) (lf 6375989319)) (node (lf 3195173) (lf 122058139566174) (lf 3195173) (lf 3195173)) (lf 119856096346202))) (node (node (node (lf 2483200005) (lf 8412670146501176623132) (lf 2483200005) (lf 2483200005)) (node (lf 103365704188044) (lf 6845808712) (lf 103365704188044) (lf 103365704188044)) (node (lf 6510321749) (lf 7453250294686092181516) (lf 6510321749) (lf 6510321749)) (lf 3539297)) (node (node (lf 1812127763) (lf 14630469704) (lf 1812127763) (lf 1812127763)) (node (lf 12685107373) (lf 136347495776358) (lf 12685107373) (lf 12685107373)) (node (lf 974947) (lf 7305766419586253045782) (lf 974947) (lf 974947)) (lf 85770967498780)) (node (node (lf 8043618172539877081226) (lf 1116987273641525292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 7305577260705321746440) (lf 125908377182403) (lf 125908377182403)) (node (lf 3285391) (lf 972878685588357156) (lf 3285391) (lf 3285391)) (lf 1026922976333217803)) (node (node (lf 2886000675) (lf 1026920777444524086) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 972878683709308936) (lf 1744981) (lf 1744981)) (node (lf 3375413) (lf 999907975907491910) (lf 3375413) (lf 3375413)) (lf 125353386131556))) (node (node (node (lf 581639) (lf 1116978477548699676) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 136347495743560) (lf 3959873587) (lf 3959873587)) (node (lf 14967062686) (lf 828744804740546580) (lf 14967062686) (lf 14967062686)) (lf 3391859)) (node (node (lf 14295408787) (lf 835670) (lf 14295408787) (lf 14295408787)) (node (lf 12953575611) (lf 1103469879568367636) (lf 12953575611) (lf 12953575611)) (node (lf 2023603) (lf 738675004505620506) (lf 2023603) (lf 2023603)) (lf 1138760)) (node (node (lf 103914386186381) (lf 981879283881033772) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356253318) (lf 5903651732698609958920) (lf 13356253318) (lf 13356253318)) (node (lf 3293453) (lf 7305793449980110340134) (lf 3293453) (lf 3293453)) (lf 9328918600)) (node (node (lf 10773348923200854310916) (lf 8043735281518988918842) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9002984002601856041108) (lf 7969903241739952013320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375425) (lf 10469851164)))) (node (node (node (node (lf 548871) (lf 819740901202378780) (lf 548871) (lf 548871)) (node (lf 58827026554915) (lf 105560230395968) (lf 58827026554915) (lf 58827026554915)) (node (lf 66526963769429) (lf 7305586270103599759372) (lf 66526963769429) (lf 66526963769429)) (lf 3195211)) (node (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 119853210615894) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731139018789) (lf 7010528441314304147476) (lf 57731139018789) (lf 57731139018789)) (lf 3506557)) (node (node (lf 14563942549) (lf 819749695013699628) (lf 14563942549) (lf 14563942549)) (node (lf 106115624272032) (lf 134703462531120) (lf 106115624272032) (lf 106115624272032)) (node (lf 206716307161192) (lf 7305649331493499338784) (lf 206716307161192) (lf 206716307161192)) (lf 16643981323)) (node (node (lf 6375858207) (lf 864791191127326774) (lf 6375858207) (lf 6375858207)) (node (lf 1663173) (lf 738665108900970504) (lf 1663173) (lf 1663173)) (node (lf 3293467) (lf 108858631045168) (lf 3293467) (lf 3293467)) (lf 1117009263874179083))) (node (node (node (lf 1335435) (lf 864776897476165660) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 9150611986836148224064) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (lf 3391835)) (node (node (lf 1302667) (lf 136351925076026) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 1026940568653824090) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500755045) (lf 6272586621870053474326) (lf 66527500755045) (lf 66527500755045)) (lf 954848888546885643)) (node (node (lf 85232590831888008332066826) (lf 864785692227010604) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 7231754255613330292744) (lf 14161633475) (lf 14161633475)) (node (lf 1810621) (lf 891800694129475616) (lf 1810621) (lf 1810621)) (lf 981884783653765174)) (node (node (lf 53330676293661) (lf 100062001283126) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107619411) (lf 7969759126551875895304) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 891817186803892286) (lf 3309863) (lf 3309863)) (lf 119856096428122))) (node (node (node (lf 10000343173) (lf 1026906483659030556) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1026940568519524424) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 882782497342357516) (lf 14832853205) (lf 14832853205)) (lf 3457381)) (node (node (lf 10403111059) (lf 868424) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 134702523547656) (lf 12684992669) (lf 12684992669)) (node (lf 1007699) (lf 8191246163922941165590) (lf 1007699) (lf 1007699)) (lf 1116978477548142603)) (node (node (lf 51129505521691) (lf 8412670155297269645356) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182341) (lf 666607518621007880) (lf 125908377182341) (lf 125908377182341)) (node (lf 3514795) (lf 891802893152731172) (lf 3514795) (lf 3514795)) (lf 954868679756480523)) (node (node (lf 12013838499) (lf 1116992771199942710) (lf 12013838499) (lf 12013838499)) (node (lf 51133264076869) (lf 7305766411889671651336) (lf 51133264076869) (lf 51133264076869)) (lf 3506485) (lf 136348502524006))) (node (node (node (lf 1630343) (lf 85769021341724) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 1026937269984608340) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348640) (lf 6272586620770541846548) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539315)) (node (node (lf 1237015) (lf 125358956118106) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 1103489670777962516) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108019663920054450) (lf 7305658335394219212826) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1106006)) (node (node (lf 6936696433977169445004) (lf 1116987273641721900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 40136939708425) (lf 7453178234893030866952) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260687) (lf 909818391173873702) (lf 3260687) (lf 3260687)) (lf 9060565064)) (node (node (lf 125355869642914) (lf 954865382698156090) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232775720983) (lf 999873891047030792) (lf 52232775720983) (lf 52232775720983)) (lf 3522881) (lf 774704902646890524)))) (node (node (node (node (lf 548883) (lf 7822257242551085383708) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 954868680964603968) (lf 102815948431523) (lf 102815948431523)) (node (lf 16711885013) (lf 693631311650439180) (lf 16711885013) (lf 16711885013)) (lf 3277139)) (node (node (lf 9887580933094851559428) (lf 119858981978166) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 125351037239382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13134550210374361710628) (lf 891813891221798932) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 125353386082315)) (node (node (lf 12416458889) (lf 8412535047308448284716) (lf 12416458889) (lf 12416458889)) (node (lf 5033730115) (lf 1103500669115629636) (lf 5033730115) (lf 5033730115)) (node (lf 136905708437720) (lf 7305676353091263610912) (lf 136905708437720) (lf 136905708437720)) (lf 94565113888779)) (node (node (lf 14966595743) (lf 100062001168438) (lf 14966595743) (lf 14966595743)) (node (lf 14832722061) (lf 747672308155727880) (lf 14832722061) (lf 14832722061)) (node (lf 3440925) (lf 972885284000301124) (lf 3440925) (lf 3440925)) (lf 9060483158))) (node (node (node (lf 1597603) (lf 85768350007324) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 116554675683400) (lf 103915460059301) (lf 103915460059301)) (node (lf 999920078253867210) (lf 738667311682322444) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178845)) (node (node (lf 2214731789) (lf 119859653066816) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 1117012562409242714) (lf 105015911211163) (lf 105015911211163)) (node (lf 13355992207901063921738) (lf 720658410730946582) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 981870486713761803)) (node (node (lf 102815008776339) (lf 9150449846254446313516) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734143692867) (lf 8190984947447971807240) (lf 46734143692867) (lf 46734143692867)) (node (lf 16510599358) (lf 7010528450110397169700) (lf 16510599358) (lf 16510599358)) (lf 1116992772475125814)) (node (node (lf 10805829789) (lf 1116992771199778870) (lf 10805829789) (lf 10805829789)) (node (lf 6107586579) (lf 891787497708060680) (lf 6107586579) (lf 6107586579)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867)) (lf 9060565088))) (node (node (node (lf 11074117765) (lf 981870487116922908) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 125351037239368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832803997) (lf 101164465848332) (lf 14832803997) (lf 14832803997)) (lf 3457383)) (node (node (lf 14161240211) (lf 14227865684) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 1103463281961631756) (lf 35738356244527) (lf 35738356244527)) (node (lf 679987) (lf 6272613645666841002010) (lf 679987) (lf 679987)) (lf 12214919222)) (node (node (lf 10478164982626875818004) (lf 981879282807259180) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834058006599) (lf 6124994647185017716744) (lf 47834058006599) (lf 47834058006599)) (node (lf 3227913) (lf 891803990382477350) (lf 3227913) (lf 3227913)) (lf 1026926277217255488)) (node (node (lf 15235080355) (lf 864793390150582330) (lf 15235080355) (lf 15235080355)) (node (lf 12544200349672429731908) (lf 7453367386077380771848) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3359035) (lf 102265050841116))) (node (node (node (lf 9740205138888510980100) (lf 102266124582956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3422855189) (lf 8412697198885266473044) (lf 3422855189) (lf 3422855189)) (node (lf 7181475939) (lf 7969687075554907602964) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 12282159251) (lf 15301640288) (lf 12282159251) (lf 12282159251)) (node (lf 864796144299327646) (lf 1103489670912180246) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2023543) (lf 7305676349792728727578) (lf 2023543) (lf 2023543)) (lf 14630871130)) (node (node (lf 8117414155484147122316) (lf 94565114363948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745221) (lf 6125039683181291503624) (lf 57730333745221) (lf 57730333745221)) (node (lf 3227925) (lf 909828291207708714) (lf 3227925) (lf 3227925)) (lf 116554004594699)) (node (node (lf 125355869642884) (lf 981886979791339578) (lf 125355869642884) (lf 125355869642884)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (lf 3227973) (lf 8412490002516081475612)))) (node (node (node (node (lf 1138821) (lf 837755299711893532) (lf 1138821) (lf 1138821)) (node (lf 102266058326154) (lf 105560230510656) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232909840411) (lf 7305604284502109274124) (lf 52232909840411) (lf 52232909840411)) (lf 3473749)) (node (node (lf 774704907278172292) (lf 136351656640566) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711622839) (lf 125351171489878) (lf 16711622839) (lf 16711622839)) (node (lf 134155788370116) (lf 7969876226739257507860) (lf 134155788370116) (lf 134155788370116)) (lf 10470121500)) (node (node (lf 828750302433935496) (lf 7822257251347178405932) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 6644392003) (lf 5460866824533992112136) (lf 6644392003) (lf 6644392003)) (node (lf 1007707) (lf 891813892027105312) (lf 1007707) (lf 1007707)) (lf 837769590141796363)) (node (node (lf 12819095703) (lf 1116992771199664182) (lf 12819095703) (lf 12819095703)) (node (lf 14832672909) (lf 7453232278088559411208) (lf 14832672909) (lf 14832672909)) (node (lf 3211553) (lf 999907981276201030) (lf 3211553) (lf 3211553)) (lf 136348502523990))) (node (node (node (lf 2483101701) (lf 1116978477548503068) (lf 2483101701) (lf 2483101701)) (node (lf 103365704237220) (lf 1117009263874179144) (lf 103365704237220) (lf 103365704237220)) (node (lf 1810525) (lf 747674510937079820) (lf 1810525) (lf 1810525)) (lf 3408225)) (node (node (lf 3288604689) (lf 12885770304) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844155546) (lf 7114375264) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7315742821) (lf 828755799991205910) (lf 7315742821) (lf 7315742821)) (lf 85771235885084)) (node (node (lf 6862900449933387776138) (lf 94564443029548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681115941660810297348) (lf 5903624711100845686792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 3219847) (lf 882795691481890852) (lf 3219847) (lf 3219847)) (lf 954865381221548043)) (node (node (lf 105563922088092) (lf 9150566945342316298294) (lf 105563922088092) (lf 105563922088092)) (node (lf 14295916691) (lf 855785093397463048) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 999906876395864132) (lf 3178801) (lf 3178801)) (lf 136347495694347))) (node (node (node (lf 1105927) (lf 9150566931048665137180) (lf 1105927) (lf 1105927)) (node (lf 450611) (lf 125351171489864) (lf 450611) (lf 450611)) (node (lf 53332690034767) (lf 891789699013197836) (lf 53332690034767) (lf 53332690034767)) (lf 3457387)) (node (node (lf 5704491029) (lf 136353669906516) (lf 5704491029) (lf 5704491029)) (node (lf 34638576148511) (lf 1103490769752735756) (lf 34638576148511) (lf 34638576148511)) (node (lf 2007251) (lf 7453205266386399789082) (lf 2007251) (lf 2007251)) (lf 12482723851)) (node (node (lf 88521223397525) (lf 1116987273641639980) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 7305586267904576503816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765)) (lf 116557292929096)) (node (node (lf 3020202019) (lf 1026922976333332538) (lf 3020202019) (lf 3020202019)) (node (lf 119311307530437) (lf 7453376393276635529224) (lf 119311307530437) (lf 119311307530437)) (lf 3506491) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 11543429164) (lf 1138699) (lf 1138699)) (node (lf 20669825044) (lf 116555078434900) (lf 20669825044) (lf 20669825044)) (node (lf 7181459491) (lf 7231844334202947633172) (lf 7181459491) (lf 7181459491)) (lf 3539321)) (node (node (lf 10805764245) (lf 15301656676) (lf 10805764245) (lf 10805764245)) (node (lf 175926223028256) (lf 134702523744288) (lf 175926223028256) (lf 175926223028256)) (node (lf 7986798679) (lf 101165405372442) (lf 7986798679) (lf 7986798679)) (lf 15301927012)) (node (node (lf 2214846487) (lf 8043618185729653817398) (lf 2214846487) (lf 2214846487)) (node (lf 12101532535098123534404) (lf 7010483398720960593928) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 3227927) (lf 7969903260431649685546) (lf 3227927) (lf 3227927)) (lf 116557293027412)) (node (node (lf 10846928735012479320070) (lf 102261695709242) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1777753) (lf 828743704692031500) (lf 1777753) (lf 1777753)) (lf 3211591) (lf 7084369465202851627036))))) (node (node (node (node (node (lf 286725) (lf 819740900531290140) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 105558888218688) (lf 100066766635142) (lf 100066766635142)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (lf 3457353)) (node (node (lf 1155211) (lf 11543593004) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 9150611997831264501844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 59930162520133) (lf 7305658332095684329492) (lf 59930162520133) (lf 59930162520133)) (lf 3416479)) (node (node (lf 14564139159) (lf 16643981418) (lf 14564139159) (lf 14564139159)) (node (lf 106115624304824) (lf 134702523793446) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023607) (lf 891797395594592282) (lf 2023607) (lf 2023607)) (lf 1138790)) (node (node (lf 6375596059) (lf 7822284278442500816950) (lf 6375596059) (lf 6375596059)) (node (lf 12175328513094792527882) (lf 720650714149552136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3195163) (lf 107759119401008) (lf 3195163) (lf 3195163)) (lf 116557293109332))) (node (node (node (lf 1335431) (lf 864776896805077020) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 105560230592576) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584816600607743361050) (lf 7010483400919983849484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3490135)) (node (node (lf 647199) (lf 12483035194) (lf 647199) (lf 647199)) (node (lf 32439015923739) (lf 119853613318234) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400238713586335814) (lf 909808495569223700) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 837755296490422283)) (node (node (lf 1269787) (lf 9150422824656682041388) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (node (lf 208915397443676) (lf 882793494874718240) (lf 208915397443676) (lf 208915397443676)) (lf 100061329932299)) (node (node (lf 53328528793629) (lf 954863183406465078) (lf 53328528793629) (lf 53328528793629)) (node (lf 1728595) (lf 828755799051681800) (lf 1728595) (lf 1728595)) (node (lf 3260709) (lf 7305793463174249873470) (lf 3260709) (lf 3260709)) (lf 1026940570868416602))) (node (node (node (lf 4630683653) (lf 954848889755303964) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 7114244168) (lf 3288719403) (lf 3288719403)) (node (lf 6510321693) (lf 7969759128750899150860) (lf 6510321693) (lf 6510321693)) (lf 3375461)) (node (node (lf 10403094675) (lf 786504) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 1103458883646619656) (lf 12685107357) (lf 12685107357)) (node (lf 974931) (lf 7305793441184017317910) (lf 974931) (lf 974931)) (lf 85770967531548)) (node (node (lf 1286173) (lf 954857684774584364) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 7453151213295266594824) (lf 15369674949) (lf 15369674949)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163)) (lf 102261695397899)) (node (node (lf 3422871587) (lf 1026920777712959542) (lf 3422871587) (lf 3422871587)) (node (lf 51132995625029) (lf 999900281473581064) (lf 51132995625029) (lf 51132995625029)) (node (lf 3391797) (lf 972888577166475338) (lf 3391797) (lf 3391797)) (lf 125351439925259))) (node (node (node (lf 1122439) (lf 1026906483793362972) (lf 1122439) (lf 1122439)) (node (lf 3691405347) (lf 136347495776328) (lf 3691405347) (lf 3691405347)) (node (lf 53332690018337) (lf 7305586274501646270484) (lf 53332690018337) (lf 53332690018337)) (lf 3424627)) (node (node (lf 14295474325) (lf 868438) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 1103473178103300116) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859795) (lf 7305649328194964455450) (lf 1859795) (lf 1859795)) (lf 14228185172)) (node (node (lf 121506572230797) (lf 9150566939844758159404) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630342) (lf 828747002958528520) (lf 1630342) (lf 1630342)) (node (lf 3162383) (lf 882796793409601574) (lf 3162383) (lf 3162383)) (lf 125351037042699)) (node (node (lf 125905692565667) (lf 954865382027067450) (lf 125905692565667) (lf 125905692565667)) (node (lf 9003002017000365523092) (lf 909801898499457032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408193) (lf 136349911810076)))) (node (node (node (node (lf 286731) (lf 9150404801462079504412) (lf 286731) (lf 286731)) (node (lf 58827831861283) (lf 954868679890862144) (lf 58827831861283) (lf 58827831861283)) (node (lf 66526426865737) (lf 675616916899020812) (lf 66526426865737) (lf 66526426865737)) (lf 3244363)) (node (node (lf 1155085) (lf 12214403126) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1026940568519524438) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930162274341) (lf 7969759133148945661972) (lf 59930162274341) (lf 59930162274341)) (lf 3539325)) (node (node (lf 12416360585) (lf 7822239236948668891180) (lf 12416360585) (lf 12416360585)) (node (lf 106115490054304) (lf 134703463465030) (lf 106115490054304) (lf 106115490054304)) (node (lf 206716307161176) (lf 828753601639006240) (lf 206716307161176) (lf 206716307161176)) (lf 16644137080)) (node (node (lf 10805829787) (lf 954863182198407222) (lf 10805829787) (lf 10805829787)) (node (lf 1810635) (lf 7305649318299359805448) (lf 1810635) (lf 1810635)) (node (lf 3326235) (lf 118754235842608) (lf 3326235) (lf 3326235)) (lf 1117009265149542484))) (node (node (node (lf 1597579) (lf 954848888547246108) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 105560230641728) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610245066907) (lf 720652913172807692) (lf 122610245066907) (lf 122610245066907)) (lf 3440987)) (node (node (lf 1302663) (lf 12885491776) (lf 1302663) (lf 1302663)) (node (lf 105016045559987) (lf 1026940568922259546) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731273498697) (lf 828747003898052630) (lf 57731273498697) (lf 57731273498697)) (lf 954848892238331932)) (node (node (lf 102815008792731) (lf 8412580083304722071596) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 7305541231908302716936) (lf 15235375299) (lf 15235375299)) (node (lf 16376365244) (lf 972865487422292000) (lf 16376365244) (lf 16376365244)) (lf 100062001020939)) (node (node (lf 53330676293649) (lf 1026920777310191670) (lf 53330676293649) (lf 53330676293649)) (node (lf 5839151171) (lf 101164196954120) (lf 5839151171) (lf 5839151171)) (node (lf 3162411) (lf 972881980096708670) (lf 3162411) (lf 3162411)) (lf 1117012563415990362))) (node (node (node (lf 11074084997) (lf 85768752775196) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 119853613269064) (lf 4228243499) (lf 4228243499)) (node (lf 1810651) (lf 972854491231944716) (lf 1810651) (lf 1810651)) (lf 3506533)) (node (node (lf 12013723795) (lf 16643981384) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787617948) (lf 1103490769484300296) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1007667) (lf 891795196571336726) (lf 1007667) (lf 1007667)) (lf 11543830572)) (node (node (lf 15944730714125) (lf 954857685848326188) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 5682272789415183171592) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567)) (lf 105562176667712)) (node (node (lf 15235063971) (lf 7822284280641524072506) (lf 15235063971) (lf 15235063971)) (node (lf 51133264076821) (lf 7969849198544423469064) (lf 51133264076821) (lf 51133264076821)) (lf 3522869) (lf 136347495776267))) (node (node (node (lf 1122313) (lf 1116978477548748828) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 116555346788436) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401323098144) (lf 7010456383720266088468) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 14630568026) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325111) (lf 1103490770289606676) (lf 12819325111) (lf 12819325111)) (node (lf 2040053) (lf 765696602269892634) (lf 2040053) (lf 2040053)) (lf 704523)) (node (node (lf 8117288054694580748428) (lf 1026915279886385196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 7969687068957837836296) (lf 57730333745223) (lf 57730333745223)) (node (lf 3293455) (lf 972868785957175334) (lf 3293455) (lf 3293455)) (lf 136348502523976)) (node (node (lf 1026915284114751620) (lf 1026922976333447226) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 3547567) (lf 774704903586414620)))) (node (node (node (node (lf 548899) (lf 8043618171436002656284) (lf 548899) (lf 548899)) (node (lf 837764100167843978) (lf 954868681233039424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16644776148) (lf 828747003226963980) (lf 16644776148) (lf 16644776148)) (lf 3375445)) (node (node (lf 9887652990688889487364) (lf 12214599734) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 6845890646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134568224772871192612) (lf 101165002719252) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 9060565003)) (node (node (lf 14563942537) (lf 819749697026965548) (lf 14563942537) (lf 14563942537)) (node (lf 5570601027) (lf 1103500669249847366) (lf 5570601027) (lf 5570601027)) (node (lf 136905708437688) (lf 765699904562872352) (lf 136905708437688) (lf 136905708437688)) (lf 94567328989228)) (node (node (lf 10671579287) (lf 1026920777310076982) (lf 10671579287) (lf 10671579287)) (node (lf 1810629) (lf 828753600028393480) (lf 1810629) (lf 1810629)) (node (lf 3490077) (lf 107764488405060) (lf 3490077) (lf 3490077)) (lf 6443155467))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658915868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1026937269984591944) (lf 95119232770189) (lf 95119232770189)) (node (lf 999920078253867162) (lf 828753600296828940) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211615)) (node (node (lf 3288473613) (lf 12885688384) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 125351171489888) (lf 102816351084699) (lf 102816351084699)) (node (lf 13355992207901063921706) (lf 6272631657866327261206) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 981870490002604060)) (node (node (lf 120407194820755) (lf 954857684640268332) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 630578721601978376) (lf 55531042054213) (lf 55531042054213)) (node (lf 3162371) (lf 7305676355290286866468) (lf 3162371) (lf 3162371)) (lf 864793387331960843)) (node (node (lf 106113677910173) (lf 981884780768084022) (lf 106113677910173) (lf 106113677910173)) (node (lf 102157552558725185994768402) (lf 909801896485978120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3391789) (lf 891820485338775620) (lf 3391789) (lf 3391789)) (lf 7114326027))) (node (node (node (lf 11074183301) (lf 8412697168098940895260) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 6845890632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810589) (lf 7305793435686459179020) (lf 1810589) (lf 1810589)) (lf 3359083)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 666609718919331852) (lf 35738356244511) (lf 35738356244511)) (node (lf 13651140118577370775602) (lf 7010483408616565243930) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 12214255627)) (node (node (lf 10478164982626875817996) (lf 94564443144236) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630151028807) (lf 6272568599774962565128) (lf 56630151028807) (lf 56630151028807)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681)) (lf 1026926274868150283)) (node (node (lf 12013887651) (lf 954865381221662778) (lf 12013887651) (lf 12013887651)) (node (lf 12544200349672429731860) (lf 7969876220142187741192) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3391803) (lf 10469572636))) (node (node (node (lf 1188989884648439812) (lf 105564659515436) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 20669939748) (lf 981901274113589332) (lf 20669939748) (lf 20669939748)) (node (lf 7181492323) (lf 6051252713483388846100) (lf 7181492323) (lf 7181492323)) (lf 3449251)) (node (node (lf 12282224791) (lf 835680) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1103490770423824406) (lf 1581121) (lf 1581121)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 1106016)) (node (node (lf 8117414157133615890572) (lf 1116987273641803820) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166948361) (lf 6272613635771236352008) (lf 48933166948361) (lf 48933166948361)) (node (lf 3277077) (lf 101166479114282) (lf 3277077) (lf 3277077)) (lf 116557561380948)) (node (node (lf 30239724199971) (lf 8412697184591615311930) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3260741) (lf 774704904660156444)))) (node (node (node (node (lf 1204357) (lf 9150422815860589019164) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 981890278728876096) (lf 1417261) (lf 1417261)) (node (lf 50033349713947) (lf 7969687071156861091852) (lf 50033349713947) (lf 50033349713947)) (lf 3490133)) (node (node (lf 253969) (lf 105565599039546) (lf 253969) (lf 253969)) (node (lf 16711688377) (lf 125351439925334) (lf 16711688377) (lf 16711688377)) (node (lf 134155788370084) (lf 882786897804951572) (lf 134155788370084) (lf 134155788370084)) (lf 774704906874748956)) (node (node (lf 972865490509791368) (lf 8043618180232095678508) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13356277955) (lf 5534653800828964536328) (lf 13356277955) (lf 13356277955)) (node (lf 1007675) (lf 101165808025632) (lf 1007675) (lf 1007675)) (lf 864791188308672523)) (node (node (lf 14966579351) (lf 954863182332723254) (lf 14966579351) (lf 14966579351)) (node (lf 120959836651660) (lf 7969741112153366380552) (lf 120959836651660) (lf 120959836651660)) (node (lf 3244321) (lf 108864000032838) (lf 3244321) (lf 3244321)) (lf 136347495612427))) (node (node (node (lf 4630585349) (lf 954848888681562140) (lf 4630585349) (lf 4630585349)) (node (lf 95119165653132) (lf 119852807929928) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510321755) (lf 828755799320117260) (lf 6510321755) (lf 6510321755)) (lf 3440993)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 136347495776352) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315742765) (lf 891795194289455126) (lf 7315742765) (lf 7315742765)) (lf 1026906483658555399)) (node (node (lf 8043492070650799079562) (lf 1026915279751938092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 6124985639985762959368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 3227907) (lf 891802890870849572) (lf 3227907) (lf 3227907)) (lf 102263641784378)) (node (node (lf 1335331) (lf 1026920777310273590) (lf 1335331) (lf 1335331)) (node (lf 14698569923) (lf 882806691161735176) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 7969903275824812474438) (lf 3211569) (lf 3211569)) (lf 136348770959456))) (node (node (node (lf 73735) (lf 1026906483659112476) (lf 73735) (lf 73735)) (node (lf 483379) (lf 125351439925320) (lf 483379) (lf 483379)) (node (lf 53332690001999) (lf 7969903243938975268876) (lf 53332690001999) (lf 53332690001999)) (lf 3285391)) (node (node (lf 5704425477) (lf 14630469718) (lf 5704425477) (lf 5704425477)) (node (lf 96111964126363120197550110) (lf 891789700288266252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219)) (lf 12483387450)) (node (node (lf 88521223397517) (lf 981879283209945132) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821732469624815622) (lf 7453160220494521352200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149)) (lf 9060401224)) (node (node (lf 6778298403) (lf 102261695512634) (lf 6778298403) (lf 6778298403)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (lf 3522875) (lf 10469769244))) (node (node (node (lf 106507) (lf 119858310889516) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 116555346870356) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 7305631310497920057364) (lf 15369789635) (lf 15369789635)) (lf 3187075)) (node (node (lf 10134659209) (lf 15301689444) (lf 10134659209) (lf 10134659209)) (node (lf 175926222913568) (lf 1103500666699710496) (lf 175926222913568) (lf 175926222913568)) (node (lf 7986798647) (lf 855768598575562778) (lf 7986798647) (lf 7986798647)) (lf 15301640203)) (node (node (lf 4228128799) (lf 837769592691966006) (lf 4228128799) (lf 4228128799)) (node (lf 12101532535098123534344) (lf 7231844327605877866504) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 3277079) (lf 972870984980430890) (lf 3277079) (lf 3277079)) (lf 116557561462868)) (node (node (lf 10847144907794593103878) (lf 1026922976736215098) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (lf 3227975) (lf 819740898920677404))))) (node (node (node (node (node (lf 548869) (lf 8412535038512355262492) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 105559559307328) (lf 1400875) (lf 1400875)) (node (lf 66526426882121) (lf 8191020978444014092300) (lf 66526426882121) (lf 66526426882121)) (lf 3490121)) (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 116555346919508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930162520101) (lf 7969741118750436147220) (lf 59930162520101) (lf 59930162520101)) (lf 3441021)) (node (node (lf 10805747849) (lf 6863008545114027376684) (lf 10805747849) (lf 10805747849)) (node (lf 869299194305118368) (lf 101166210834470) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2039929) (lf 972862188887408666) (lf 2039929) (lf 2039929)) (lf 1138794)) (node (node (lf 4228112407) (lf 864791189785149494) (lf 4228112407) (lf 4228112407)) (node (lf 14698504387) (lf 6125057697579801018376) (lf 14698504387) (lf 14698504387)) (node (lf 3244315) (lf 909835981346619440) (lf 3244315) (lf 3244315)) (lf 116555346771979))) (node (node (node (lf 1597575) (lf 8412580074508629049372) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 1026926275002662976) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610379350219) (lf 7231844329804901122060) (lf 122610379350219) (lf 122610379350219)) (lf 3342681)) (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (node (lf 11585104751532957909034) (lf 119853881753690) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13208400238713586335782) (lf 8191327227616722354196) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 864776894657298443)) (node (node (lf 50031738724379) (lf 864785691287486508) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 630578717843881992) (lf 14161600707) (lf 14161600707)) (node (lf 2007261) (lf 7453376406470775062560) (lf 2007261) (lf 2007261)) (lf 100064886964278)) (node (node (lf 53330676293663) (lf 954863183674900534) (lf 53330676293663) (lf 53330676293663)) (node (lf 5839167571) (lf 7305676339897124077576) (lf 5839167571) (lf 5839167571)) (node (lf 3162407) (lf 882809987549134910) (lf 3162407) (lf 3162407)) (lf 1026940568519524363))) (node (node (node (lf 4630814725) (lf 954848890023739420) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 136347495612488) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 765688909446594572) (lf 6241820701) (lf 6241820701)) (lf 3391845)) (node (node (lf 12013707411) (lf 15301640264) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1103463281693196296) (lf 12953559213) (lf 12953559213)) (node (lf 974899) (lf 882787997316579350) (lf 974899) (lf 974899)) (lf 85769020735499)) (node (node (lf 18143888236565) (lf 8043735273822407524396) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 7969660047360073564168) (lf 14295801989) (lf 14295801989)) (node (lf 3326211) (lf 882795693897973796) (lf 3326211) (lf 3326211)) (lf 1116994970222805003)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 51132995624981) (lf 101164197412872) (lf 51132995624981) (lf 51132995624981)) (node (lf 3424565) (lf 999917871512141912) (lf 3424565) (lf 3424565)) (lf 125353654567012))) (node (node (node (lf 1237127) (lf 1026906484061798428) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 981901273039814740) (lf 12550856883) (lf 12550856883)) (node (lf 1585320401457348696) (lf 675621314945531924) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473779)) (node (node (lf 14295408773) (lf 16643981398) (lf 14295408773) (lf 14295408773)) (node (lf 12953575607) (lf 134702523645972) (lf 12953575607) (lf 12953575607)) (node (lf 1859763) (lf 6272640667264605274138) (lf 1859763) (lf 1859763)) (lf 14227767307)) (node (node (lf 103914654638221) (lf 1026915279752134700) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166964805) (lf 7231817306008113594376) (lf 48933166964805) (lf 48933166964805)) (node (lf 3211535) (lf 7969885243834116915238) (lf 3211535) (lf 3211535)) (lf 125353654517832)) (node (node (lf 125905692565637) (lf 8412670162993851039802) (lf 125905692565637) (lf 125905692565637)) (node (lf 9003002018649834291348) (lf 8191327221019652587528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3440961) (lf 6715389547731715719196)))) (node (node (node (node (lf 548875) (lf 7084387479601361141788) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 954868680561950784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (lf 3260747)) (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 119853881704534) (lf 135802102669479) (lf 135802102669479)) (node (lf 13134568226422340206660) (lf 972858889278455828) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3383707)) (node (node (lf 14563844233) (lf 819749695953223724) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 134704671424600) (lf 1597507) (lf 1597507)) (node (lf 206716307046488) (lf 7305658338692754096160) (lf 206716307046488) (lf 206716307046488)) (lf 94562832187399)) (node (node (lf 10805829783) (lf 100061330079798) (lf 10805829783) (lf 10805829783)) (node (lf 1663117) (lf 7453223270889304653832) (lf 1663117) (lf 1663117)) (node (lf 3375389) (lf 104465953521726) (lf 3375389) (lf 3375389)) (lf 119855827861590))) (node (node (node (lf 1335443) (lf 85767678918684) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 116554004594760) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610245001371) (lf 6272631652368769122316) (lf 122610245001371) (lf 122610245001371)) (lf 3490139)) (node (node (lf 10604331142) (lf 116561118134336) (lf 10604331142) (lf 10604331142)) (node (lf 105016045559963) (lf 9150612001129799385178) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500755017) (lf 7305604289999667413014) (lf 66527500755017) (lf 66527500755017)) (lf 85770967367708)) (node (node (lf 120407194837147) (lf 864785693300752428) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 7453115184498247565320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023647) (lf 6272640672762163413028) (lf 2023647) (lf 2023647)) (lf 100064887046198)) (node (node (lf 10625612834976808796176) (lf 100062403936310) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5839151123) (lf 855758700152225800) (lf 5839151123) (lf 5839151123)) (node (lf 3195179) (lf 7453376426261984362564) (lf 3195179) (lf 3195179)) (lf 1117012562409111563))) (node (node (node (lf 13221568645) (lf 85769021210652) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 119853881704520) (lf 4228243495) (lf 4228243495)) (node (lf 14832853149) (lf 76972793659404) (lf 14832853149) (lf 14832853149)) (lf 3539301)) (node (node (lf 14161207443) (lf 14227783764) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1103492968507588616) (lf 1564735) (lf 1564735)) (node (lf 811091) (lf 972859989864153110) (lf 811091) (lf 811091)) (lf 11543085067)) (node (node (lf 18143888187405) (lf 954857686116761644) (lf 18143888187405) (lf 18143888187405)) (node (lf 47833655337027) (lf 5903633718300100444168) (lf 47833655337027) (lf 47833655337027)) (node (lf 3178761) (lf 7305676356389798494246) (lf 3178761) (lf 3178761)) (lf 981890277923356683)) (node (node (lf 11476983971) (lf 864793389479493690) (lf 11476983971) (lf 11476983971)) (node (lf 48933972254741) (lf 855758702970912776) (lf 48933972254741) (lf 48933972254741)) (lf 3359031) (lf 94568469331996))) (node (node (node (lf 1188959098322862084) (lf 1116978477548781596) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550824083) (lf 1117009263874195540) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 7231817312605183361044) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 10256777031044682629126) (lf 14630600794) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325087) (lf 1103500665894404116) (lf 12819325087) (lf 12819325087)) (node (lf 2007269) (lf 828755800259641370) (lf 2007269) (lf 2007269)) (lf 14630838362)) (node (node (lf 8117414157133615939732) (lf 1026915280154820652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964745) (lf 693629116385280008) (lf 48933166964745) (lf 48933166964745)) (node (lf 3178773) (lf 972870983906361386) (lf 3178773) (lf 3178773)) (lf 136348770959432)) (node (node (lf 125355399856260) (lf 102261695627322) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (lf 3178821) (lf 8043555121041219354652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755299040804892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 105559559422016) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (lf 3391829)) (node (node (lf 11610988677) (lf 125356540198966) (lf 11610988677) (lf 11610988677)) (node (lf 12953526455) (lf 7114326102) (lf 12953526455) (lf 12953526455)) (node (lf 13134568226422339960868) (lf 7969849205141493235732) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 10470088732)) (node (node (lf 14564139169) (lf 819749697295401004) (lf 14564139169) (lf 14564139169)) (node (lf 6644342851) (lf 1103503968992739416) (lf 6644342851) (lf 6644342851)) (node (lf 1121531563521802424) (lf 891800691847594016) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116987273641295883)) (node (node (lf 12819095707) (lf 100062403821622) (lf 12819095707) (lf 12819095707)) (node (lf 1613965) (lf 7231871349203642138632) (lf 1613965) (lf 1613965)) (node (lf 3522845) (lf 909835988728627270) (lf 3522845) (lf 3522845)) (lf 9328918614))) (node (node (node (lf 872488965) (lf 85768752660508) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 116555078336584) (lf 103915460059277) (lf 103915460059277)) (node (lf 999920078253801626) (lf 7305658327697637818380) (lf 999920078253801626) (lf 999920078253801626)) (lf 3318163)) (node (node (lf 2214731785) (lf 125357211287616) (lf 2214731785) (lf 2214731785)) (node (lf 855787295844221098) (lf 125351439925344) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 109412288167125515646877738) (lf 828753600967917590) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85770967449628)) (node (node (lf 120409073901723) (lf 94563771940908) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953868501719538221060) (lf 5534689829625983565832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075)) (lf 102259413696523)) (node (node (lf 12953329823) (lf 8412697182392592056374) (lf 12953329823) (lf 12953329823)) (node (lf 14698586323) (lf 972852292208689160) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 909834883848290372) (lf 3457325) (lf 3457325)) (lf 9329000544))) (node (node (node (lf 13221666949) (lf 981870487519576092) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381430800) (lf 7114326088) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911)) (lf 3391851)) (node (node (lf 1946329107) (lf 14227914836) (lf 1946329107) (lf 1946329107)) (node (lf 35738356211759) (lf 1103466580496564236) (lf 35738356211759) (lf 35738356211759)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669)) (lf 12214951990)) (node (node (lf 10478164980977407000588) (lf 1026915279752052780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56630687899719) (lf 828744803935240200) (lf 56630687899719) (lf 56630687899719)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449)) (lf 105562176831552)) (node (node (lf 15235113123) (lf 981886979388538938) (lf 15235113123) (lf 15235113123)) (node (lf 12544200348022960848916) (lf 8191237149027105013768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3440955) (lf 116558702215196))) (node (node (node (lf 1188989885118226438) (lf 11543314476) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 20669939732) (lf 9150566961834990714964) (lf 20669939732) (lf 20669939732)) (node (lf 6913024067) (lf 6272613642368306118676) (lf 6913024067) (lf 6913024067)) (lf 3473785)) (node (node (lf 100615985488019) (lf 868448) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 1103500666028621846) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121147479) (lf 84669375053850) (lf 8121147479) (lf 8121147479)) (lf 786443)) (node (node (lf 1302559) (lf 837769591081353270) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 720650710391455752) (lf 57729259970569) (lf 57729259970569)) (node (lf 3162391) (lf 882798992432857130) (lf 3162391) (lf 3162391)) (lf 981901273039798283)) (node (node (lf 56628540137507) (lf 981886980462428218) (lf 56628540137507) (lf 56628540137507)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3342661) (lf 774704904928591900)))) (node (node (node (node (lf 1335429) (lf 864776895194464284) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 981890278997311552) (lf 26941055131685) (lf 26941055131685)) (node (lf 104576584825608357357961290) (lf 6051252709085342334988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3539285)) (node (node (lf 385041) (lf 12482838586) (lf 385041) (lf 385041)) (node (lf 136352328261814) (lf 7114375254) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 7453376399873705295892) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 819740903148535836)) (node (node (lf 972878685320429716) (lf 837764095133827116) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (node (lf 1007725) (lf 7305766425083811184672) (lf 1007725) (lf 1007725)) (lf 954863185621057590)) (node (node (lf 14966841503) (lf 8043735279319965663286) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 8191102041038283653128) (lf 5302214727) (lf 5302214727)) (node (lf 3277089) (lf 111063023288394) (lf 3277089) (lf 3277089)) (lf 136348770959446))) (node (node (node (lf 1409392645) (lf 8043735265026314502172) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237196) (lf 6443155528) (lf 103365704237196) (lf 103365704237196)) (node (lf 6241869909) (lf 7010528436916257636364) (lf 6241869909) (lf 6241869909)) (lf 3490145)) (node (node (lf 1812111379) (lf 14227767368) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 1117018059967348836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693613) (lf 82470351798294) (lf 7315693613) (lf 7315693613)) (lf 1026906486007955484)) (node (node (lf 8043618172539944263818) (lf 94564845682732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14295802051) (lf 828743704423596040) (lf 14295802051) (lf 14295802051)) (node (lf 3252619) (lf 972867685371478052) (lf 3252619) (lf 3252619)) (lf 102260353220619)) (node (node (lf 2617548835) (lf 100062672453686) (lf 2617548835) (lf 2617548835)) (node (lf 14698569875) (lf 891813890416492552) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 909835983359918150) (lf 3244337) (lf 3244337)) (lf 125353386098788))) (node (node (node (lf 188423) (lf 85768752857116) (lf 188423) (lf 188423)) (node (lf 417827) (lf 1117018059967332424) (lf 417827) (lf 417827)) (node (lf 105784551419033653416149022) (lf 972854492306014220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3482023)) (node (node (lf 10182981046450943836164) (lf 786518) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691405495) (lf 1103500665357533196) (lf 106115691405495) (lf 106115691405495)) (node (lf 2023651) (lf 720660609754202138) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 103914654638235) (lf 8412697176895033917484) (lf 103914654638235) (lf 103914654638235)) (node (lf 98531217821735768159698950) (lf 7969669054559328321544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3244301) (lf 999900283486847014) (lf 3244301) (lf 3244301)) (lf 119852807815179)) (node (node (lf 3020201989) (lf 1116994970222919738) (lf 3020201989) (lf 3020201989)) (node (lf 9003002018649834406084) (lf 8191246156226359771144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309887) (lf 125354795368476))) (node (node (node (lf 221195) (lf 11543511084) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 1117009263874277460) (lf 34638307680279) (lf 34638307680279)) (node (lf 15369789603) (lf 7969714097152671875092) (lf 15369789603) (lf 15369789603)) (lf 3219847)) (node (node (lf 10805764233) (lf 136354743648356) (lf 10805764233) (lf 10805764233)) (node (lf 106115691421881) (lf 134702523777060) (lf 106115691421881) (lf 106115691421881)) (node (lf 7986667575) (lf 7305793443383040573466) (lf 7986667575) (lf 7986667575)) (lf 15301959780)) (node (node (lf 6375612447) (lf 8412553067204515938358) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 7305631303900850290696) (lf 1663051) (lf 1663051)) (node (lf 3293463) (lf 12348882992) (lf 3293463) (lf 3293463)) (lf 1026937272333533268)) (node (node (lf 11208507526) (lf 9150611983537613340730) (lf 11208507526) (lf 11208507526)) (node (lf 48934106603593) (lf 7231790286609372577804) (lf 48934106603593) (lf 48934106603593)) (lf 3260743) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 155655) (lf 819740900933943324) (lf 155655) (lf 155655)) (node (lf 58827831877675) (lf 1026926274868215872) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287332425) (lf 666609717644263436) (lf 53332287332425) (lf 53332287332425)) (lf 3162443)) (node (node (lf 1400971) (lf 102266795671606) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 1117009263874359380) (lf 101717107957927) (lf 101717107957927)) (node (lf 55531981545509) (lf 747678908983590932) (lf 55531981545509) (lf 55531981545509)) (lf 3473789)) (node (node (lf 12416458901) (lf 7084369473998944649260) (lf 12416458901) (lf 12416458901)) (node (lf 106115624304800) (lf 1103500667102363686) (lf 106115624304800) (lf 106115624304800)) (node (lf 1693419988264484952) (lf 6272631663363885400096) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 16644104312)) (node (node (lf 6375596055) (lf 8412580088802280210486) (lf 6375596055) (lf 6375596055)) (node (lf 119860392116362) (lf 6272631650169745866760) (lf 119860392116362) (lf 119860392116362)) (node (lf 3277083) (lf 972886377069330480) (lf 3277083) (lf 3277083)) (lf 116557561544788))) (node (node (node (lf 1204363) (lf 864776897207730204) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 1026926275271098432) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610379350171) (lf 7305631306099873546252) (lf 122610379350171) (lf 122610379350171)) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 12483117114) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957909018) (lf 1117012562409160794) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214755541699262988326) (lf 972858890352525332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 85771235688476)) (node (node (lf 85231410240267290920763402) (lf 7822284272944942678060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 828739306377019400) (lf 15235342531) (lf 15235342531)) (node (lf 2007229) (lf 7969885240535582031904) (lf 2007229) (lf 2007229)) (lf 981884780365135883)) (node (node (lf 53328528777233) (lf 9150539923744552026166) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107603027) (lf 7453250292487068925960) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 7969885257028256448574) (lf 3260711) (lf 3260711)) (lf 119853881704459))) (node (node (node (lf 9463472261) (lf 85768350122012) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 119853210615880) (lf 4228259887) (lf 4228259887)) (node (lf 12839366271999406669852) (lf 855760899175481356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3424613)) (node (node (lf 14161191059) (lf 835656) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 1103464381204840456) (lf 12953559197) (lf 12953559197)) (node (lf 1007715) (lf 7969885235038023893014) (lf 1007715) (lf 1007715)) (lf 85771235967004)) (node (node (lf 18143888236557) (lf 954857685445673004) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543813) (lf 8191020976244990836744) (lf 15369543813) (lf 15369543813)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)) (lf 1116994971498381370)) (node (node (lf 11476967587) (lf 1116992771199909942) (lf 11476967587) (lf 11476967587)) (node (lf 46734814781461) (lf 7231979435594699227144) (lf 46734814781461) (lf 46734814781461)) (lf 3473717) (lf 1117018059967332363))) (node (node (node (lf 1368199) (lf 9150611967044938924060) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 116554675699796) (lf 12282388643) (lf 12282388643)) (node (lf 12986944728738600517664) (lf 6051225691885624573972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506547)) (node (node (lf 954848892909928580) (lf 14630518874) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 1103486372243030036) (lf 12953575583) (lf 12953575583)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691)) (lf 14228217940)) (node (node (lf 121506840682637) (lf 94565114314796) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259987013) (lf 7305604282303086018568) (lf 57729259987013) (lf 57729259987013)) (node (lf 3244303) (lf 891803992664358950) (lf 3244303) (lf 3244303)) (lf 9060532296)) (node (node (lf 94569074278532) (lf 954865382429720634) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232775721031) (lf 972852293282758664) (lf 52232775721031) (lf 52232775721031)) (lf 3506497) (lf 6862963500321660567580)))) (node (node (node (node (lf 286739) (lf 837755297430192156) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8412670166292385923136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691900403601495457864) (lf 6272586616372495335436) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3342667)) (node (node (lf 80999653353768227677749252) (lf 12214517814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 1117012562409111638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134568226422340206628) (lf 81370840170516) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 1105931)) (node (node (lf 14564139157) (lf 819749696624312364) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 136905775325369) (lf 747685506053357600) (lf 136905775325369) (lf 136905775325369)) (lf 94567328710700)) (node (node (lf 12819112095) (lf 981884780365283382) (lf 12819112095) (lf 12819112095)) (node (lf 13624713357) (lf 6272640657369000624136) (lf 13624713357) (lf 13624713357)) (node (lf 3391773) (lf 891820490707484740) (lf 3391773) (lf 3391773)) (lf 119852807929867))) (node (node (node (lf 1597587) (lf 981870486714122268) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 981901273039798344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120410684874907) (lf 7969732107153134878732) (lf 120410684874907) (lf 120410684874907)) (lf 3539291)) (node (node (lf 1140957193) (lf 12885606464) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 119853881802842) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500738633) (lf 7305631311597431685142) (lf 66527500738633) (lf 66527500738633)) (lf 85767678558219)) (node (node (lf 120409073885339) (lf 864785693569187884) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 7969624018563054534664) (lf 1613893) (lf 1613893)) (node (lf 1827007) (lf 7305658340891777351716) (lf 1827007) (lf 1827007)) (lf 100064887128118)) (node (node (lf 10625756950164884652048) (lf 100062672371766) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6107586627) (lf 882780298319101960) (lf 6107586627) (lf 6107586627)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331)) (lf 125353386082400))) (node (node (node (lf 10000375941) (lf 1116978477548617756) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681342992) (lf 1117012562409111624) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810645) (lf 891813890684928012) (lf 1810645) (lf 1810645)) (lf 3359079)) (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 1103500665089097736) (lf 35738356244535) (lf 35738356244535)) (node (lf 811059) (lf 6051252716781923729434) (lf 811059) (lf 811059)) (lf 11543863340)) (node (node (lf 51129505521685) (lf 9150539918246993887276) (lf 51129505521685) (lf 51129505521685)) (node (lf 56629748359235) (lf 6051207670890045292552) (lf 56629748359235) (lf 56629748359235)) (node (lf 3211529) (lf 101166210220070) (lf 3211529) (lf 3211529)) (lf 105559559241739)) (node (node (lf 12013854883) (lf 8412580091001303466042) (lf 12013854883) (lf 12013854883)) (node (lf 51132995510293) (lf 7305793433487435923464) (lf 51132995510293) (lf 51132995510293)) (lf 3522871) (lf 100066027552796))) (node (node (node (lf 9740205138888510980100) (lf 100067101294636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837769598262853778) (lf 981901273442500692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 10256777044239291965446) (lf 136354072559706) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 1103503964429336596) (lf 12819292319) (lf 12819292319)) (node (lf 2007253) (lf 7010528444612839030810) (lf 2007253) (lf 2007253)) (lf 14630469643)) (node (node (lf 8117414157133615939724) (lf 9150611975841031946284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 6051252706886319079432) (lf 57729259986953) (lf 57729259986953)) (node (lf 3195157) (lf 93465468076074) (lf 3195157) (lf 3195157)) (lf 116557292945492)) (node (node (lf 1026915284114751620) (lf 1116994970223034426) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232641470487) (lf 5903624713299868942348) (lf 52232641470487) (lf 52232641470487)) (lf 3195205) (lf 774704904257503260)))) (node (node (node (node (lf 1106053) (lf 8412553052910864777244) (lf 1106053) (lf 1106053)) (node (lf 102266125508746) (lf 1026926274868330560) (lf 102266125508746) (lf 102266125508746)) (node (lf 51133398278219) (lf 7231817308207136849932) (lf 51133398278219) (lf 51133398278219)) (lf 3424597)) (node (node (lf 11611119757) (lf 12214648886) (lf 11611119757) (lf 11611119757)) (node (lf 136902151184567) (lf 136347495694422) (lf 136902151184567) (lf 136902151184567)) (node (lf 125909316706469) (lf 7305793440084505690132) (lf 125909316706469) (lf 125909316706469)) (lf 10469212171)) (node (node (lf 14564139145) (lf 9150404810258172526636) (lf 14564139145) (lf 14564139145)) (node (lf 5033746499) (lf 134704670769240) (lf 5033746499) (lf 5033746499)) (node (lf 1007723) (lf 87967909937184) (lf 1007723) (lf 1007723)) (lf 1116987274916986924)) (node (node (lf 14966579355) (lf 100062672257078) (lf 14966579355) (lf 14966579355)) (node (lf 1810573) (lf 7305658325498614562824) (lf 1810573) (lf 1810573)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785)) (lf 9329000534))) (node (node (node (lf 1409359877) (lf 85769021095964) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 116555346772040) (lf 103915460010125) (lf 103915460010125)) (node (lf 990912328639266970) (lf 7453232280287582666764) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375457)) (node (node (lf 3288473609) (lf 12885737536) (lf 3288473609) (lf 3288473609)) (node (lf 855787295844221082) (lf 1117018059967332448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13355992207350703931434) (lf 747680008495218710) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 85768349646859)) (node (node (lf 120409073868947) (lf 981879282807144492) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940559313576148996) (lf 5682263782215928414216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 3195139) (lf 765702103586127908) (lf 3195139) (lf 3195139)) (lf 102263910105146)) (node (node (lf 12953329821) (lf 981884781439172662) (lf 12953329821) (lf 12953329821)) (node (lf 14295916739) (lf 74773770403848) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 972885278631592004) (lf 3522861) (lf 3522861)) (lf 136348502524000))) (node (node (node (lf 13221798021) (lf 981870487788011548) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 136347495694408) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 7969885229540465754124) (lf 53332690034775) (lf 53332690034775)) (lf 3441003)) (node (node (lf 5704425491) (lf 14227947604) (lf 5704425491) (lf 5704425491)) (node (lf 34638576148527) (lf 134702523580428) (lf 34638576148527) (lf 34638576148527)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267)) (lf 12483354682)) (node (node (lf 10478164982626875768844) (lf 94565114232876) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98530627489893313900199942) (lf 7231799291609604079624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3326217) (lf 891813892429758502) (lf 3326217) (lf 3326217)) (lf 1116998268757737483)) (node (node (lf 1351717) (lf 102261024423994) (lf 1351717) (lf 1351717)) (node (lf 12544200349672429617172) (lf 882780300735184904) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3473723) (lf 10469687324))) (node (node (node (lf 9195012228) (lf 116559775957036) (lf 9195012228) (lf 9195012228)) (node (lf 169328146415636) (lf 1026937269984690260) (lf 169328146415636) (lf 169328146415636)) (node (lf 7181459523) (lf 7010483405318030360596) (lf 7181459523) (lf 7181459523)) (lf 3506553)) (node (node (lf 819742003734659206) (lf 16643981408) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 1103469879971020826) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121147447) (lf 891813891624452122) (lf 8121147447) (lf 8121147447)) (lf 1138784)) (node (node (lf 2214846491) (lf 7822257256844736544822) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 828750301493461000) (lf 57730333745161) (lf 57730333745161)) (node (lf 3211543) (lf 891806191687614506) (lf 3211543) (lf 3211543)) (lf 981901276328181844)) (node (node (lf 56628540203047) (lf 1026922976333529146) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511405016791359471638) (lf 666609713886167052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162439) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597573) (lf 7822284264148849655836) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 1026926274868412480) (lf 26941055131661) (lf 26941055131661)) (node (lf 104576584825608357357961242) (lf 6272613637970259607564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359063)) (node (node (lf 647185) (lf 116560715481146) (lf 647185) (lf 647185)) (node (lf 1531963) (lf 136347495776342) (lf 1531963) (lf 1531963)) (node (lf 134155788124324) (lf 7969885233938512265236) (lf 134155788124324) (lf 134155788124324)) (lf 819740897712504843)) (node (node (lf 972878684649324680) (lf 8412553061706957799468) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161584323) (lf 5903588682303826657288) (lf 14161584323) (lf 14161584323)) (node (lf 1007709) (lf 855771897110446112) (lf 1007709) (lf 1007709)) (lf 954863182198259723)) (node (node (lf 8191210140627843104918) (lf 954863183003811894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6375989323) (lf 747672311913824264) (lf 6375989323) (lf 6375989323)) (node (lf 3178789) (lf 118759604682840) (lf 3178789) (lf 3178789)) (lf 119853210615819))) (node (node (node (lf 4630618117) (lf 954848889352650780) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 125351037157448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241869853) (lf 7305676342096147333132) (lf 6241869853) (lf 6241869853)) (lf 3514795)) (node (node (lf 5570207763) (lf 704584) (lf 5570207763) (lf 5570207763)) (node (lf 12953559227) (lf 1117018059967381604) (lf 12953559227) (lf 12953559227)) (node (lf 1007735) (lf 101165136936982) (lf 1007735) (lf 1007735)) (lf 1026906483658555403)) (node (node (lf 8043618171440365453450) (lf 94565114118188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369543875) (lf 7231790284410349322248) (lf 15369543875) (lf 15369543875)) (node (lf 3260675) (lf 90166933192740) (lf 3260675) (lf 3260675)) (lf 981886979388424203)) (node (node (lf 2885984291) (lf 1116992771199860790) (lf 2885984291) (lf 2885984291)) (node (lf 981901281160872082) (lf 909828288926007304) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309873) (lf 972886378143219782) (lf 3309873) (lf 3309873)) (lf 125351439925255))) (node (node (node (lf 319495) (lf 85769021292572) (lf 319495) (lf 319495)) (node (lf 417811) (lf 7114375240) (lf 417811) (lf 417811)) (node (lf 14967070879) (lf 999876090070286348) (lf 14967070879) (lf 14967070879)) (lf 3359091)) (node (node (lf 10537312403) (lf 15301640278) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405471) (lf 1103466581033435156) (lf 106115691405471) (lf 106115691405471)) (node (lf 2023635) (lf 6272631660065350516762) (lf 2023635) (lf 2023635)) (lf 1105992)) (node (node (lf 103914386186389) (lf 981879283612598316) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356253318) (lf 675614717875765256) (lf 13356253318) (lf 13356253318)) (node (lf 3260685) (lf 101166210678822) (lf 3260685) (lf 3260685)) (lf 9060483144)) (node (node (lf 6778363941) (lf 954865381355978810) (lf 6778363941) (lf 6778363941)) (node (lf 9003002018649834406036) (lf 891787499989942280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3350935) (lf 10469818396))) (node (node (node (lf 352267) (lf 125355869110316) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 1026937270118940756) (lf 30239992635415) (lf 30239992635415)) (node (lf 125359560868002) (lf 720657311219318804) (lf 125359560868002) (lf 125359560868002)) (lf 3375485)) (node (node (lf 14563942551) (lf 868454) (lf 14563942551) (lf 14563942551)) (node (lf 106115691389089) (lf 1103490771363348516) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040055) (lf 882790196339834906) (lf 2040055) (lf 2040055)) (lf 1106022)) (node (node (lf 2080595991) (lf 837769593363054646) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 7453205256490795139080) (lf 58829979639883) (lf 58829979639883)) (node (lf 3326231) (lf 891820483057057840) (lf 3326231) (lf 3326231)) (lf 1026937269984591883)) (node (node (lf 100066766635142) (lf 1116994970223198266) (lf 100066766635142) (lf 100066766635142)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (lf 3293511) (lf 819740899860201500))))))
set_option maxRecDepth 524288 in
private def p22658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d62ef85f48767196c1d9459d8cb6167229bc67d0a6d17be33e85ee8b4319f42d045238d16148a333c6890a45199634085228cbf1a1c29146318d0a148a269c66909a5184633384d28c13199426945458cbe134a223c631088d0ece30883b2802b151400a453f8a7e005229dc53b002914de29b80148a6714cc00a45ab816a016c73345a58542060412582da8b03017c304456f81820174726455182ee39fa289c5191cf914460438e04893713b424d41ff80ce07fa0fec06703f9080603382008433021c10c4213810e084a10ac0870429127e275851087bf13bc1ef40f780ca03da04cc08301311276276849e88eb13b424e43e589de0f921f0c4ef07c10f7627783dc87c713bc1f1436389d6144a068c08501a104ee042813a8273021409c413f810a04fa191c06906c50a8e191835e8407019c1014221817205dc0e0807d048a017c05e8145006e396c2a6854f0aa219ec33e866b0a6616042d285ab0ade166c00a8e7f0252395c721820f01ba06bc23a83af054613ec11084411bb1399e733806c9cff01f405e8145024d16d632e85b482d702dc72d416982d614a40b44253848e02e412946358302017c1408e7e84a70bd412945dd8c6a1772307c5df0c1d3a8e33d85809d4302ec0754077808e01da2b3c0b10acd3a3602f8e8c8a87150c04945738cb615ca74fc21b04a13a7617a81ac9d370a042a04e998bee1532304c2491c8515a633e8608814f029c2b480ec8b530a042d44e97806a024a038c0b7073a01c274ac05b01d93a4e16781ac80e30dbc02d80708ac7158c05341f183e207ea330c6830cc2134a748c05b007201b22dece650b793a3e05a82450b51394e02d803b06ea01ba724c2f504a916a602d8e530c6a16a40fc800f00063922729c05b0aaa15f47294e8d818205fc03f82a10502049c73f8e8b8af2161229cc015014e14e429b45b18c6a16c22f8c66b0be13a260f481ed1d0f071c11e46018bbe18022a1c543014d3a160288233038e079a2b2c565014d3a0e73b82fa9ccf399c0d64e819cca157273fc0c101d50836150820c9cfb10ec1d48457083d39ee04b823e9cf301fc10645d38d06174a2b0c5b10c6a158273bc6710bc939d62848e738a4619bc34186808a93152430d4dff9bfe119a314c6830c5119c633986708c2b1a0c30a4e7184b609d2737c25b04e539b62378e6b8952375a2e8c25b054e1744346866d0a11398612d8e609cd319ec2d54e678b36399633585509cc705140d64e5b80be396a730c2731c3e0a9a72fc68d0ba1397613985bb9c6a14222d6c5ad0b76094272dc03700d9156e33e855a9bb3134c2918dd90cbd17ee02f8e568acf05dc0a380a70122150e2b1867b0ab114d63f981df10c500162d285a90a6a150c2a685ff000914f62b380a680e3029c2b185670a6a14f42a685fb000b00140384e598cd617ea72bc1c103f5395618b83f306b9394e036800101d539460258de88b7719f42dd4e4f811202b2725c569014d15062a080a68af319ac2bc45698af219ac2b345418a8215a22dfc5430b7d001600283588aeb19ec2ba4e4180ba392a2c3c06d014e39042a6457b8cb6161a2a0c5410af603aa726c17f01d5183633d85a48b0719f42c145f78cf617da29cc67d0ac9002609485830b0e14e42a085650c1a029c0048380827b021409e4e4b8182029c2b185650ace14d429c853d0b2e160c2bc81af0252115c07645a78af6196c2d34e4981d601b4723c5750cf61532722c67d0add085e0438216870f02241c346558a8616a22b5c6830ca907c62d480a70a8615aa0f4c1e9003a07c20a0c0850281390e0e081f8828303240a0424f849e029c2dc8e418cf6158a71fc01f0062079a026c04d1bd119fe33f85228b9f02140a0454b8a96173a70fce1f0ba107460e781d109d138f627f8515882213ac14d85148a93152433b4e3b858e13bc2954e3989e612b42834e37824a054270ace150ba138d633785c38d06170a2a3c6710a8e179417b43f589f20d541fa4e3389d60a6428a4e318a0213ac14b85149c5f18f42a485e705f138b60e580328bc30be414185e10b9b1a342e64e2b88a214aa6eec2c31bb938a616184eb1bb9389e226852a9c4b1194711c6150d0618e2710c1a905f117162e282f90a8e179270fc68d0b81387613a8def8a4637bc2e24e1b889614aa331c66309a538662c886178ce6185a313c6270d1a163270bc68d0c4d3856346866c9c27107c708c4d30c5619cc331461f8d1a187a707c2b7057209ac10a4e0d9c0e13a2705c5911c1319cc2e24e07805a00bc23f4e0583aa08521d8c3a707620cd400a85ed0cf614ca701c5071c0311946ffc6710ce618ea24cc4ed093137f61fe8dfb874a0f426fcc2e1056d37de162852a9beb17f46f9c65b0af537c629186471bdf19cc34241cb8392072c274435f80d20d7a6f6c19108c137ae05581b886c313ac27f8514863701a418d83609bd3018c03b4de78a460bdc34086830bc5379626c8de388a63786164852a9bbf13641638ddd88a614aa6edc5230c4e3766346867e9baf14242478dd58cde191634186449ba710ec20f40d181a204ea6e8c4f70a15373e1db83b90065373628584c504e5372e28d8261059e0a92101c1cd0405107621d851908ae0ea420e4dc99b92100c2028a049b93280c2068a149b8f371c4c6840d1351371e20184051321) (ReplayFast.packedGroup 6 0x307e6348083010e2fd40a28c1e95ef020c0438c2d028e341a56fc089010a14ac26c8f6d086e1a643788083010a049456a8adf029a2bda696cf610d8d32ce6988cb3050234b27c3c3a707a53e161e983a70e513dfe044808508923dfa7bec4531ef93e0e1e98f8184ea33ae2e5861c99c3303c1148cea99bf020c0438085181a337c10f8ce09eff0ed421b4f7d858e020c0428f7b836e05ba7bcc0190052079a7b8cf711d693dde054802701ed392628d8e4905513ad616280830032021c0148df71d6a08fa7bac4bb040e0aa42598f738ca6175a668c65f0c921232634c083010e02146078cd1029a31a276fcedf09653dc62948f678106021c11e4f61824a1ea2669c51b0c0d308e28d8f60982b020c0428c231829152e27b854a9917020c04382a11886052c6454c239ece31dc0a58c22982b3054669454b8506142c2a586789edf009c00c80e68e5f12ec3974f6d804e006427780e69ed706dc1824f698e42102439645498a920f4a77bcef70c6131ae78983d0982b31ac0a68c149ecf05140a38bfa9853052c6144f65839a07f27b1c5c30c0e08b413c4f618976081c33f8e5f05493d7e0e981d509d13d7620e840308ae18a431c84669eb7017c0de85329eb303040534f5781020e7c2b14f55816602e458f4f53832a0ac409c4f51831e02b27a7c3331b6d3d366ea85089e9711c42494f499e7a02b404282ba9e8f39cc6e84f4588320e022b0c21f011e158473c4f4382fe03040934f418c7a199a79fc0af006a06e40a180909ba7010c6e94f3d810e02b279dc0bb01822fb20b3c16703713ce629b854e814f01740534e8b8176052c0bf81271d1603b279bc21f038239e279ac05700653616188830f1b093cce0c980c901ed392e0bc8e4b01dd3cc60ca82b105e13cbe15882129e5b110423286390c76185433883d707a60d9c26185069e570b7413282b49e53114c04b81729e4f11bc2474f25874a0fec1e946258c4a190a791c0c302713c862c786389e3f0ed41ee4f1d8b2a055278dc63f0cad3c662758de09e2f127c26e849a9e2b09642e582729e27186c3334f118876119a787c449076a0f7a765c4b91d953c361da83e29e17112c04b812f02e13c261da834307c53c1e206850a9e0b197c32984b49e0711b4780c34308e93bfe2ea8e091ce13be61ff8ef907a53bf631c84649df711f40194ef98c3619dc2854ef78c2e0f4a77ac66f0a153bce23e847b00653b162218ec49de310241e980d302e606842354eef876a10c2776c2c10a55195621e86549dd739dc17c4ee981c60f7a773c0d902a93b96156852a9dc70ffc2854ee187fe3b1a76fc6530cbd3b7616682f89db70aa476cce5f0b193b5e087816c9dab148c25f850a9da7146c33f825b1cbe0aa2768ce730a0d3b3e12d82a89d9b071c10a4ecb810201fc7604ec98ce2195a763ce730a153b1603e807b02a706a40a94ec38a2618ac338850a9d8311c425a4655874e108a2ffc05f0bfe396432a800b8a7a002c0fd4ebf810602b275ec01b03cd3aee0bb80c108320022304c44b086d129625286510c113ae60c880ac997b32f41b78cba9d6f053404742db848e0bd416d4eb589da07b2759c03b016e0dd40374eb186b23a640374d819b02361c1b98d7e9b030da41b68d809d5f064c06481389d5b10ac06845ab85ea05ec2d54eab830a0a040754acd959a14aa31ac41508c1169e23f84e8864f0c9c19284e883f30a0431a85a703f13aa670282a48b030a0405d85810b4e03aa753c57b0abe0242752c43b0c613a861508181024d0b7e16f80ac9d2f06740564e95861e0d5a747c19900ca02b273fc1af0122156c2cc4e7d8ae21572733cea30251398601a806c9cb7096c1524e5784e6170c2f182f69cab03b46f9853e9c9b08dc2954e499cbe19fa721c4eb0a55390607685750ad938162ed84d29ba70f3406e468d81ba1a2e2b9853e8d13113c29546878a8a1702342c051046e059404c46238c4618422d6c3970a550c862ae8e6500d90c7e190831f09d1083e121821d037e16b410746838cce18f423246818a9e156c048467d88a619ee0b2852a8ba3060c7204009810200222a1c07b0a8507c602f81f0876313dc2e843af875e0ec2038c08100e100160308004841b01fc1064673848e3922335c39f1ca919a60bc8ea080ef018c03b466582f23a52331c1791d1d197603d8e968cb7146c730406d80b601b2039c05b00e501be02d806e80eb016c03a44b78a2e12da25ac517096912ce28b84b28963145c25844218a321082093c07d024d07e602f81f8812701ec049420f80fe083a094c07d02510d6e030835a86b301841ac408f80f6023a1c1c08107050d5e030835686bb01841ae41fb80be07ea076c05d01d903be02e80ee81d70174075438181020e02048c07b01210a9628d82a488471464211441f8a32107a32cc5191ba50aa628d82a8854f146c15346478ce6198a310c6730c4118fe33986468c0f1a0c33245b38d0616ca2c7c6830b1d14ee335853a8ae319ac2b845638cf6158a299c67b0a6517ae33d86068bd317ac2f445db8bd6176a2e5c5eb0b9516de2f585b68b2b17ac2ca463d8c7e18f2316c63f0c59188e31f86228c3718fc30d46058c7e18122c9c63f0b25194e32e86588ca3197432846038cba180a324c65d0c91151634685448c9f1a3432946258d1a193a2efc5df0c49)) (q (ReplayFast.packedGroup 6 0x11c425c848e8e0f1b0472480631a8e2f14383840d021e2f9a6a3c36b1a8e019c0318b9b021e2e4a6a3c4a10dfd1ef625684af0f79181630286769927075c13c4c7f88de12323ccc24d0b511e0672487068d8331fc64980690d821e041bb8799021e041c6934799821e02d41ba837700d236bc1ca8c57006a01b42a7855b012219740a18021002e039c10d8069002e008c1a181ef0df2351a3c0ce490f3201a40878dbe8d8331fc649836906de0db4360810f1b6d1b061b6836f18fe324c08786c1020e34aa360c36d1c92324c63f810f06de0e5462e80af0712370c1ce808100ce35ac6e280651f2e016436083551c9614bc6d546c18f923cb428687810cee038c31e86c1088611927cbc10f199931fe6498f9706d20dbc1b68c9b07120e546518c0701020e7401a80af194e01946328067190e323c1228587022a31fa2c3c05902f2161a7cdc5c304f13e5e72480691942366e37f84ad0e0d324e0348d9b19220dbc6494d9b9f2e04240348d9a9f3339243cc4d9b9f320ddc1b68d9a9f33365c1b78d9e9f2f019403181211c9201a420983db1b27364c1ba83691b35364e6c7836f1b25057e010801702be039a7cac0dd0782104a7c9c0350642024273ec14d1cf9335e7c98cd70296309a7c9c14d028a30627c8c52b028605940488c569c970a041268e4a8f33103420087989f1f0c5c1c04f5982fe3d62309c0ab004204ec6ee85ce85a30e9c1e886131c2e397c20f81450aa206b416882a49f1b19bc7c5c5c304e532a6654850c96733e2459c8b19028e2cda7c4cf89163e052c5b04f89829a051458e4f8583be12f424a4e7d812239f406e4eb18026000c7584c77859e06a406c8c768e4b096425d87249e570b0c79543f5874a0fd27c1c2c506153df6280829706c51d7e14d83608eb71d6c3af83fd0f211d6e1fd84070eb53dee20086e89edf307c1394f6d89fe127a7b4c2c71c353d8e2f783349caf09fc72b4e4989fe392424f4f618592025c1204f2985923ca2795c44d025e05b278ec2e1057e0c1a771cceb1ce1389671283d09c93104431dc3f90de61ba436f86e308820e94232863b0c420fd437f462389f2188c1fa4637874a0fd4232861f0c6d0b6e0bd82da9c7709142ff4005800a07ea2f0c17f030217822d8c2c1056d1626187836506ad158605e814b025108360e881fe801f0a8410f820d024e00040078560841b16242bd85b10abe0834001808e9c27377404c4561848615826edc32b09d135c606680f69a633bac28645e58c2e1792696c65f1a0f194c2584cef857e3caa37cc1df0df133b633786450919339621f851904c204947094ce1857e14aa66fc4f30a0d32e61998cb388e21232655c4c3098a3e0a611c50305ca14c2609c18f1e791f1626683c709251ed623984b08f2f0b2404b823c8f0f2e4c6aa83691aad1dde3188e0904e51b6e20684431d8d01e603c86da8e4b13ec2398dd880f301e4392870a8e5f114c1638e428e5b09242b14729862e14e2392c6f10e4313fc1b146b99e82119a113cddb0a2501e603c872d1eee1bc436780791efa1c847bf86b90f42020c0438029010a10fc09282610a3633b46098cab044e148c2ed82a7050207fc67347218d9e01e47be86b90e421dec25d84450a36181c33784f71dc61e52390c0790f691b1e25e86a18a46172c390422d8c22023630d83d080f31b3c041808500f208b435082c701191a8636780790d421b1c116472183be39ba363cf7f0d6610ec28d86c70c0e19bc27b850b081a1a9a363c4bb0d8d1aae2288e3a845b3df437886a109ee146c04180870d561104204850b0cde170c3038e6f045a089461d46a18a36020c042872f0d420b1c3928f690e421104333861b036e05bc0b4844d01a63e12392c2c701060214046c4511ef501e6367851b088632cc03c872f0e4219fc7bf8e170e520494289872480f33ddc37886cf1966110c28d8079097a19fc70b826109ee050c0468f7f0eee1ea469685130f2d1dde28d84bd08d319fc327820705af11c4259408d8a3612f433f8089010a1e1c10384711c92151409283a30c121dda03cc4f70886146c044808300f2021c04287c50cce181c31e866f0a16100c3cb82610886081c6118ced197230ec6b882d905ae02340a38f59073e11a23e2c089010612ec3e28787089e0d0c1cd4cb38d9e1bc422184091966186c1e081430a36020c013801901b2039c1e984c30a162fe47b1866e9967146c33b86671ba21cba654c66f0b8639c2378c6f11ee21b3a645c2750b9619e42854c89810600640438029047f07b411f4c3d891e307e32485c69823096413a46f18de21b6a56fcc73028e2fc2378c29b0e163ddc7be8adf18221a643788ca9183d1bc634c82ff1912049437884491ede1b9c37b8115187a10246454ca9889e3dba634cf1d0a452b7e7bb8c6915bd322601481ff010e02146548ce519de0a0436a4c3d8106021c6448c3d02961a62634c30105fe00a40ff86d5182231a263acdef1cdd31a610d80190052079c0438cb318d23056276852a95bf3df456f4c11840e1c1257bc66f0b8639ba56fcadf0106021c0428af7182a33840418085044608746084c1585fa1a640928c75182a307a57bc2fd0d32086c00c802903ce337c0928af718ea30561508c1498eb3dbc7bf86f098d3077c37e4c2d88e2123a60fc08718d2307c0a3814b18e9) (q (ReplayFast.packedGroup 6 0x34340b585550b7e091405b80171d3e0262198c06900ca32bc05d80671a1a05ac2a6854f1c8a156c05b803700b203742a88d21066202443ad8c271a223a146848f5b01020e34692455180d20e540488c26864305e405d80b5006e01642a6854f0aa615d42b18e450b3a199406e81af0782116c31d431981560ab417842218156008400b81611f2e02620afc06900ca057c0bc817b02fa33042978cc882bf023c00080b5006e02ac034802102be0884190852b08a6112c09d83188643034c034806509da14947968af3161e2b640b980bb029a39f419986bc844301a41ca83970a5613bc2758b0f06e6104c589415f82be023c00080b5006e01a4110837506423162110c15f011e000405a803700d2019c1108c3506430c8433e422182be023c00080b5006e01a4036854d0a9e3a8c2ad867d0aa2314c1c482208aa301a42fd829f055e154460c45fb815601a4010802304260b2409c831999ae1a52110c0b5006e01a4032805900da15342a785750c1a156c33e8c0915b6316462a8c3f01761994334837704921d6c2fd827f1eae0eac18c862282bf023c0008037016a01b42a68395071a057c069806900ce005c011868f0d2a3ca416181610d96079c10986d70ede08846a6821d1a5d088628d80690df2338c699820704411be624e86f88edf01a403380651aa232ec6bf8d3b017636147ad415f8286005c04c8145016a00dc055806900ce019402c8021046a08dc16081391a02338c6788cfd19d232b41888e9101761d6c2a7408f80c601a40328b5900022ef40af808f16fa05e405d80ed0afa16fc2bb806300d22df43b7878d007a010c5958395179d1e362ad806300d219f459580170132086c033806900c62e5c5d882450172094233ec14d0cf91dbe2ad806300d201945ac8b7d0176019c5cb8acb01a6016401181431e52114c39d8b2b072a0e345e78bd900860c443ad8ba50f7a084a3adc07f038214da39dc03d0cfb02c4048408f80d2018c047811517b5023e3ad806300d201941fc80d3015600843b7808f165619f45b3813b02b6046a33ec06300d2034c3b7808f16562b2c00b867d01321ab41cb878d024a3bb439d467d80c601a4032808f16560fe4069811b00c601a4565867c811f018c034806516b202ec0478b6702fe390459a408f807a018c034806516b202ec0338b970156008409d85cf028603742b685710aea157475580ed1792026c158808f174a087c5d8476f87f23c3c3b74b35807a052c06e47b78ae216123d5c0ab0042057415681388f47053473f46ed802e008c72681e68dc700f4368c0b11cf9057e379806300d200045de8bdf02be366a302c4990a1f138c1f1415f80d2018c0328b5902be2f6c5658e490a1e104414d829908aa115c37180ab0dda03642988e1b0c0a1a520afc3e9020f10042028e490f6d00060348063020e00040af87a30da2018c3d5810f167d1eae0318367021e2d223d1c15f000201a40318b4717791b460878b408cd709141248ba082bf19ac1ba815f0002041c0348d9300d2043c65046c18502198a335c0690002057c6c78107021e325a302c2c305e107de33a850c82bf00040348d93020e00041b4836f021e326a000c15f020e043c03181f70d82019400083f3166a0dbc63240018d8207dc0af81070c0a0dbc30283a100ce019402c8c8718ca0e240c38ca301020004647460580c60e84055806700ca01640108b3516760e4c1c4839516860c5c5a484a10cd617e42b48381082a106459b8587027604540b94587815600842e782c3027507de08386c108aa057c034810f071232741cf81f71e5a0e4c1ec843108220d0c19783f90b0e1e8c3d584af0a1a18141bc458780d210643098c6e83ef018c034810f16820e545ff80af006a01ec209806300d22d040338c8300ca318c08a829918f61bfc36881f70b0d057e79686c100d20e4c6308389167a32440af80691b2a115467b843508321bb259ecc610726018c3608db3167a018c1c48bbf1e5a2f1418b806300ca2d540338b9307420164250866b0bf215a41c0841916c6057e0af852a9b671b041d0838900ce019402c836f1b3a32fc6af8081030e0fcc0008d7c98c3041c360806900ca0f6c6488f9f18c12ed627a850a820f1b045da810697c3142471a8274800302dc1228563014e1534000806c976b2ed40328be106de3e7c6664be1976a01a4033806500b2361c6638d651b5e02dc0c3824507120e546dd8c571eae00d42a6806c976b1ba420086f2820f1b040348063020e2ef46d98bc0820f3e843608bb5020e2f846d9c3e70dd12f86034806500c636ca5dac06900ce01940318059176a2f6c5ae8b9b0742061c5f3836709422f4c1c4839517c22cbc33580b31c750dae1b58371179d3e86360806900ca018c5a08b351f3f0fcc3744db396b22df41f484630f2136be7cf8daf06ee36ca7cfc37306ea36fa7cecb1306e62c3a6dbc36906de0db46db4f99849217ea2d4c1850b513e5e160813897af2f7c1b28bd69f0f16ec6084f2d804a005c27784ed0695392e0978265056d2eee21e8f86968f2f141b38bba968b131413a47c98b863042360c6c10de51ef6161852a8e0f151433646c18156018c3608e491f321c1c5a38b450826118422783b507c60d0c0318067167601a45a08b4909421ef43e447079f321b0403480630e0e2ef40878bda9a8f) (ReplayFast.packedGroup 6 0x405d806700c601640048221073a0c5c0fa8b9516f62ebc5e3824502f202e474d41f58176019c0318059008607d45b88b7516f209140c28eab050215042bb8f550a6e1d6c0de8b731d0a2dba0fac0430176019c031805902f207d45d68b911d560a0412685770a8214dc3ad80b1037a2e845928e85171107d61b3804300ce018c5cf80b902f202ec02c82450a7a150429d81f50dfd08860318bd106ce2f8a004c08f02ba002c1318093022a000405d806700c60164011800916fe2e645e88bb302f20c3c02180b9048a02842c1855b0a6e1d6c0de8ba7171a0884797821316d20a7c0a28f428443086c1198eb716590026049808f02ba002c1318115000202ec055806300b20c5c1ec85270a520bf42c282210012010c2fd82f104f61bb430985770cd215bc5b0461380ce018c02c85370c2619940e081bf170919960338063171e06f45c34613804608d410a45fb8a4e005c1608e1280130e7405d80ab00ce018c5ca8b7b175e2d940bc80b9048a05140048ebb082a11845ea45858a520e6a053c1790172029a2bdc1e708e90f66047809302ba002c08a800100c60f641cd852508a6112c22786131f1215ec72483f30d5915ee209815c87b30e5c295834f89de0c86275841284c70c84131808100c60e5c1c68acc8643098c040807b00c62b0c59682ff871614aa131c07d00f601fc05580630042008c1318b1d16460abc10982c90271098e03e808100c608841c68b68814315dc0508564841302ec2b1856d1f2907ee2cd85970af2158c050c35101d9002e0ae8093022a023c1b4836f001602841ca8d228143002c047836f02ba024c08a80671a1e002c0ae8093022a023c00080a1015e02dc61040a1822a02841b78d1681430dbc0b582450aaa16fc1288c2b043602ec0b5854d0aea3aac2a7855b06de00dc0118091043e052c66e8d1f1e5e344a005c08f06de0da40008059016a02841c98397069e002c17f8c488143023c1b783690002057404980590412002c05083951b05028602c800b016a0da401b80bb04c631240fd80a11a710bfe0a68f9284c70164005836f006e098c2bb855b0cfa3132131c3891e5a0164005836f017602ac0b286690cca3aac724827b069a0d4420981f307b2317c23084370a560bfc6234209811e0dbc1b4800102ba05e405a803707f202ec033805906420d3c1c4857b187235a40a6867d1cfa0e7418b855d0ab2157c2bc853b1d4617ac2b1859d02ca19a41318383070206bc104843b05a115ee03d8081186d0d3e0338d628643019c1ca8d62801705e405a80bb02d609142a68e650aea1834332835506a2002a0fdc1d7016a00dc036814d00f605e405a80590a9a154c19085750b3a091412686691cae06b2050c07b037a0284748834d1e7102860de807b015e3a442a685750c1a3d6c076834f014207ea2b0c3bf09d10cc60a68145183505760478f9f0f021bcc047815d06da00041b7806700b2143433b863d1b6e35ac1c483951b8631741ce8317015e07cc23584431f2505760ae808f07d63dec3c84301871a2ca20aec00101a60194031815d02350bfe17e831882bb018c56780671736024c000815d05fe0c045e5852b05020a540db844f0e3a036434e415d80c6023c055800103720cc42fd8b2f00f600f40a181a1159e019c5cd80bb00b2008c33d8be51bda1054295815d05920b0c5b5821302fe15845d485850af607042bc853f069a03b233dc001007a02ec04783f302ca1e443a585770ab6391404880dd0166110417d846b0c7a179a2fdc063159e19ea2d4c4df09ce0a4a049c08f00c6024c2d48b468127000403180650b522d5405d806717262b240478059072a2c9c01e838907262efc1ce831703e62ddc04985771d5617ec5dc817f16c61eac295409380ce018c5c980590046156c3ad8ba3042a086c04980b3175517ee2d4806300b200040338b9300ca2d545648395164e023c1c48bbf073a0c5c0f98b7701763aac0768bb907d60fcc5e08bc31c9237b420983b50c121eac70d41f3807a01ec05d81790cfa02c42ae85590af214ec2b181f301d516a6047806906de16a40578d93072a31422d4c001006e01b4047836f000200dc034806700ca0164011854f0ab6364c6af8cbf01760e241ca8d9d18a20c5c049875b043608546b94165830e057e1f980ec811f01a404781651b26023c000806902ca2c2c0af8037015600841c98395189e02bc036854f0ab602440a1814b1bd633dc670813882cb023c03485a902ca361c1bb8d8882cb16a40b2815f0002023c1ca868f017602ac03480670d2a17ec1bb8d6702d615342a785750ab63aac6d482ff1e7d17ee055806900ce35942fd816b05fe153c2ad8f3e8d2b31641bb8c568d1f01a40328cc706ee332a2d4c11502bd05960af808f0002059417f806900ce019408a8d81016e17ec1b98cc31ac216a46d145fb816e01a40338065198e35946d385a9848a16a20b2c03700d2019c08a8d81016e3e740b28d6502d6153c2ad80691bd60cc47c84165816e00dc034806706e635840b5854f0ab637ac19881430a5602440b28c52866302ac22981b882bf01a40af83311a2915460c2879886630004034806502be32bc05d80671a1a023c055802102d609142a68e690aea3aac68e8331028615446138cd71ea604e4688829f1e6d1546000808f02be01a4198814300ce)))) (q (q (ReplayFast.packedGroup 6 0x6223b7c5171e091d66203840914b91a3e06c854387ae33ac13c442f80021d620f9c1a902a1068e36b842f0246112c102808906fa150c010838903461a3c26a84dd0a560b1411884750e9607cc281876f0d5a29fc4f289a1150628cc25683b08edf27a45408a87146e269425783b08de729a42008a328d1f2b0c3ad873b1d5e1be43d186ff0cd3104c6f4811a83e7283c50986f31395068e2a187790eb60e2439d808900421b5c091844b070a081410d81f309aa13741af852b058a08c437f84750e961c7420981a30ede13c428186690ede1474347881710ce2124432886304b6142c1d284730e0d1a3e3b784b90d1e20dc2578f4e8cd33b4c40c86691035069e06c87908347203406c8c7d190a329464a8c8d193e069c0d1805f049a0e8412741f383e62b0e276852b046212720f9c75b0e763abc21786f90dfe1e8c38e81f30a4e1e020f9c7790a560d7c2098b1115da2b745898b07162a2bd457d8061061e0e840f9480d904a203437988288f57104c08d47a389d61e023c8c1a908d63c840a8478d81b206a457047819ebe08623bcc1cd04311dbe06c81a918f91be616286f88eb7007410c474b89fe14c239dc0c301cd1c76203840907f629121d8c2cf07611bfe0c581b88df309040e381ec8a87112c16082b10cf506265778ae715d22b8c5758ac5031200fc12683a1015e150a36bc44b0dad1a767b984b68d2b1bfc34e86f90a2e3b9c34a858d0972397c76789f68dff278c53b86f314f51be642d88150de712e4769469d90be1a744fc46ed826a02b2374c7af0f621ad43bc84b90a2e1a5236bc2350112008433dc67b0a5500867a98195004202b2356c51709721ab2368c3d30d97134413a46ad88e23c1234ec0d904b63b6c0aa469581b231a2347c9ff10da31dc4e4467d9ce6143233dc4d50a6119ce14e8b0c8cd3145c763466588063b1a104c1a90411003e123800e8cbb066c07b43b18a360ec2032c4a900c9002e058800a8b0306142c041f9849a07e217ec4e505f90a7e27a829e8443020c110463b817a2cd231acdb71b5d184e25c8cb882cf06440b345fb85863c2a2d5c0b90ce50cc622483308b0f00f433e458589723d2a2b3c4411e4915060c881b88a7301743344537815e1972288c2bf1bf10fde0cb8eac87b304bc21984e705750d6e03e807f1d9d0d3627082b4845f077c1174331825e084a18cc265051d0c06016801b03d90bf615b82bd0582144216dc0370b550b46187835a84a7087412940059d620012157c05301cd0a7e1ff83a507ed098e1988c2919b508ce51980d91065088603180ac84270ed421941fb832e3c8a0fac43f1c6d06b60e6821482d71f340ef87dc820f00dc05b806c812707140ff408f80fa03040bf853880cb13cc2378ced0a11002612c8dd88003019404780090002024c1b6836f1999024e032806316ba1ba41f3810680030004004808f01260da41b781ad0a5601941c98cc48127002403280630002023c0b5839301262d5a0b5c06300ca2b1c295415d88a605ca000c009011e0194031800106d2024e1b38b5e8003024c08a806500c60024047800100ce0164011816b16a22d340ae8b57072a0e2458d8b5b007a05341ce83170cfa156475185eb070210542c38b4b017a05dc2b3812704920a7c10c8b5282d70dbc032811503ea32c4032839506de00dc0348067181632dc33e855d1cca05ac65e41f580ca33120d6c0651e5a2bc20aec06500c6008c03f807b00fa2d4c58d8b4b046a0abc10940a7889e0f8a052c43d074e0f42050c6150c7211aa005c03d0f4500260ae80010126023c0058009035a04540fa80a7002e00941a583c10176019c031803d01421b445b840a18116018c02c80a516fe0e7418b81fb16ea3d540508187030a2e042978b7883f709145ba41f583ea0cbc08a834303f508267a0846a83f700f403d83f90176019c031805903f62dc45c88b9902f202c433e839d062e1e8c73e855d0ab2157c22085790a763a8c2f585630b3a059412e838104860b420fdc08b00c601640528b7516fe3d54122839d062e02840c3863a81430164052803d011601ec05d80630042150405082810ab61d6c5bc809116e6050c7a98f88814b00f403d80bb02f202c4052867c83eb0454053c0bb0156019c0318059072a2cb458f8b2101020e7418b8179164a02e412280a701420fcc2b48b310c6a0e020d6c389001102962ae855b0af2028407680a5069a07ca004c00b02ba024c08a80010176023c033806300b2098c00481ad03ea05e41c681fb172a2ebc59482450172053439d855b014107ee1c681790176018c02c830f00860d9c0fd84551c920824052809f0142156c33e8b3284130e340bc80bb00ce018c02c822116422c94561824501720bfc2a0820905fa09ec18c8f888443019c031805903e62e7a0fdc043061e019c031805903f60fcc1a88b3103e62e720fdc1790176019c03180ed0aee156c33e8b21164a2cc412283a1014d07d60318b7b06ce018c5c141ad8176018c02c8221061e0d9c0fa80a50146027c1a881fb01da15f42ee823305b606b45c142db80c62eda0d6c06700c606b45cf423380c62f320d6c0ab00c6008417a828105b606b414f8143029a051409c838d1639088605d806700c601645ca8b7b175e2f1c122817901720bd40fd81ad029a0c02004c08f02ba002c1318093022a) (q (ReplayFast.packedGroup 6 0x3642228b6b12de2da44e24b918e962e3e17680ac971b127424d83471df52cb65968a769713307c13c46f98df2159a5c3c3a515e630425c0c3ff081628f25bfc50116b52de60ef81a7834e37425bbc2591f1a142a5bac50b0cde19142e18585079e09e25b9c77d12cd2dc606c84450eaa102c52d4b6f8a2e111425d85230b2a18c470480d904f209d4267876f040a088c10e8ee71bce048c16682bc96d7145c06c84450eaa10244dd896516d3304425d8dee96c7068417d4b61881637425aec29506312d6e14c836296af077c1394b5583be13ec7354b5389f612a473a478381b211143c14b519a0e171a5a6cc11122110a615f84288e7713cc39d4b1d83be2bd612c827295ab0e941e94acb8652376a561c2bf1c851ec61ff8409152115ee018801f0af51ebe161812f0866136626c852a8f473c54291478d857e099416e82b68af70cac18e857a8cf71024010c0d90ea9005e1608021087219ec1c88eed09b213b421982b11c9e0e3400b475384b21d4a3c1cb150ea91df620487548ec712a466f475599562bd23a9c1d704e51d461de8137086510a6170867b0a6210a4270c4e10a211cee25485088dd317242e5861b0a4613241ea46cb81b21ba2361c2eb0d7b140c29846ad8d960f5234acf1307ad0f661d28ef680430b04225802107b201661c58058869b0d34298423f8972181a02cc0590582008411f81950d2908fe160823f05690166160802100b21a5615d823f89b63bb202cc059027600bc1c34059889601642768eec802f005c011823e8d23145c23884b9046337c424741a784b23e3202cc2c1089602241be83910cf63bb417084d9086602b400b873b1bd601640f6877d034e1eba0f6c51708e212e469641a78d7a1e343a840599bd61b0c3c187550f1a1ec2010c0590462008402cc1ed16390086225802107122b0a010c20500b201f40f6807b0d2a01640f68691071a112c03e807b040a02241be80210d5a1dfc35f87530ec6101c0d34021858a37dc33d802115a91a4603e807b0d8a1e143a18ee704233b641ad41ed858207b4348838d04220b0456582408d230b042258c150d211a4e70c85668d231e8c02c820501120df437686910d5a1a4a5a5c44f07120f741db83b5070d2d26738827504b225f247cc4ad11f12d1e71a850c968b21945138ac915352cfe18e8b3e96870b147214b3f88220f7259ec40d080a2a5259dc2cf0dad2cde22784ef1dd91dae000876a8ed300043b44b3589ea1992599c4f91bb12cc63148efc9643048c767419f88122c84286405980b2067c58e4ae181a609d2012c025070d067e02c819f0592114c5704b2f9d06142a596c40314d12cae25c8ec0965306c40564ae187222b82593c2c918292c962768de296470cac1c34b2188a619bc33b86150c7a3bc20cfc059033e2c72575c51708e613cc3308aea963f0e1c195831d093107560ea81c709352c7610c8031070d2c6e42b80d915e92c5620483ff15292c2e12c8687182103260c980c902752c1e0eb847495eb142c368c66f0b8618543684af399d60f4a578cf8d0a192bbe2e28c1095d719bc2844ae98cde1432573c6070c6219bc7048b450a112b8e237800895c30e1c0128f3c8763100c2068a2c85ff3e6c337419f8582067c0f6c4ed05fd067e1088059070e007c0f6819e87230bb433d419f80b20e1c01283b1058209041c88089015a0b040cf8c130cf5067e57082ed033d2b8616081990cf50ec602c8387005e007c07382b10276064c0c583b095b70bec73b850890370e9440d4acd8972287a565cac5070d2b260d48f5c958b007c0f6480d89aa14aa02cc23100b117961d28790846308c404b82c90bca086234ececf1c3e39ba2f2c1c7048108c6225812f1bca10ca02cc44b00b210cc1d184d909be138c3d185e508960df4102852b0a6208c4166880d0d5a126c28b89e50d3a2b1453f480d93d229ac542851b04b6396c27c85d50c8e11bc24d8a808bcb01642f2880c958f191c32b84b49533071c23a45e58f46112c21984e309be13641d1837d1bee0814295853104620b342f249cf81b2159a2f2c49b0d5a273c34e8a990bca145c4fb8ac515652a6628b8817158a218a34ec9eb1532396c239869c939f145c50b89cf144a2b1612d8e5b08e613e47024a2b866637f250cc63d08d5203602c87a30896203421940a187f603640d480a10acd203627184df09b20e8c406481b81b21e42406c44b1bee0814295853104620b3424d881b143228ac2f2881910ca20344344a2b93f22ae44068ab494332a6c42689ed01b2146c12d82a50baa176c70486170a4609dc24583d49037274450c8a271456203628d825b09f211bc75447a3889610cc26c8eec8f2313d477c475b880e0fec52146ff8b9609d22f2c1a901b20be42f285668df31874374c5cb18211b5e7758dd08cd3079423a41a39c1209d20c4ce09182101660d186d70896022402c8eaf0eb6008439d818909da14ac16286ff076314c427f866883131d6c39d837d040a048c04480210dd214c428186f90712104c0c486b50d5a0ec455b8a51095a2aca1d8c6ad13ee2adc4dd83b1143d1ba604480210e951ad642f8ab514aa2a5406c833307fa326202cc1a3089608141be82c10a5613b402c818994ee1ab453d40598562068c044821b07121bb42768123002e0164031806700d21ad4374873b01b2) (ReplayFast.packedGroup 6 0x3bb43c8843f0886256c4d98b5515450cc60128330885306a456d4331802e13bc2278eed06fa0cc43f984290a2e197c32986310ce210bc25884c108e61b6c52c442f9566294427984ad0a1110a625d853512ba25940d48f5d12a90cc621f84430fe62a82012c01709de11246708024834737542834025802e0ed42248433004a02243b586ec80b33b1c31884c50345009600b83b5089210cc012834307c6034c1ee83f909de01640f9cee50a61016626e84f11e02142c0eb82fe804b005c01281f30852148421787b506620df422483b50fee077c23884b100b2195a3dac1f30852110c47b442f8662219c2218ab688531e4421440599c1218fc02c4429804a07cc1be896f0976145c33f864f0f6a2af20f9c1f30a42005c198842906fa10bc405866f0fe21cec28684af1069202e23889ac885f0cc4419884909ea218c239842e885307cc2218017004a14841be899d16960fe421481df101619bc2868763095e294a405c449076a202a214c471127212bc214850c935b15ac258499d83e6110c478494597121612405c6450b8601662c2805904f107ce012801703e6005c19886f30a2e0c763188e090ce20c743f8c3f916951bce25c84bb0fe107ce0f985350de61e461be81ec8de7145c5038a1f0c6219c42068e39144914d625c880a83e70df429a81ed0a2e18c433883b5089210cc09181f301a60f7c1fc8ec71ba213cc36189c083e7145c33385930c6238240aa81f304f209d44b284cf04461dba29ac4b9097624ec195c96b08e613cc2178954863b3b1c6e684f30a69016619780d307c5009659b8017802e2d3418e8025002e29cc540879109d63774422843f00b225340ef84bd14e614641c3832906561bcc4a24791863a009454089ad129a12f43618790928b1e8c4d24025802e25143f98025063a005c2758ddd107e0df40f688d2928b271c01246f389d6099428084e88a872a6410a4391933a10ec4cf42ab928a10ec4a34025802e2d3418e8017135a0df40128a75150629f421d81ec804b1b0c155802506fa13dc2a184bb07221bcc41fca6f087610fc41f4a6f94de110c41e46f38a2e3b1c0f686f314ed151e2a38508953b099415e46e989723d34659464b875229b218ec017169a005c01280891722005c36186e9135a2d84325831d15822724558897308de13ec28c83a7097a002218ec0170dd226b40128387005e007c1c880e7063a1ad627984f515390c760128387063a0e443258b6108262c5435a850b163619ec33785190fea2dae25e86068c972d840128089157e2ad433d88650586114c5b84613897a2d4a046c3330c2602343254b51874a2a3a374c0170dd22d364d687f28dd31b0c00b837d135a2d442758ddd0dd121ce0ef88728dd32a140f68a850a2e1ba406c8b4d097619fc291864f0b9612c4608847313812d3606c8955074a2d325a8c017135a1b0c012837d07222a140f68b510dd10e461618ddd08a6136c1c88f4896a303645b58b51097625ba542c445150926b600b802501120b044d68b71872202b25b4cdf119652a6623e8a9896c310f42208aa495e7101c19983d0950b10f42208850938f13ac77689ad8872114c02c49a38976199a4a5c4f31d8d24ae1d38c6a90d709643308ef4909710244dd469183be1a42405c4bb12551fce2bd83868f2325345408a85134a2a1c0ef84fb1cd91c967c083d6885f0d5425684050e49005e00b844b0f06022421780ac8f0704d417684330d37137c29845439292253c4a584b908e21cec214cec909610aae4d3890b1342268c25484bb08e2077c2798dd6802f112c3d78017055610a43f086c30a86036422287831392298c34d8a9e8ea30ff41d28af28d370ff45c34429889613b429587af0d861d441c2808906fa1e4434d84290e960ab421984e3071212623f5c441100510a625d87eb04b21fcc435847309f610a23f9c2590976145c27b842908e620d442583fd1d8e110442e44298a2e10a23f5c80b0ffe201c3fd84f3081612b423983550e4b1c94285469b8a2e1a6c3f987e50fd611cc27d8259074a15142e08af503ae2e323c8c44b0d860df42a187910976036422285170a4618c432f85cb0c2e194c60884b1099a11cc1e989ad07fe271a2a1c0d9088a13b4295874b1eda0ab41fc843309c6126c24c81d7065e150a3c8c0d9088a2da460885c90b96186c33c8b61074a1e441e983fd12812d864ac8b6112692da606c8445122e242420587548e4b19d432884a28557112c3d786c3002e0aac39287f510ca21a440484bd03be11bc57a85c70c92123c25588368e4b112c3d786c306fa1ba425c84710962195c70481ed08821fbc0ef8af510051ba628b87f110c6201425d847309f60964214c4b10cae194c70486470cbe0f1413a42ab802e0df421482ab08961b0c044872516d21d2c72182ad08660e8c06c844516e22dcc0ef8b9918221ba419988c8973309e43748333132d2dce06c8445122a30443748333127d2dc628e84bd12e22454585c46f09f62c2a5b7c4f31cd52da606c844516d212f43c189c918221ba41998a6296d32dcc4b9472596e21f045c88abe8557111422586c316d21d2c72182ab055a10cc1d18b6f0a2e07b44958a250e4a261a5b7c6c301b211140f68b6f169b145c5a6896b122217042398b9584b213ec2a24b51957a27142398b5118212da622281ed0a2e))) (q (ReplayFast.packedGroup 6 0x145c0118aa1087a2dcc54841a5922e002453782c3034a2b04091812f171e06ac20482fb03b207b44b6895d122225ac1d38473044d0bee54181a483db0b0c560812b010a12ec3e080ac83b310240ec89b5173626aa0eccbab1e8d06ae537800905860694560812f17562e3c0918a81129229c425d86670c5a250a0d2c917001229bc4698409034a25b4011895d074e06ac5b789108357145c5aa8226834b245c537800911a60b0c4a28023171e251c3df87c3155606940f689c2834b0e9c20484410eaa035c06d84f71ba209647a382270cde19e42e186150c5217a42298af5014a08ac0ec831505f60bdc5b1853b0356069416a81230a7a116432c4947971e102422084bb128e24ac1028ec709823b7a4a3c441097610247a38894928b1104513851709762dcc50b49438a2629a248bc00914de38a447e486b8812110456d860710f6122457446b583be2b6a2c2ce170cb10f2e2f5855883ef19240fb43c993461432113c4f710d507b61618584801307b471482c3044e00242c283cb0a2e12e41e486b48797259c54a89bd03be0ffc0d343c98a3e2af423883c903be254c48783ff074a21aa1e4cb7507920f2c4a246b58c622dcc7048953163a26a2004ce2905862aec4b48a9703be00244df8585933a04bc5b74009874a11c425c851704b213f45e08008844f29ec53e894714ce199423881df09ea375c2578a3083db089c71481ed0a3a12f425c802312e6255c5b7840909ea0e9448a850b04b219bc2e18661090a2bd20f6c227088207b4204802315b6077c5d38f4716e62dbc48641ed844e1104714802315c218c4704863f03da0fec54f895903be16141e6827883db11047148ae1058618c47048b6f03da245c43d8471090e1ad248bc44115c218c470486670c3607b41d383d301a6245c57a8bb903be256248bcae11362245c22b812308a626b435c43a388822cc2113ce29044e19940118b6f074610ec1558bb314ca077c27b840316ed008e6ee84db0045199625e84b912990e8e1d181df129a250c48585170cc90e8e56d840314d6266c28b87a2804704bc0114227858629b44a78a87097a145c23881df044e26744d3825909fa2bd42e385c10b96194c2a2852307460ea421c8a75086e0df42584227824604bc1138a749393141c4d1cdd51859245e4e489171362268c4dc43d599d60f52308c4fd04b218425e0c4710a2e0e942a286430b8216141e78276977f11843a54bbd889a0b0c7214bb984b213f43234493865e124a113c43b044d2ece2208390975b11041554b698a2e2da25d5c441087629c25d4c441087628ba5d3c5190a2e25825d1c1df1ede30b25c7c5190a2e2aaa5aac47312d5268e289862d1345008e1618b550ed60adc0118b8e95972b2c1c3477783be1dda5d0c4551dba1d2a193c32706bd2e7624c805703cd268e28b89a2973713d47614b999c2e107a5c8c02d00620efa5c4c1151dad2b061708ac096c7142c645867901a617a45b1816c970f14cc2f6833696e713d47704b7188aa14c25b7c2c316dd19661d38658950733bc0d6850315052dbe4ce812b08c21b0a56dcadb0b9609cc26584c51d8d2d8646a84ad11792d7619f847496af26fc2038998968b28342068a00967f267c20589908e3b01dc08c43b1968a1c741d88b3e84db09b415a4b4596ae2e045a24b5794ce29f42028a3096ab0214014876a969b10ec5984b4594ae0ff454b4b3f94da100451c4b318a26115c5984b1b856e0ae4043826c95c7021404382b884db09ac136803295830ae40438ac089c3138455c4ae18a32145c5584adb8cf23b52564c38707352b061708e0e957b13d427b89a895730b842984ab788ae2cc420e4ab387f20f92514c3a309a228a254cc4f5080a3b1a541c2dd16b929be2768ddc8ccb13dc3324a2995c20f8a4e3c1cb03cd27160918422935b06840b6499d84ca0bac15b492b84ca0bac15a487b8a3224aa42fc06512e11ad657a89c880b3016425f84cb1915184e6eb866f099e3e2a194c4c51edd0bfe027809883e70bfc286401790f6009400b81f306520cc422784ef06fa1b0c7768ddd0c262a7c55887b512e62afc56089c9075213f428c84bd15c5184e30989ad101626744e286b50a163b1c33785190996170c5ab89608c272a9442f8967156a2ae44de8519087e184a4e2c99d135a12f449789610fea2b244ab49ad933a2d14555499d888610ec42b487b802e07cc22784ef1dda1fca433c0d308223c3a405c403081a290a3b7c4bd10151da643284bd0fe907ce0128017076a11242198769026a393a012c025002e07cc194c44f070e0ca459f41f3804a005c27783b5089210cc27f81f28bc7077c43e431d8a02104471941ed92c62c744dc4025804a0c7400b833109de37742278eed0fe60df436187b503da145c433896f156e28a455e89c5097606a423986070c621dbc2f18e0905f6087457a480b83be1e8a3f8c1df11091ed63da8aa7087e21823dac43b088621623c8c4ef1bb91dae10a82ba863b005c198831c8ddb26ec21d89b4866313bc2278ce0863b0cc4012801709de113c18e84b908e2377477687910ed610ec3f686ed10a91dae3f7885d0ddb077c5b746db83be21ea32bc43b0fb10c7600b8025089e0cc428b84ef1bba3bb43f986f310a6216c21d831c885f113c07183e28663005c227833108e212e401284ef0d86) (q (ReplayFast.packedGroup 6 0x2fac656827b17de2ffc1f580ef0afe18041448c0507422fe2144ccad050e0a247b2819717da2fec5fa82bd05422282656ccad03fd32de018835f196e2ffa07bc19901ed32de1f9852f180932ce0bd82470ac532c618f8f34995b00746f44bf98b1232b2145c28b17f115be2b78bec995b01345fe4ca582222fe2651c11717f1327e161815c937f145c4df412d889a04b24dfc5190a3627d2077c17907d603ba2d1c5730b451e5602780e680ab0154073467389d619ca008c01106ad1dee4df81e88ee7243c0ef89ba8e07110422187d48dc321cc45a4127818215742ac855f0af23a8c2ce856f1d26049a35cc34b00621ae234cc7030d3212b437043ff8ee60ffc20487948ee71dcc201877a993b0e941ff83d2988f03646234c199ba238546e5426384c6306264cc44f06862aea64bc4551845323e22b86828d331a64015835e98e7110455d832f1c49319e15f8a6e8d33323c34c870a95bf2b7c6334c1d983a333c0a58c728d331c8464c8c970d32020c0428f6d022a1b841b7894c992f325c64cc10f1ed9325e041808502d204547b64729873a1ca220fc3a9083d323e647870b09fe020c042849f06c6043c08a816916721a624a6ccd7129908262218208992b02a403c82f099232fc42448bfc991f00646f44c8d9eda045c3904a9d810e02141758a9c8c67315c3194c8b828e06ba643c087010a0afc15c4c85806200bc13746ff889e0d0c28744c596de1ba432684c50dfd320e01783bb06b318241ac843093e32834221881e8347068c5b74815888611044204811902a10fc21e8810902b204c22289e08cd319a44f88443102519a621f843b10290d261a4866884eb11f40f18f0084bf097c06a82748a6f110c30344cf9d0214da148c0ff052112463228f8b099e12420e1c1bd038609ca63ec4eb09de0ec263bcf630a9d31c627b85bb15e9178e2f188f098df05340b5478d825e1e32634ce99179d3196739873a987312f461c4c638ab6161a630ca3101b220c20c2c1851359317e51c80d910712da625c8b6898b303643e94c578ad20e025e2c0431789315655b846098a7096c627c2070551312e0c8818b09c1312617082bf0605311e2228e1c988713bc1648e2a987f034c73883f9168d07ee30481fb086130e60ef83288cb7049432d4c37889e0d0c1ee4a6d832e29b261ac44b086130be02d805d00c22d62171c2e3015930b627784490a5530ae27a84571c0530a602a83dc851f137c1474c2595d214c2610c44f07c9307e2228606982f305c0a581451849305e60b814d19a925364a68bfe98370d7c00f8de89833300c638814718f9303e636814718f1253663d814718dd012e02589c68c270304076416f858e05ba2ffc03500dd0a9e13082a686b3065c09c41f180fe01f46074013806200bc4a6400d8bfe0d64006801303e10a1602e805f05090ca630984c10651184e30985089827036422287549817115c78846b980ae07ba184c4430d710b8e0da82e3061130260ee8e6e97cb0b141834be38832339a5edc18b010a02b2367c087010608ec367498b806e02f40a280b50252262c0374187830e0fa44d64bd3874216225e7c39d062e0d5a5e5c0bd02ee04a25e2c30f06ca0f3419a42138892084a5e1ce7119d6159a5b8c2cd16e12f06226812f05862e225d9cd9f1b2e12846ad4b81859e2e0250cca190ced2e9e2288ee8973b112c2194b9b824a144a5ccc0d918212e0612d82a696ef075c0f94b758a362dce12d8544950b170c28d825b0a8a181c21c8a288a931524283450f8a1e11d24a3c097128d1f0e25c87c285af12e416b483f950a20fa5b7c4b9196508860ce822096c7112478f45e182ee17822e8c07d0ba12d5e0bc89ac96a3012c7164b4586aa365a598c0d91ce12c567058e7095d30b9c0564ae18352110c2334abb810602241cd4ab7810a022421b49a38c6a2f4c4d18be6953f11ec1a08498801f02cc007487b887a21ea4c5c5830a9d25ce4c58972952f0b3c2e24a9588fa078c24d41d583aa0862548c18f02d10bde10e82f6950f10ec55b4a8386820edc1f14a7d843a396a537c085010e0aea536c19d056d29965328d6d1896088c69e4a6594ca08741148c4294cb30bc10f8d3493c72d844e4c409170126fe27281c91739173e0ca85ce936300b475e426784ce275c20589e284cf102413349ad817603b24c5cb3f081a262a2e2c5c504e5058e0b1852a8cc734ac5f38d8b199a198c6b549a787e63d624d1c36717b5192e3258b5114e904b609684329317262c4c884091331253e46588d9080e23da133c40d13a506c613381b08dbf25044b48407129d06c613480328003000436f416d825a06c40b640f381e6046a147c4e7051d25ce5ab89a692af2d14205840914092536137831e818f031406384e8819b0334149494788a60e6a4a2c299051d250e12d825912f5245e58a8a37080a29aa469c33316d112d6102837d09691f0e23884b08f830e9446d47bf973219fa095c2c305da04ac15b464b874e192a32cca91080a294222cc25908b23d1a249c43d136511661fc83df01a63872194c329091d0c5619e83e283b312f40ec42fb89523c9a0fbc1f7091d07b622088ce83b3077c318863f1c1209e413980d3099e124c1f140098f2200220d5c4b9139106962018b9a804712f425c89728013002453781a512ca245c53b8ab50976) (ReplayFast.packedGroup 6 0xf4c66384550a2e298c6678a371982335406c80d319da33221e9c51714c6333c51b8cc71982147c26486c3132e3744337861507a61ebc6754ced906e06847954ceb81b220da674c6b51271336e2248f08999f333c6638f0f0822181466d4ce388aa056266dc51714b6298c6638449199e3c3c1fc84ef1982147c28e8eed0d6a24fa667cccf19af13fc208849e99ab147c28b851d00b2298a667c0d30a3e145c28e8a6314aa290c2018058999b0f4c7118ae089c3330458c851714c6138422a8cc105c20afc18381a11993147c28b8a551486202c56944e1998e33042708135000233041708c870159331e28b85191499330e31c8ae09983146c44e4cbf9c5e11aa19ec33d07b932f618783348a9312fc26485489977075c0d34cb981b21be265bc3a5045932b62248f0c994b0b0c72542f7859e0bdc6e54c0188062b4a326c2591801026e04d806e8b6f190c3268e5f0b6e172c0ab4ca3919623f42558900993713cc27b88968c0b0d0c2278604992311441f24c8388223c5a0e2c47d038a126a606cf1b0f852b7e6068ade983b348c67f81451935303660e814d028a3032007c147001d1b7e64186de87c7373c1f140ed80fa03b219cc3cd00860ce2647c3bd077600ca645caf70a0d1a26277868882b3005c0ac4c838816102449c4c4d9bea05fa622c037016a01b2613c40911192afe0ef813e92df02d40578c268047008c4b784bb157d30c6239822c980f30dc2718f0097eb10041d484570c452cc616487e28b0b04945fa8b3108c616142e04c0599d62eea601c1970279300627b8be097ff20c421f8a4697fb14c431e845515c12fee1ca89a697f3020c11d4bf7805e007c0734bf5824a054606c8150962b03644f84aef815e39824f8cee31775208e4f884450882208a566c33300e1288e45284b9114d054658a815093fb2b34511481983520364577424d903203644f4418983121642125c24d0496352a4f2c9e513ee205c5f689fc97e7038407280328c2705dc309498b82ee262a579c44115e50e161c28c8297d7111477341538886054a007c181001d2f4e1ce8f8e89af135c5f54315889e0c522ffc0af0bfd2f2e1f38bd296a305145e5415988923bba061c159018507c603d81f08283064c0a043a387f60e8a031c06316a121ae28c886a97e31114050408f80ba023a5d1c4bb174508be25e822e97df0b14120416d889a05b2560c2bf15811e0e22f878297db111433d47af889a1eba47cc4af11f1073621681cc8c2702c4645417f82fe184a383c25b0e0d2fae26e84e5064d2ae626f8c348f7b11343de451189ce137c55c842b0a212c6614d8c4895a737fc5da44c7858e131a3dfc43f024a1efa36bc2cd0d790a9e16782a7028a1b5a568c46f0956128a548c2c506051ae602b86b882a30364222815080cb0194197873b0cde2a1433640cb819609ba4d3c24104760b0410c43dd889e0f720fac1f51e42302a469c4f71ce91e6628d82610cc11d9e2018bb48e5310ec2008c8e8d1f12e4469413f895213cc72e4139827204fc0cb84308c1b00b40188b8d069515be222868e898f0a547b5435785e214c204fc5f90a9e0d5c04f806e88bb0e7c231845c87af0e7c7a2428d80a601440b8428b81021ca2144c0a903710a1e31884c7091909de2598f730549062e1628c2c8187030c0c5813a84a71024768403f807e02c40a38ea70251088e016801b03d5087e28d8ec6843b0d1405341f989ea2a22006c00d189a30c410e8c44839f0afc18241cd832e11820abc25b0972077c6298207045e052c13b4071888a036477183d680d335ac1408ccc80cf0b1c183400d801a35bc1118d3e801b08a410f8d36800b0654548400380062ffc03481cc800700140518002800b019c5f98071001a2c645fb824502ae001460340718942301a001cbf700ce2fcc122800d1632000c60384a106de01c460081f917ea3e64306854d039d07e63b38f3c839f0e247598bfc80cf019c0e6c003015a1a6460341ad83a207f2002c36f000900360068c0682bf05f47ab40ef885a0e1a076c3a1134d02ae29684e880eb16c40d682bc80e702d40374003980e000c58c800d809a37a47288bfd1922007c24e88c506ce0d7c5ff4003980e02ac5f9800d016a2fbc0c6818b031e2fac5f68bfb050203b40fc8df30006154c039400d82be02ac5f98175039a2ffc250836f001a09345fd80ef1c8e01d20e6c2a31802073460281cf1ca60c6c5fe41cf81562fcc02f81750a9a3d5c1228bf682bf027c0e68c050742057c5ff41cd81562fcc0ba819b033a2fac3cc8bfa82bf027c0558bf302ea07345fd815f180a066c3cc8bea839b0674602815f873e0a8c6004157817202dc5f78ca5163103be0ba8199032a06745f58f3b02be3012039c07306ea0dbc5fe831b17fd03b60c6818b0ade2faa055c0ab01da2c641458cac81db03b4055818d17de02d40cc8bfb00da15542df80ef03fe080c0e28bf504a62fc2077c28b015503b601c8bf1038a07f2055c0ef17d603b405540ef994603ba055c1fd17de063c5fd818b17da02ac0548ad3039e07140e68bf117ea0af41508b2911461f4422181570b2a148c112823b10e103b658c80b503fa07140e68bf117ea00e4036854d0aaa15d42df80ed17f6094e1298bf681db05d40ca8cb71e7603b2077ccad194a2b4408e8287051a0c9c652811d1806))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c39dc6070cde1cec463487b98861f4a2a5c4430a950b5e10382d690d70cbc0698ab28c9f0a5418146438c86193c16b483f8886230a407c80f0886275a41ac2e5192a1b1a416caf51033075c7b04811865e1f165148226898730e449c4489887630aa1f1c2c91cf500161ab80050a6105465298403148100860a8802105c20afc1f181b5060d0f8e1708c8701590f661708c8700ce06cc0564021804222f21d1c443046706a423540219156008446183fb117d008601084eb02a237741f1823308963bb43c18cc70896111c1e986310c2e0f6424484c3065e2aec056423389d6377411984b9148620dc52a8a4d01b206a41d18566846713ac6ee844707a618c430b87c504661f4a3e2ca4718c22eea1f1ca51147e2fc4419400180020f8a3dec001191d1df60008bf28c1b000430647638002393a3acc00119611d560008f508e0f000477942e380020b8a36fc001184909b6000826c8d8f000457446b580022f6a34ec00116510b7e00082de836300040d8469580022c6a339c0011719191e0008f3c8c7f000475f45e180023ae22c2c0011d2d02b600080ac8067000401944838002373a119c3d3041105b62548834804305440b680210882230a010c3b107a600845228a3d0c8e377426d812b04ee26347a384b91485008620983b1074a120c0108a571072317c2b382330c2a1154661402189ea161425c80208b0b0f4c76344839bba136c09582770ce50e8e7118c0a82db00041d881510eca29745288a3f088216143be84830586034c524816d015909de17586c3194a1182119c3d30d862984585899882a322f413b8a3f02a222745288233178509de0a88447118622fc13b84b9119109de1e983fb074a316477b4151917a0e8c0a8844d1e32227446288c3198e11042f083d304ed178666383d3127e24d423883a504b62ccc49e43a3913a0e8c519863f105628dc25c8a310886178231fca390f2e1b7a1d1c3a3088e22741e983b10c7e1a545228a63074a12e462f8ef68d2b111c1e9802108e212e41ec867f0d2a191e5f6882c8c7f0e8c2238584874722741e987970746331c31f8a5704ee250231fc3d30762191c2208a3d14aa18fc1d284f508e21c1a323ccc707a618c433f86710c7e191c23886950d6a24d234ac3d3074a13d45b9464787a62cd4521463f976a28f21d1ca5d14a21a7449d8a5b088212ec1d145e1946228e41e98b351459161652e8a3f046617922a5cb35147d130e25e83d30c6231ac34a863f03be1f12244c7e9139e24d21ecc44707a628f441880d907b1111e2228441106109de22086a08293081c13b412984c22e04167854b0bc20be4060814902523a8c223421f98d6130c76341f585361c820a8c8bd113a07d40a88f7d043e2304397888b074e230c3e988c708de13ec2448ce4843f1cbc5248833046627c42c28a5082a322f410f889d02a220bc52380d9178628ea0a8c8ab0fa6230c09281a902a1122622b88be843f07d427583d31bc62274462821f126e291c25e8818843f191c43a41f5843e07d44e98a33126628c45d484bd07a61a820fac3b1043e0f4c0fa883f091229245278937097a1d52244c21f113a07d441f8489162a0f4c36387e8891308cc4f841f583ea087c2448a49149e24dc5bc8267131d12260fa821f113a122452e89410c8f077c25e843d0f7912262448cc7087a0f4c33386310c7a19c43b18f4714a6119422a8c231329122649d8489098f12ec52d4489887a0f4c7a3899304cf0b94263421f83ea1e5c1d88267146e28bc4e98a33147220ac25c843f0c8e130c10f426787621e5c1e9826709122924527882f149a111425c87558c6219c43b18a4a8913122458a88388913122421e8c130ea9191e1e98647192e1efa3aac3d3106e12e4632883489131a74244464787a618c43388763132a297c238864689132974609883284cf1e5c4ea89dd1022099c4ec8a09074e1e5c40783d301b23bda0fac1f513a628cc51c84890dbf24cc12d81df027e28d2244c1f513a61e5c4158a2f024a28e451881a5145907d60fa84891492293c49b8a47097a077c5d4840915b5122666081f507a610f424486df0d8e1a763ac8a508913122434e84bd128224e424189348d3b10f41e9869d0d42250234ec43d10d633a2244ca5d14a228fc241c43d176a115c70043a387a6252c52c41f599821a743cb81f5149e291c5f6882e83eb0ec424481f5140a20745018125074507d62418a5718be20e452281a903e9120e21e848317da31843aa4483874e0f4c416825b09ea2ed43378615090619823cbcf610f2e071c10c4489887a0e9c1e9887b08a6122243dc43d074e0f4c43d867f1dee0cbc70b80d3138a122612d8c47091127161648097128e05c41be89c48d3b292452e8a51087a10245f687551066034c22982c9012e3d840b8823d03ae048c102869c998f12f425c893e804320dc0108a6289130f4c41c8adb0cfa12246354cc193ba27644ea89d710d6282625c89da9033077c5d48c748f7b0f4c63a448389060292323c26109ee191a3d7c4a9118d1d6e204867c89c336e46da841919fd0f4e660851709c2331c66783d309d6282451b88190e96115452a87bd0eb61ebc41b48198a2e138450482cd14aa330466383d309d61ef441b8ccf146e0bac40c89969993112c77647af8a3e132406c8ccc87a7333c28b8a63122e) (q (ReplayFast.packedGroup 6 0x145c27b82591822076c1138285062602fc29f83b3082e1f0a4c7c4b9131d26464d08c39121525d61d284f712e9263e0d58471034626360eb832f096925d62398aeb06aa129c13f829e890f28942398486929712ec29b42e991a610e417447c583ae034c37f44878cde170c3368a2917290ba60d3832f090e1f12098c0270261076617481d8906b0b8441a464f8c9e328a306c0290c1912262018488870b112c1c240cd88f6033218ac3b70629067e220819e8e53145c76f428b8a321ca2129c061051506062208252824f0604093460d803a183222ec17d08b9252605c8cb2928f146c63a426d95c609b24a0c645187211c45b7890d120a0cbc27a8a84896b0f8c25a8946927b09645d148118a1a19bc2e186450a2e11c44088b6e927736e46e0836917d124e66d48bcd06d236921e1c4710dd20f0c2a248f98876110c429447788ee2ad235dc9a1088226ea249c7e50886243a1c8c3910882124a285cbab14ed082e197820a88f326944858c5312ed11de221886481b7205c22189f681af13dc285866f0c2a1afc35d8841109223e41d28dfb01b6035c113847908ee2e1a49bcc27167d24d60698cac90bb24d4220844510b924d653c8443108524ce06c8c9c921326ec221880491f3210464e884891bf0964392467b9376268433d88048333066c0cc8530918b13dc27989c0910339bc57a897c906f27cc22b89ea826b04d441b843510f7139c5364837826a10da098c2c1005e006c34a8131015920c600b8434905f146c28b88a68f631ec4596481588961e0a3f5c9bd088226923b4c7eb133e110c3fe47658eca244425c89148ecb12ec25e89c28e1f1bcc3b446658cca252425d8a80888f20542238a768d4320bc38188d088d311a447844c984c21d92205c40b0e1e193a205c4c90d42102c4184725888a0364392440b8992102c350cb250c9d102e5b0802d095a102c44b84f70a1619bc2e18b990fbd13265b089e309920f4c35088c308823d1c419c8c9097621d2418cb6106121f4c33d88c28d4300b444544c9805a12b43508897110223fc220851709763d1a1e8c3f9174d0e8e2068dd10cee18f41d1421f843e13241e8482f888a11043ed421f843e37ec43c84bb11c51fae22287ea8edf081c60c402d8c9e1c3c01647678a36145c49042ab975a0aac21e895a819b0cfc24c402d8ece1a64327850309da1dbc24b8057067e06c4274880f0a0614c441783bf005a07f4066482f8d32206e22f80ac8edf1a6440785030a621dbc0cd880a8ecf193c24d876701e21a64327847d03fa13942818293101f0bbc056480b8d3202b23f4c34309311efe479844111a9152e4e4854a8f5f2a545fd849c8edf126427284dd08fa07f414947678d3219ce24e833f0ce5047e728811e8e773e0c34c875515211c3e34c8605953e0d0c30284990e1b11f43be46a1895a23ca33fc3931829031e70380c68cbf2ed433b86790c7a17a45708b711c4107ae018801f03d5116628d84588c9f23e43d788f9118919264058a5483f70ed422481fa86b314a41ac463182d6110c2f145e189de0ed427445b7908e304c533454b919a100c4684345889e0edc241877d068a0f92266cc2907bd131e28d8b6a839f0b740e744c3888a206a254c2e50c9d11a620188de88b3145c4fd43af875e29fa223c815088a216a1d7cbed10c50c26223882b088e110c51842fb81b22f82105c45313890766132819b032e01d4149415788ae0c22010c15719ae00820a4c2cf029105b6230835682af232c2618157057e152a0abc4c30042131c0ab86d7198d055e26384c300420f4c105816d0bc21cec0ec82fb088619fc32f86311cbe16d470483af08b2055c7bf82e282af055c52644598e1e0b8a1d7c73705c50bee4eb893914a6295423784a903be16dc24741d989861a9c171416d8416131c261802107a605b40a182fb08b211a422181d90ede24dc22483ae83b30f4c4c78909076a11240ec446990f6264222cc3d313aa25d440783b50892116217dc021031627540328a4a82db130c10584c700420bec35587e902da30e21d7c3d3126e0ed422c42fb8316310c417420b898e130c1e9889d0d42308c22a85e108d2049421f867f0cbe1efc70b8e5f0c9213342688421055202041058f7514be077c17d420b899a1c3449f893d041612a463f83af008a123a234c4c30bc20f4c39d87e9106220dc21d84688bc30b946118f710bc22f92350c89d098e0f4c3b38833087e1a845a983d30ede24f243dc26110f51a861e986a1121120ce3b384c7098600841e9883312661fa4418843b0edd24ce39d84c290f724e455f8a5290671aac3fd4765840e2b1a263c765098e1d9e01086d709851d964ec8765098600841e98a510e7620cc221867f1c2e1d9c52483b505c6112422c899285c70a541714767973628fa39dc6ab00411b5e16286888987232c36b84c30a960b0466386d70986152c16084c7898e24ea2a5c6890041130e36b854b00421cec3b388c707a612a427984c3107f110c73a476780421e443e9473b89de0f4c77684390e75152e36b802107a629443c8854b10651b5e4558021118a20fc66384b90a42276c43d8a4314aa202c3b381a90cf22cec56985e9132e115436b8e2090f7310c25c8836907f2314010883f113a0194529893d1482077c57b876680cb11bc2798064907f2314010887b107e) (ReplayFast.packedGroup 6 0x3dc00a808b09ee102c284866f0b8619e42f485d305ee22e207bc015011613dc20585090cde170c00480f7025200543f041299732235a07bc259081613dc5f080d301ee142433785c313ad03de00a808b01ee04a420584f718e2142433785c30012053c432896d08ee2ad40d48b9908522a0411588d315362e3c6718c00829f102c61c89670fea0e8c49f412989ee102c284866f0b86174c33c85e905ed03de00a80f7144d041e284866f0ce2191414340f7802a022c4978095881630e2045c4f7002a102c08385090cf217a4337858f18e2075c12c8be10252053c07b80d914f6388416682cf13d20b04120808b012a054c09185b10d2a13945ae40f7802a03dc3f04107802a03dc094814f04b213dc20581071051053e12c84f708160d141fc8be10f8a069a094c01504b203dc27b840b11722f8409487e101b2235a094c7e104b213dc20585090cde174c5f08b3700422cf415383a313f1041e17d8a1281ef13dc20585090cde170c41640d783ca0002052cbbb014a034c10540d580ee2e4a05fc5090cde15ac32284710dd226346a340458a162eac21e8aa0804b2a8421f885a802b009400a840b18e2075c1fc8c070a9501062068405152500960128045002a0354205851709ee142433685cd0cde170c2c7850504b231c4608828503ae0104209829d017e0cbc18d8d9701ae0c2442e83550e0616da06bc4f70a1219bc30a80d7182637ec3eb40d789ee142433b863d11a208cc41d884306aa20aa05fcc1109da120423a80f71b22138c23684dd044e083405f83131ab60cec0e188d10bda14cc76286a8804b050c00a8045090213dc06a840b0a1219bc2e1850504b2304441680090826035c14e81070636365c0128441078a2bac4794025804a277c4f3835513a5041e63881d709ee142433785c31822120428b847501ee135c01289df13ce2d144e940d7802a03542058c7103ae13dc284866f0b86304402284810c2a145c2828ec709760a7406b80f7065e087a07bc4751b2211b41e3822681af009448c40c18686113c0718c15085e32b437f831509be0ee4564868505b203dc32e8530808b102c00a84f70a1219bc2e18c1101a62754638402598e213dc284866f0b86304402082590cda17342e9876f059e2e0460c8283018206fc0f085a301b900562058159004a00543d840258302056427b80d50816142433c85e90cee18f4336861f0cea194428b8045088e0094609885b1092035c4ba83ae804b141453b8a691082388457082cf08aa115c32f89e5004a2ae4538404598e213dc284866f0b863044020866d0b9a096414286790bd219d4301856b0ba6145c23881a31d96011449e81db078608fc113844304be10fc0a78417075604a46988b2f0a6614ec16a854d0bda16bc3058107066a39e41bd8bd31655060606a818109ee102c284866f0b8620b400484a68303050c205804589ee06ac0d180450a1219bc2b58ecb08e212e433685cd0b86145c12c8c1103b63b1c11383c3050a105c1d583ad0d1905660ac840b090d056617484f701aa102c28486770c7a19bc1bc8535094e31c42f1816b03022b844aa845508ae05644ae45358a2e13dc25c81ab0c62234a1bcc40b00120de4253c8a50ede21fa174c40b090e035462182e9004223c41d187dc85d3102c27b85090cde170c28b84b905d2068a243c01508d10de62288810868b326413a8345186d060628b894a81ab06042058dc906f2129c411848109ee141c336861f0cea194433785c30a2e304457a8607008212ec29a8b9901aa28045058749142211cc1aa8487172914d640e8821103e25d441344a786f2102c27b8dc90a0e273c3374487894e0eac7ad81c30b3e07821bcc40b09ee3724283866f0a6a102c6e4844f1022285c50384f70a0e19d43018517144a121c1aa832f06f114d64118535047f145c11f4535943e283c5f6882485b30a7438e41818bea255c2058181141a285427b8507140a19b430f86750ca225d451041818a6a13b420584f70bea255c28b82d9030212ec22986611bc224a2330c4bb09ee141c336861f0cea19441d2819f124a25d4496419f8592067a16cc957081613dc283866f0ba6170c50581430a2e2bd460881d700823d840048995124e272c72d8ecf09760b6405e8b3501ba10ec2b6ce670ad914d62fa8535081613dc4ab85070cde15ac3228a0d142a287c4fe83a508e22dbc6a38799065e075c4e684b5001114d62fa89570a69067e04b819e8a6b102c27b85070cde170c28b8661141e060457a88190a69198627b85070cde15ac2e185170972263c0c089928beb37242fa80e319761bfa2fac40b09ee141c33786450816310c439453f865e2da21d9c847087e2a2200ac4f70a1219bc2e18c1118e2010433685cd04b20a142b58517097211c476586e903b61a2c60f88d30cc2097c21f83130a7e00541d985f5080a0cd2345c0410a1219bc2b5851708e23b2c37481db0cc202fc189868b1ba5078e0f1847485ef2bd444182f7114d278e28b889313921f3a4eec4531829276e16484391829276623881f7131a2dba4ebcaf513ab075c37f49cf8b862bd43e28c109393110c33e4873916a21cc6a349c588161d9430389091872124a4e0c4410ee5266625d8180932b272c1038926878712e46e8866d0a2e13dc12c83c31d8d264e5078b1d124d105e0228ecb08e2))) (q (ReplayFast.packedGroup 6 0x8c2148c3fd045902361d283fd0119073e13282dd0522073a1e8c63f04790f3e1aa84f91bf618643288ad08463077c11843c980a20262116c3a509f208b218cc5030631054604c8158808301040a843c789b6378a1e2c301055d0c6617583188787021c5fc43b986d600520b7c09705923a247b0415d822a043c794408f8622023a06fc2c702ba05bc06f85ce86d7041c229836b1bee3ad426d879706f704ac056436b820e06dc41a8067020d0ba61bd8b1285bf00c4562406580ca25c2083c015020e12bc094c4810041041e16f84ef089e37dc16f833105be113c09484b90a2e30e417484f70926041a174c12918720b7c25c851705d2247441f87e685d311c425c836b0a110b7e09484b90a2e0ba427b83b9107e0b7c46843b985be1f52174c1290972145c282876907720ba44cf897313910ba625c82e887731da4401875b0ff90b7e27b84b90a2e234c7c383cf0dd104a616f86d7077204a433743b9922e1432094c2df0b861f8409483b885bf30e444142b7858a3dc45f783970a560b7c26d8be50d6a0ada1dcc2c5137a2fb434489a4876f12e429b40bf817e110c32b43af875e10ec21f87ee875f256c22187ec820f19f4083886b07550eb606c827909161ab2083c107098212fc66843ab95ce12fc2658be0833f0d0c0cf41d383a608621d1c51f0a9103d613480f4867b0edc19e439187a20ec20bbc51917e900fe0bb803e86f70da4588408b811619f21bcc25904b6221a1b5c6e90cde19b41978a8486070afc16f830286770214044843481830b24060432d89da13a438683de863f2cf432443138a36145c4f44309874a2dd217dc3a916e90bde06c8cab0da2141a174c0d917da2b9c28b89bc85b303641ea8b9885a711cc34342b581b21f22153cb4717310a962678aee853f065c05640f58a0603d2143c87d088221da142c083050907465c881d0801b021c006428594ca1b3a006c6990106003436740f585de03d414942838c86351a13ac1cb0b4d09c61308c4e84bf081c394425587f20822119c3a70f81000666d8000845712ec26441578352055a012c8f9004907ce1aa81f28007305c6078002844f146c28b89fe827b04f40ca81970a6104b622f812c843f0c7c2b0421580320836015834b1575082e10a82b5032a0aea0fbc93903ee2f1c1b78da283ef0dd41b38bc883e711bc2518625091d035e27380d68117234c04541dd8a32146c4f941db87fe1e2c3dd83fb0f3903864d1863506d603820e1c2df0431051e4a68b3906d2305c00181c3028e31b20e1cc7906d231ea0d5c02f0695068e10c823c80d336ac0348662833f0f7464c848282b3113c1cd414f848a053a0a9c3691acd053e05b82550b7a01b208fcc9b1da103a66068d4681cb00dc01a800281c318d45eb40d789ca0cb2060c44d1829000637f8c990686113c5418ac900a2000413a8098817f1f6c21f88e6802b005405f89bd018220244c480d7080626ba06bc1a90886102c50c850c8183005405f89bd081626bc27a84030a0e19bc32280c10a421fac21d80e3136e32b41978343138612540eb8f611f0a2452060c0bf002a26bc27a840b137a100c283866f0c2a19b44cb80c1134a28ac1d28dfb13860cbc2768ddd12fe2dd4645846d160d030605f8015135e13d420589bd0806141c337850518862454004897f098e03044e140bf802a371c05f80e9002a102c286866f0b86035c3b480e10012039408f8441029d047e737897681cb03a400a80bf01ae1da420580e100120e4420a81430a1a19bc2e985c301ca03de220889281cb242c4c1897708f2077412d8e71040e0a9405e811e81c3276c3b440d788160054286866f0b8610e41a180d701ee03840eb80e5100607cc21f80d3195a26ca072c4430876200449a81f281c3326437f8f0101c2039438340f78686038c00486ff195a075c07b843b029f39bc4bd40f79cde25e206bcc99068619bc2e1827501ae1df4069847b19263c0205fc0151b8e02fc0748521002a145c205850d0cde19b44e2800902a603dc35d899108e227040fb40f78286053c07b41538a42105421d86ed0ee60f220a7c3c10ba6170c4a0891112fa2d246298c09040e02f472d811f81ba0b4c2b640f79282261a05fc0e9002a102c6e3852113c6047c286866f0b86148407180f71ec202fc0eb86ed0bf6220208fc50d0cde15ac32285210ed2276435d40f789ea3d844d581d7065103a607b814f002a145c20589370a1a19f4336811f01d2267c4d484c3164a200a08fc4bb002a03dc485890d09860e9427a87e500122414489847316e903a659280e913362fb43ff40e9964a054c49b850d0cee18f4336861f0a0a056426185e5074a034c14e880715d609c420987fb1a820d5408f80e9053d06062258c1482b324dc11987fc82a7260c4c28bed074a067c3fc414f81ee0054282897301ee005428b840b0a1a19bc2e1860709721d944dd867b1342067c268881904e503de00a8dc7002a03dc64c8343089e145c205867d0976054c0a7890e82a7102c00a850d0cee18f428b80f70cfa12ec2828153120e030411987e482a7102c64c8343089e053e13a80d701a60384072870716ee3c0206bc0d70a1d03de00a8517081603dc0a789bb09722af473a414f881a008207bc0150a2e102c33e84b90eca261c4dd850d0cee18f462182331009022e42589a0802b) (q (ReplayFast.packedGroup 6 0x354c0518d5d0342030c05780070212092c323819b0239001e0518d5b0186320402e800700c232d46ab831b1aaa0f3406e41099aba00ec6a9817b007e356404080c31902158c2cb810d1866020c0848145053e339a084c17b007e356404085630b2e0422086c17b018632040a68109821a353a06ec03f1ab20c440618c8100860cd42f685f30bd615cc1c080dd082a050c0a280c919cd00ee0518d5b007e35640618c810212355402183cd062204fc5c9837318ee00ea09fc0c31902028c6ad81091aaa0f346ae82210b0a30cc04286e3017a339a084c1090146356c093836d066d049e0618c81072a30cc0a6848e81d716ac4a485b88147028c1918d5701d635541b38d5e820b01dc61940eb9aba028c01f8d590646355c1fc80c319020e4c1ca8c33016205342c3855d0ae215e4075828d0202002c65a83c116ae0fc40938c730c7503ae5c980d586de357a051cd5d0186320405180d5172600dc05a806f0a9e156c1ca837681ab0134051c0a3015f02c405a80d51865028e01f8d590646355c1ce83171aaa028c2cc85770a9e030c640804300c202040378b93051a15940808cb5017603ac0578083015a16140cb8d5319ce0b5473140af818632046aa8043007e35641918d57062e028c2a7806f1726040465a8c33073605341e084530d4e049a051c5ef018632040218128807f0a8c1c68c33020a342c0618c81029a0e246aa8043014600fc5c98787015d041608283890146044c09f82a30f0d04fe06180a30712320435a8ce70296044c5c98d55008602ba090c16507e615fc3008e94814704140518d0b024235746ad830d03361d8a051c4cf05460cf46ab8d5b01fa32d41b28d57061e030c64083cd00c200f403d80bb07d6061c6ae8191035e162416880a3135a395432385770afe09746a585ef0bbe06fc19c813f081d06be1e6803d1ec617e20c3c1871bea2f2a090c0c31902356c058817d029a118c0d783890b36355472c8bcb02410aae0618c81031a064c1558d0a899f356c5c980c3190200dc1c68389186635541b980af029a052c68586b519cd123e2478108824f030c640803d0122049c2c28d52891f030c640803d015d105e0648c9f02810f060618c81029a00f465a80bb02f20a1c1e0857101ba161c005855907f617ac5a68bd307bb306c6ab43c1818632042ae8586850f030c6408b5718c615da01fc37d07120e341e08d55186615742af85790b3a00fc67382a307b900fe0618c8107f202f4309803f150e05fc14343dd839a0f721f4cb5719690f766ab80c3190235740be8073135a32d40c987628783030c640838d06ef161c619433d87123552186c1a101860fe408e41218546355a086c0b91d3901ce1f383f3050e356a01dc03b00e504260268b92815f17fc0578680820b0e3461940fb9ca6357a061c0fb0186356c1b083b081f7030c3908412818704240618d5706362c0c1ee84df09ce0c9a061c109067a356c0618d5516c60dda061c1091ab60d0c06180fb17260db401040f986da0432061c0c30212013409040c38212356c0618395071230cc6ac810501f22e4c65a836d07d6043663485fe8187356c6aa8b631bda030c07c8d5d19ce32d41f48c4d179504261ed8d55021a2e4c1e081091a160c341efc3751abd0dde1af8d5706ca22fc1f583e7196a35740cd8460861b02d401d806f0a9e17bc65e83351aae0c341af43378636355a155c98b19cd04a60948336852f39942ff428d82f20a1e0808cb484c30ddc6af41ed8a5e354a022c2ab008a0f7a07bc261050d011607b81ed04c2011414687bf050f11cc0a441ed8d42011410d8009050d03de07b81ed005a0a5a0f6c1ed052f2dfc20b41ed8f7e13cc284866f0ba6170c3508045043607b400482ab0a3e0f7c24782871cde0a5c16684cd90361af2155c43903da1a846ef8ab709950a3647a844111ad0a1e4518441113d05c60b8820516410116155841705560a1c02286a1099a2064290832882df096c40c8af0808b1a847b086a1164a05bc3508b25008a0b2421c828d025e1e5a266c40b082d132e09680ac87eb14044a240f781ee2232155c4eb0d4210e41fa8f190d42389c15543f58d420b24143430387fa0fd20e3c77903a6308c10c82170526066c0e3863f17dd0a5614a826518ce0c0a0a8c7f111f900c6017803100120542264ced917d5131e16389dc8987104445e429794fa151a0e7c501052e073c71843ad8c2a170c60f8307888a0eb215ec2bf05c20c1c35a8ac0829312ec0a441c985961dec15e40cb8392032a260ce51009a11d225fc06101020e7429e44a786be0382249c49306ce0dd45be43a180fe1cb2008c5750bee0fcc1d0801102c9128e5c881ca892b063c0c8874a892734841b78b7a841712ac3ef41ab803606aa0a8c20b02761daa027c04f02a109a61348e0c84f316ec13c448f8d321c1437b89990dcd122e29482370735120e54a803303ca19ca0f1c47d03c50d2627183490905121e2258b4288f313ac6f14447888a24ca0abc51902ad0d062398728865b0ed45b184cd068206c4196443d89ae0c6c24c434783a207f219fc33f068e06c2214c8f708861f8a20bc8f7088223621ffc0d911b107b60f688d1087a239a0f6c43b03d90f7e456844111650f560ef8882879f118461141f383be07ca16ec333079d0236255808c83e712ac0f94231897a) (ReplayFast.packedGroup 6 0x104402281f5087a03bc10083f90e42045408b8103021e039408284f900be028c3ea87e104b20e9428b84730522134c19785cb0ea61272051c4f9035222b445c8259074a2e6428b82d280bf22240d487ce80b70d5465080a31996359c5ef854d02f202d42ba8ea30aa214e40fb827f02ee2d44681805b0a5e35dc49d845b00bd041645b81a90fbd039604f832f072a03941aa87df112e237c46a40e59a1a2df465780e512de154468a8cbf029d027e249809e8203066c08d804d07ca0f84294887a81ff3014608405f80be0e8207ecc990c0903ee28b822a81f3021c14240f1888a0b62077c021007e03bc0fa88aa81df0374229803f01ba2c9c43a80ef113a2dfc463888b01ee2322077c03f09d6377406ec0dd004203bc3e9803f0532222c12c8f6d07f2130c24e832f0e4903be3e981d701ba230c077888b15ea172431e8259007e03c40d485c5059a1d2c22a8ae107f23db2078c29b115503be14c803e81bb1c8401fc8c31196102c077844f00420d0c46384f30a1219bc33685c31452037444e8017118200fc45f40ef9196102c46183d3117a01142048bed0cfa1f4c0108b25106503767378b7503ae3c0a06acc15072e08f2066c4730459032634488d08187075c32d402f8c2a18a401740bb994e362c5f38c5d1b5634ac0a682da816f033424140b381b22342057c4f304f102965b2836716cd028e6508d29188a2f7a04fcd291a460da45c1409d802e0e1a04dc0ad08be1b7a04cc09916fa02e45d84099816e02d468a406f86de0dd46d6405d89ea322a007cd8d19f2346c6b98d7d001e314202bc90111ca0d54465401780ba112c03781e9182a015c00b883108620ab434d40919b12359c6658d291b521b045ef405780de017422580090132024402b81e700521e0c0564099889601bc02e800903d230542768ce11c7e03bc766852f039102461e4839a80df01bc0488137010a19ca048c06f0936127427183890c1101ce43781df112901be40a80ad089601ae00c8f7f0419018622282f680bb017422582c1182a322409a80ac80bb0174160844b085a14ac16084db14da191c15d405d802e112c16084d90861011e20586e8807f102c244403b835234c428682cd17fa19da01bc84f06aa20e2017c3a70149004622982c9012e05c41f1400b858a0b94611850317ca06440e383d0800f0c8c00880071a16002c01f8d591aae0c5c0618c8101fa2e4c07f80371ab603e41b68c33013e0e542f78bc51aa900460038d0b001606346ab803f018600440178d5b07ce35740dc8ded1e1e0d840ed86c7007603c418c84a9051e0d6201dc0071a16063401f8d711e661822017c0071a1603fc0054011800e342c00580ff1aae356c1f38d5d000e342c005818d002235c4297828e8023356c1b083908017355c0038d0b196a002c00883eb0226356a008c00b196a355c0088d5d000e342c0618c810226356c0c3805c8023355c01f8d59062e0e7465a803b06ba00442bb8569070611cc5e984150afa17742ad85830016001c68581910c8e352c03580610a5e354c0238ce70276300c00d802f057e09b2023c2f3007e35640618c81160a106c15085a51d1613ec13e8c33094a011c39d809880d7050c037806b19cd01be0a180071a16030c640815b1866353c01e80b3012101ae0038d0b0322191c6a580c3190202ec75081ec80c3001c2a08d0a80b70ac410c40119aae32d40618c810176004201dc0c3190202ec2fe8df3002305940bf81851aba339c6a980850b09002e65a8d57007e35640618c81172600dc008803b00162f3a01dcb9301aa355a008c011172632d46ab83f31aba03546ab80071a1600fc6ac8ded082a0e545e98c33052e182a008c0c319022e4c01b8cb5017600fc6ac8d57062e0e740038d0b1aaa1e1c0908d5d1bda10545e9860b0be204a2005c5fd0c0237cc2ab809b1359001e01d8011000e05f401f8d5901863204030806b186602c42c3800b0aba156422b857902be2d5c02d80dd196901ae01d80110212001c0be803f1ab2030c640806f1aae02bc25f806b0af201cc3c3406f813a028a035c011018632040848d550086001c0be803f1ab202bc25f8e591cca01aa030c0a3007e35640848d550622030c6408007073e0324619809d1aae315c030406b80de2f3c0358b92813b00fc581809c81930c442c383cb070102761af8325003e00bc1cb852b02c20272030c011007e3564003839f02fa020403080af0ac9028e01f8d5902123554188800701863204673841916a2162c30783d6813b04e4776809880e7040403983e8807700fc6ac81091aaa001c0d080c319022c0c6ad809d19ce028c20a803b0192050416185ad082d028e6ad803f1ab2001c0848d55073e0c44051863308b9028e1f380a2813b02f40a284191ba61edc5a8401181f600445c983dd00d701cc0034011821235541ef810900d6030c6aa8007034200446ab835f005602b408681188023030c6408043013a01bc2a680110209043601f8d5903262f8c15540fb81f6041665a8d4f048e090c6a98d4b010e3a3a07dc0c319022d5c07d8b93050e041207dcdf30aa6027408480fb1aa90426093804d1726357c1b7833681bb04045c94007807e3564003839d01470c8c6ab403b8186068408e40078146356c0038261172600ec02ec04d1aa900ee0518d5b000e0dc46af40078076)))) (q (q (ReplayFast.packedGroup 6 0x15ac0af4165815e0dac03e807b0f1a1b145f5878482b7005c0ad41638662056a097c66f0ad618a42e9812f02b6057e765812c82b70d6c3a0412f80fa020415f812f1d961e9c32a86890f0904be15f807d01021e9432a86890efd00c6097829507b20afc344866f0062170c2c7815b0ea613b4670839717dd056e03e807b0d3e2fac38f409d8af60272018c0af0a0a0afc040807f05c22b040208689082600c41a681cd1af100c615f84ed19c22b0400b808100f60acc0188543013a0e6462d412f825e19ba0aac473096d04be2e9835b0db104b61ad8742820302bc20580c980821432057c0c9015e1b72064c0c90d9a04040968ec50de904b609786d30b2238243a985911c1204bc3698101025a2e6458e86e519061bea097cb7f025904060af86968193057c04080c9025e040435886b70d5e107431785db06b62cdc3514101825a04bc06480af02aa1e7c3a68ec5035216442c685931c12397c2f3835b0e7e049c3938c1105f2034c16684110e962efc6f6810082ab02bc36e812d0dea10fc03e80811d8a06a42c685931c2e179c5d08420825f055406480af02c6049c0ad80d9025e059439f416382aa0324057816302b71dd4468874902b6189c762416380fa01ec5f5812f0b221c9c7048b98825f01f4040807b025d055602280c902be01f404086b10d6e1aa428c86550c5618bc3168e090bb6199c1ad86a3024e058a064c155015e01f403d816d02f2032439982c1185a1d245f580d9031103260b680c9025a05e40aa84eb015e01f40408ec5035216442ca85931c1219042f38c1115ea2e6417c80d303ae0b343a5845515c20fe4787873905823bb41208427084a059c66c40c9825a05e40b6815500fa01ec45182c102f617242c98beb019105ee6088b9910ce23420bcc155025a13ac0bd88a30e560b040bc417b825a0554275817b08923bb418e871882f705b40aa80af02f61ccc39c8ec501b2164430b85670e7905ee0b6812d09d602bc1608eed02e21c6c38f8ec501b2164430b85670e4505e67768171933a109c361416d82be04b40aa86a309d633220b1c69f15ea1abc0eb8617074a0fec5dc8dfb08da121419784750d7d05560af8697025a0554433816482ab055403e807b02c623420aac15504223b120aac12d02be02bc03e807b0e9e1a94221835b0bb2164c5f5815510ce1d220b1c4c906b504b6057875702be1b2403e87b91d8a163470b812d02c61eb2096c15f0d9202bc3ab87b91d8a163472f835b025904ae095827682c7144c3cd415f8e1202bc714815e82c32b2c642838682bf057c23c8163042e0e340f8415f88f2085c0b18161039a1d2c0ca815f05e1058e23c807d010201fc0b1821719e5058e23c816d02c313ac0b0816282db020403d807f042e31020afc07b00fe0a6461d412f8caa189c5f540af815e04bc0af870882cb3bfc1ad415f8ebe01f403d829b0822057c3c7875d0eea0e94624873f06b617542ec86170b262bcc5f587a5098e1ac20afc29b0ebe10440ad862f0bb60d6c624815b0c56188439c873d0e6a115c181870082b701f40408655083a1dc2097c0af00fa02043dc879f0ebe1e4c1d4812f082201142118ac30c5e228c2ed835a825f1e4c1d4807d010210e4211862f0bb60d6c58c88a2825b005c3a240af80fa01ec37a80af025a1d141ad85d70bb216d42c9812f0d92110c5f581550f12034c656815b09de11246fb871482b701ec03f822f06861f1a097c12d0e8a0d6c2eb8653098e1f1c76587ca825b0afc17085110f36056c364812f025a191c15c415b80fa01ec616878901b21a4c5f540af8e5e1a5c221869709fe01f403d8515163202bc1ad85d90b262fac37240af89fe145403e807b0e7203645f58e190536312439a8739015e1cf20a6ce870481052e45d87e3035223da0a0cae50a5504fe27584ff064d04e627c84fd112d04de220868e81c70c8c6cb40af87fa2b52020c54b026e034c071840b063e0eac25c83f908d2301c0eb80af008104de1fc80e3081604a409b831f0cb22da41978c20826f04a409b80e307f2102c6108001063e0cbc5b48658826f0fe41a18c90824f0b044ce892b0d86065c32340e38252038c09383b3080a2ffa093c04508720fe42058f7f1e1e2d8c069832f063e19346e384c50cb2301c19681d709e209e2071c3f90872011407183e5025214842058343024e00841948c39080a075c7b08952826b39c44514129881a100c45f412786861962090c3b5195a0e3c21b411d91721f840d488f480bf017c449410d89fe05b2084ce6f11450416237823081ef12f40f940e599a62a1402240a387fa0b7202dcb7f082201140fa80a301de10f407b849909ba0d8c08b810f0206045423684e307f20414072849908fa11b4086849d03ae096427e820115ea17042e485450c7a0e94235846511aa016c1f783ed06ea2d62082c3f90daa225c446863708ae132c44840f781de0fe41978105093611b426e836301cb042408684eb01ee225c44680e5052103de08683f909fa096408e8cb711aa05dc4678bc10182227c07b8876823b23fc11688d6821b146428b882f177a23b2084c8ad111222e41d28dfb0a2e0422082c3f903ae0412084c61b0c210416077810511aa223446b82590a2e11cc57a81770b96233c29180c1097621da082c32f09d637ec30e85cb04e603966ee83788147) (q (ReplayFast.packedGroup 6 0x116420582130866010402e807d88161d9438782a70cc901a6611801706d601540918041118a112c20585070cde174c034876518e20964010807d0976089415489fa80fb0cac4b640698816010446285070cde15ac2e9845900ba047c218890908ee036c1be827116aa12c202ec3b5008a022a02bc51b0a2e0c4c12683a280ab03e4025405385e60a7402980e1129e104c02b80e280a723dc3f1842900a6236405088e480a7001c027400f8096014c0078139164607543d7849709160352007c4ed1c36014c26e84e301e214a4160800f067610cc05b813316fe0d5a029c05309320b241978f6d0936075c0b3405382be126201ec4f90611009e0268139152a03c400c802b051207f41af8de900a6017434c80890106009c00c8087010a32640a780550079014e015849d03ae014c253805d9932104a029c6990e6e22fc3b687610806017201ecd6b1b7e31746bd8d051b8a34ac6e18ca7016200f412481c1030602f41294007952a07fc078829d000e0054026890100a601fc191807c80a704e4078801500a6075c060814880a703c409c829d002a013454a849b120207fc27184dd08f6001c298835706be06545ce8152809b04e40ea80d5001f04e40ea800f093a0e5411d400f801e013440d8b1e809b013424b848a809b0314276849901560c6c197800f01e20b240f281d7018a2a5427684df06921ef43ac846103fa03d400a815902aa3db2007c52f01e20b242a0823703ae04e40ea8529018a2a54042802701521a64230852d1efe2adc0fe800f055e138c24c832f009a02ec7bb829d00a6055403440bb8d320a4c1fa810303b602ea062c4e702c614a406280a918a903160b184e509320b2409c833f152a1394078854109320134197849b03ae09bc06580c50232046c14e81678fd205520b1c4e50cfe12620acc29d08260ec45d9890082730b040ac816309ca137453781390a620bb40564139858204e20b1c49909da0e4c776415989da33220aac3f902aa15bc0ac87d6829f0fe40cf83b08293052c44c825911762a5c454413994da118207fc40d080e29d207cc2c5030103c62768df7058a3dc41c980ad072e078c08081a281d7140c016803a81c3310c02740cd81b203fa02dc5191d49014625c8cd28097013c02980e101e600d400a8051065e013c022804b1eda0554066805b074a0024078815881c3238401a80f3002a23947b683f900a20cbc027888f119a238c43c88af04b211cc39281490fae0024450405b905e016c09c83a5128623d461888f2819b223c02d889280a70fe47b683b080972404472889911b2240c12c8517019900d617980510096058c02781f500a60e540da84130762202c5f38d6b18ba00d40a78d8a80a7014402580f3009e131c1ca82bd042e01e420983b1065e038453281d71362014c05682af08260ec4131819301d5038643887cd00e221da029c7e30fa2102c64d8c8a80a303bc24c84dd093a3de44d8870700a238fc1af84ed09c6014c025804f01c2104c390829b022a02b404f815b02d2051c07c815980b61f6a07cc7d7115e06a446e404b809a126426e84ed093a1264271804a81e72dfc0ac80f3009e0ec40568f7901f103ce281804f09da02a417786bd08be06440cd8347052616a427284c102ce014c079416789ca0cfc23a41658a062a7436181d90159058e0e281fc82b3013c209415591a2016c46640a786de0d9c5ea404f8686013c0ac8155014e10bc17f415589c61fa2027c6890686013c04e82cb085e0ed43f9415380fe01f2027c34309da013c65683b50fd2127426e805380a6271a09bcd6302a62e7a027c6ab0fe60006000804f02b1032601680c881d701543d54031806203aa07bc031049d031e0fd8cac8007000c36d80ef11d612ac24081e9064635241aa88da817f13e407b400380063dc4056849505ce2f92001c4790fb2000c1ca80ef017e0c8c00180770822038205fc00308f213fc24084eb017e031c3ca40bf88f20554056815b092a03bc46780bf01de0ccc60e40bf895623aa001c47902aa02b40ad849501de120405f8163026e05940018333119d059623c816317ee2b2429483c5048104de09b80ee82c705642088b4a817f02fc0afc3931c8504de42a885110ae20f4255813682b706540cb874a817f11e405f847902aa02b427f82c1027a0cbc24a80ef02b6215442b84ab16d1056e4df80ef09fe056c25c853f0956127c55182551435056e077831b143a2abc5528a8d01460d540d4840114e625341ed8d2682ab120404180890d321e8464486b30f5214a4221853f073504be3c08b91043104b65cc80d90ea104066258f1c81bb12ec12f40af87fe1f8a040c8e50fc6236406c8bc30ace2604365861c80ff23bc47b845711c901f66d084a11b3101ee46a88970fbe08cc078401181a60042018c0af00620bcc00a81010cde174c2b5870100fa0bac03d407d8e020404337856b0ba601f403dc07b025901f638081010cde15ac057803105e60054281840b0d7a0764020827700f61b1401d87b280f7020403f8154806300c4057807d0dde1bd40d286ea806301ec36e8031025e13b47b480af01ba1b4c37a84f71e0d04be05786dd06d61bea03dc0af005a00c40208cdf0e0100c636e866f006204bc2e9815b0316058c2b585b300f601fc765822f0e21056e2b585d30b1e056c76581650ba6) (ReplayFast.packedGroup 6 0x364001402780e212041dc8055019a170c01384b900cd009e04a803d019219b401686450902181c06a832f00ca009c06cc3b5099503565b7885e819b19bc06483b880e30024240807081970d441a988e0818b14641d4841f09f23842053c46d0bc10296226812102d100160028172803f007c05384190149029e0538bdc803f2f441b38bd8800b0b0c002401b803a006c00f8015802a09bc060c3bf00ed02f6070803c802339bc73881d7002101260248160806b012401a40bb8092386a05bc049025d02c602484a2815f012413440ab809206b2051c0490f0102860248274813b012410f40138092004a031c04900c5022e0248df680f301240e54077809213a202bc0490a55009e0248003075e10ec6ee896512a6228c23884f501c9005600e801f08fd000e00a800300ee005602488ef00f2009c02b80e1002a26d4064866f0ad6310c4ae808b1bba27cc5558207097611cc2594015811603bc47784ad004e015c621845101c230e400a408b804e23bc02b8c4301de022c2578c3912bd022e01388ef00ae0384554407991de01e402e40898092378a040c0491bb900564b088ef00f20054064866f0c8a102c4ae8b6f065e11c42e1866d004e015c514800912362dd427a808880fb12f43bb404780923bb2013c027008e01de00788e8808f000c013c07711620204553802700ee0054064866d0cde2a940fc8aa100e212e4023847100fa228a040c08111dd0226545809512a102060408077002a0224045813901e5000609c809d06860002045c81317da03f44f0408980ee0054064866f0102022440989bf13ea0edc4f9408980ee01c2040c25b0102075c73785c90c7a022442c87b50352251c2e280ef059a0b3c4dc86bd08aa2ac423384b909760fe407f8aad068a258a044ce6f0b9619e403b80c9002902064778081010b01fc01e408181021f6409480ea810301dc02e8107136901fe2058c07187e1bfa03ec32f01c901de03b8079804a23ba03bc00300fa073c3af83f91c7a03bc040807f00ee02145e180d900f1021600789f28103214446888a3001e2b34550407d804a23bc007807d000601fc54589b51972214a03fce3d001e29c203ece3d008a03bc42889b311a204b45444079801e214a03bc00f151501c60b2805d020e225202ec27b0029012603f804907f201c4293807900ee01fc120805c809301e472880790a4a13b429380771bd209040248085022e044403e8b0115ba020457d40858a4e090403c852509da2c3457e814115ae044c57c808182e631ba03ec079022e01f203fce5100f101f60858aec80bb13b427584ef00b901e663e8079069e2b3a03cc07900fa0d3c18d8b1080fb03bc1ba834f162d01e603e80ef069e01e203ec4ed09de01f4584839515b20a9410d82290d722bfa03ec4ef01de0dbc1908b1680f30ba41b9836d161d01c663e8b0080bb00f40a8402180ba235c240802100f201143af83f9066601c442680a310d101c6038856f114e075c15b83d480f300f4481405d91ae01143f088f511720284471403d808a00fc20580c90cde170c30a803d00ba01e406c8307075501e602b80790a2e1f8203cc057007a00fc064866f008a181c25c87e080bb00f401f80c90cde015c022805d047e211201ec057007a009e01f850501e601340138069901e1af201ec03f019219b43378057008a01a4420886510c6145c23984f30c0e1bcc03c8017102e00f4424407990a60e9c5ba8127102d01a602e840b0082018202ec0250816001c46888ad008200ea02bc03f00ae0f1c095879680af0114064866f0012170c07980550c0e199402b805d09722484033c3d51cdd017648f896d019219b44b58473007a255202bc095097623ea02ac767012a1162003c503000e00fe0128014800f001c27f88d8800f015c27f890100aa140c27884df00ba001c113889904b223dc4728885120600fc45483a508e603ec0bb862306fa23bc22a8c3480bb140c27f889900ae019c004805c80cf140c27f800680bb13fc4808055002e192c033805d109e0334547406790c20334553405d84b232e442c88390a32115c311847310d9015e02b84ff11f9015e02b825909fe2404237850309aa23dc47288d900ba0204454803d0b8209cc6f187f080bb13fc46c88e511ee13546ee80af0df1015e27f85031131015627f83b0806b07440ff4025804a03c401a8024805f39cc0644025804a0b1c229880d004a114c163852b00ae0dac01782e709de1ec401281b308a60b1c05486df032e0c142058b89162d00be012802f0012015c03c80ac805f015c1b580251bc613542298eb5078e0dec6218045012e102c02a80410a1a19bc33b863d005e11ac23281a108aa037c298402f808a2a8401788d080af099c012c025058a322402b86c717c9015e01282c5191206d4056402580ae0dac234805706d623c402a805706d60094462840b0a0e19dc31e846b03423c740ee8ed108ca19bc2e985c3106e01a45a4816b028a3b3c112887e80af0b8c02a80a9079d015602e845f00aa3dfc056405580ba112c0338055002e117c03f82150816010402b804505c60dac462807d1d8d01fe1628c89015901a673781a712f9019e13381b7058e005c033830b0de21b1a02ec05d089637dc19d84d50dbd0176611801700ba11341638079101a1b7a02ec44b00d2005c611836b00aa))) (q (ReplayFast.packedGroup 6 0x10402c802d0802055a006c00d015900561058282802704ec06880cf00cd0036006813905823222006ca9d003200a400681d703de003c0278011007e0174022851709761e8a002c027000a01ac27f849f0646004c10d836300ee02dc086819902b612540ba80a90092003c00d8035000603bc0388117021e057404f80150a5e007401980b500a60b7c00f4015813e30bc0fb8031002a02e412382f501ee032c5d28b59168216045cb403183ee00c41b78369026e30746ba8cff1d1a3312018c1f7013e30bc048811d06ea01bc6bf837f006100ce001801d016a014c0198301003f021c044801e8067006c1df803300f206ec043801f807201b42a785550b4216fc0f0801f06ea12ac03d401f826e36241228250803b005400f80b9026e24ec5af8b6d17be19ac0764013804e13fc24f8363022e009c27f8363093e0fe4007800500ee020c10b803500d60114001851901de0c8c08a8103021e004c04f810d0092056c00e839700ae0b2c0a18085008611540ce81f70116021e043836f06d23512045c5e300e61b841678a230d05010e0298043010e02260df81bd1a99014e029836909c1021e6a183751a91021600a80b9010a032c5c58ba517b20dfc1074085817230bc01881f70a5e007c09b893b16be2db433585d0802b2edc5d783671761004e00981ab0696183400a4083816207ac111826f08fe030203cc2df0602028403c826e80ef009c27f849f0822009a029c36f003d010e04c8043003e0dd40378db1083233f2021c93b09c232846c48053199636f4681839f0086090c047407180260d2a035c1f5004d019e7038076803b05a40a387cd0fba1f7c05f87d6800b009c007844b00d602ec225801d004e13fc03382cb015a127c1b1849502b6117c21a810f071a0012033c4ff013500760138089070a0d7c00e80ef0896022427f800f093e0d8c66b8117021e045410a80ad02b6117c21a837d07120e340a3823b03ae1f74010820b01d100760138087003a206c3a5401d804e13fc05183b5008a085c10c801d03a604fc1dd83bd010e003c2438f310eaa022405d80e7046a03bc1a5849f06c6045c0a387d70faa1f843ee808d0fbd014e10b8d76805f077c73785c70ca60b5a013c0710112022c14e808500fe0c8c077806701060d54017802700a63464167864f012a3632038c07f002211cc052804f0c9e00040388023187a025a052c07f08e6011401780dd0055014e0298026812f39bc01740958116063c04481b881170b14045823d029a3dc40e18be5036a191a045c3970115000600088fc810b00040a5408380022392029c00100a500de000803680ff0004480407180020542033c0011131008e000802280cb0004598406180021ed202ec0010e61016e00089ee80b300043fb405580021c2a028c00112d101060008930807f000438b403d8002248a01dc0010e8d00be00088a8805b00044ac402b80022212013c0011175009628182eb0d7a076413282c10b6204e402383f702e202bc09d4011920600060008165007d000601e80270022009445286fd000203bc01f840d005a0324654816f0cde19c4069887f0ba623ec25d8c5300b6048c001869d01490096000802700221f7401288b500ba225423480ea804f000405e8041007a00fc064866f0b86009c3e8802501d6226a013ce6f03ae01fa000c03f019219bc2e18027000200bc000803f019219bc2e1802b01a604d2015c02b007e0004064866f0b861bfc0eb8108805f1f6c05981348003009c01f80c90cde18543ed800111a2111c46e40018056009c000402b802223c2013c03f019219bc2e1801111e2009c00488a30212075c042402780222c944784011807a004459b802680230ee4064866f0ad619140168027005e00ec290832903ae00442388b6f065e12d401580c706fa1f0a015c0450075004601d83b9019219bc28f85d30b86009c00880650772032433785c3114e39c4069802d0c8a00ec290802f0a0600aa008c011114d00ee1dc80c90cde174c2e180270076014402a801113d9015602a80510fc10156028803b005e0ee4016802700820184535818b00ce22ba028c3b9019208fc337403b81de00ec28b84b9153100ee1dc80c90cde170c01d8e6f114d00ee01d802703ae3d843f0403b80760ee4064866f0c2a03bc5158405005e1914016851d0626016428180d3005500ee0778405005e0ee4064866f005a014430384b900aa2744281803b114501461dc80c90cde01441dc80ef080a00bc02a88b900cf140c016803b11e90156225808b004d00be07783b9019219bc2e1866d000626fc0178e6f00ce01c402a8485153101c603383b9019219bc2e1802f0ba6009c00889bf00e2014442640718772010401688e30972272446e40678772032433785c3005e174c0138011000619b421d843f00ce01541dc80c90cde174c2e180270022211a033c003087e11c43f0402f807a009c1dc802d019219bc03389bf0cd2229c25c802f0771019e22782c9012e019c18a8ac9065e09040eb849080cf025c16480d31f36075c120406591ae0eb43f04027804a009a02ac4f505f500ae1da8f7f195a0c5410e832f0362029c2464027807a009c03882cb0d11009e1dc802d019a191401e8451004e3dfc041802b159202541978b6f0e25009e1dc803d019219c40388095004e228c49084b900b6) (q (ReplayFast.packedGroup 4 0x1400682cd0d7a11540058011001e000425c807f0012000c2818797027a01842a080ef0956004c451828b00b5004e239825b00260a841a0401399ea031466e82f5115d0036007800100fe00240018007000a003435e8013032e1e5c0778323095636a467d8355006e049402d401380121182006c007000a0024001800d101d003e0048003000e0014079804d0d7a0b340068007000a03cc0268068801b3d9c1e1803b01860192004c007000a140c0048b5b00a900260038005099a001c4078004800f0034003800f0a0603cc17582650d8601d400481d9002610ac055400f84020032003c007058200340128203012608e2003c047001a11343c88007024e00d2006c081001e0b04344800d05da003c023838b026204e416080a9000e14c40c8829f14da0ae4273826b040a0e5c1c989a701de0c8c06b81d700c60abc0a387dd002a0082007c01719ae011400b84ff06c6127c087800d05da005c3a5845f02b60bf427f81d90646066424a81010012006400780030a321d2c22a84ff093e0fe400d86e10bc605ac0398ae1041218e415a8664803707a4077801b013e07dc043805f170a0a045a7401b83d2000c28c839503562b7c04e87cd0fba095c03e4019991a005e004800d020201fc008801701de000c030804b00460004255869100a2) (ReplayFast.packedGroup 1 0x1c002850316b600240018519000e01fc007800100160034451803d0876041425580ee801b00440078001001600bc015400b800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22658 : (runProg 6 (evenMask 217) (s22658,get4 s22658 0) p22658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h84 h90 h102 h104 h107 h119 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u104 Z2907 104) 119) 120)
  have u116 := (R u120 (R u119 (R u104 Z2910 104) 119) 120)
  have u88 := (R u120 (R u119 (R u104 Z2914 104) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22658 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4958,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5588 u100 100),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨Z2247,Z6895,Z2247,Z2247⟩,Z3651⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R Z5775 u117 117),Z1358,Z1358⟩,⟨Z2560,(R Z7097 u28 28),Z2560,Z2560⟩,Z3874⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1644,Z6386,Z1644,Z1644⟩,⟨(R u121 Z3048 121),Z7377,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4171 u20 20) u84 84) u115 115)⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u38 38),Z6790,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3441,(R Z7708 u88 88),Z3441,Z3441⟩,(R Z4570 u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4982 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1080,(R (R Z5633 u112 112) u115 115),Z1080,Z1080⟩,⟨Z2319,(R Z6935 u88 88),Z2319,Z2319⟩,Z3719⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1461,(R Z5817 u112 112),Z1461,Z1461⟩,⟨Z2623,(R Z7156 u116 116),Z2623,Z2623⟩,Z4064⟩,⟨⟨(R u76 Z597 76),(R Z5231 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1695 65),Z6718,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z3191 62),Z7461,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4332⟩,⟨⟨Z758,Z5467,Z758,Z758⟩,⟨(R u7 Z1995 7),(R Z6818 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3489,(R (R Z7766 u28 28) u116 116),Z3489,Z3489⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5015,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5675 u100 100) u107 107) u115 115),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u62 Z2360 62),Z6976,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3764⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),(R (R Z5864 u115 115) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2939 57),Z7258,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4102 u115 115)⟩,⟨⟨Z651,(R Z5256 u100 100),Z651,Z651⟩,⟨Z1746,Z6741,Z1746,Z1746⟩,⟨Z3324,(R Z7527 u28 28),Z3324,Z3324⟩,Z4399⟩,⟨⟨(R u1 Z823 1),(R Z5494 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,(R Z6844 u28 28),Z2136,Z2136⟩,⟨Z3563,(R Z7830 u116 116),Z3563,Z3563⟩,(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5040 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5700 u100 100) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7043 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3835⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u127 Z1583 127),Z6110,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2957 121),(R Z7309 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨Z686,(R Z5288 u117 117),Z686,Z686⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z6764,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨Z3378,Z7605,Z3378,Z3378⟩,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R Z887 u20 20),Z5543,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2186,Z6870,Z2186,Z2186⟩,Z3614,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4962 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1036,(R (R Z5594 u100 100) u117 117),Z1036,Z1036⟩,⟨Z2254,Z6910,Z2254,Z2254⟩,Z3663⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5089 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R (R Z5789 u107 107) u112 112),Z1372,Z1372⟩,⟨Z2576,Z7109,Z2576,Z2576⟩,Z3878⟩,⟨⟨(R u76 Z585 76),(R Z5210 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6506 u88 88),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7404,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z5439 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6795 u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3447,(R (R Z7716 u88 88) u116 116),Z3447,Z3447⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4987 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5641,Z1088,Z1088⟩,⟨Z2330,Z6942,Z2330,Z2330⟩,Z3735⟩,⟨⟨(R u71 Z324 71),(R (R Z5113 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),(R Z5823 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2668,Z7176,Z2668,Z2668⟩,Z4083⟩,⟨⟨Z621,(R Z5238 u107 107),Z621,Z621⟩,⟨(R u65 Z1703 65),Z6723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z3209 126),(R Z7472 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4340⟩,⟨⟨Z774,(R (R Z5474 u107 107) u112 112),Z774,Z774⟩,⟨(R u57 Z2095 57),Z6825,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,(R Z7780 u116 116),Z3505,Z3505⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5023 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5681 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z6984 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z5990 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2943 57),Z7275,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4115⟩,⟨⟨Z656,Z5271,Z656,Z656⟩,⟨Z1758,(R Z6746 u116 116),Z1758,Z1758⟩,⟨Z3337,(R Z7550 u116 116),Z3337,Z3337⟩,Z4431⟩,⟨⟨(R u65 Z845 65),(R Z5504 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2147,Z6849,Z2147,Z2147⟩,Z3569,(R Z4702 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5047 u115 115) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5755 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7056,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3841⟩,⟨⟨Z493,(R (R Z5166 u20 20) u84 84),Z493,Z493⟩,⟨Z1591,Z6138,Z1591,Z1591⟩,⟨(R (R u121 Z2964 121) u125 125),Z7325,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z699,(R Z5296 u112 112),Z699,Z699⟩,⟨Z1822,Z6773,Z1822,Z1822⟩,⟨Z3386,(R Z7621 u116 116),Z3386,Z3386⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5547 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2196,(R Z6881 u116 116),Z2196,Z2196⟩,Z3619,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4969,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5612 u115 115),Z1054,Z1054⟩,⟨(R u76 Z2284 76),(R Z6921 u88 88),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3703⟩,⟨⟨(R Z269 u38 38),(R (R Z5094 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1390,(R (R Z5796 u107 107) u112 112),Z1390,Z1390⟩,⟨(R Z2584 u58 58),(R Z7130 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3951⟩,⟨⟨(R u76 Z589 76),Z5216,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1666 1),Z6614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7427,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5447 u100 100) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1959 102),(R Z6807 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3454,(R Z7744 u28 28),Z3454,Z3454⟩,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4995 u100 100) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z5665 u100 100) u112 112),Z1107,Z1107⟩,⟨(R Z2342 u125 125),(R Z6957 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3742⟩,⟨⟨(R u7 Z336 7),(R (R Z5119 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1487,(R Z5833 u117 117),Z1487,Z1487⟩,⟨(R Z2740 u55 55),(R Z7200 u116 116),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z4091⟩,⟨⟨Z637,Z5245,Z637,Z637⟩,⟨Z1714,Z6728,Z1714,Z1714⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7503,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,Z4364⟩,⟨⟨(R u76 Z785 76),(R Z5479 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u57 Z2102 57),(R Z6832 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3524,Z7800,Z3524,Z3524⟩,(R (R Z4658 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5029 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5687 u100 100) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2393 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3789⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,Z6030,Z1555,Z1555⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R Z675 u30 30),(R Z5277 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1770,Z6751,Z1770,Z1770⟩,⟨Z3353,(R Z7581 u88 88),Z3353,Z3353⟩,Z4446⟩,⟨⟨(R u65 Z853 65),(R Z5517 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2157 u58 58),Z6857,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3589,(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5059 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1296 26),Z5762,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u57 Z2512 57),Z7064,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1600 u87 87),Z6202,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z3018,Z7336,Z3018,Z3018⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z703,(R (R Z5303 u115 115) u117 117),Z703,Z703⟩,⟨Z1832,Z6780,Z1832,Z1832⟩,⟨Z3415,(R Z7646 u28 28),Z3415,Z3415⟩,(R Z4555 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5559 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,Z3635,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4975 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5621 u107 107) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2310,Z6925,Z2310,Z2310⟩,Z3712⟩,⟨⟨(R Z294 u72 72),(R (R Z5100 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u76 Z1430 76),(R (R Z5802 u107 107) u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7148,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u76 Z593 76),Z5225,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1678 1),Z6713,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4315⟩,⟨⟨(R u71 Z748 71),(R Z5452 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1968 102),Z6812,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3470,(R Z7751 u28 28),Z3470,Z3470⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5000 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5670 u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2348,(R Z6969 u116 116),Z2348,Z2348⟩,Z3759⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1497 u125 125),(R (R (R Z5843 u112 112) u115 115) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2777 62),(R Z7228 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4096 u112 112)⟩,⟨⟨Z646,(R (R Z5251 u100 100) u112 112),Z646,Z646⟩,⟨Z1736,Z6733,Z1736,Z1736⟩,⟨Z3320,(R Z7514 u88 88),Z3320,Z3320⟩,Z4383⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5486,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u121 Z2119 121),(R Z6839 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,(R Z7815 u116 116),Z3545,Z3545⟩,(R Z4667 u112 112)⟩⟩,⟨⟨⟨Z88,Z5034,Z88,Z88⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5693 u100 100) u115 115),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2403,(R Z7020 u116 116),Z2403,Z2403⟩,Z3806⟩,⟨⟨(R u26 Z459 26),(R (R Z5155 u20 20) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1565,Z6074,Z1565,Z1565⟩,⟨(R u121 Z2952 121),Z7301,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z679,(R Z5283 u107 107),Z679,Z679⟩,⟨Z1788,Z6757,Z1788,Z1788⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩,(R Z4474 u100 100)⟩,⟨⟨(R u26 Z869 26),(R Z5526 u100 100),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z2164,Z6863,Z2164,Z2164⟩,Z3595,(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5064 u20 20) u84 84) u107 107),Z194,Z194⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5769 u112 112) u115 115),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2525 57),Z7074,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3864⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6310 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3032 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),Z5423,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u40 40),Z6784,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3425,Z7674,Z3425,Z3425⟩,(R Z4562 u112 112)⟩,⟨⟨(R Z938 u20 20),(R (R Z5568 u112 112) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2242,(R Z6891 u28 28),Z2242,Z2242⟩,Z3644,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4959 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R (R Z5589 u100 100) u107 107),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,Z3656⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),Z5777,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2566,Z7100,Z2566,Z2566⟩,Z3875⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6410 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7381 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R (R (R Z4172 u20 20) u84 84) u115 115)⟩,⟨⟨(R u7 Z720 7),Z5433,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u38 38),(R Z6791 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3443,(R (R Z7710 u88 88) u116 116),Z3443,Z3443⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4984 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z5634 u112 112) u117 117),Z1082,Z1082⟩,⟨Z2320,Z6937,Z2320,Z2320⟩,Z3722⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1464,(R (R Z5818 u112 112) u115 115),Z1464,Z1464⟩,⟨(R Z2634 u55 55),(R Z7161 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4067⟩,⟨⟨Z599,Z5233,Z599,Z599⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7466 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4335 u107 107)⟩,⟨⟨Z762,(R Z5468 u115 115),Z762,Z762⟩,⟨Z2083,(R Z6819 u28 28),Z2083,Z2083⟩,⟨Z3493,Z7769,Z3493,Z3493⟩,Z4626⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5016 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2364 62),Z6978,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3775⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),Z5954,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2940 57),Z7265,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4106 u117 117)⟩,⟨⟨Z652,(R Z5268 u107 107),Z652,Z652⟩,⟨(R u102 Z1755 102),Z6742,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z3326,Z7539,Z3326,Z3326⟩,(R Z4407 u117 117)⟩,⟨⟨(R u1 Z825 1),(R Z5495 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2141,(R Z6845 u28 28),Z2141,Z2141⟩,⟨Z3564,(R Z7838 u116 116),Z3564,Z3564⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5042 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1250 57),(R (R Z5703 u100 100) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2461,Z7046,Z2461,Z2461⟩,Z3837⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1585,Z6118,Z1585,Z1585⟩,⟨(R u121 Z2961 121),Z7313,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z687,Z5290,Z687,Z687⟩,⟨(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R Z6769 u28 28),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115)⟩,⟨Z3382,(R Z7610 u116 116),Z3382,Z3382⟩,(R Z4491 u100 100)⟩,⟨⟨Z897,(R Z5544 u112 112),Z897,Z897⟩,⟨Z2187,(R Z6872 u116 116),Z2187,Z2187⟩,Z3615,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4964,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1041,(R Z5608 u107 107),Z1041,Z1041⟩,⟨Z2256,(R Z6915 u116 116),Z2256,Z2256⟩,Z3665⟩,⟨⟨Z247,(R (R (R Z5090 u20 20) u84 84) u100 100),Z247,Z247⟩,⟨Z1375,(R Z5790 u107 107),Z1375,Z1375⟩,⟨Z2579,Z7114,Z2579,Z2579⟩,Z3879⟩,⟨⟨(R u76 Z586 76),Z5212,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6542 u28 28),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5444 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6799,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3449,(R (R Z7728 u88 88) u116 116),Z3449,Z3449⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4992 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1089,(R (R Z5643 u115 115) u117 117),Z1089,Z1089⟩,⟨Z2334,(R Z6944 u116 116),Z2334,Z2334⟩,Z3737⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1474,(R Z5824 u117 117),Z1474,Z1474⟩,⟨Z2669,(R Z7178 u28 28),Z2669,Z2669⟩,Z4084⟩,⟨⟨Z628,Z5241,Z628,Z628⟩,⟨(R u65 Z1704 65),Z6724,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7484 u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4343 u112 112)⟩,⟨⟨Z778,(R Z5475 u107 107),Z778,Z778⟩,⟨(R u57 Z2097 57),(R (R Z6829 u28 28) u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3517,(R Z7792 u116 116),Z3517,Z3517⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5024 u107 107) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z5682 u100 100) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6988 u88 88),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3782⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1547 u90 90),Z6002,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2944 57),(R Z7276 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z657,(R Z5272 u115 115),Z657,Z657⟩,⟨(R Z1762 u100 100),Z6748,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩,(R Z4434 u107 107)⟩,⟨⟨(R u65 Z847 65),Z5511,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2149,Z6852,Z2149,Z2149⟩,Z3570,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5049 u115 115),Z141,Z141⟩,⟨(R u121 Z1279 121),(R (R Z5757 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7059,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3854⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5167 u20 20) u84 84) u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1592 127),Z6142,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7332 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨Z700,(R Z5298 u115 115),Z700,Z700⟩,⟨Z1826,Z6775,Z1826,Z1826⟩,⟨Z3388,(R Z7628 u116 116),Z3388,Z3388⟩,(R Z4506 u100 100)⟩,⟨⟨(R Z913 u84 84),(R Z5553 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3620,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4971,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u87 87),(R Z5613 u117 117),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6922 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3707⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,(R (R (R Z5797 u107 107) u112 112) u115 115),Z1393,Z1393⟩,⟨(R Z2585 u58 58),(R (R Z7135 u28 28) u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,(R Z3959 u117 117)⟩,⟨⟨(R u76 Z590 76),(R Z5217 u115 115),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1668 1),Z6638,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7432 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z742 71),(R Z5448 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6808 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3456,(R (R Z7746 u28 28) u116 116),Z3456,Z3456⟩,(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4996 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5666 u100 100),Z1108,Z1108⟩,⟨(R Z2344 u125 125),(R Z6961 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3752⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1490,(R (R Z5838 u112 112) u115 115),Z1490,Z1490⟩,⟨(R Z2741 u55 55),Z7203,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z4092⟩,⟨⟨Z638,(R Z5248 u100 100),Z638,Z638⟩,⟨Z1726,(R Z6729 u116 116),Z1726,Z1726⟩,⟨Z3317,Z7505,Z3317,Z3317⟩,Z4371⟩,⟨⟨Z787,(R Z5481 u112 112),Z787,Z787⟩,⟨Z2105,(R Z6833 u88 88),Z2105,Z2105⟩,⟨Z3528,(R Z7801 u116 116),Z3528,Z3528⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5030,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5688 u100 100) u112 112) u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7009,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3801⟩,⟨⟨Z440,(R (R Z5151 u20 20) u84 84),Z440,Z440⟩,⟨Z1556,Z6031,Z1556,Z1556⟩,⟨(R (R u57 Z2948 57) u58 58),Z7298,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R Z676 u30 30),(R (R Z5278 u107 107) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1771,Z6752,Z1771,Z1771⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩,Z4447⟩,⟨⟨(R u65 Z854 65),(R Z5522 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2159 u58 58),Z6859,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3591,(R (R (R Z4909 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5060 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5764 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩,⟨⟨(R u76 Z525 76),(R (R (R (R Z5173 u20 20) u84 84) u112 112) u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1606,Z6206,Z1606,Z1606⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z704,(R Z5308 u117 117),Z704,Z704⟩,⟨Z1833,Z6781,Z1833,Z1833⟩,⟨Z3417,(R (R Z7650 u28 28) u116 116),Z3417,Z3417⟩,(R Z4556 u107 107)⟩,⟨⟨Z928,Z5560,Z928,Z928⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3637,(R Z4932 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4977,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5627 u115 115),Z1076,Z1076⟩,⟨Z2313,Z6928,Z2313,Z2313⟩,Z3713⟩,⟨⟨(R u7 Z304 7),(R (R Z5102 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1439 76),(R (R Z5803 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7150 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4054⟩,⟨⟨(R u76 Z594 76),Z5227,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1689 65),Z6714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7451 u28 28) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4319⟩,⟨⟨(R u71 Z749 71),(R Z5464 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6814,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3471,(R (R Z7752 u28 28) u116 116),Z3471,Z3471⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5012 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5672 u100 100) u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u62 Z2351 62),(R Z6972 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3760⟩,⟨⟨(R u1 Z389 1),(R (R Z5125 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),(R (R Z5848 u112 112) u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2781 62),(R Z7241 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4097⟩,⟨⟨Z647,(R Z5252 u100 100),Z647,Z647⟩,⟨(R Z1737 u38 38),Z6735,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3321,(R Z7515 u88 88),Z3321,Z3321⟩,(R Z4386 u107 107)⟩,⟨⟨Z811,(R Z5488 u112 112),Z811,Z811⟩,⟨(R u121 Z2126 121),(R Z6840 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,Z7819,Z3546,Z3546⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5036 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5694 u100 100) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2406,Z7023,Z2406,Z2406⟩,Z3823⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1574,Z6075,Z1574,Z1574⟩,⟨(R u121 Z2953 121),Z7303,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z680,(R Z5285 u112 112),Z680,Z680⟩,⟨Z1789,Z6758,Z1789,Z1789⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u26 Z873 26),(R (R Z5528 u100 100) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,Z3596,(R (R (R Z4914 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5065 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R Z5770 u112 112) u117 117),Z1341,Z1341⟩,⟨(R u121 Z2541 121),Z7075,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3866⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6334,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3033 57),(R Z7368 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5424 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1843 u40 40),Z6785,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3427,(R Z7683 u116 116),Z3427,Z3427⟩,(R Z4564 u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z5573 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2243,Z6892,Z2243,Z2243⟩,Z3645,(R Z4954 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4960,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5591 u100 100) u112 112),Z1023,Z1023⟩,⟨Z2250,Z6898,Z2250,Z2250⟩,Z3658⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5071 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R (R Z5779 u115 115) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2567,Z7103,Z2567,Z2567⟩,Z3876⟩,⟨⟨(R u76 Z583 76),Z5208,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1655 u128 128),(R Z6411 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z3071,(R Z7393 u116 116),Z3071,Z3071⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5434 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1902 102),Z6793,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3445,(R Z7712 u88 88),Z3445,Z3445⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4985,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R Z5638 u115 115),Z1083,Z1083⟩,⟨Z2323,Z6938,Z2323,Z2323⟩,Z3732⟩,⟨⟨(R u7 Z316 7),(R (R Z5109 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1469 u30 30),(R (R Z5819 u112 112) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2635 u55 55),Z7167,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z4071⟩,⟨⟨Z609,(R Z5235 u100 100),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z6720 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z3205 126),Z7468,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4336 u107 107)⟩,⟨⟨Z768,(R Z5469 u117 117),Z768,Z768⟩,⟨(R u57 Z2086 57),Z6822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3498,(R Z7774 u116 116),Z3498,Z3498⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5017 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),(R Z6980 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3776⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z5958,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2941 57),(R Z7270 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4107 u117 117)⟩,⟨⟨Z653,Z5269,Z653,Z653⟩,⟨(R u102 Z1756 102),Z6744,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z3327,(R Z7544 u116 116),Z3327,Z3327⟩,Z4415⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2143,(R (R Z6846 u28 28) u116 116),Z2143,Z2143⟩,⟨Z3566,(R Z7849 u116 116),Z3566,Z3566⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5753 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7051 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3839⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1586 127),(R Z6130 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2962 121),Z7320,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨Z692,(R Z5292 u112 112),Z692,Z692⟩,⟨Z1820,Z6771,Z1820,Z1820⟩,⟨Z3384,Z7614,Z3384,Z3384⟩,(R Z4492 u100 100)⟩,⟨⟨Z909,Z5545,Z909,Z909⟩,⟨Z2188,Z6878,Z2188,Z2188⟩,Z3616,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4966,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5610 u112 112),Z1044,Z1044⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,Z3666⟩,⟨⟨Z261,(R (R Z5092 u20 20) u84 84),Z261,Z261⟩,⟨Z1376,(R (R Z5792 u107 107) u117 117),Z1376,Z1376⟩,⟨(R Z2581 u58 58),(R Z7124 u88 88),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3881⟩,⟨⟨(R u76 Z587 76),(R Z5213 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R Z6554 u28 28),Z1659,Z1659⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7416,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5445 u100 100) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6800,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3451,(R (R Z7739 u28 28) u116 116),Z3451,Z3451⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4993 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5663 u100 100) u107 107),Z1095,Z1095⟩,⟨Z2336,Z6947,Z2336,Z2336⟩,Z3739⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R Z5117 u20 20) u84 84),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z1476,Z5826,Z1476,Z1476⟩,⟨Z2674,Z7181,Z2674,Z2674⟩,(R Z4086 u107 107)⟩,⟨⟨Z629,(R Z5242 u115 115),Z629,Z629⟩,⟨Z1706,Z6725,Z1706,Z1706⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7489,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩,(R Z4344 u112 112)⟩,⟨⟨(R Z779 u12 12),(R (R Z5476 u107 107) u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z2099 57),(R Z6830 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3519,Z7797,Z3519,Z3519⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5025 u107 107) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5683 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2384 126),(R (R Z6990 u88 88) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3783⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨(R u57 Z2945 57),(R Z7288 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5273 u117 117),Z663,Z663⟩,⟨Z1767,Z6749,Z1767,Z1767⟩,⟨Z3351,Z7571,Z3351,Z3351⟩,Z4439⟩,⟨⟨(R u65 Z849 65),(R Z5514 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2151,(R Z6854 u116 116),Z2151,Z2151⟩,Z3572,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5052 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1280 121),(R Z5759 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z7060,Z2507,Z2507⟩,Z3858⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1595 127),Z6154,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z701,(R Z5299 u117 117),Z701,Z701⟩,⟨Z1827,(R Z6777 u116 116),Z1827,Z1827⟩,⟨Z3412,(R Z7639 u88 88),Z3412,Z3412⟩,(R Z4508 u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5555 u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,Z3632,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4972 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5618 u107 107) u112 112),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,Z3708⟩,⟨⟨(R u102 Z292 102),(R (R Z5096 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u76 Z1426 76),(R (R (R Z5798 u107 107) u112 112) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2586 u58 58),Z7141,(R Z2586 u58 58),(R Z2586 u58 58)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u76 Z591 76),(R Z5218 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1669 1),Z6690,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z3120 u128 128),(R Z7437 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4247⟩,⟨⟨(R u71 Z745 71),(R (R Z5449 u100 100) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6810,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3458,(R Z7748 u28 28),Z3458,Z3458⟩,(R (R Z4596 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4997 u100 100) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R (R Z5667 u100 100) u115 115),Z1110,Z1110⟩,⟨(R Z2345 u125 125),Z6964,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3756⟩,⟨⟨(R u7 Z339 7),(R (R Z5121 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1495 u125 125),(R (R Z5839 u112 112) u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2744,(R Z7217 u28 28),Z2744,Z2744⟩,(R Z4094 u112 112)⟩,⟨⟨Z641,(R (R Z5249 u100 100) u107 107),Z641,Z641⟩,⟨(R Z1734 u38 38),Z6731,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z3318,Z7508,Z3318,Z3318⟩,(R Z4375 u100 100)⟩,⟨⟨(R u76 Z790 76),Z5482,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u121 Z2115 121),(R Z6835 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,(R Z7806 u116 116),Z3531,Z3531⟩,(R (R Z4660 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5031 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,Z3803⟩,⟨⟨(R u26 Z446 26),(R (R (R Z5152 u20 20) u84 84) u115 115),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1558,Z6038,Z1558,Z1558⟩,⟨(R u121 Z2949 121),Z7299,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R Z677 u30 30),(R Z5279 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1773,(R Z6754 u28 28),Z1773,Z1773⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩,(R Z4454 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5524 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2161 u58 58),Z6860,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3593,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5061 u20 20) u84 84) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5766,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2521 57),Z7070,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3862⟩,⟨⟨Z531,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),Z531,Z531⟩,⟨Z1614,Z6218,Z1614,Z1614⟩,⟨(R u57 Z3021 57),(R (R Z7351 u88 88) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨Z705,(R Z5419 u100 100),Z705,Z705⟩,⟨Z1834,(R Z6782 u88 88),Z1834,Z1834⟩,⟨Z3422,(R Z7665 u116 116),Z3422,Z3422⟩,Z4559⟩,⟨⟨Z932,(R Z5562 u117 117),Z932,Z932⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,Z3641,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4979 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5628 u117 117),Z1077,Z1077⟩,⟨Z2316,Z6932,Z2316,Z2316⟩,Z3715⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5807 u107 107) u115 115) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),Z7152,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4062⟩,⟨⟨(R u76 Z595 76),(R Z5228 u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z3181 62),Z7454,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4330⟩,⟨⟨(R u71 Z751 71),Z5465,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),Z6815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3472,(R (R Z7757 u28 28) u116 116),Z3472,Z3472⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5013,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u62 Z2354 62),Z6973,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3762⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),(R Z5855 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2790 62),(R (R Z7246 u88 88) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4098⟩,⟨⟨Z649,(R (R Z5253 u100 100) u115 115),Z649,Z649⟩,⟨(R u102 Z1743 102),(R Z6738 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z3322,(R Z7518 u88 88),Z3322,Z3322⟩,(R Z4387 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5490 u112 112) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2128 121),(R Z6841 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,(R Z7821 u116 116),Z3547,Z3547⟩,(R Z4674 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5037 u112 112) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5696 u100 100),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2423,(R Z7032 u116 116),Z2423,Z2423⟩,Z3830⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5158 u20 20) u84 84) u107 107) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1580,Z6086,Z1580,Z1580⟩,⟨(R u121 Z2955 121),(R Z7305 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z681,Z5286,Z681,Z681⟩,⟨Z1791,Z6760,Z1791,Z1791⟩,⟨Z3375,(R Z7594 u28 28),Z3375,Z3375⟩,(R Z4483 u100 100)⟩,⟨⟨(R u26 Z881 26),(R Z5530 u100 100),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2183,Z6866,Z2183,Z2183⟩,Z3611,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1353,(R Z5772 u112 112),Z1353,Z1353⟩,⟨(R u121 Z2542 121),Z7078,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3868⟩,⟨⟨(R u76 Z577 76),(R (R Z5181 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1633,(R Z6362 u28 28),Z1633,Z1633⟩,⟨(R u57 Z3034 57),Z7370,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),Z5425,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z6786,Z1871,Z1871⟩,⟨Z3428,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3428,Z3428⟩,Z4566⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z5575,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z2244,Z6893,Z2244,Z2244⟩,Z3647,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4961 u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R Z5592 u100 100),Z1032,Z1032⟩,⟨Z2253,(R Z6899 u116 116),Z2253,Z2253⟩,Z3661⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5088 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,(R Z5784 u117 117),Z1369,Z1369⟩,⟨Z2570,(R Z7105 u116 116),Z2570,Z2570⟩,Z3877⟩,⟨⟨(R u76 Z584 76),Z5209,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6434,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7399,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z5437,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6794,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3446,(R Z7714 u88 88),Z3446,Z3446⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4986 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R Z5639 u117 117),Z1086,Z1086⟩,⟨Z2325,Z6939,Z2325,Z2325⟩,Z3733⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1470 u30 30),(R Z5821 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2637,(R Z7168 u116 116),Z2637,Z2637⟩,(R Z4076 u100 100)⟩,⟨⟨Z620,Z5237,Z620,Z620⟩,⟨(R u65 Z1701 65),(R Z6721 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z3206 126),Z7470,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4339⟩,⟨⟨Z773,Z5471,Z773,Z773⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,Z7778,Z3503,Z3503⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5022 u107 107) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R (R Z5680 u100 100) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2370 u38 38),(R Z6983 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3778⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5133 u20 20) u84 84) u100 100) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z5962,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2942 57),Z7274,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4108 u117 117)⟩,⟨⟨Z654,(R Z5270 u112 112),Z654,Z654⟩,⟨(R u102 Z1757 102),Z6745,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z3333,Z7548,Z3333,Z3333⟩,Z4416⟩,⟨⟨(R u65 Z843 65),(R Z5501 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2145,Z6848,Z2145,Z2145⟩,Z3568,Z4687⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5754 u107 107) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2477 u64 64),Z7054,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3840⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5165 u20 20) u84 84) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1589 127),Z6134,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z693,(R (R Z5294 u112 112) u117 117),Z693,Z693⟩,⟨Z1821,Z6772,Z1821,Z1821⟩,⟨Z3385,(R Z7616 u116 116),Z3385,Z3385⟩,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5546 u115 115),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2194,(R Z6879 u116 116),Z2194,Z2194⟩,Z3618,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4967 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5611,Z1046,Z1046⟩,⟨(R Z2266 u12 12),Z6920,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3670⟩,⟨⟨Z268,(R (R (R Z5093 u20 20) u84 84) u107 107),Z268,Z268⟩,⟨Z1389,(R Z5794 u107 107),Z1389,Z1389⟩,⟨(R Z2582 u58 58),(R (R Z7126 u88 88) u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u76 Z588 76),(R Z5215 u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3107,(R Z7421 u116 116),Z3107,Z3107⟩,(R Z4208 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5446 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1957 102),Z6806,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3452,(R Z7741 u28 28),Z3452,Z3452⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4994 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z5664 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2339,Z6955,Z2339,Z2339⟩,Z3741⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1481,(R (R Z5828 u115 115) u117 117),Z1481,Z1481⟩,⟨Z2680,Z7195,Z2680,Z2680⟩,(R Z4087 u107 107)⟩,⟨⟨Z635,(R Z5243 u117 117),Z635,Z635⟩,⟨Z1712,Z6727,Z1712,Z1712⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7494,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z780 u12 12),(R (R Z5477 u107 107) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u57 Z2100 57),(R Z6831 u88 88),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3521,Z7799,Z3521,Z3521⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5027 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u20 20),(R Z5685 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6994 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3784⟩,⟨⟨(R u65 Z430 65),(R (R Z5149 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z6014,Z1554,Z1554⟩,⟨(R u57 Z2946 57),Z7293,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z665,Z5275,Z665,Z665⟩,⟨Z1768,Z6750,Z1768,Z1768⟩,⟨Z3352,(R (R Z7578 u28 28) u88 88),Z3352,Z3352⟩,(R Z4443 u112 112)⟩,⟨⟨(R u65 Z851 65),Z5515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2154,Z6856,Z2154,Z2154⟩,Z3579,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5058 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5761 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨(R Z518 u12 12),(R (R Z5170 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 Z1598 127),Z6158,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7334,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z702,Z5301,Z702,Z702⟩,⟨Z1828,Z6779,Z1828,Z1828⟩,⟨Z3413,(R (R Z7641 u88 88) u116 116),Z3413,Z3413⟩,(R Z4554 u107 107)⟩,⟨⟨(R Z915 u90 90),(R Z5557 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2202,Z6886,Z2202,Z2202⟩,Z3633,(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4973,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5619 u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2300,Z6924,Z2300,Z2300⟩,Z3710⟩,⟨⟨(R u102 Z293 102),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1427,(R (R Z5800 u107 107) u112 112),Z1427,Z1427⟩,⟨Z2596,Z7145,Z2596,Z2596⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u76 Z592 76),Z5220,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1672 1),(R Z6694 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7442 u88 88) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4248⟩,⟨⟨(R u71 Z746 71),(R (R Z5450 u100 100) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6811,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4998 u100 100) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R (R Z5668 u100 100) u117 117),Z1119,Z1119⟩,⟨(R Z2346 u125 125),Z6965,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3758⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5122 u20 20) u84 84) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1496 u125 125),(R Z5841 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2745 u55 55),(R Z7225 u116 116),(R Z2745 u55 55),(R Z2745 u55 55)⟩,(R Z4095 u112 112)⟩,⟨⟨Z644,(R Z5250 u100 100),Z644,Z644⟩,⟨(R Z1735 u38 38),Z6732,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z3319,(R Z7510 u116 116),Z3319,Z3319⟩,(R Z4376 u100 100)⟩,⟨⟨(R u76 Z796 76),(R Z5484 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2117 121),(R (R Z6837 u88 88) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,(R Z7813 u116 116),Z3534,Z3534⟩,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5032 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R (R Z5691 u100 100) u112 112),Z1235,Z1235⟩,⟨Z2402,Z7018,Z2402,Z2402⟩,Z3805⟩,⟨⟨(R u26 Z450 26),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1564,(R Z6062 u28 28),Z1564,Z1564⟩,⟨(R u121 Z2951 121),Z7300,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R Z678 u30 30),(R (R Z5281 u107 107) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1787,Z6756,Z1787,Z1787⟩,⟨Z3359,(R Z7590 u28 28),Z3359,Z3359⟩,Z4463⟩,⟨⟨Z864,(R (R Z5525 u100 100) u112 112),Z864,Z864⟩,⟨(R Z2162 u58 58),(R Z6861 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3594,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5063 u20 20) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5768 u112 112),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2524 57),Z7073,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3863⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5176 u20 20) u84 84) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6234,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3022 57),(R Z7355 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R u7 Z707 7),Z5421,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,(R Z6783 u28 28),Z1838,Z1838⟩,⟨Z3424,(R Z7671 u116 116),Z3424,Z3424⟩,Z4560⟩,⟨⟨Z935,(R Z5566 u112 112),Z935,Z935⟩,⟨Z2213,(R Z6890 u88 88),Z2213,Z2213⟩,Z3642,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4981,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5632 u112 112),Z1079,Z1079⟩,⟨Z2318,Z6934,Z2318,Z2318⟩,Z3716⟩,⟨⟨(R u7 Z306 7),(R (R Z5105 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1447,(R (R Z5812 u107 107) u117 117),Z1447,Z1447⟩,⟨(R (R Z2612 u116 116) u118 118),Z7154,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4063⟩,⟨⟨(R u76 Z596 76),Z5229,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z3182 62),(R Z7459 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4331⟩,⟨⟨Z754,(R Z5466 u112 112),Z754,Z754⟩,⟨(R u7 Z1992 7),(R Z6816 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3488,(R (R Z7764 u28 28) u116 116),Z3488,Z3488⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5014 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u118 118),(R (R Z5674 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 Z2358 62),Z6975,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3763⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1530 126),(R Z5858 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2938 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4099⟩,⟨⟨Z650,(R (R Z5254 u100 100) u117 117),Z650,Z650⟩,⟨(R u102 Z1744 102),Z6740,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z3323,(R (R Z7520 u88 88) u116 116),Z3323,Z3323⟩,Z4391⟩,⟨⟨(R u1 Z817 1),(R Z5492 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2131 u107 107),(R Z6842 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3550,(R Z7828 u116 116),Z3550,Z3550⟩,(R Z4677 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5038 u112 112) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5698 u100 100) u115 115) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u127 Z2443 127),(R Z7034 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3833⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1582,Z6106,Z1582,Z1582⟩,⟨(R u121 Z2956 121),Z7308,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨Z684,(R Z5287 u115 115),Z684,Z684⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z6762 u116 116),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3376,(R (R Z7595 u28 28) u116 116),Z3376,Z3376⟩,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u26 Z882 26),(R Z5542 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2185,(R Z6867 u116 116),Z2185,Z2185⟩,Z3613,(R (R (R Z4916 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5067 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R Z5774 u115 115),Z1355,Z1355⟩,⟨(R (R Z2556 u115 115) u117 117),(R Z7080 u116 116),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,Z3873⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5183 u20 20) u84 84) u115 115) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1638,Z6374,Z1638,Z1638⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7375 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R (R (R Z4170 u20 20) u84 84) u115 115)⟩,⟨⟨(R u7 Z716 7),(R Z5427 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z6787,Z1885,Z1885⟩,⟨Z3430,(R Z7705 u88 88),Z3430,Z3430⟩,Z4567⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5582 u117 117),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,Z3649,(R Z4957 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22658 ok22658)
