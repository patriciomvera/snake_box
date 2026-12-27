import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s33637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 1103489671851704356) (lf 13490512009) (lf 13490512009)) (node (lf 129207784521898) (lf 7305649331493499338784) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 684626317392527492) (lf 1008906378532012043) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 8412634131997808754742) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101173961) (lf 882786899952435208) (lf 15101173961) (lf 15101173961)) (node (lf 16712130745) (lf 882796790993518630) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 1117018061242564708) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 8412697192288196706376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 738671712144752652) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 972886378545872966) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 9150611964845915668504) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 9150639028225121796196) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 882795696850763812) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 7527172396562072010796) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 134702523826218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538181550126) (lf 882806692772347936) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95117487743109) (lf 918844284206678088) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243499) (lf 9371972910223507357750) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 720650710391455752) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 891803993067012134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650343447) (lf 900803493189976088) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780440) (lf 9371981927318366765128) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 6272631652368769122316) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 6375596059) (lf 900819985864507432) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1103475376321282056) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 12349243440) (lf 59930162274341) (lf 59930162274341)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8412697176895033917484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 134705074077790) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023651) (lf 747687701318516772) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1008918475777507404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 8486421113790339317824) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967005335) (lf 738665113061720072) (lf 14967005335) (lf 14967005335)) (node (lf 3383707) (lf 972881979022753840) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233367) (lf 9150359763266782461976) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466222497946) (lf 9371972922318135263308) (lf 104466222497946) (lf 104466222497946)) (node (lf 12913288357932668928030) (lf 738672812193251350) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424567)) (node (node (lf 4362346521) (lf 1144019866924613672) (lf 4362346521) (lf 4362346521)) (node (lf 97926681079912863791333380) (lf 1103500665357533196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 909835986312708166) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 9372062976718496792620) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 134705073471582) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 882806693040783396) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 9150611986836148224064) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 972878683709308936) (lf 8120901705) (lf 8120901705)) (node (lf 3162391) (lf 118759604731992) (lf 3162391) (lf 3162391))) (node (node (lf 101715094446217) (lf 8633977029991542095896) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372719) (lf 9371981937213971415130) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 999883789604470810) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227973)) (node (node (lf 1008911880453079192) (lf 1035947767908483112) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 134704671129688) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 891813891356016662) (lf 2040037) (lf 2040037)) (lf 3424627)))) (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 8486322023603420708908) (lf 3020234789) (lf 3020234789)) (node (lf 14564270277) (lf 1103503965503078436) (lf 14564270277) (lf 14564270277)) (node (lf 7315742765) (lf 828753601639006240) (lf 7315742765) (lf 7315742765))) (node (node (lf 900803498022609030) (lf 918839882200645643) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460010125) (lf 8265123229802647207990) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679505) (lf 999880490264281096) (lf 1679505) (lf 1679505)) (node (lf 1007723) (lf 882806693175001126) (lf 1007723) (lf 1007723))) (node (node (lf 12013723795) (lf 1117019159478976523) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371927884122838220872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844702937114) (lf 101165003014156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227941)) (node (node (lf 156132798840844) (lf 9372062965723380514840) (lf 156132798840844) (lf 156132798840844)) (node (lf 106115557171361) (lf 9371999958209550696550) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 765703206050545702) (lf 15504023779) (lf 15504023779)) (lf 3490133))) (node (node (node (lf 1597575) (lf 981868287690473483) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 8486403088396713525292) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 16443179056) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 101165808074784) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 1026930672914726919) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600047) (lf 9150639002936354357302) (lf 7449600047) (lf 7449600047)) (node (lf 22817685572) (lf 7305631303900850290696) (lf 22817685572) (lf 22817685572)) (node (lf 17114579134) (lf 101166478655530) (lf 17114579134) (lf 17114579134))) (node (node (lf 10256632915856673923078) (lf 1026904284635398168) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819341491) (lf 8265123241897275113548) (lf 12819341491) (lf 12819341491)) (node (lf 990912328639266970) (lf 7969732107153134878732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 10805829787) (lf 1026920777309929512) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1103490769484300296) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 9933013040) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 125353386082344) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254455082893324) (lf 1103490773510832196) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1859763) (lf 7453232293481722200100) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 1053954470104891403) (lf 1433745) (lf 1433745)) (node (lf 417811) (lf 8265123235300205346880) (lf 417811) (lf 417811)) (node (lf 16577716375) (lf 7969741112153366380552) (lf 16577716375) (lf 16577716375)) (node (lf 3260681) (lf 972886377069330480) (lf 3260681) (lf 3260681))) (node (node (lf 1261056276323049480) (lf 9150404799263056248856) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1548461) (lf 9371999943915899535436) (lf 1548461) (lf 1548461)) (node (lf 140202833862875) (lf 882788000269369366) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)) (node (node (lf 53330676293657) (lf 1026930672914726952) (lf 53330676293657) (lf 53330676293657)) (node (lf 918844288368394372) (lf 87970863341600) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007335) (lf 999910177883537482) (lf 15504007335) (lf 15504007335)) (lf 3391851))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1237127) (lf 1237127)) (node (lf 15771984035) (lf 8486367065097252634678) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 6272523563778688778248) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 101166076510244) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 9371981922920320254016) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 7969849198544423469064) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 7969885257028256448574) (lf 3326231) (lf 3326231))) (node (node (lf 119309428072601) (lf 8633995044390051610648) (lf 119309428072601) (lf 119309428072601)) (node (lf 140200686117023) (lf 8486529217773582450784) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457315872) (lf 765699907515662368) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 1335331) (lf 1053965465221333032) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 1103489670912180246) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 828752501724708890) (lf 136354878750920) (lf 136354878750920)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 3020201989) (lf 7379562415175108132908) (lf 3020201989) (lf 3020201989)) (node (lf 1777865) (lf 101166210834470) (lf 1777865) (lf 1777865)) (node (lf 69826438324327) (lf 7231889376796291186720) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 1035933476472012864) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 8412724203990356328502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843345) (lf 6051207670890045292552) (lf 1843345) (lf 1843345)) (node (lf 2007261) (lf 999900283486847014) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 1117021358502264843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9150593976835685220424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 909808497985142796) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 19059179532) (lf 918828887084204072) (lf 19059179532) (lf 19059179532)) (node (lf 106115490054304) (lf 16442884219) (lf 106115490054304) (lf 106115490054304)) (node (lf 15772475619) (lf 891803995617148966) (lf 15772475619) (lf 15772475619)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8043699245025388494892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 134704670638128) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 7453367399271520305184) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 1035937874518523976) (lf 139275) (lf 139275)) (node (lf 104465350082726) (lf 8043681241621995257920) (lf 104465350082726) (lf 104465350082726)) (node (lf 14564352151) (lf 6125057697579801018376) (lf 14564352151) (lf 14564352151)) (node (lf 3195139) (lf 7969849217236121141290) (lf 3195139) (lf 3195139))) (node (node (lf 10671562903) (lf 1143997876691861528) (lf 10671562903) (lf 10671562903)) (node (lf 12685041819) (lf 8412724216084984234060) (lf 12685041819) (lf 12685041819)) (node (lf 15101305037) (lf 7969759128750899150860) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 10671579287) (lf 1144014369366392872) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 134699302109192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 118759605043288) (lf 15369543845) (lf 15369543845)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 1333088032240467976) (lf 9371954890327439704108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832738507) (lf 134703328641092) (lf 14832738507) (lf 14832738507)) (node (lf 2007269) (lf 7453250307880231714852) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1144026463994478603) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 9150566950839874437184) (lf 1466531) (lf 1466531)) (node (lf 1108007568621060246) (lf 101164196954120) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195149) (lf 891820490707484740) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 8486367048604578218008) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823350956079) (lf 8634085152666482901082) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 999881590581215254) (lf 140202833862863) (lf 140202833862863)) (lf 3375425)) (node (node (lf 123705863954585) (lf 1144024264971190312) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 134701584121898) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 738672805482364950) (lf 127008828350631) (lf 127008828350631)) (lf 3539307))) (node (node (node (lf 40133852274697) (lf 1144008872681259052) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 8043681236124437119030) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 7969876235535350530084) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1117015861950873696) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 8043699260418551283784) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 7969885227341442498568) (lf 15101272265) (lf 15101272265)) (node (lf 3522841) (lf 7969885260326791331908) (lf 3522841) (lf 3522841))) (node (node (lf 7969822190145161576596) (lf 8634058094784834912280) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 9150621011627589025888) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 909815095591780384) (lf 15101321437) (lf 15101321437)) (lf 3490121)) (node (node (lf 11208532131) (lf 1053967664244621352) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 134702523744288) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609034) (lf 828753601236353050) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8486367059599694495788) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 972868787232243750) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 882793492458635296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1663115) (lf 1116998269764829248) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 9371954895824997842998) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 5903651732698609958920) (lf 1794259) (lf 1794259)) (node (lf 2089087) (lf 7969876236634862157862) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 1144050654123114616) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 9150611991234194735176) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 828750301761896460) (lf 121510733373595) (lf 121510733373595)) (lf 3457321)) (node (node (lf 4228128799) (lf 1035922479140667432) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1103466580228128776) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 91269398118438) (lf 15772442787) (lf 15772442787)) (lf 3539291))) (node (node (node (lf 1089541) (lf 100064618266664) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 8633995055385167888428) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 134703329247300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023669) (lf 7969885240535582031904) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 1117002668079775816) (lf 253963) (lf 253963)) (node (lf 35737416605713) (lf 8633977051981774651456) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577667271) (lf 7231862342004387381256) (lf 16577667271) (lf 16577667271)) (node (lf 3350935) (lf 108863999754288) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 8264916047727113371672) (lf 12282224791) (lf 12282224791)) (node (lf 12819194011) (lf 9371954907919625748556) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 7969876222341210996748) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 5167980613) (lf 134699570036748) (lf 5167980613) (lf 5167980613)) (node (lf 61029808365607) (lf 909834886801080388) (lf 61029808365607) (lf 61029808365607)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 139646432772107) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9371972904725949218860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 1103503968053215306) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 891802890870849572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 20669939748) (lf 9150593972437638709312) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 972852292208689160) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 972886383511928902) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007063) (lf 8043681219631762702360) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 8634103167064992415834) (lf 12953575607) (lf 12953575607)) (node (lf 14967070879) (lf 101165405732890) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 123708011454617) (lf 1117004865827602472) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736542807803314182) (lf 134702926299198) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16711999717) (lf 828753600967917590) (lf 16711999717) (lf 16711999717)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 900819985864507403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 8633977046484216512566) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214409) (lf 738671711876317192) (lf 13893214409) (lf 13893214409)) (node (lf 25233924214) (lf 8191246171619522560036) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8633995070778330677320) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 972852293685411848) (lf 14564270233) (lf 14564270233)) (node (lf 3391773) (lf 7969903275824812474438) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 8634085116382599184408) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 9372063005305799114848) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305049) (lf 747687708029403172) (lf 15101305049) (lf 15101305049)) (lf 3293515)) (node (node (lf 11476983971) (lf 1117019159478976552) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (node (lf 129207851638955) (lf 6125057710773940551712) (lf 129207851638955) (lf 129207851638955)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 7527091331768779194412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1103490771363348516) (lf 14564270279) (lf 14564270279)) (node (lf 129207784521898) (lf 7453223284083444187168) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7379382255801213173892) (lf 1116992772206690358) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 8486421108292781178934) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679561) (lf 891794099207192584) (lf 1679561) (lf 1679561)) (node (lf 16711884985) (lf 891803990382477350) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013707411) (lf 1144039658134208523) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8486484168583169130568) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 747678911399510028) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 999907976310145094) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 9371972893730832941080) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187619047604256) (lf 9371999957110039068772) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 972867689398337572) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 1597573) (lf 864774700399067160) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 8043681230626878980140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1103489672254357546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 891813892027105312) (lf 1007735) (lf 1007735))) (node (node (lf 112711552868493) (lf 981894678989979720) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 8634112154473037873206) (lf 7449468971) (lf 7449468971)) (node (lf 5973368901) (lf 828750301493461000) (lf 5973368901) (lf 5973368901)) (node (lf 17114775774) (lf 7969903258232626429990) (lf 17114775774) (lf 17114775774))) (node (node (lf 84022336846697872777953286) (lf 918817891967893528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858475160) (lf 9150639012831959007304) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 828752500785184780) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326251)) (node (node (lf 4228112407) (lf 918834384642424872) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 134699301601288) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594628) (lf 107762072191024) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 109955994943499) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 8486484153190006341676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 16443179118) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 828753601907441700) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 1008918473160097803) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8633995066380284166208) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 828753600028393480) (lf 14161600663) (lf 14161600663)) (node (lf 3178761) (lf 891820483057057840) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 9371720692151699734552) (lf 48929945346057) (lf 48929945346057)) (node (lf 103366039781530) (lf 9150621000632472748108) (lf 103366039781530) (lf 103366039781530)) (node (lf 12913288357382577569822) (lf 747680011448008726) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473719)) (node (node (lf 6509830169) (lf 918844280247222312) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1103503963892465676) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 972886381096009798) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383))) (node (node (node (lf 319495) (lf 900814488306286603) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 7379562420672666271798) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 666609719791681544) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 891813892295540772) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161703) (lf 9371972915721065496640) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973286937) (lf 101164197462024) (lf 5973286937) (lf 5973286937)) (node (lf 3227927) (lf 7305793463174249873470) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 9150485864056349065240) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691372703) (lf 9150639022727563657306) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 84672328351770) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 1008911880453079184) (lf 1117012562409111592) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 134705073782878) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 7969885235038023893014) (lf 1876169) (lf 1876169)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 8633895976193365557292) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646789) (lf 1103475378334548006) (lf 1646789) (lf 1646789)) (node (lf 7315693645) (lf 7231871362397781671968) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 981890277923356683) (lf 106507) (lf 106507)) (node (lf 103365704237220) (lf 8412697182392592056374) (lf 103365704237220) (lf 103365704237220)) (node (lf 1843401) (lf 81372988162056) (lf 1843401) (lf 1843401)) (node (lf 1007707) (lf 891813892429758502) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8412724213885960978504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388194831515674) (lf 855765302456598540) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162407)) (node (node (lf 19059179546) (lf 819749693805658152) (lf 19059179546) (lf 19059179546)) (node (lf 106115624304824) (lf 9372063008604333998182) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772459235) (lf 91269397610534) (lf 15772459235) (lf 15772459235)) (lf 3539285))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 8633977040986658373676) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 134703328297008) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007715) (lf 7305766425083811184672) (lf 1007715) (lf 1007715))) (node (node (lf 7527046280383705464964) (lf 1026930675263766600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 9371999931821271629878) (lf 11745452199) (lf 11745452199)) (node (lf 22817734724) (lf 7453205256490795139080) (lf 22817734724) (lf 22817734724)) (node (lf 140204243140798) (lf 891806189405732906) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256632915856606773254) (lf 1035911484024356888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341483) (lf 8412697194487219961932) (lf 12819341483) (lf 12819341483)) (node (lf 999919527894007962) (lf 738667312084975628) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 10805829783) (lf 1035927976698888232) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 1103492968507588616) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750348836) (lf 107764488765508) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 125351036780555) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 8486511174787770613804) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124496039062568972) (lf 1103492972534120516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 7969741127546529169444) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1053954472319729740) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 8412697187890150195264) (lf 1499315) (lf 1499315)) (node (lf 16577519767) (lf 765686706665242632) (lf 16577519767) (lf 16577519767)) (node (lf 3293449) (lf 999907975236206640) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 7379562404179991855128) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559213) (lf 9372062994310682837068) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 891795199524126742) (lf 15101321423) (lf 15101321423)) (lf 3277119)) (node (node (lf 53330676293649) (lf 1035937872303685672) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412634141899923931268) (lf 134701181468708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 111060607418442) (lf 16577781959) (lf 16577781959)) (lf 3441003))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8633941017687197483062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 630578717843881992) (lf 7449862223) (lf 7449862223)) (node (lf 2089207) (lf 7969849213937586257956) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 1035951066443415563) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 9150639008433912496192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 7305793433487435923464) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 8191246185913173721150) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007049) (lf 9150503878454858579992) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 8634103170363527299168) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818464) (lf 101165808386080) (lf 193520556818464) (lf 193520556818464)) (lf 3293511)) (node (node (lf 2617548835) (lf 1117015860944044072) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1103500666028621846) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 7305649328194964455450) (lf 1925227) (lf 1925227)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 7527136367765052981292) (lf 6778363941) (lf 6778363941)) (node (lf 14564270217) (lf 1103489671985922086) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324303) (lf 7305676353091263610912) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155211) (lf 1035933474257109003) (lf 1155211) (lf 1155211)) (node (lf 103365704188044) (lf 8486511180285328752694) (lf 103365704188044) (lf 103365704188044)) (node (lf 1008919579920498832) (lf 6124994647185017716744) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007229) (lf 101166210727974) (lf 2007229) (lf 2007229))) (node (node (lf 83572884127876) (lf 1117021359777448042) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 9371954905720602493000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 972858892768444428) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 1302559) (lf 981879282806915112) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 909818394126663718) (lf 15504007363) (lf 15504007363)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1143997877296545816) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8265060173910305767468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 134705073340464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 7969876233336327274528) (lf 811059) (lf 811059))) (node (node (lf 139271) (lf 1035937872303685643) (lf 139271) (lf 139271)) (node (lf 35737416622121) (lf 8265042170506912530496) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967054535) (lf 6272631650169745866760) (lf 14967054535) (lf 14967054535)) (node (lf 3252619) (lf 7453376411968333201450) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 7379472332187444281368) (lf 12282175639) (lf 12282175639)) (node (lf 12684976283) (lf 8486511192379956658252) (lf 12684976283) (lf 12684976283)) (node (lf 123160135155916) (lf 972854491231944716) (lf 123160135155916) (lf 123160135155916)) (lf 3391797)) (node (node (lf 12819095707) (lf 900825483422728232) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 134700107661324) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 12349243502) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 136348502523944) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732491784) (lf 8486529189186280128556) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758980237) (lf 1103500669249847366) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 1008926169741606923) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 8412724209487914467392) (lf 1466515) (lf 1466515)) (node (lf 1108004269683425430) (lf 882780298319101960) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244301) (lf 972885284000301124) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349911) (lf 8633941001194523066392) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956063) (lf 9150593986731289870426) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862815) (lf 82473305096214) (lf 140202833862815) (lf 140202833862815)) (lf 3408193)) (node (node (lf 123708011454623) (lf 981896874993221672) (lf 123708011454623) (lf 123708011454623)) (node (lf 56629748359235) (lf 16442884144) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805189808295) (lf 7231862349700968775702) (lf 135805189808295) (lf 135805189808295)) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 864791193073483830) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 8265042165009354391606) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 675621317093015560) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 882795694300626980) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 1117015860944044043) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 8265060189303468556360) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 8191246156226359771144) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 8191246189211708604484) (lf 3244315) (lf 3244315))) (node (node (lf 7969822186296669536392) (lf 9150566928849641881624) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325151) (lf 9371981940512506298464) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212065) (lf 972865490375082016) (lf 123710025212065) (lf 123710025212065)) (lf 3162443)) (node (node (lf 11476967587) (lf 1117018059967332392) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061188665412) (lf 1103489671583268896) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 109412288176133265261609002) (lf 891797393312710682) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 83571943735320) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 8633941012189639344172) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1103503965637296166) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538450182190) (lf 891800691847594016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 1116998268757737483) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 7305604282303086018568) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 7453376409769309945894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10000416900) (lf 774702701744554008) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184537) (lf 9371972920119112007752) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 6375612447) (lf 1053936877918584872) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 1103469878763061256) (lf 5570617411) (lf 5570617411)) (node (lf 8634112179769926238370) (lf 93468420866090) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162463))) (node (node (node (lf 872488965) (lf 100059182333963) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 9150503889449974857772) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 134703463465030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 8191246169420499304480) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 1144024265575612488) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 9150485886046581620800) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564253847) (lf 7305649318299359805448) (lf 14564253847) (lf 14564253847)) (node (lf 3449251) (lf 111063023042608) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 8412490000317058220056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013887643) (lf 8486529206778466173004) (lf 12013887643) (lf 12013887643)) (node (lf 69825364451407) (lf 7453376395475658784780) (lf 69825364451407) (lf 69825364451407)) (lf 3522869)) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 134702523580428) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 972885281584382020) (lf 65428391780423) (lf 65428391780423)) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 819749693805658123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 9150620983040286703660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832738445) (lf 134703731294282) (lf 14832738445) (lf 14832738445)) (node (lf 8523800679) (lf 909817289648767012) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 1053962166686400523) (lf 1695919) (lf 1695919)) (node (lf 2523172) (lf 9371954901322555981888) (lf 2523172) (lf 2523172)) (node (lf 6510288969) (lf 882806691161735176) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 999907981276201030) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 8265042148516679974936) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575599) (lf 9150612001129799385178) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612367) (lf 882790199292624922) (lf 140202699612367) (lf 140202699612367)) (lf 3547567)) (node (node (lf 123708011454609) (lf 1144026463994478632) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106405347334) (lf 134703328952388) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040039) (lf 7969741119849947774998) (lf 2040039) (lf 2040039)) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 918834384642424843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 9150485880549023481910) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 747678911131074568) (lf 1695949) (lf 1695949)) (node (lf 206716307161176) (lf 891802893555384356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 1053967664244621323) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 9150503904843137646664) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 675621317361451020) (lf 16711884953) (lf 16711884953)) (node (lf 3440925) (lf 8191264204709729747014) (lf 3440925) (lf 3440925))) (node (node (lf 10404368998033136959498) (lf 9150593950447406153752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 8634112179761805312100) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 90169885982756) (lf 15101304993) (lf 15101304993)) (lf 3440973)) (node (node (lf 12013854883) (lf 1117021358502264872) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 134701180649508) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772434634) (lf 738678303040503840) (lf 15772434634) (lf 15772434634)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1103492970386636836) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742821) (lf 7969732118148251156512) (lf 7315742821) (lf 7315742821))) (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 8633995060882726027318) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758963857) (lf 909808497716707336) (lf 13758963857) (lf 13758963857)) (node (lf 1121531563521802424) (lf 972868784883105830) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 1053968763756265483) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 8634058121173113978952) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002698) (lf 765693309909024780) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244321) (lf 8191327257303536304202) (lf 3244321) (lf 3244321))) (node (node (lf 2214813709) (lf 9150620972045170425880) (lf 2214813709) (lf 2214813709)) (node (lf 175926222913568) (lf 9372063007504822370404) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 999889287162609700) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 1204359) (lf 900803497418096664) (lf 1204359) (lf 1204359)) (node (lf 125355869642884) (lf 8265042159511796252716) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 1103500667370799146) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 909828290536620064) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 981894679258415176) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 9150620988537844842550) (lf 4228243495) (lf 4228243495)) (node (lf 186922882973764) (lf 7010483398720960593928) (lf 186922882973764) (lf 186922882973764)) (node (lf 17114775742) (lf 8191327237512327004198) (lf 17114775742) (lf 17114775742))) (node (node (lf 10256524826167014998022) (lf 981868287690604568) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116998273120780440) (lf 9371999941716876279880) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253867162) (lf 7305649320498383061004) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 6375596055) (lf 981884780365135912) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 134702523547656) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750594596) (lf 108861583835184) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 8634058105779951190060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254455082893380) (lf 1103489673596534846) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023603) (lf 7231871364596804927524) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 450611) (lf 9150503900445091135552) (lf 450611) (lf 450611)) (node (lf 16577716423) (lf 7231871349203642138632) (lf 16577716423) (lf 16577716423)) (node (lf 3211529) (lf 972885277557686320) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 7379517368183718068248) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465551409306) (lf 9371981929517390020684) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101321435) (lf 765694409957523478) (lf 15101321435) (lf 15101321435)) (lf 3522871)) (node (node (lf 4362346513) (lf 981894675969933352) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 134700241944598) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012120989734) (lf 999907978860281926) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539303))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 8043645207327418089526) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 909828290805055524) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1144034160575987723) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 8634112159970596012096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901657) (lf 7231979435594699227144) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 7969876249829001691198) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007061) (lf 9371846792941266337816) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117047) (lf 9371999951612480929882) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 738678309751390240) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 8265006124671624741008) (lf 1144034160575987752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503777987) (lf 16442884206) (lf 15503777987) (lf 15503777987)) (node (lf 16711983305) (lf 8191246163922941165590) (lf 16711983305) (lf 16711983305)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 2751766533) (lf 9150404810258172526636) (lf 2751766533) (lf 2751766533)) (node (lf 13490495625) (lf 134701314867238) (lf 13490495625) (lf 13490495625)) (node (lf 7315693613) (lf 7305658338692754096160) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 1026926277217255488) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 8634058111277509328950) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101141137) (lf 5682272789415183171592) (lf 15101141137) (lf 15101141137)) (node (lf 1007725) (lf 909828290939273254) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8486511190180933402696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 882786900220870668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211559)) (node (node (lf 156132798840844) (lf 864785690750451752) (lf 156132798840844) (lf 156132798840844)) (node (lf 869299194305118368) (lf 9372063010803357253738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 101166211039270) (lf 15369789635) (lf 15369789635)) (lf 3227993))) (node (node (node (lf 1335435) (lf 1026904286984699928) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 9150485875051465343020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 134703462531120) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007699) (lf 7969849211738563002400) (lf 1007699) (lf 1007699))) (node (node (lf 918828891648401546) (lf 1026930672914726923) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 9372062982216054931510) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 7969714090555602108424) (lf 14967054547) (lf 14967054547)) (node (lf 3162371) (lf 972870983906361386) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 1053925882802274328) (lf 10268893331) (lf 10268893331)) (node (lf 12819341467) (lf 8486484170782192386124) (lf 12819341467) (lf 12819341467)) (node (lf 15101305051) (lf 828753600296828940) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 12819112095) (lf 1053942375476805672) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1103500665089097736) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 108864000393286) (lf 15369789637) (lf 15369789637)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 126452897726504) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 8634085127377715462188) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495254455082844172) (lf 1103500669115629636) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1108019663920054450) (lf 828755800930730020) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302667) (lf 1117004865827602439) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8486484164185122619456) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568621060294) (lf 828755799051681800) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326217) (lf 108859033698352) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 8043645190834743672856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 909809598033641494) (lf 17114603743) (lf 17114603743)) (lf 3309887)) (node (node (lf 87046201075363972919787536) (lf 1053952271081603112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026930679425286276) (lf 90169886597156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 999917874464931928) (lf 16577781927) (lf 16577781927)) (lf 3457387))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 828739306377019400) (lf 1695947) (lf 1695947)) (node (lf 17114783927) (lf 7305793448880598712356) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731940489) (lf 1053965465221333003) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 9371999937318829768768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426767385) (lf 882780301137838088) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424537) (lf 891817187206545470) (lf 3424537) (lf 3424537))) (node (node (lf 6789122479188201341064) (lf 8265123213309972791320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292319) (lf 9150612004428334268512) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 882793497827508256) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342663)) (node (node (lf 2885984291) (lf 1144037459110920232) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1103503964563554326) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 7453223280784909303834) (lf 61030076801099) (lf 61030076801099)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 548883) (lf 548883)) (node (lf 6778298373) (lf 8265006130714777223212) (lf 6778298373) (lf 6778298373)) (node (lf 1646729) (lf 1103492970520854566) (lf 1646729) (lf 1646729)) (node (lf 69826438324271) (lf 7453250305681208459296) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269899) (lf 1035933476740448320) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8634085132875273601078) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 675614714117668872) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 7969849215037097885734) (lf 1810621) (lf 1810621))) (node (node (lf 83572884127876) (lf 1144050653854679160) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 8486529204579442917448) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733439179) (lf 999880490532716556) (lf 121510733439179) (lf 121510733439179)) (lf 3326247)) (node (node (lf 2214846491) (lf 1008900880973791272) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 134700107628552) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 972868788909965350) (lf 15504007331) (lf 15504007331)) (lf 3440987))) (node (node (node (lf 1597603) (lf 94560953106443) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 8412634126500250615852) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 16442572848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 679987) (lf 882793495277371424) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1053952273028038728) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8412616123096857378880) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716441) (lf 738665108900970504) (lf 16577716441) (lf 16577716441)) (node (lf 3293443) (lf 891806192090267690) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 7527046284777389129752) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819259563) (lf 8634085144969901506636) (lf 12819259563) (lf 12819259563)) (node (lf 1826911) (lf 891813890684928012) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 14966579355) (lf 981890277923356712) (lf 14966579355) (lf 14966579355)) (node (lf 4899512387) (lf 81373256704012) (lf 4899512387) (lf 4899512387)) (node (lf 1892455) (lf 891817189756682302) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 136347495235595) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1103503967784779846) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 101166076002340) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 20669939748) (lf 8486511185782886891584) (lf 20669939748) (lf 20669939748)) (node (lf 1108007568620961942) (lf 891787497708060680) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162383) (lf 107764488454212) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394327) (lf 9150449835259330035736) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732417495893667069982) (lf 9371954915616207143002) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 738675011216506906) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 106113677861009) (lf 1026932871938015272) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027628456416746422278) (lf 16443179156) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108012517094375590) (lf 7969732112650693017622) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 864791188308672523) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 8412616117599299239990) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 693635715602530312) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7453376408669798318116) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 1144037459110920203) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 8412634141893413404744) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 891787500392595464) (lf 15101272217) (lf 15101272217)) (node (lf 3277083) (lf 891820485741428804) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161576584) (lf 8412724187497681911832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200551833775) (lf 9150639026026098540640) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 999887088139354144) (lf 15101321433) (lf 15101321433)) (lf 3195211)) (node (node (lf 12013838499) (lf 1144039658134208552) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061188665352) (lf 1103500666699710496) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 109412288167125515646877738) (lf 7305793443383040573466) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 83565568262155) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 9150449846254446313516) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 134701315375142) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 909815090625511456) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167751181) (lf 1144019867529101376) (lf 5167751181) (lf 5167751181)) (node (lf 7449485359) (lf 8634103147273783115830) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 6051252706886319079432) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 7969885243834116915238) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10201768068) (lf 819738698689347608) (lf 10201768068) (lf 10201768068)) (node (lf 105565532897432) (lf 8634112164368642523208) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610245066907) (lf 7453205258689818394636) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 1103472077786349576) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 101166479474730) (lf 1876069) (lf 1876069)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 105562176487464) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 9371864818334892130348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 134703731900490) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 891800694532128800) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 1144024264971190283) (lf 647179) (lf 647179)) (node (lf 11215841098488869093392) (lf 8043699256020504772672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577667223) (lf 7453223270889304653832) (lf 16577667223) (lf 16577667223)) (node (lf 3514795) (lf 118759604551728) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 8486276976612030644248) (lf 1253401) (lf 1253401)) (node (lf 104466222563498) (lf 8634103159368411021388) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825364451359) (lf 7969885229540465754124) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 1318945) (lf 1053947873035026472) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 1103490769752735756) (lf 6778593349) (lf 6778593349)) (node (lf 61029808136231) (lf 999906879348654148) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 9150638997438796218412) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 1103503968992739416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800631) (lf 972867685371478052) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 1053962168901124186) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 8486529200181396406336) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 891813890416492552) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 108864000081990) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349909) (lf 8412616101106624823320) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 9371972930014716657754) (lf 12953575583) (lf 12953575583)) (node (lf 17114587343) (lf 891797398547382298) (lf 17114587343) (lf 17114587343)) (lf 3178821)) (node (node (lf 864779649745617040) (lf 1008926169741606952) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736546106338197510) (lf 107762072641604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892553) (lf 972859988790083606) (lf 1892553) (lf 1892553)) (lf 3359091))) (node (node (node (lf 79791760605869320014209030) (lf 981884780365135883) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068262641749675245580) (lf 9371846809433940754486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695945) (lf 81372987654152) (lf 1695945) (lf 1695945)) (node (lf 25233924184) (lf 828755801064947750) (lf 25233924184) (lf 25233924184))) (node (node (lf 5570224147) (lf 1117018059967332359) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 9371864833728054919240) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 693635715870965772) (lf 136904298930329) (lf 136904298930329)) (node (lf 3473693) (lf 909835983762571334) (lf 3473693) (lf 3473693))) (node (node (lf 10671579283) (lf 8486529178191163850776) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272225) (lf 101166076821540) (lf 15101272225) (lf 15101272225)) (lf 3457357)) (node (node (lf 15235080355) (lf 1144042956669141032) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 134702523777060) (lf 14564270279) (lf 14564270279)) (node (lf 15772434602) (lf 828752502127362080) (lf 15772434602) (lf 15772434602)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 2751766563) (lf 8412535047308448284716) (lf 2751766563) (lf 2751766563)) (node (lf 13490512009) (lf 1103500666968145956) (lf 13490512009) (lf 13490512009)) (node (lf 7315742797) (lf 747685502295261216) (lf 7315742797) (lf 7315742797))) (node (node (lf 900803497552822404) (lf 900825487650652224) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460059277) (lf 9150503894947532996662) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843405) (lf 972858892500008968) (lf 1843405) (lf 1843405)) (node (lf 1040507) (lf 855785095410728998) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 9150566955237920948296) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002650) (lf 81373256089612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 972888577569128522) (lf 3277089) (lf 3277089))) (node (node (lf 156132798840844) (lf 9150638986443679940632) (lf 156132798840844) (lf 156132798840844)) (node (lf 106115691389089) (lf 9150639029324633423974) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 90169886490660) (lf 7181492323) (lf 7181492323)) (lf 3473749))) (node (node (node (lf 1335431) (lf 918817891967762443) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 134701583810602) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 972878685319921696) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1008916276754251848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 9371981917422762115126) (lf 7449468967) (lf 7449468967)) (node (lf 22817734738) (lf 7231844327605877866504) (lf 22817734738) (lf 22817734738)) (node (lf 140204243140798) (lf 972868786359828518) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10256632912558071889926) (lf 1008889885857480728) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136352328261784) (lf 9372062992111659581512) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 7453223273088327909388) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506477)) (node (node (lf 6375858207) (lf 1008906378532012072) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1103489669972656136) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 111060607123504) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 123151745089547) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 1103500668712976446) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1035940071326973963) (lf 1302673) (lf 1302673)) (node (lf 417827) (lf 9371864829330008408128) (lf 417827) (lf 417827)) (node (lf 14966907031) (lf 7305658325498614562824) (lf 14966907031) (lf 14966907031)) (node (lf 3227913) (lf 909835981346619440) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323049494) (lf 8043600154838469885976) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1581245) (lf 9150639015030982262860) (lf 1581245) (lf 1581245)) (node (lf 123710025195727) (lf 101165137297430) (lf 123710025195727) (lf 123710025195727)) (lf 3162431)) (node (node (lf 6510092321) (lf 1008916274136809512) (lf 6510092321) (lf 6510092321)) (node (lf 1026932878649893058) (lf 134700913033248) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504007367) (lf 108861584162886) (lf 15504007367) (lf 15504007367)) (lf 3359083))) (node (node (node (lf 1122439) (lf 1026915282100977708) (lf 1122439) (lf 1122439)) (node (lf 15772016811) (lf 8412580088802280210486) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 972878685588357156) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 9150620994035402981440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 7305766411889671651336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 7453376422963449479230) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349897) (lf 8412634115505134338072) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117039) (lf 9372063002007264231514) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818520) (lf 747685509006147616) (lf 193520556818520) (lf 193520556818520)) (lf 3227975)) (node (node (lf 1008911880453030032) (lf 1026943867054456872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486430125394151096454) (lf 134702523662358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040009) (lf 7305631313796454940698) (lf 2040009) (lf 2040009)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 6778331173) (lf 9371765739143089799212) (lf 6778331173) (lf 6778331173)) (node (lf 13490495625) (lf 134702523793446) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 7969741125347505913888) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 1026926274868150283) (lf 352267) (lf 352267)) (node (lf 103365704237196) (lf 9150566945342316298294) (lf 103365704237196) (lf 103365704237196)) (node (lf 1646737) (lf 5903633718300100444168) (lf 1646737) (lf 1646737)) (node (lf 25502367852) (lf 972878685722574886) (lf 25502367852) (lf 25502367852))) (node (node (lf 14161240211) (lf 1117021358502264839) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8634085142770878251080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 891794099475628044) (lf 122610379350227) (lf 122610379350227)) (lf 3227943)) (node (node (lf 19059130380) (lf 900814488306286632) (lf 19059130380) (lf 19059130380)) (node (lf 106115624304800) (lf 134699302215688) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369789603) (lf 882796796362391590) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 1597579) (lf 1035911486239457304) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9371846803936382615596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 134703730999344) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007667) (lf 7305793446681575456800) (lf 1007667) (lf 1007667))) (node (node (lf 918828891447050372) (lf 1035937872303685639) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 7527172407557188288576) (lf 12819226791) (lf 12819226791)) (node (lf 14564352199) (lf 720650714552205320) (lf 14564352199) (lf 14564352199)) (node (lf 3187075) (lf 891813892698193962) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 1116976278524985368) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685041835) (lf 9150566957436944203852) (lf 12685041835) (lf 12685041835)) (node (lf 14832853197) (lf 7305658327697637818380) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 14966595743) (lf 1116992771199516712) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 1103503963624030216) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 111063023648842) (lf 15369789605) (lf 15369789605)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508196) (lf 9150593961442522431532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13758980293) (lf 1103503967650562116) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 7305676355290286866468) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 1117004865827602443) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 8634058116775067467840) (lf 12282388627) (lf 12282388627)) (node (lf 999917878626533526) (lf 7305676339897124077576) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3178765) (lf 972881985465417790) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 8412580072309605793816) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 8486511200076538052698) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321375) (lf 972859992816943126) (lf 15101321375) (lf 15101321375)) (lf 3350935)) (node (node (lf 106113677910169) (lf 1117002666804314152) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026932878649892996) (lf 134701315686438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 7305631311597431685142) (lf 15503777959) (lf 15503777959)) (lf 3506539))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7527172402059630149686) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 7305541231908302716936) (lf 1695943) (lf 1695943)) (node (lf 2023655) (lf 7453367401470543560740) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 1117015860944044039) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 9372062987713613070400) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 7453376393276635529224) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3490073) (lf 7453376426261984362564) (lf 3490073) (lf 3490073))) (node (node (lf 7969714099905612644488) (lf 8412697165899917639704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325175) (lf 9371972933313251541088) (lf 17114325175) (lf 17114325175)) (node (lf 193520556769312) (lf 891800697082265632) (lf 193520556769312) (lf 193520556769312)) (lf 3408201)) (node (node (lf 2886000675) (lf 1035953265466703912) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1103500666297057306) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7969732114849716273178) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 8412580083304722071596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270217) (lf 1103500667102363686) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291535) (lf 101165807566880) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 1053947873035026443) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 9150593966940080570422) (lf 3288719403) (lf 3288719403)) (node (lf 745555) (lf 828744803935240200) (lf 745555) (lf 745555)) (node (lf 16376365244) (lf 7305793449980110340134) (lf 16376365244) (lf 16376365244))) (node (node (lf 10201768082) (lf 1144050653250650123) (lf 10201768082) (lf 10201768082)) (node (lf 136902151184567) (lf 8634103157169387765832) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 81373256597516) (lf 121510733439131) (lf 121510733439131)) (lf 3408169)) (node (node (lf 2214846487) (lf 1026915279751708712) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 999890386674237478) (lf 15772442819) (lf 15772442819)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 94567328481320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 8486421102795223040044) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634058124478226456714) (lf 134702926594110) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13651140118577370775602) (lf 7453376406470775062560) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647185) (lf 1117002667811340360) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 8486403099391829803072) (lf 26941055115281) (lf 26941055115281)) (node (lf 14967054487) (lf 828752500516749320) (lf 14967054487) (lf 14967054487)) (node (lf 3318163) (lf 107764488110128) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 8043555118842196099096) (lf 12282159251) (lf 12282159251)) (node (lf 12819259547) (lf 9150593979034708475980) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701915) (lf 7305793435686459179020) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 12819095703) (lf 1008911876090232872) (lf 12819095703) (lf 12819095703)) (node (lf 5167947843) (lf 1103475376589717516) (lf 5167947843) (lf 5167947843)) (node (lf 61029808365639) (lf 891820488291565636) (lf 61029808365639) (lf 61029808365639)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 9150611975841031946284) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832738501) (lf 1103500669518282826) (lf 14832738501) (lf 14832738501)) (node (lf 8121147495) (lf 882795691481890852) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 1026940568519524363) (lf 1433759) (lf 1433759)) (node (lf 2523186) (lf 8634085138372831739968) (lf 2523186) (lf 2523186)) (node (lf 1108007568218308758) (lf 909801896485978120) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211535) (lf 909835988728627270) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 7527172385566955733016) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732696719070564040734) (lf 8486529214475047567450) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587355) (lf 747682210471264282) (lf 17114587355) (lf 17114587355)) (lf 3506497)) (node (node (lf 123705863905425) (lf 1053954470104891432) (lf 123705863905425) (lf 123705863905425)) (node (lf 98531217785703672605851654) (lf 12349243515) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 747680004737122326) (lf 1892581) (lf 1892581)) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 900819990092513334) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 8486403093894271664182) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 720657313366802440) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 7969885242734605287460) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1319057) (lf 1035953267681312868) (lf 1319057) (lf 1319057)) (node (lf 105015777091735) (lf 8486421118188385828936) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 8191327221019652587528) (lf 16711885001) (lf 16711885001)) (node (lf 3375389) (lf 972885279034245188) (lf 3375389) (lf 3375389))) (node (node (lf 7969822190145161560200) (lf 8486511163792654336024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200551833759) (lf 9371999954911015813216) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321377) (lf 87970863235104) (lf 15101321377) (lf 15101321377)) (lf 3244363)) (node (node (lf 15235063971) (lf 1053968763756265512) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1103503965234642976) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176132714901618730) (lf 7969885237237047148570) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 774702701744422923) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 9371810775139363586092) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 134701583302698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538449985582) (lf 972865486348222496) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000834017446539126980612) (lf 1144019866924613643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 9150611981338590085174) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 8191246172719034187814) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 864774695634141208) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 6125057699778824273932) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 4228112411) (lf 1144008871808172072) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1103473177297993736) (lf 13356277955) (lf 13356277955)) (node (lf 59930162520133) (lf 882798995385647146) (lf 59930162520133) (lf 59930162520133)) (lf 3293535))) (node (node (node (lf 4630585349) (lf 109955994943495) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8265123224305089069100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 134704671424600) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 972865487824945184) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 981896874993221643) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8412634137495366893632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005383) (lf 7969732104954111623176) (lf 14967005383) (lf 14967005383)) (node (lf 3547567) (lf 12348932144) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 8633850929201975492632) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466222563482) (lf 9150611993433217990732) (lf 104466222563482) (lf 104466222563482)) (node (lf 12913153249393756454942) (lf 720658413683736598) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 4362346527) (lf 1116998268757737512) (lf 4362346527) (lf 4362346527)) (node (lf 6778626117) (lf 1103492968776024076) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012121219142) (lf 107762072535108) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231))) (node (node (node (lf 73735) (lf 900814488306286599) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 9371999926323713490988) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 134704670818392) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 855785095276511268) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1117012562409111559) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 8634103152771341254720) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 909828288926007304) (lf 6510288921) (lf 6510288921)) (node (lf 3326223) (lf 111063023337546) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394325) (lf 8486403077401597247512) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114341567) (lf 9150621008329054142554) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 972862191840198682) (lf 17114587295) (lf 17114587295)) (lf 3195205)) (node (node (lf 1008894837821472912) (lf 1026940568519524392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512067) (lf 134703463170118) (lf 13490512067) (lf 13490512067)) (node (lf 16711999689) (lf 882806692101259286) (lf 16711999689) (lf 16711999689)) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 1008906381149601846) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532857727317475340) (lf 8043699250522946633782) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843407) (lf 101165002981384) (lf 1843407) (lf 1843407)) (node (lf 16712130777) (lf 101166210220070) (lf 16712130777) (lf 16712130777))) (node (node (lf 10134659219) (lf 1117018059967332363) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 8265123239698251857992) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454455960) (lf 720657313635237900) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3490077) (lf 8191327255104513048646) (lf 3490077) (lf 3490077))) (node (node (lf 14698143899) (lf 8634103130781108699160) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028272) (lf 9371981942711529554020) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764448) (lf 855774099086491684) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490125)) (node (node (lf 12013887651) (lf 1144050653250650152) (lf 12013887651) (lf 12013887651)) (node (lf 1646791) (lf 101166076616740) (lf 1646791) (lf 1646791)) (node (lf 15772237994) (lf 7231862355198526914592) (lf 15772237994) (lf 15772237994)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p33637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c4110453f87c6134a060c0c10db61f543ce853ea0cb019c0258084a0c71b6c0605061804e008482fc4070109417623880dc8d9f1b3c04f4081829a020282dc41b138941663b186c2a0af015c08c50558fbe1efa7f0cfe101813f0614f8fc08eeb1d943b3c7f50ee910de04c84368dab017c06086d50fe61b0c03d800704491b6606086d50db21fcc3f186c30ece01e400483d48877026421d5053833e02348294fc985c23f22829c0fb05c23f92828c03b013d1b7606086dd0f421f5c310471f8d8e1c7a826d04d0181413e24480dca09b1b64363807a8dbf1b7c06045438d36150a825c69b06ad049602f813f0249412607f811aa08f17bc21146b380be1aca822c6d501810896112822e8fbf1fec3ef8636a0870594089504180be092401e8076a07f1b1c396503d827e039c12582991f9140ee1be82c0a0731a6c3104fc980be3fdc3d08713045a004c0038fc89fef017c36586e71fed3f867f082308e971f543a54fcf81823f3c0e646f38dc61bca7e8c01901823f4435847218f421c823b0c7e30ec140de0f9828ea06b03fc8055033871e0c9a3b6c74f0ed91b3e36780c0a0630144142902f83e6087236bc6d7018140b60f88fd88da71b1c369502b81f6048a814c4f902dd095e04782568e671fec3995027856a0e12812c4d90afd408e3418326a0430154089501f8fd21d5280ec7e70e891ad63d086b4a03719e480cc68f0fce1fec3fc50178e6e1c663ed8718a02b3efc16b50138e761d6c3f88744a023125c272867a8f271fec3c9500f8a6a13423f4c7eb0fd1403636e80c08f071fec3c146b981da1ae2805c069036e0bdc09d471b8fe61c6a804c06701ea1054044500786f60b02387c7e30e1d1b1e3f186c6a00b01840924fe580c23f92801c0f70afa07927f8c2d51f7f3eb433c471d8e3a3fc415e40838092020a399c73305a91b463fa86d09e433efc15e46c18c6e1a3c79087dc8d431b043504fc58b4a18dc7e287b09ff71c347f4c7f50e393f867f4870e9fbf018c7fd46cf8daa1fcc367470b81ca09d415e46b981263f7a35bc76d01821ae436f46af8e161c4c35786b70d861dac7f050018db20302359c0c10daa1b6435786b30d861d9c7f0cfe100f53ffe3f187669ffb1c4c3d0876a9ff707bc1174ff987320f727fbc077000a048a7fac04b1e793fce3688ff18fea1caa7f7c0991fdb11b406e4feb9fd603027f3cfe701811b8e3f186e29fd71b8c7f4c7e30db13f9e36d8f5502453f9606086d90d661b8c0954fe381821b7415f872f8d6e1cba7f0c00907ad3eee0498fba8dc31fcc3704fdf808e029a7e6c0611f993f76030803d01ce04fc7edc0771f7b03047de86c29fb30abc03582f504791bd63ea86f49faf06740914fd58fe61c2a7e9c06701011d8e3f987629fa31fd436b4fcf9f7a1c0a7e6c0fb1f97030436c86b30dc60492372c6e50faa1c427e4c12300ee3f1e37087f30d853f1640387dc9e8f02647a34fc38d6e1c4a3e4c7fb0f91089638980c10d6e1b7210fc21f004208927e0c1ef04593efe06087291f7b1fcc36a4fbb809e029a7dcc06b055e07c411e408780ce021a7dbc06b055e07c411f4fb5804600d410e4f2f809a3cba402c69f0d83201436087f78fee1a3a7d9c3d109a53c5632a8f148e8b195433c46bf8d7e1d1235ec1fb03fa193233dc4a70f1219ec35e87ee9f6304cc1874faf8caa3e4a7d6c7e71f571fec3994fa981ee078a7cbc68f0ad63e5c3fc4fa78cce193c18b86849f4b176c5294fa38caa19ea7d0cf49006d3e7e2f38a269f3b19743504f9b83920e023a8c7510e7b201c39e4f998f063e5e3fd87a69f2b071c1c04f938d0e1a8239ac6590cf11aee39a83810d761d527c8c805100e1cc27c7c2d71e971a3c7a587349f1b0b1416b4f8b892e129a7c4c52f0d2d3e1e0e185689f0b0b147c1c22905cd1f863f086368f0b1fac3c247918f22201c37b4f818cc21a92377c6bd0ddd3dfe40387909efb1bec7bdc7eb0e693de601880330b353dde155826a9eeb159c7b9c7e90fd61ea27b8c65d069e0b9a7b7c01f00660f2269ccd3904ea3b127b6c1f503e60d0a7b5c33f0686025c0f982ad04d53da61af833e9ecf131c25f81109ecb019c20b808689ab0e9c26a4f63813211cc1d3843a9ec30af438587f30e513d7e1a483428e8f1fcc3a34f5d86961a5a7adc0cb01b2077a7acc06d0cde0f9a041c06701e6056c0414f578ed23d563ea86e48b970f9c2e385cb0c993d4e04b83429ea3033c06a80369e9f16ac7a6c68f0f6a3d2e3f587fc9e9307d40fb864c9e8f11d421d4f458d063d0e0b484fe9e83190432384d09e7f057c27f479b8fe61e6a0f3c0c501a2078a0f0c1e7018e078279ec067082a021279dc64f0cc21a1279cc0d703c5135604c84730865133e26a8643099d3cde2bd86969e6b15c434b4573835e077c2b986969e5702641d08f2a9e6711bc798c06d07ee0e7c1f34f2f80ce03d420680849e5b019c237840107cd3cae227846d08653ca6347837f0ff21fec3a944ad898212b40b84f278d16106c3038f258a0a3c8e34787911e43201c3fb4f1f8cf216943f387b38ff61eca78ec68f0e4a1f6c3ff4f1b8c7a3c6629886968a1b1a2c29d850d08ca1a7278bc68b0836142a78ac6790d3e1f94789c80710093c4608781829e1f139c33e4f0d8cb219ea785c62905a93c260fc82ab0489) (ReplayFast.packedGroup 6 0xb141a782e8a2b31f743e685f4a2ab10b48664905811a022c0c7890511b2023404886fb22aa1bda8abc67302660c328aacf7f1ef6142c8a8c63505ad24164829150a2a7098c7af515191262434343914d8ffa450e37f913c920b12648a188eb0a5a1514291890511f2194434b834922992416302860b1209453e2c585faa29b21ac3078609120b231c2168904a2970d3419f5143a28645263f391478df244f28a2c52f085a148a8a1c893121a13747d151418dfe1ff289fcf730ced44f6046913b8116063a89cc5370a1144de046809121f244d624b91338f2a44c63c284a6a25f1f9c33b512d8f4e1ea43c1912b8fd2129c3138676a253163c2c68036a24f12642925025837a4092892c3490d2d224e449904711d544868908524a247407c1c05121865a1a5a88fc7cd0fb9447604680910a5a43e446c4893a21e224c88286ff0eae446e0e390d1069a0e0288cc2630d2e18ec2fe511784c617f288ac66b06be444e2ab86a6a223098c19e510f8cd644361af86a4a217024404790fa909f09fc105884ea213406433b5107837a0e3a882c08d0116440e0e3818ca2031fa433b50ff88e243f624880dca1f716142fa50f9892e142a87bc0630ed63ffc7e19001001e08ba87ac09108ca1eb2879c09301de0372878c01f043943be2978528a0ab41542e050ed80a602a2875c055044142c607b90b0a1d30f5c82c807aa1cf06bc07b905c8feb01843fa8f5702550d5614d837d06a943963288220a1c716442fd50e185360df486fd00d0e260d5286ec0e5087e010c36750db807e0fb41eb8ec5a0b201e268ecd1d1d920fc47614d1d87da0fbc7624c7198e232ac0708d1c98e3039c0718c70a1b314b42988183003e02a286bc047015143560128182a1a7155424c85228a3b147478850d18cd61a92867c4b10a45433624c852d0a8a148a865c13b096e05da38ec26f0e39104e2098088a0eb166483a50c98b361932863c0d703b90ea61d583a90c9943163ce8540a18711bc1f350c1882a022285fc4970a0942f67a582d8a17701a40db80dca17315dc0f250b78cd615343534fdd80aa3f7285ac1b9027542ce06d8492a16315dc0f150af82d215f434184fea15b0de41658342a1570d7406e50a9872a0f52853c3a5079942962c586009e0f1b941184f059e0e11ac78250a381ea3cf2850c6c3213f1b84843509d806a088284dc2d51f561d4c1bf509988de124a84bc0f108b602a284ac2dd063d424e7b6821ca1230e7c1f3508f8c6e1cc2846c3870639422e33586a2a11303fc09d5087833a03ec8025085873e0fe41e650839eaa4012840cf4d0b5141fe2d883cca0fb03c422c80aaa0f70e7c1e6506781ee077a38fc71f00f51c7614b81ed0e3a096282fc68f20a71d641c043a5874a0e8c326505180ee3f1c7eb50478cd6153435150458e7a1cc281ec15b207701247e950398ffa1eac2b34ff98efe1ff27f0c7111eaa04aa7eec0ff029e044a7cec0f1014d3d4e339831286130c2432283109e2b3ff41eb480788d640e2367c08b0d9d089603182249007018c7f046a18d0e1a822e5c06d0b951abe03286ae9003065c7ee47ff853640ea3fdc091208d150e23585428ff30a9482947f588c63fe23f9c6871e291fae04a8f528fc701b482f4125832e04923f0c19720791f6e04590508fb31a1c7ce407b80be01ea03bc05f00ed01e602f807880fb017c03e45f78d1217da2fac6890be917ce34485f28be31a242f845098d161422282c68b0a0908b6031822c813f022c04f4259811e09620bdc08d02f50f6603283d887af01941eb4421812210821eac06507a90f7603283dc87b701941ed423380c608ca117c063045d08c6031823082570184095412780c2049a094c0610251048e0308122883f024420f425b811e096a211c09108451a76343869c8a171a2c28545078d16141a34fc6870d3d020603480808faf054c83347d58fd61f823e0c7eb0f811d063f587408ddb1fac37647b58fd61ed23e9c7fb0ff11be63fd86f88f1b1f8c3c647098fc61c223d6c7f320891ab63f986ac8ee71fcc3e9475b8fe61dca3acc75b0eb11cee3ad873a8e031d6c38046f18eb61bc23d5c7ad0f551e263d687888eff1eb43bf47718f5a1dc237fc7ad0dfd1f363ed87cc8f871f6c3e1477d8fb61df23dbc7db0f6d18de40386368f8f201c3e347bd900e1ef23a7c74f0fb11e8e3a787a28f431e843eb479d8faa1e723c7c7d50f1d1c1e3ea870680331fd400c475f8fea1d7a347c8030d1d1ff6400868e8ff31fe434747dd8ffe1a3a358c7fd0d1d18de3ee863680331ac400c46ad8d5a00627e0c0631f813f5e07d80611fad41e607680471fa53dde04b8f768867026421940af812602ba055c093015508f6035823c886b026421a4439813210e2122c06b048909060358240847f01ac11f424380d6090a135c09704d50f9e03683e6827701a409d408980ce0222054c0930151029e04980a6815b024c05645b38ca216ca042c06701091a1632786849e2302547884183812a060a81ac14f20693fd607a8ff49e1301ac784507780d206ac0a9813aa0eb165c01b47258fb61c92839c34b051541c614d80eb06fa0aea815c19f00c60b84815506f8dc61d22836c5610e9b126429447138f421d32040c04901011ad600c86b50e2541ae1078f1ea0d3179c18f506780d606ac17c813a8db7)) (q (ReplayFast.packedGroup 6 0x91c66c528780d601a41248845107a19fc2b687a70f5e3eac3ac82d707020b0c942c34d06254a0e03480671baa32fc09f8e04a4f3179c93c52818036009493f811924ed49fe035806900ce33246ed813f1c1d208693a831100d6009400d831b104249fc08c8d94905b206c035801b004e0884416820f1c9549fe012801b023249dc93ec82b09b6179c412527780d601a46a1806b00ce050c63d4821a4ea0c5c18d92771042177c93c882b09b6209293cc4e309be229a410c82124f2137c93dc87f045223a293cc4df108949de93a831124ee019c18d8025003604646435277a4ea0c4493b831b00d2009400d81191a9d49de18b831b01a20314012801b0bb6208409f811903be35ca932c31105d9208640d9265104149d618891b4a4e71264269431180d2019c188813d24d61a0c937927198fe35ac09f8d469fc33f84119526f804a006c08c526d81aa03147c48492a4d7034406281de909304fc6ba467f908a072441e431189ee49ac33f86831092136403580690052006c27d882b1066209432d85670f4a3c4c7c9834d062220842f0881b105a0f3411483bd1d1149ae27d85db105d23ae47587a4a4d30d3c3ec837f24cf1d6440848498d062122932c229105d498e1af9261868e0e3a92fc06b00d20dbc1658312909313dc4244de180da01a40338de119ba04fc711484989f617842ed88491f0149760358067198639fc1268e4290930d7c00d802704422124012801b023201ac92e925b1b194976012801b0232019c63f484981a203140f288491035496e12582491ca94966420925790ee08a44585255844a382e00b83dc909300a400d83cd00da01ac42288411092213441e83bd039238d470585bd1c5d494e036806719ba092c75c52518036009c110435583320d527e3cfc70251493e14c90f6a49b0a6411246af8d5e08ba925c26b24930b2c923c349067d49161ca83eb07a9490e0f59241854e08ba91fc7610eed48f67a883e6a477173c8d052398cda1a9291bc29d01ca400291ac6bd04791de6210861d0f421de2919c50302f5412e0d382a9209548c603081a5201948be24d83af0c9948b60108112a457147c26a5229834604aa869c52f084a434a913c0ed0109489603285bd056f02442f781ef056e08bc8edd1db0e290ade15b82590e46476e3a7861c856f0adc8ed861ca447448c33e52218fba1f342f848f9868e23e290fc06900ce07640b7521d84260824424521b8fce1ecc2d147918f22063290cc3470d2d485e33486a2a42b19cc32652138092021a908c3bd241f16142d1520d826619cc8f59208a417189c31491cca4131264291886b09ad481e0d69178889b1f743be844ca40b19cc26652038a6e1412900c34f070147fe02980aea3fb3b5467183ed1db947ee6618e8907da3a2a8fcce7d1d1a17bc74951f78a6a15aa8fac6690d4947ce10585aaa3e313dc8da51ef89e646d28f6c789094947ae27c84d09ab335ac6ac81851a1147a632c901aa3cf3dec16b51e58126007404b802d04420a428f1c5a523c31edc39b51df869647760498097051d476e3d0900ca3b335940c28d00a3af213c34751d58a5a077a8e9c4dd22571ff435887892255474626f8f8aa39f070c6b951cd894e472e16b91c98e761e2a8e3c03b00ed47163ee87b70b45470e3e685f2a3831624326511fa23e17ca8dfc4990aae14aa8dec099012e17fa8ddc54d0afd46e629b8506a36f00ec03c86d30fb546d63328684a3671f5440551b186960e428d7d1310d6146b63ca84a49bd3348c0c28de8a35719948d4c4fb0d09469e15581f9047d46967e38122a3473eac3e9827b05b507fe0ff82010c9946860f8823e884711841cc83dd0eea108a8cfc465073216f41ee519d8b7a0f6a8cdc52f224d466604884630f59319607280eb18c9465e0a18128a32b196c34f42ed80d20bb28c9c5850b51464602c90a6a30f45e406e809506850c968c38324a31f1e143e5518d8b06161c54e51878cca06b48c3518b9d8a0f528c4cd13028633ea8c3c1e509e6461618e868485db01b426742e585ca18a41764d9985320a746cc51838bde1c728c0c27121b945fe3d587fca2fb3a1475380e908ca3f2a8bdc5ef0c3d45e604b82ad01b945de07d8cfca2eb1d4c1c04fcb80c23f2a8b9c0590b6208828b8c059006d45be2c986710c99447614b81ed04de09627f5c0db019608fc010808490d711cc4354fc5832e3fac094490da25a159a484c4f1079124167bd875491f30d64165833c91d73c4c34e48d984523a1a463c5830b49203e2c18fc4823b1eac4074117823a007c08b4447888e24142f3890891670ab41bc486b874e0f9a427c701031d0f3e3da87ca878f0f1c01183ce888f22cc4278349088e231a427c84f10d5231e48289091127193c34b484f920a242446388f9011e022c449890d0d0e1f74392884e918f2414484860d11f11e5e34387958f121ff2223c44711d64474298852d0f2a231c46c878507721dee24b84a8888f0234048808b09b61e5c87c88d90a5e231c1dc84470ef61e1425547978122022c3cb877d22de236429788c70772111a8b7c7950f0a136c4828909092e12941de88f98bc223e28b6c5370ad1442e302910aa2d7023404890f8a2d31e0c3d985a30c6212928b3c6510d2d45962c5842d0bf5458e09991618ce6135a8afc6730619457629a869ca2b7) (q (ReplayFast.packedGroup 6 0x1f9c415cfab1f1915b63f3878309550066033806d0032320c6e283e90ada15d46e183f1105636da409cd5d102635ba415c06d0aee35bc014801b0a8a0f2486a84591aba204e0c28d0e8adb15b400c806700da320c0358d911026369200cc82b07da0fa400c8c709027092c422401987d220ac1f683ef00d601a402e8029003631d46e68d971aa236f427a857d121241fc6ba8849089e36140739041102643346e4803d03d61b1486a83991ac203ec00c4c758a8a00a400d85750aee36ec6b983c908b2435468981851abd20ae0338c89105608ac2798c8707d631d4640482b8ada019c644882b1b5e369c63f4daf80d2019c2bb8da989ea05ba6d3c13d00ce01ac63d806d00d236646458c770b7a05a4474866f0baa191c269482b80ce369c1f58c8118ea20ac27688f098eb019c1f48029003615142bb83c918ee116486a8c749b4f019c643857500ce4a3c64345b780ce01ac63d82a7191515b603385630b6e08ac26d856d18fe321c947816918ee04f46ccc06900ce31cc0cb806b18f601b4641805d18fa322c6cc80eb08d216f46ce83dd002200547e54d9d8ed23ffc7aa9001001a40122b6c4db0ac616dc03680670ada337440c8cf08adb136c2b64d9b8e6e1c64128456da4de08ac2db856d00d6019c6ce8cc3196e338c2de8d9b0bae49426cec1650ada16dc0338cbf00d63324115801b004e088494185d71b3535362c286050b4915b62db822b1a9a136c033856d0f521fa437681491b3a369c670815f1945369e0b2815d1959367678788309ad3191c32084d29a9b16dc6a68819102b01ac03480671986325c6718cd103d6065c23485bd048e03ac40a924c9a9b16dc11584db00d6019c6648cd9048e4a5a3b8c7710fdd30660e388988b6f35342db8d9d1033059493745b79ad20fbc48685b68b770a947e445b79ad20fbc1f68d4d1b3a08ac03580271032241c2db8ef70b7616c4875481980d6009c2eb90eb0b773a9c42945b788d208ac40c83ef07da0fa406a80c500d616f42db85bb1d32124c2278e851d460a7460c883124d649fa60cc06b1d0a03a40348ddb1832017409e815d1c1e065c7e2917d058a03f484782d69ad3136c115806d00d63a746b48ec89b3724344834d899f560b6a6a6c22b1a9a136c0368da500d636446b4c24b252d355e2298d0e9a9b0fa41f68c7183ce115e014801b0ca20f345ed41e781aa0314249843d00d6006c01384571b1e36fc6d1846901d2092c6388db908a2114c34b92191a1a0d2404581e71a9a09d410e8d8098e301ac6c785bd054e11a40348d4901aa0314249843d01a6034402e8025004e02441cc87790bd617bc6cf826b04da0d24790926d033a060c6ad4457887a113c22c845718e21a5a6a9c16924d53536034805d01d2092c14c8f21057a1cac36887db1a8733fc0cb8cfa98e30344062806b00d201741a4834703c631c46b38d8b1a86364c68180e7032e3664230803b0d9e06141388d5706663622638c06900ba31c46a98da91aee372c68b80e904960a6409f8197012211846a2c03b1fb531c6034806700ba11a46a28c711ae235346d38d11027e065c125808b007636ba6a2c5bd054e11a4069806900ba009c04883990ef217ac2f7826b1a8a34146cd8d6900760384125813f032e36be03b86c7246d36761f480d501a60314036806b004e4a546d68bd51b1a124c1f6843d1b56113c22b8daf0d2e36cc2308399054e16f43bc85eb0bde36741a4826aa537057c935529980da01ac1f6803f1d16388c75c82a701ce01dc365872f038e0b0283fc029003641fa92ed25b24b94a5e4868852a49f493c00883dca4a701b403592531d154a56012801b02354a4e32a869ca5230b841528fc4a51f0fa427f46b78d6e0f72946c38703c9107e1cc841e9f9b06747e650d581a24352945c7330fcd4a2663b8c7598c6061463a5287842618342d5528181a2031409e81e521b549ee1538ce2a4f33e642555275802e001c8745265807e01e41e0875f0d8947ce30691f2a4af169431586b0a1b701a40339270a1371b0c3b183d49d4f3a9c725824d1d093a9e1248e4784963972446c2c5213521fe2ed88b090730e5486d467f841e2232188ce47049a3a0a115c31124ea499433f831904561994036806909a619949398ea7107217842ed927910fe495c47452798cca49cc75385e70bb620e42f084db10ee22c492bc557092a006c01382210bce01ac014801b079a495c26d88e7041e0ef472252578cbe22ac45182c5041e160c345921da11e0b52753c84509b621362f38840907320e42ed84db24f520e62ed85e724ad08ae93a867f063204f418885e7045520b6123824919b120868f082d4845701ac033801b004e1784110822b1992392c01e921d1d0a3a9c12680e9053a49f403b422b8036009c2f082210bb608ac410824924f12086033882d197d08ae0368839109a08ac941882125023b22941c06d00ce33e42de8cf0a503006c013822100da03a44108e77243a410493ed03f05792086420802900360fb42de83cd1ded19fe188867f24fa2082939c0d501a201b403492730ac1208640d882124f301ac0338cc90036009c2f08cd90442091c65f482190362084124882d8496006c01385e104423972410c5e1105919fe2f0882124ea0c7406880c503ca199418880670036009c110928124f24a0c9438cad0cfe) (ReplayFast.packedGroup 6 0x3dec31982d69f8b01847e251598d12456295bc4db09ba2c6295ac4db09ba2c8a959c6551e3d4ac60e1894ea55f12ac956d1c905b5410626c9040a557071c0c552a9838e35aa953c1c71ae54a9633086a6a547040408d52a18352078a94bc5210a5e109404c83490d2e4a5c24492a0a52f18e494b52a184ba05fc06e529b8d12181494d529f8df63dec3c2929da2a2129a94dc58522b14a66343865522114a5e034806d09ad352e0e38d4a8ef311943bc50cb8372432a947c04f0235483624c920ca46f022c91b47f5834a1fd21abc2a106ad3dde3028f769b6b06a46da4c71808231c2919c1a1246548463029210a33b11a48ce47ff81d61ffa3fdc4650ff5150e0d38542a1af07ec86b4dc7836a371a941c1b51a9131960748c64a4ff0d3c3ec522781e202a2858c1af21611f6e07087da9ed30d1c7b44047808e489a93dc31b235514760da851c8157396c05592758042008c936c26b01b610d2935c5dd1179497e2de86aea4bb18c42854e5b8192032c13580350869335e66b8cbd0496396a66bc2470492335a929cf7d05ad4946343868b11c9493e322833ca483084c13f522583e208f290dc2cb06154756107883486cb0d9491c519989f2133a8c9c20b0c1a231a8c5c031003e088236cc6d9000600448c5517f803e00cc1e650d785e2090286ac1f10481425e07486aea0ff192c1874325870e0c92838c0f10159410e13790708d5f49d435750418cd612642ab84cc9fbf155c8934fad80aa046a7bbc3bf23253d5e1df83bd13853ade1df8b429bc31b940944ddf83d60a9411640ed81da435a0a6c04901fe053408a4ddb8b2a00da6e6c0f51fa50c460fc8f76814f0c4412580a69b8f11d428f85609b83165c21585fa9b6b47540c14da78046044a6d1c1b706f13666131828a8de71bcc0bd4d978c16168a6b0c6570b06486c33c46c1858a1b026aec5bd2481355e24b84a49aa707ac6b04d4ba2fe15ba6a4c51f0305336e31e863909ad325e2288696850f065c1434c6d843a16ca433c52f030520667ab83dc902f3734115428781d63f2a0f3c0d1018a07720afc45b0d2d029e1248e5880bb15f40ef40199bb6029c0f3801907d2019c3418d53103231dc6cc813d09fd006606a81e7018a0fa424980a702be0064036806b00d2019c02e801b174a33746618c9719b6119c0d2839524f647f466885bd07ba1db44338c6d212e114c34b8cdf1b2e48941438ccc83cf029c6ed81e7102e019c2be881918ed219e045829901ca1b7a40bc1e7014e376c033857d1945079e05380671fbe029c6ed806d00ce079c40c8c8283cf376c2bc81e68b6f0a642db41e78032057c0538ddb102e079c34b481780ce009400d9043172916de14f8cca851315e434b41e780d2019c0f3929518e5079e233819b03ce0a2434a869300ce017400d80270d06206463185b7043a022c0718f5d20c60c9c18f8f55027a115e16e81288513006c01382890439079e29a80c50036079c24380a883cf079c033929518f9079e03381e708ae20646404457869241fc2d983bd10cd079e033929518f209d463140a79bb601b403581e7014e3a2c40c8d90814f079c6ed801900da115c2be881703363eb42bc806d10322f7c34b834900da031400d80a71a1e01a46a5813f21aa039c6d2824b1f9206146da832d1ab9205e0368d6f1032388a22bc1e71bb6115c40b806d1aa620646b7481783ce376c0368dad2536388a22bc3e908ae00fc0f38ddb003201b402e81bd01ce066c6a492531bc201dc76e92990d8611ac15388170f5935260cd80e701aa0314249806d00d2017440c8d4b027e43546e38da508d6092c03b86c323321eb46e0808b1aad322633784d698e309d404f445780da057c0f38ed11bb620646db41e788ae04f40f3445787da0064233815f1bb601b4035806700ba115c0d28c711d1247f475b85bd01d2092c9278dc898e30fa46ed83ed03ce059427a8c7083cf0fa41f681e7090e49bc638445780d2377c40c8d4883cf0fb40af8ddb00320fa406a80c503ce49bc27a849283cf119c035806900ba115c6a48d8f03ce06942be8da71ada368c686813f011637220afc3e90052006c0af83c8990b31ec2de8c8a82bf057c6ed80250036410c243801920820fa464483b303ce019c233806918e649442278459034a3214631806700d631ec02e8c8b18fa467c7ff9236a4a3022c0488c6308aa32128bec1eb04594356035806d1b220a646d2507f80da01a4323864109ad41061f490410052006c24383c8a0830fa4036815f1bb6006406a80c500d2124c22788191a9637040d2846300da0354062849310321164687868300ce01b4641808b00d2352c0358d9100ba13fc09e8dc91b49057e036815f1f59205639d82da82bf0fa40338ddb208231fc033907f02be32dc40a8ca2a0830fa4014801b079a0ecc6ed84d920fe178492e88530adb15b433e4fdfa52a31fa7d6d2951b59057e0af926e9e1f3c3c66e83f11da13c3e1f783eb19b53a9e8968ea3838e15ba6edc0191b9b14d41764dcb9f5a0b5a6e4c0e904960a643d68fcb0d86001403b4dc583de08926e1c60d04260b6c2d5d1e10b5536e614f8fde9b6700a400d8531079136be1f58cd49b4f031400d80a89b2f031400d80a69ac3091c9264d519f7e3e32644c029003619441e64c758cda497a00cd2950031242631482d69093)))) (q (q (ReplayFast.packedGroup 6 0x3d3c12f825d192e0a1459c8b47224a175c28c8b871d4e2bac98a846d15523c2421a85e30066008c1d089fb1646046c97fc2290772363a753cb75038e2d1c23684350bc600cc01183a11646124c08d83b901ee35b259ccc9717ba0a143288f4f1671358e39e82e6967311b421a85e3075e0e8499485b316670814563d20b26a50a165ee86511e9e325c89285150a320a1420c825525fd0a163288349158e11b421a803300460ebc1d085d7023616cc2f18205050a124c07b838f066a19343298b3905b61cec3f8867916652b1e23684350066008c1d783a10bae046c2d985e3050a124c07b8b39158e2cce5a5861116852b1e563861116663a9c5604b399ac635dc0c28d16958f2ce45638ea789ba3a9a896d12d0add4bfe30391590c624c7297bc70125a74aac880c179224d3d3e29691249ac3083c4634bdda2020d245ee92d304aa325c20c8d61112614b494d85e725fe182c1df8f4f26f61a1c31792f705b14bfe59a89d715f2083c26d92c5877a4aba6b0d1010692325c12e825f17ba4b4c20c936704aa4a6c97f860b077e4cd49bd8d61171a2aa434382c50ffa0b643bf93709ac30efc305937b1f1a2aac3438d610ffa2a8c3c484ab258a12a299ac25f04ba0d241ac924b071e0e2c0bc8519037a0c54892818b022e1c045c8868ea5ff2d245a3865525fe354454252ff86b2492c1c78179037a062c4eb86fb041e4bea962c49509b24cd2880c34917ba4b4c64b936722022e0c59e92c5153a19746a88b81112614547c687390f124bfc94bc665252d4bfe25583b925fe2c5a880c34917ba4b4c12f825d192e106488088930a324c542ed934516822a0459d865d270144061a48bdd25a6097c12e8c97268a4402962c25f04ba0d241ac924b0716146418a9125022e4b129a2c6070d1210643fe877f08da112421a809b2689440659f8b410caa44046a88a80a2030d64925838f071605e40de83150316259c37d84e522014e0612a86110bee1f2c3e887cd1ef61c04406869f069a0e3c0de818b1f1a05e498a8a80a5a70d7c96986a70a324dfe3228f68a6fb11b421a5371889608149b4c09b05253d3e30587fd0efe112c04d8293040a3d3a5eec255192e4d9c20c8bdd26da4b9c9b4929b26e20efc305904115523e349bdc7390e761e24347862d095141068209322a6e341049b85369893219ac94b9368a6f3182c6b0536d86de368e33686a697bb126412e8255192e4d9c20c936d1b462f729bbc3bf26eb182c9b9c68f0ffa4dbe39d878925c14cc65a384dd16692f7694d93730cca4bfc99884cd078e13ec08b81e126de0efc3058bdd0f294dbe5618af9166a0ef49b75373a5364dc41df860b09561e243fe868726462e329b8d323168d4db624c825d04aa325c9b3841926da368e26c84cd099e481432286391b46491c28c9124a6db4da433292ff266213341e384fb022e07849b6913115be2c5c5b583b926df071c6b6536d83c22afc59881c726d71a0c6b55369a6d244c49918b80a2631a248985369a6462cfa979c60725e544c630391308f2b1e542555323a4164c8a8b7c2cb22dd4d9e1d3847308694d963089194a0a7414c40850ad830642b2927d24f0d4d4d8e165836d06794d8632a865b16f94d7e3289124a6bb083c9ad4c97992e0d24229828ea6b71a249acc5850c0a4d5e7a685a4a5170b1494540a5814a0a3a910c6890b0a18149105355838e07044ba5353a5de19da9a8c47b087544fe89f8568a69f19ac326534d8696224a9a5c10102254d2600c88baa68f006445b48878032221a9a2d2d505254d0e332927b1ec63e9c26684cf0936127421d80d902754c7634486b122b23dec3c2858126394d0607a80849b4f00cc6d3533f858a0b6299ec48501b94cee5b484e10bba2c2a87dc60521f54ce60999198a66f19741a7869ea66b19bc26653338cde1752998c4f3265f1994266532d8f121ee292ec7f722b23dfc92e52c7a58e202a995c4f509994ca626e84e1161d423e162908f1f194c9e18693258362041c0c153238cee1f9c94ecfab0f064a72990c635094d4c7e8e484a6a63b18cc16c84a9263708141d985b2a6331aec7c653178d0e4072898d15922621ac298ac35924954c4e94b84a6a26318c48985311971a2d8c3438f22a61f4bb424b84dd226524263e986b10fce3dec4848678a61b071c0c8530ba2820642984c78909514c1e95684a6a26b136c89a92eca60b13ec08b53038f2a12a2791cf2325d94c069768b04a5ff199427b84cca5fb0db418652fb9ef60b6a97cc73105a94bde4fe820f17054bd61a69246a5e7161c8ac4c9788f6325a978c745041e4bbe6c487e6a5db125c90152eb806e0b4c974c49d0c994b9e33086a2a5cb136426752e39f561e0c970d15109514b7e09b92dd893a044296cd2d916e94b6e32683350d4d4b6629b8b62a52f13642664dbd838e0e1480f8678992f4a5c12f834908a60a4c6de8651192d4b5e3028ad29b7b4b5421d4acf95ae2b7c5768acf157214dc1de8dbca5ab008c11052d38d4e18e434b52d189ba12aa967c05505253dce7b9856ea52f14bc94b91268bef161c30885f6a59b07cc2d952cb8e760b5a6e5cb8d16ee2aac26e82c51b963c32964c3c5043616ca963c7e90e894b165f18bd90d362f92961c1a901b94b0635892bf9ef63e3295ec20505b540763e9901ca5771a2495cc6b122b2) (ReplayFast.packedGroup 6 0x2964503901d2206071c9c951078d121064883860525361ac412a8f7b0f6a23e4969926d143a179c9088a10a5a71a2430287dd0f9a1ac43c287b51ef60b2c9ca91090bce0b6c16b820f0c6a263c1de84a8a213181488485dd242228b2883c6890a5e4b4c80e86090d621a3c7bd870127320d1c5f1835902f2441c0c5539993724e5e10482daa5a70b2c20c92d3272b1a24304868f0e021ac47bd82db05ae18cc8ac825504e609bc0c78f2902f20d341a252d394ae4b4c9c9c48714914e463c586f102914b4e9698f7b0f0a0b5c31a84a709b63e7a969c52f0df64b4a97bd2f70d1d47ae3448285015610648f5938d0c0a1ac43ee8f7b0f6a1f347c6921124da283c50087970bba28229c6c487271947ae34491eb271f181448451eb8156121c8f5538d8d124c8c26e8a9114923e343048f4aa3a718248e951eba6a64c8c27084e5161625d424c8673026647aa94cc4e1253149d6325834481570a1493a80aaa717160c820d1e3267d28e6162820184021cdc16a42018b0a1edc2d240ab81564db414282011ea210648208a39077e4dec7c68a0b2677027499d4a39a0823d445428a391f1a084c236873b086a1a3c01a80330046088c08d8bcca0833d4452a8b3d153a02747c6846d0e7610d43478033004602bc08d8bb484030a14055936d26ce106482085210d121a3c3fe873b0efe4e2c10086a30cc23e34543538ba65e4cc404e844b07723e3454f85e714e94cc67c68a06a65f3e345404449858a3dc2055c28524ea0a14055844926ce106499850df9ea24d9c20c932f21be027499d8b8317021a1c3fe877f08960ee42f38b16a677084c1df937b08960b643be862f0fb9437e7a88b3d168e437c32782cb0cce11b49178434a65f3d4451c8a5514be29741df86870ffa1e2425584a909b2125499753319ea24a84979809d26621a1c34787fd23ae1cec3bf81791f1a112c1df8a9d05960d0c34a9126a6632e0c10983bf26f60b6a979cf51167a2d24968c21325731a1c40ac8150d1d4a867a88a3914aa297c1df868726f61ff47c68789141612ac25484d9092a4812224c285089249d61d7937ca21329843cb8a5aa1f71f743e68796a04b4d4c528444981560a14224501d942e295c7d2c3471125149624a81790a49112680e8fa50d1214843fe877f0832112434485210fba1f34347873b083240943cb926d167e176c59d50258d121484347873b24e93e9634485210fba1f3420c90250402296452b87971f49409634485210fba1f3420c8a3d14761e5c2ed8a36a03b1a2429087fd0efe1a3c39d84191f1a407434a851906860b2c812926d08922a02812c52121f54076290901d0d121a3c39d87fd0efe10649508655204a027488091d6a04b1a3c39d902522120b6c270821309162bd2950d275089302742245297a6a62dba93acb4124db084c16d5025a6a60b6c1098b30a03b407481250fb940e0804501501d8d124074290c6050a41409652c8a3d18db181410043af806a008c1d747978b0e18442f84515813a112a1e7c3bf1b2d08061df85850d121ac43da8d9681570f3c1428c6d040249d412a811b01561e5c7a8834726ce106481290fb1126145428c8be321be0efc9bd91310d0e1ff43c49297095544c652f8b911555437e51c8b49150a084c85ec6871cb70b1485e479784aa10643cb4b9184264cfa3cbc6892536148495c40ab8832396c7a880ab06224d9c20c90fb172214b428c8bd9077e4dec7c68be3152a2aac3cb92d097c70d1c1658359067d2f6633a933126452e461bd92190c7a2e445ef8bcf17c62ecc292868f00ca119c045817906721c0439d818b17b23e340cd80e3054a437a87dcf5114aa2e0c59e8687013a1ff43bf84489ea33d44306860b14713d4652a860f1679396e12a8689253614843fe91590f1218c42c384a709b2138427284dd267614b42bf848b03b22572290c6090c0e28d21e7c2851cb631b41008255083214847a88ac515d62b8450e86070b0a0efc87d8213079e16a27a8c2850a42396c63692750236080412a8f512049396e72d846d086a0eb42f384930a5a224c1998524a04b29745c68b4724da2e027a8c25508324a84812852d1ea1409612a8419204a224c1999126a04b4a6c5b68b3f2716409489852a18832095494d8689038e4a84348851527164e3430392f30d1e1c042ed8191013a294a9c6d29b168228d488186091502456416586670b0219329c5c6891672295c59f93898d1e02743808190a543071c2b1841904aa4a6c0558e5b224e0ccc950889319fe295c04e8b3ea4db084c30786871ed7027478e827e8a431064142936704aa31b410093530cea49d408d80ab2646136429086950a5a145428c8f51149a4cc42668b6b042602743228f6b1a01148626c9367224e148419986970c7213327a8d31d257531b6018803324d9080693a8201006a0ebe1d783a118d9080621a8f51040207cc9c3c5b30bc60f229c2c01910ed4e0e02880a8a703071c82f53738c0a40729b8c34f20bd4d4e26e9322850b0d241428c9705160a3c98cc051244d440e1a7931897bb1c041a48f5f02f22f748815345877e4dca99ac63509514c76303860516614c563bf844497bb026c1474b398c0e181459f4285992e2f743288285224a145459c52db8cae19e2753c6571aa12ce6328846d086a0ebc33592da850b2f742f08bdd0ca2)) (q (ReplayFast.packedGroup 6 0x183c5a353c38ce6486a9e0c179067d4efe10482d4a77b1aec99f4b658d0e1a2c5b253bb85960dbc19f53b985960dbc19e53b784124cfa9dac7d327671d4c1c253b1838e4e940c8539b91f20d649cd53af84ea0b6a9d6c17917c54eae32a865915554ea650a8744904318a441053a78386062a9d2c6fb0e023dec34793a38c5e0b5a9c5c2130c1a4e2a9cec09d24a52656109820f13294e560e09102a71f0c8c1c6538d951e2b441a78b66a6a3084c107899ca68701d40a4533b86220cf2989c343067e0ab413553118426264a987c6490679494e1629253031d4c0602b83caa3cf1ac431491e6968b195432b8b44a5ef2a44979c6591aa14b3610489e6a5970b2c1b5833ca57703ac6a947c18f961f042e052b9838e48028a5cfaf02f2452a950c2b51e514a2e32782cb0cce1932936cf7b267d3c8e791826a9f473dd47d1521185960d128f6c34f1119474e30687d2a38347b43dc51318d2a060c1a150df8426083c4c650ad86be1aa2055d08b015540767a6920e9e47163c9664f0b8e763c2a64bc4db077a129252fc7b50ea9286e02c83cc8447184432d869c815702ac64b90ad192e3c8c05582230832407433a8a1b14be1a1c86f8487238244c430682130d621fdc7bd8f7f05b20b1454a92ed151944c620c8a45149a44d48988a2aa3832dac5ac8419226a2c5c898c4f72685297e5b28b8314be44c4345939ca03b3d8c20c901d0d0e4704243843708723d4495080db006a1ac41358f7b25e623e47c6933b153947068e0928b14ba2dd43069310a383474c5c0501d96ca2e0c8e08a5f171a1a2c24b84870c1a40745bb4acf88da121c21b42239e4610640558c971ec64844343926d08da10ec21b80350066008c1d683a10446046c243848325722b3c95d860d04261fdc6c08f7f077a4c0458752bb948a29340e39135220628ac50584f724094ae69d18adea533071c881526d883249b452e8b810c1a4cec9888b47090e2dd2936d2110d0e1064936848723a64a2e343920d148a4c3c526526d9ec6106421b84391ea24a8406d80d9006a00cc358826b1ef64bcc6e58f8d26761a4c54e82cb0ce648ba908cb651706297c345920d84263c363068814992f02ac64b8f0ca3a72d649878b6aa3832d945c18b490d16125c30583bf260545be04e8190a24300c4135510989ba2a4280ec4dd235d3c8e80e8c9701563c8c856c3af1f3f11b421d4f23a15a407464b80ab2242121c34484191e46181491086b10fee18447bd87b50f8e49b420c91090bce176c5148a4b226a290a791c68908323c8c7cf86090fee1f1c3cb85e70bb62d5c5b4913516293e7e5208a49226a3e7a791c68916da295c5ad86091e454486856901d192e02ac89086890c0a1ac43da935b2422084c51785e714c144863448f63170a2d7452c846d092e182421d86b1075a1e143329312a15b02ac80e8c97220242b41d79350a2031a249c750ad8d1210642368487271a10ec94b90ad00660eb430487f725761f1c12a879722021a4c8b7935316d14406165834326c6060a856ca41261e292280ec0ab1e1b11b421b4dcb830642b41a04aeda39612aa50dc2cb11f20d64333831706220c2a142c20f133d02ae1428a1b01552b6e32f908e943714bc50d4a51858a197c31b4a1b8d521a8c3218639224128563f38fab05aa18cc78f4525a3c20b6a142c0ab090e02ac2978a1b0ca2486450a852514a2106414285e10d0e2bac30487dd0f9a1e5c2eb8ae6850b0a14055852f0ca248642f08a1c94a317845774525850a02ac2978a151436178c20c8a510a4a2b6c2f086870a5e2dd4304868f0e763e346e58a9695b717845274525850a02ac29785e3038e440c56d85e10a4a136426d8f0d14f514960e385251b962aa256dc52f0bc2372c5064a5195b62ddc52886890c121a3c39d8f8d15320b2c9ca4adb95b62bb426d85e1164d2bb60e385250bc22e32292c6890c121a3c3fe87010f12062c29284a695b717845304a1f8eaa1bb40a44a15850a02ac2978a1b0bc6194490c901d143e28549a98ad71566182494c4a15a6a6285250fcaed143e2b6c34491d29b970b2c6e5501d94360a1420c93532646138480e86870bc64ca45128609272a1a3c16192caa03b178c5894dcb9b963c362eb849910d648126e5c65109fe12649068673238129ae9458f0c943702ac142901d0a5e372c88092b9274e286c109860d25ee193c90c8a6b217a2bb297bcb8d217a2aa295cd2b9274a084c30684870a5e4bdc16d873b26f61a3c1de86870bce2c929d2ca5f1416440c0e3848714994ae65c18a9d2206071c2438b6aa20314bc88093a71436084c30693a525722e3250dca5d1f4a286a9d3cb811f4a2b7a880c52f090e4e8c88082130c1a4bdc9d2c21f05b61cec3478bff179a0c6408b52f7971a2dd434392f6a20329340e3899b041e0b6c39c86ff2202062a9d1ca5516d6071c4f893998412409c883c90505b5372e88393991b954e86343868e9b97121c9a986751b962a54526939f8d0e3e349cec60d1e954e6e188921aa7334d4c99184d909ca121c4bc9393893247ae339813309a1441e99184e109062c5a80ec689050a02ac20c91eb220e407430286b10fba3dec3da87cd24da44247c68605141e1e5c2ed8a08a5a7120c53d501da20e1a242978419203a182435887dd1ef61f347c68a9f15421e5c2ed8a9aa03b) (q (ReplayFast.packedGroup 6 0x137433b8347271d44fe89f949780d2019c012801b023605ba89fc2ed037a14d432984dd227d13ae422949501a24654062806900ce009400d813d09d60464a4b549581aa19ac068919505da15843328845018a01a40339295292a20c426f949783be353aa4ac2ed0c721914034806702de05cc1c38389067e144c34b51958cd619bc33986652922241e4838883108a245406880c500da01ac034802500364d1c27c88310232077c7c681c30e6234fc6b78d671e2616f41709194a9231364991506b89b22126424867691e319ac03680690932155c26b48e980d601a4473c6490c820c3a453ccc30b7a3372422c8a71089230627b82ec914f230447880190bce229a3e4c6050f661f2446394952829230600c88a70906006445385e311ce2304305949111d2160c32b906aa92b081412a828aa9274314831549180321774453511186924442a46d11704c64c3a35ac1eb0d6a377a1abc19f06ad50563029414a41f18149074d9986923662638c0e518e1449e2969126a75f199c18c948c900f0aa4403529180c64a427f3c0611fcd43860cc90e09b3b01846ce4ffd8b7a467c7fe82309e2b16f478a8d5ca3471c443648077000e08ba7e6c08d1f99159e2b382798d1a09e48d193b28acf1f4c35887531ef64ebc1c2411d8ace04747c9548f80ae3dbc08a548d89fa1a12891d1230cf115462a886a286d30da41b380dc871b0d1c1c6548b838e15a2a44c5452651521e1ac838ea90b013404354838126026422e5481812a0264294547f826e51f6269945d09a1515609b830ea89f513ca2a547b956e184455c54798ce6134aa3bc4f51ad151d629a857ea7c711b424944e789ce4f8a9efc58f27bd51ce1658fb0a7fb19cc9fe4f459e8a054c2675471835a22caa37c01909ba229a893c545224d519e27a8326a7df183c95052e98cde4ba27fcd3ef088a18b47fc4ead8132519a729c5611b8e34ce0dd833e9a6334c47568d3304e63972698ce5304de09d46984e539a5209c4729546d86164fac193521589324852836d06d0a4d10d61d78434a807031ca01546b856a094aa34c1b1020e04ea859c0c9216543c601890f0a8cf0e8401b5465886611d42674439887216341d085b2a7bf008401a93869a9f35cc643813f1a9d48161d6843289cf4f7c2739204a8c70ad44f146bb8d760b52a1fcf930fb250faa30d27305d9457e0998fb122be517e157823ea8bb11dc1f3515b8cba456a822d33f208a456aa2dc01919a22102902ca7309ba29ea8b1d163240951664e784db13d5496e338944f0c9933466688cb724b6390aa2bc209049d515633992e8a8a71374512544f859a513a83ec05320f95146179864ca89328b426d8a4e99a35124668544f859e00daa26c4710925512e00c8840856f0a9c15b4dc980c63722a24c24d048e330aa21c673093a0b3c3265441a882510aa23c13323d6133c24d83e69f6319cc7d85163a2c613faa22d4451576136c56c544589c213745595443964e136c5bc544189c21374589543f8cb62a92668ce7f24b6334236cc0650db150f63a0880aa877040c082864ca8733e4499b543784523dc2a1ac64d0212134a574c6790e8a195c57452c793d608a45b85293a58e4a4a855c35b215550ce27084e5126550c624b91d0a85f134c85a84cca753084c9d4542d80322182a15c0c9018e0de2a14c21314b539367268e690bde3992a13c47f0922461aa12c36f23e942de1b790b6a79b0efc9e6542386be42da69ccd391ce147468e887f6a0a70d3c8299336a79b0ef457d53c186e21a922f9c5870be5376e34493cc904320842d245938b26376a283c34d2782141a942c11f2509452e24b87e70fca1e4c789914b0a0d4e3e3f287ef1e261eac7d78569069a06f49c747d5858a19743ea54218c1a181452e541fa39212a2a0ec3bd15f9506e1df83bd15e54cee165933b24350a161098284a623083c988526d842649b2a0cc4df26431ac47c78785264123ae4758568a82f49fc7c8cf91267d50562c285f2a3cf479c3505413841e28e280ec68920395046345868916b1470e3ee85852385503e16d8fab0dd54cf611485c088f311e499e540d89524cb4907540b88361112a04d33f1eef08244e44f5184122752290c5211ea13d363448f4d1eed501e26884d308ee1582a02c04f0231472e16291caa80703642495401869a3e021efc753204d0ec624d83df07614ffe23a8436a7fb126c32651d19efe141a8e5d1cb23a14fee18893f985ea0cf2459c34311660cfa9fbc7d30d3b202434e53cf86be4f3a9fac6870d122e323aec4e526451ab6356875d07814fce18a9156a7e314d435353ef89b60ee425284450efa1e1a9f6c58126353dd67ba8676a7d704cc7a953e991f20c441ac93c29e2f125c78b51b9804200d41e44b658d122d92526c497237128ce52686070c1228ca526cb350c1e29329f2c62f05a94f769f293dca7cf137427084e512b54f9626f84e316214f8e54b84db14f54f8615a837ea7bf138453953dd92f6136c4b14825803220929edd3d506792a9e32a86590cae2a9a9ecc33f0682025c9ea53d7812a025c1a053d585a20b4c01b53d38b1e080a9e7c33f0c8a44329bfd37f279d0e361af838ca7a31a2c3448b62a79f0d7c35353cd8fee3dfc78b53cb874210d29e4c65105a2163c32653c7a2a2141a9e2d3c50c0e182451d53c594ba) (ReplayFast.packedGroup 6 0xa7468b5061a0c2032c20380350b9e0f9a395c3391a091c8e39180f321811c8e0b38d088daf0be468442bf8bde0a5c047911d04de1c8c7f4874f0e561b5c8bd8353057d55c69128d00875b11d41d6556fa95e55b617a8d089b8b023c6e2556b9a0a55a619c8cfcaacf091c1258d011fea318aab2c5bd08d23ffc38783d7002e3572ab1c16b1a114f2e22793caaac3113c686555f8bd61872aaec29900c608948068f2103d207bc3d0826d1a0a187419583390bd60cd4989555b834e067c68a851f19f9556667d84c71a293f2667d91891f91555e0048d08aaab09346804dcd836e534c09d84b7003e344c1f78dcd18c5534e6848ec582ae056463183ef1a2500260048cff20ee054c0838cfd0342067c68a8d0b070e0c94a15854d03c100260ca819b033233f468a8d0b098213245d9800929a6340a004c4c706723414687946902ae318c0ac8d1307de04f468b9555233a0024762555588d207bc78a95538496341aaa8d54d0111553e01190a2aa9b055c684554b8b7a0e5423483dcaa9307b412bc26f04ad24169f08905277d4f9ea7280dca7bb4f9c9ee5547927655163078966947b18343058a3caa87182c49a4d3f8286051469f4f5f86923d7aa4fc939293d5506265864caa7f137c5ba553d8092046a36dc6510db554ee2ea85e8aa73008c1f3553788d61eb28dbc0e1236d54d602b811aaa6710fc3675531827a045aa97c64f064e2f52a96c64f063e2e92a95c57d09fd45ee151917aaa533f2c6ce801507a93d7e7af81b30679549e078845b2899548ea929522a26708146cc4505892e44cc2825525838607044db5523924e071c48f40cf8ac2033c06e552182d6104aa8fd0df137154763058a20aa37008401a83cca66b4cd47c74ddb8c0e376a900c1c10ffa1bfc0c5506da40249fa067c0cf019a026404a906ca3b30d1c3f54d55a3b23552a8cc1c11ac94ed60e393b4aa2f0b2c3f55515812e0254a89c2cb1ebd31ae7d5933e98d3024c04b827398d209cc633826f18d509ce1388273196954461a4828eaa1f16d41ee550d812e02546594ccb812e02541a4834099670d1c1a04c6998d232cc13a8ccaaa1712642954d9b9b360b62a84c6890c0e1f4aa09c6052825541e2c59116aa0b025c04c90a4aa07155c845550185920b5aa7fc6511856421461647db877e483a369c6d30fb51cce39986330b4d53f63058820a9f7469c19e52cd8cb23efc99f509d80b242741e64995932a4b3452454f98c660b52a7bc651009608840f9821f0d26011c14754f58c7218f41ff84cca0b3416476751698c1a45a2a79c26311f153c614c822ea9df005c11754ed81460a4aa75c45921d947162c191c4a9d3153c2bf54e78156148a80ec6052039308e31d85fd0c9e308c6098c4b189231442f785bd170d53962ae86a2a9c7193c328944904264ade95b8b6ca9c34adc58554df809a41eaa6ec6390c7a06bc0d584d0a9b7084c4c054578ce20c4a99ec65f2679405e80b9456a6ff06bc0d4937ea9b30b1432f8229277e17043de8730a9af040494154d584163532a69c2af24690eb61d6851b087545a61098820a25f45a489742fd8c9a175435e82af05fa08f2a68c20f1041513ea2780369aaf19ac2af86a69a6706d4699476f893248121f9c3f30ede355aa67c52f0a450b1e16382d6991f06740ca8c8ea99b017c074829720c54ea632a860d2751532e339813309a553262968182a98f1a54147523f872e108491f83c0a98b098c1a0833d0c92043494186009ec316442fe40e584ea03947b0472d8e5a0af292fc46924bd48069339200a98703dc2bf4d5f9a26357c0c28d72a983356c0c28d6ca97f0fac1ca81ef08d23c52a5ac20f0412281a6eec901042621ba64ac03d296932466488145027e3772648d4bf1929220e6488145110552fe0a08cd8992332fc0a08c90a97b0fbc72c54bb8496468aa5cc501030552de2e4864ca96b093403b54b3807601e29e5c46d279552c604e8940a3cf1a1c8f3441381ea104aa57c1f9055608f2a56d0f707ae52ae0088017044952a6030806305d5529e21690ee942b04cc0ba4821942a18944104a15942a19e293ec0e924fa01ea9c8d3910955529633586a30aae528e23a8432a943192c32284d09273139426e8938a93f293c26f8940a93b11b42fd480d8f862032a4dc34b071d52661028292a08b197482250978532425aa4acb810c162d1a7f6c1a9012a03dc7f6504d80be41329f8c6bd048120de04b8093051a20da9c7c5cf1e6149162339244a50303d403381bb20b93dce04b82ab01b93b3e230839907a937560839282983306ac0a981de922b069409549078b1617f23b7c7830edd220e09f8dd490e70d349f8484981d201ea3b0c76107811fbe2c8911689d720ac40444b59efa062a190c665108a0c8426e84eb108a306427587ef0ce619ac441910312290c8627583210fde21cc11580d301a2212425a86730cd6220c48a8379069e0c7c7674873864214d433288498ce619bc335890705d91fbe3328898864313ac012801b0cea21243f788230ce60c8408c92808fdf13ac42487ef0a6a01b40349199110d212642281c70ca621147b986768fdf194c27586730fde212443947ef908a194c33b87ef0f56522a8cac46903d63c5289fc4190bf51e7e389879e89d74654422949509d60bb429a866b0ce61994329913f1066))))) (q (q (q (ReplayFast.packedGroup 6 0x201e018823c86030c0414a8031047a0c0468b82a9100d465e9238311068921261258848a0c341848bbcd032ace341a830c03f072a11a41f585b507ae1db43668fff00ca136468380e9049a01e46809189205a0be468594af001255ec682505181ce051403c502b82aa400a7ebd1a71a053f4e1a4829286af0d5c6838f2f01ea377c6878d0d072a0fac68490c10e4633fc075881919f6065c3fc8d9d07a9377eaa7945d1bbe3cf62e78d029bbf131c68b83c98e4633fc67d81972b0a0f2241cc2a51fc120060a08d128dcb16c484241fb9e623432039c1fb18c61c8c67f80731a06341c14c80eb03f6318c20a80c70dca1b9e09e80888dcb01cc68188391a2a105c400808d001a33f40d881b319f6342c37382e10dc920e641c81b919f520e60da8cfd0376342c0398d0305c240ac372c6e51a1601cc68181fb18c63fd468095831bbd20060fd8c63082a01cc68180630326418c7aa8839100233ea41cc0c72aa120660ab8088900307ec631872319fe01cc68186e722ee06cc9488d0a8dcf064c80243579a12548468941fb83f6342c0d681b7036633fc67d917706ae16ee7aa812486af07ec68581bb1a2a06cc0d68cff01ce105c67e808d00e6340c031819306ae418a20bc46b1a2d0d5e03983019a060a6468341fb9a0e07ec67d81ab19fe039c0d88cfd011a06e468a80731a06092c0398d03054a018c0c987ff1a2e54dc39441fbab1a01cc681955300e6340c0c986210b7507e607580e919fe1c8c6314135853a0b02066c0e9192901ce0fc807318c61b5c79e4073ab1a03340fc81ab19fe039c0db8d0b00e6035c03b86cb0e5e04d411e94af03e2341468090431a0d04d636b81f8819b07e406b80d1019a2ecc01e803f1a0234340f8823f047a19c4180813522e107e60398cfb1a2e105c63181fb06ae20040fc441799f6031c3918cff082e1b9a403d56d1a151b9e79e8d1719f61b9c40c8d0e8dcf035c83085cf047d07ee68b8cfb00e6064c06b8c6306ae07e407388391a26465c7aa86c900fa01dc1f7803d1a1e48ec68041f999fe06b468581af1a2a06a467e80d703f208fc11e85b505ba345c7eb86e70f42201a0fcccff035a06a40fd81f9068920e668b8c63027e563c7e9803d107234027e9c13f00e6200407381931fa601dc00691a49fa70d5c02f80730326039c40090511fb633f415481b31a153cf606b823d295e07ec79e81bb036a0d1279ec0d7047a031c0108fd320c204c48cc808480e7031c06b8f3d19f652240399591047a0084aa68fd2ab233cf4aba54899e7a33ec06380d7027a56346318fd300421b5c11e4f3d9e7a5224631958d00e53cf606380d7047a008479e813d1fa6318cac6c3571a2d3cf606b823d0042031c79e8072a91352243918cff018e173c68b8d0f1032105e09e81410112105c689481988d20b743918cff082a2064685958d29df03ac6835489818e035c11f80211e791fe62348d1680e7035c631807323421d2e0948d0080e7318c02f81930b6a173c68b8d0f08d201cc67d81b7036206e40d58d0b19fa345467f82a90d36023407386dc80e7345c2e78d0f08d2318c03980d7047a07c46808c630253093468340739a1e345c2da819305ba04a4374876d07b60f740398011002a3f9c15482a32912342a2e6c79d0ed10d5e1ab8d13231205140d58cfe86af17341ab8cfe8b9b035c5d9813f19f634243a58d0305f2090c11e85cd09621af23a5d591027e33ec25d8d0f01ce064c02f81b71a160aa40d88cfd011a40043878fff0e9646741ee807529dd1d2e2de874a86af56440d581a9035a33ec67e8d0b06ae340c31087f8ab2311acac78d1503724622ac7c46908d6343caa4c4b31a291d2e25d8d0e86af04fc67f806106ae18860748d0686af06b468582a9035e345434d846b035233f4046819301ae418c36f874b0e9e18842da8243234e0b741ab8d0490030b74a578d050546023c06b823d03e234040108243018e3cf4631880108d25522ac6c193055211a4ac5cd9d1f8a023cac4c0111a0a0f742da91a69073318c07380d703e248ec8d08d0f0b6a345c234883922e63432ac3d4af011e3412ab7c2dd047955262e78d0ea91355bc6824819855e03d43918cff032e3cbc0428d0d00420e5411f85b5103204a2783cf07025149361d483e69fc3068c03082e11fc240047f2870f002608ca7f0c00d001e3f82921c08f03de354c9268d01049641946314f639a2e11a423584651a1e345468884b31a263d841f18f630a8a155c2ed94410c265224841cb2309b62dd215bc465056d3fa6146826f049a263a796d00d0e260b741aa4f15832e0664181ccfb0606342a3b5c29704de0af2386c13d027e100609d8cfa84af0a5c12b43c9854e03d420083c91a1e11bc386876b0b6a1c46aa78f2c8e1b019c38687111fd23d54094900505c245dc6859065036645e46808d052a92341a3b5d24320ca34021e4c401054e16f4234876b233e552c1ee8d111a1a0e4c227804d07911dae3b4876b1eaa3f0c802840d802608ba200c3e9080210346878d0d072a11a4aa58f150ed2004c8415585882a03d48328d012b07091c6835581880e173c7f583e6aaff0fbc2ba8d12aafb066414d87acaaf7023c1509000a2e30e948b8557980d62ecc64a80771a0200e40f8803f006e0e946865577834655d668482f919f555ce25b8d12a183) (ReplayFast.packedGroup 6 0x340a0bdc3ff10d6430c1d585fa82570fbc1f88d0f1e663432087c3c91a0504362c585b2816f0fbc92f8fd6816b056409d84b1097a514202ec71b055e02d468285ef00ba343c91d8d01223a341a05ac465234e1d8c2da85cf016a343a02ec46507321d8ca8785ef055e1c6c11f81e904b5002602e8d0f0ff2345c683805d1a1e043468185bd016e345408785d1001233ec18080250056559c16f819721ce33fa087c10d1a060174687800919f60c0408782e31a2e16f47f08d0b055a341c68295671b721c543b6919f2a9634447958d0c821f345c171812b19fa02dc68a851f1a2214040868d0300ba343c0048cfb060216f47f084231a1617bc1568d04821b05ec0958cfd021e04348d2417b8bf2341c0fc800919f60abc68581a305563414047817a8bf304ac67e810f0066007c012802b00622ecc11e823f0b92496a2e8c025005601cc06f905c816f00c42e88d030bf20abcab785d11a0617e4157800919f606940958cfd060203e405b8fe5011e1caa05bc031016e16d411f45f99a16017468780f9001233ec2fc89150dd21db437185d11a060694030830105c63f94abd95888bf3174468182dd0012017429a812b19fa043c0188c8904811746683800919f6069418080f9003e07e42e88c630e4633fc2fc8fcb027a05047b28d128bf3023c2fc8d048c4316f4ab382de8bf304ac67e800919f603e419c8d0b05c224542e9d06f06a917460fc800919f6069402e8d0f0602092c2e6c2df073716f468b42dfa1ee52ac1ee412b8056009400481790066007c9ea92dc816f0174687800919f603e4012802b00e6037c06e847108da34543fa8d10816b0e641ee405d8736318c09585b500ba002467d830100662ecc2e68d0305c2342c05b80b5034a06740908d1519fa11dc086810f0672341468381ef049608bc7ea86c305be01f205bc5cd1a06341c18081f9016e04ac2da839b18c6092c6e28d05001233ec02e82e11a16345caae808d2ad117362e7812a873704ac1f1839b001200cc00f8ddf010a021c0658f59093a558c26840b78b9a02dc68545cd8256017416e800919f60b8468194af1ec502de05b8c6308be04ac012807301ea10ee8bc8f628737002467d801f027a0e6c04340b7801210ec05b918908f3563c68b443b8256173caa98d02816f02dc05f812b0b6a002467d830101f240147aa91a31e7908ce68591791a0904ae019812788de08ca02ec46f003e0ffc02e934118c50176683803307fe12741f3800919f603e40398127096634540d2812b1eaa10ec09e813f19fe03dc02e443b83f216d40048cfb06022ecca5d8d030ba2043468b8cfd08d63f32093cd0703f200cc1ff83e70b6a12747ac8009060213448c481271eaa52ec79e440584962124003822c824f002467d80f909664624093439b8e4610144008cfe82f70c0407c80311fca042e16e82408013345c68380091a063424084810b00620be48d282408013559c0fc839b0012036c0838cfd011a0c04019817b1a2a11ac21d8c6308f2343c2e685b5080e0f9a2e6c72319fe018c0fc900d0e5e371468282ad0ffe342a23cc1f90b7a354c7fa8d0088770e6c031810719fa023418090011ffe40347e1843b1a1e16f47058d5c88770e6c0838cfd011a0c0400480db021604240198bb303f60b7e1f485ca83f71b5482685b5007e07ea0bdd29100c607e41cd8009020e33f40468301201a1cbc7e182df1a1605ec63187230ffe33fa0bdc39b00c6041c67e808d060240042638d0f02f6559216fc2ad1a0a07bc6ae82de873700240838cfd060202d40d08195033e345467f8d0b0e460abc68b8c631a0e340c12584c71a1e497c0bdc3ef2ae50026015802500e6002406e86771a2e4a440838cfd032a002423c8d0f006605ec2da823387fe0f9a0bdc5d31a06018c0838cfd011a0c04015802500e6002406e80df20c61bd423c8d0f046634441cd810b021203e40198bb31b8a34140bd8501087617e4aa044799a2e0e6c015802500e6002406e80df0ba6340c0838cfd011a0c042de846901ee33fc0ca90f724a908ce68b846500560094039800901ba037c2e98d0300c6041c67e808d02120c0407c82331a1e3d9c23c8d148467345c2e98d030b7a0e6c015802500e6002406e80df0466342c2e98d03020e33f418080f908c2173468a8621032a19de07b8cfe8c43023440194ad05ba37322e6c063011a11e60d090630dea48ca1cec3ff0b950e6e2e9917680130024171c2e30c42318a171c72329de33fa004c2331a160b8c68482f700110b8e22f85d31a06018c0838cfd011a0c0480687a11a2e0b8c23984751a1e16f4aaf80aa85c7041c67e808d0602117c2e98d0300c6418c37a80f91a2248cc2388d1485bf131c6874233820e33f42e98d03004a00ac0398d170466037c06e846f08e211b46878d151a22140c8cf85cd0a8508ce68b810719fa067c2e98d0300c602341808bb5100e4a44806906320023f0c3ce8fff025a11e468785bd2a9646741ee8d0d07d2005c1ce839b044a08cc17182df290a342431b8c630fca0fbc03a86771a261a0c4c24479820e33f40198025005601cc2638d150a8614042818d11218611e426a48078cde041c1a6810b021200c45d9864d0b22201c1a252918212041c23584691a2a3d9c6874807a48e09aa2e9c6d7100d17462e885d30c9946965d9866f296d)) (q (ReplayFast.packedGroup 6 0x7e40aa8d1101220134631805f016e345c87a8729016a343c237824b03f601cc2da8f3302563434689803f09763f6c67d813d027e12c467f4007816e341c02e8d0305320134631824b03f2017c0048073044a200c00382dd05c23f6c1ab8cfa846f342c0d181a72ab1067e05a828c82ab02d46878155016a343c2da83e300ba01cc05a8d0f00da3fbc6838d17033e0ac468583a7013211bc05b8d03053207e40048bb31eb23f8467d84c3098e07fc35580370072067c68580b51a1e02dc68381f900ba340c14c8fe119f6131c68a869b034e130c1d3846f009a318c125805f1766172c11888591fb508c60048073027a04ec1798d08833f02d4687846f016e01b40268c631a0e0174681824b03f201cc8bc8d0507fe21ac2da83031b72490c6868fd5007e1b0c42483f11a2612ec2598cfb034a345205bc0b51a1e02dc68b84651a2205561ff886a816f01cc05a8d0f00da117c683805d1a060a640fc804d18c6092c05b847905be10ec68540b7816a343c26384171a2902d60cf805d1a060e6c6838299009a318c12581f9001201cc35783ef1a2602dc11882dd016a33ec09d84b702aa0c1c68a40b5816e08c405a8d0b009a318c683805d1a06092c14c839b03f21abc1f78d1300e606940cb8d1519fe3424abf81692519048616e800900e604f40908400846301346318d0703f20174681829904960e6c68b86af07da343411887150e9e3ff4688955f2795067e23084671a223454238804d18c6067c1f483ed2afe5584249419f9a0e01746818299009a318c12581f924be345a05bcd0700ba340c14c81f91a2e11a431040b5834633ec68381f905ba555a02ec05d0556341468b8d0703f2013463180b507d2049c680819f1a120ffc208840b1a1e344c6869061016d067e14a8d17055634141578d0b046e0fa406d81f9009a318c00480730542067c361872900fa1ffc160813d1a1233fc1bd90030fae46220cfc08f03f20134631805f00e61c6c3ad87730f5a55f430f81a7033e33fc34c8d1519fa15dc2b0825b1b8e140400b87fb1a210a8668b8469051b0ffc6874237809a318c0fc83e9011e017c00485eb0bde34449e58d0d007e01ec36186cb0e5e1ffc6848cff0fae33ec0d187ad08d2343c2419366824f00f4126807b0d961cbc3b540b580ba0aac6828d171a0e2ecc05a8d0f0b9e430c43583ab1a22180c2f7812721aa4ff486b8d08824f34140268c631a020a341268126816b01741558d05011e0abc6858d17052a341c0fc804d18c6017c23480b5046e34449e583a1089e3cac2f589070796556c02c900d1a021c8488e423780ba0aac6828d17016a11a41578d0b1a0e07e40268c6300be08dc15f8d00846f07c48b940b5809a318c68683ed016a01741558d051a0e08dc86a8fe91a0108de0268c631a1a0fb401f80b500ba345c23482ab1a0a023c1578d0b052a341c1508cff046e09346808d09215e02da180c57d1e8508de0fc804d18c655dc82640b580ba345c23482ab1a0a023c1578d0b052a341c0fc804d18c616d42e48237060234441818d0d007e0e541f680b521d10c0e7b093ca8603345c682808f009a318c20c85ef0732180c05a89cd07da34348b98d01051a049e137899a816b16d423481f9009a318c02f800900e62ecc1268d011a1245cc68683ed20c20f5c6898fff016a40040d18cfa80bb01ac68381f9009a318c02f80731fde344404881271a1e01742308399049a34046848d17234240b491282f9053a16d46858cfb03461ada093c06b00e611bc06e802f0b9e049a02ec06b00e6106402e8d1508e23dcc06e8d051a2e17bc2ff885080bb341c0268c63001201cc02e83ef1a26345c18083030336069467f8cfb02aa04ea180c29d0732118404881f9009a318c02f90011ffe0f7414e81f9009a318c02f90f50e521b0c00480730b6a46846808c95027a12c467f83010e1912c614e90072005017623080911a0e07e40268c631a2e0a7402e86b3209a16d401e91a11a0101760268c63001201cc18181a7034a342c67d805d02761b0c09e807c88af1c3467f4405a0b201ea1e4c06d01ba00bc1f34357827a04ea1aac6bd047d043e0428feb2a71042e14e9000809b341c0268d1706aa105407a86e7010a008cac0810e809b43040fc8d17082a0d5467d872319fe03d437383571a2a11ac0cb8d0f214600840268d9d1a1a552c1ca8d0307ba16d4085958a86ab105407a9550860f066c67f4303834a069c18142a19a0e0a8412a808f06023c5407382dd00d6017c0048307049a340479681f108be0d5422b80790792343402c840488af117c0358009007200fc68684059d5a4e3c68884611a1d0d56361874706a90f261f683f1082e343caa48d12860f341cab68d0b060e0254908430786023c5416e81f900120b2c1aa87490e261b1c7fb9579060e33ea180c13f2ae907a606491a11a021b2c39786c30e3607a468583c919f60be418043c98d861c6c0f48d0b0192468468086cb0e5e1b840d1845706033c2468280f7208633fa0f4c0c92342340417a82451e1207a412b8d04825300f406f812900f50b8e125829903f2002403986c70e1e01f4202813d23120b7409d42df99f6068c7e440b788d2344c14e81f907de02dc682808f05be340cab3925e85bf344c1f7902d21aa342c17c8cfb2312068ca9440b7853a07e405b91a72ace) (q (ReplayFast.packedGroup 6 0x1f7434787b70e76105a210c60d04261ecc7d58417a9f21692206c8111f25100630885f287b30c648d543d7843e40dc110439b89520efca0e435780324d1c3f988ba8617369c2cd8f7924590bce7ab82f313a90c1e02b8da707990c0e06490c685e73d5c1dc89c885c711b421942df87fe426215fc05f04960a647ed42bd8d6218ac2d142a1877e5032146c54b08de133a12dc60b0c0e2e0a12bc04f244d08f608081a9030508de02780a8846713e429f42318a6e23aa117c60f0c162902116c20f02520b6a112c42d0bfd07ee0fd8225194209247034225849a091c64f41fb9bf632741258df883f3012c04341ed837647d20f4c6052385067e5f188f906b2041c8d3831282ab04bc16592fc826b18ac78f4123826a048c32b8b4f23ea04d44ee81350cae2d3c0cf81550cb204d4544812306ee0dd446a88450ca6182c594848927cd067e09a8657169e53440aac5d7169904d682381228257070482f41238cae1954314862516c2048c5ae89e5041e0b5439b87b70b4e0ef42ee8b08825347842d341238caa195c2eb8b6082430c44a2b410b8806173c43540bf9b62351c05bc14318fd01f63cb85870f8101ee67b8cf90d3633a2039c60f1ed501767a593b6809b03ac790401784c61802009c68b2861004632486410615003e1909460801b04040c1400981d6042a003d3dd1b61001622980ac8007000c8608d068007001c00280f700050016683804d18c6092c0048d028007000c0268007001a344467f87f91a1e004467d8c630026340c00286c30dc23f54247886b0b6a1034092400d88ca345a002ccff0026340c0088cfb009a318c09f80071a0e003400187f91a1e037c03b800f000a343479985b50b7652ea009c00d000e0324ab8801119f60134631813f1a0e001c06f8c950d861c6c00b80131a09005e365872f0d861dcc683800d000e037c78485b51a2e04d415e87ff06f609b4685942b06221a642f5861a8013341c001804d18c60024aaa400d80060b740068d03002233ec003804d18c603dc67f87e11a0d003616e80bf002233ec00380df009a318c0048d0101ee33fc683813f1f8e3252004c007019248ec3fc8d0e8007000c0068d03001255b40268c631f721d2a004c00d1a06000c0088cfb009a318c004813d027e342467f82f52119002602e8008802707b412b4009800600346818009002233ec00380df009a318c02f8fdb000a00f47f38d0105ba005a006c01119f6001c0268c63001a04fc33b400d8006004467d80070012004c006405d800e004467d8013832e19da006cd07002233ec0268dc918c50026047808d2ad5000e683800d009a318c001824d049601f468081f11a05000e00380df009a318c02f801119f6342c0d1800320021c3c37180091a060b8405a801324510026006804d18c6002401e8d01002f07c400380c904790026006801119f6342c0d1804d18c6017c00380df000600240398fdb0e1a005c67f400f809a318c01f807a80070034685801119f6001c064808f0006003c682805d1a0207cc03e807b0d863f5405a92251a0502d6170822c80fb001c064804d18c6092c11e8d0280f7001c06f804d18c60024039807701ee115a02ec00d002233ec685804d18c6093402e8d0305c220ea02ed587001b0034685401781ee001a006cd07002e003416e801119f6068c003804d18c603dc67f813f0ba6048a00bc2dd000e037c0268c6300be03dc67f90e11a0d00460268c631a0e0174681824b0022343c25d84c30996344c00b86c3000e037c06280c3009a318c0048bb301ee33fc0a2807d192a01dc0958d0100720f947d040178022343c25d8d131a0e01746818299009a318c125800701be01ec07b801719fe04ac38381450b6a468a03dc0111a1e12ec0268c631a0e017468182e30e0a005e3cd80111a1e131c68a84bb1a26341c0268c63000e037c07b8cff028a066c2b281cd1a120dec1be8d0b05ee50ac34c84170a810046683805d1a060a640268c63049601ec36187631faa00441cd822f002e0f62008c07b0d86341c02e8d030532013463183ef1a260e6c25b80111a2901ee0268c631a0e0174681824b000e037c004807300f604ec09e94d300f901ee0268c631a0e0174681824b000e037c06280c300122ecc33980b51a2a130425b8d1307de04a403d807d1a0200fc1188f4922e2343205ac299009a318c125800708ce02d40cd8676816b001c06f85cc80bb0024039805d0dae04ea02ec00701922ecc099805d1a1e130c265923480bb04cc09e8d07000e037c064804d18c601743618c952ae10176099813d1a0e001c06f80c9009a318c3b18d091d8a4894680824d192a07a42da87f907b500462338763000e037c0268c6300be0f7400880f7060e1eb2003c0b51a1e11bc036804d18c6341c02e8d03049607e40398007046e45e468281fb0b6a3ccc686803f016e1ddc363870f00ee04847e040b7833e02d4687846f03f616d41f3839302aa344468b807300da001c11b91791a0a17bc05b80090ff61084280843d2132089468a81a1030633f2112c4c70aee350a0fdc1551a22345c05a8d0f08de01cc0368007046e45e468285ef00ba340c05b8d0705320134631824b23b636e2003c1551a22024405a8d0f08de02dc0368d0700ba340c14c804d18c6092c0fc807303f63714003823283f7341c02e8d030532) (ReplayFast.packedGroup 6 0x208e97792da85c30064250801b004e20bc43b8841104650b410e8209056a0b82411c019105e21dc41188b7003223a442042e180d601a46e8888d05c23902474c0d30d021a0c250801900da01a4014801b069235a417684d30a6a08ac2a68f1b1176505c102820f270e22aa46cc68b0d6122662c1822c910f0c84036806909f249cc8cc4833a1421dca19dc60b067520be83480d290472ed4069417380da01a427c947881a7034c411888711b201a44178173106120be176853500da01a46b49353108a15340b9806d00d6009400d8119106636b46c68899105e16f494948d989b213e4448d3231061221e09e8886907b01b403580690c864582411c823107a034c9a3806900ce009400d8119292205d2411c0d3268e12844118825037a006427288d9112221da46cc06b00d224541844823904606f406993470032128443b88e91122136446c48e981a64d1ca37889194d6081444848d985da14d42a68cfe907b01a4033816d24e22092069c06b00d2034c32188e9251517e641e8e6281a7128406980d10bce17e41bc8daf0bb623641a7934891b3006403588b111b2210275dc5910ba936be2f39384912301ac033945a8bf33cec06880c500d2019c44884fd252a17e2448c5e7104a221e06880c524de077486d482380d651ca33fccd31b5e3362250c8870942177444844a1904601b403584a10cfe22767318e43107b16f4734467f910e178c33f883c8943006c01384a1110d208e411889d1d7631d418f4f15849a332244cc06d00d64cca411c699110e179c44c8f15108a003c44384d909f2208c0e1912c9e2b122c4434ec586923c6275dc5e7110d130e1a384c29d6b11ec24480ce9d0339543418e5c9ca74dec16b862f0c6a4c0a705c65127924baa703c66b142a134a6fdc3771aad0da61b490d09bf301240424de18bde3aea6efc09525850e4634983909b9b351ca24476f96b614dc5b6447388e61dba3f9c09d00050a8e3f984aa852f0a5c76682a31d550a5e14b829d1d69146e28d8475240937161a4833c99334ff4a2744a18bc6088224fc64d0942127c01b4c8f820a3eb251cc52d093247bc33285451472134214fcfad2a6a16ca12cc051044107be0f7829f04b132366478c99032e3232130c59904c217f26dcc34904c60a3a6d8c1830689068e0c084a10221043e20395810b9e00d408780c9047d02d60d182e11bc202d26cec583041e169a6aec347067932266448f409a8f1384a294d45a88242f42734d438932134268dc08f052e400268bd37b05ad34564d384dd135d1dd607380e11a35107e20f87751d9d344e8a092aa9a23344459f860f14ad3446306860b1475343ea108a570c122e02686c65b0a6e3e4a2a5c54b0701342e7d588729a1347247c54d07a6d635ca682c4e926852856335839f29ca0f9a119c4f9026605c450a8031093a040c119915e8e1731c47f9870a9a0714d4a4540f381e64192439c7a70ea607247cd88730ad134061a690d08e6b1cec3f8873499ff006443b906d1175110e22191b699fb34fc639c14118e533ee1c0901f0e8933de0e08ca19a7e31da64fc0330046046a0b9c01b004a019c0b94a15826605c4a9e8a14992b048c80a4c89a8ba35a251cc57f02a606ac51c4c6389d63e4a5dac675063d2ece26a920509a51b9602c86e482e7046c0b94b619ede54d2594c0e1238d2b5e0c586fb0dee3dec7bf93c69473530c0ee857e930b06f4a3a4979829201d44f14915869a488a475d3a503152356343938090bf0ee426d8794861f19241874201841e080242cd35316ed214695b86052105200e1d485ca8daf078408b88030dae181442892a7129d1b5e08b86d71ae5214608b91ce900707844018851038235ca428c9750c0a25e2403c95d0c0a2582401d2d715ad20062f184e68ff31b5c56b81c112f11fd622181908fe7472416c47e18cde19942f445f983c605b2152c65b0bf108ce3378232833f0b3c0cf40b5854a02d23ebc46522f51f561a494c48f83023ca6641af835e42e23cec6870fa9107e230841e8f3715c4a934777835640aa3b9c0e129651dae0358f728eb719aca72475181e253aa3a5c68726e11d26345925c8e8f11d4729472b9f5e50fa100c60504011c8e302940c8e43182c7a6471b8696521a38ac60514711c4e30692408e1b14b489842b780c60ada382c34b05251bd61a393ce8dd303bc054445580aa3e821e5c16124250e8602983a108aa0f2a373c51f1e8d190e321907e8dbb069c34d86dc8dc70abc12146d78386071c4a9433b877e137489740a5867602949ea455b8ab61a8a36ac3d705251ade0e3906c8d67147426942398472080a357d2671f251aae2c1933c8cef138c6dd462189ea133a1bac3752471187e1a5838a8c3714bc21483c308b9180e045805f01c23512072c24701c917e62c386110b810a0604e8f1d0501174e02b83cc8ba343c47d6424f931e174450082c510be218c2e987370e621c643e1873d0bc2176c5138a29041e160c114865f1b36093c99e85c305d60b9c14d80e908d2068c1a68fe31f0250dc51745f384d2080a2e9c5d11f1a28022e8c3d9022d0c3e186830f055e0d522e6ce091bb204fc6614245855e09122ddc583079d152e3a882e68a7f0d64165915689870d7c1c544bd8aae4e4a258c71704a111e6107841688af155c24c914488773a0c1f58e80882f)))) (q (q (ReplayFast.packedGroup 6 0x2bce32783491099205e01486250d621ed423c881690a700a49c0484daa06152629986968737411c014839b29c221345888853241a37341a48af30a922142579cd131f1e4e040bc82c325e9003e0078dde94d7003c75a449f801e127a48ac00f193123de0078e0a88ab003c22a40a5801e02922c9c00f0b250da6007836891e3003c8b848e9801e44a2067c00f019d230600792ea9177003c9ed48b7801e3fb2458c00f1d5922ae00790aa9147003ca1348a1801e4f52448c00f27b122360079206910f003c8bc4883801e461a43fc00f21e5218600790e681bb003c06e4037801e00da429c84d29c200a457d80c526e92136a708029109a48346a3834910a618142a4932890a700a4484484d89ba2bcca0d860b26f2214c426439ba08e4c8c58c8b1110c221dc3068605145a0e6c1a4854890ef00a46a54861963200a457d80c50c161e52420c2631081214e01491e8909b29cca128b0c908b1efc99e4841804e1a8a41ed36d14f520c67bd8f8d105f0f6453a482583820e1240dd05b1399205e4e187db13991ea61df89568cf714bc7ef46278c1a5472312c60b0c0a2be219dc3bf0676189431391c11b2d190e1078583058a294497c45498a921a5c007875b0cd6434435181bb091211448bc85fe8a93003c8de86390c761a9435185fd293a06ec156904e8943438c2f4439ba6462c8a1c6c3d912b90c863f392da85c3003c87f40278bfe009c2fe42a38212402a115d27b12b9046614f800280531a1c01481190c5e188c2f09015164d046601486870d162c2424c868700521a24592868b1612046400794a702fe4514216852f090e3ad413385fe81ab529c21680d483cf098c9878016823300a43438b1b15fa18b431583cf0f721e241cd40d5867217fa057c0af23fe014408640d38a5e4492035c66b00d500a6a818028818b4f3458c40bf838e256a036c00f20e901ae2a486a280d33e64a4540678a5e10b42ff832b0d2d00a6345802915fe443c55880690eaa1ea4033806b069a0df48fb86a880d701a43aa868b00522bfc8878f95156101a6345862f0c461fa43a08679160e3e042ed834d06de27145818f8314e1019e345910f156234041bf40298cd64f042a8800f0d162294352837321f9009e2cb94a2804b155c952401b8a9215fa00cc68b1e49003e0078019109a003c00c806b10fe01ac036801b01a6003c93d8025023200a4279802700d2019c2ef85e511ee083c63c8d410286360a035c0bf001e00a48f785b50bce01aa05fc06d0036034c007927b004a046401484f305c101b600780d324f622ea035c01901a6003c18b92588053003c1158535118201ac014800f004e034c012801b0032512c455820f24f604646be406b83ce003a014c5e1001d009e007806d03ce009c00d800f0442176400c80290bca22c2014c00f004e006c11085e50036034c007806d018a128429880a9063649bc00180d5005214b42198019062e02fc102806b108221dc45082c504520a8c21f8d9282e733142de8cea80db05cc19080bf040a003c036806923de1994115853509ae125400c8877094e472499f4173801e47bc007817304550c868f8800e817f003c26c881701a6003c012801b004e02fc18d822102260e3400785d90032034c26c8fa724ee179492c40bf89b20c840348067004a006c08980bf071b003c00d80270442179441242ed872a465208ac6230c5a19ea007c00f08220452007c00f10a6003c176875d10350bb600d80250236034c90f9353108905ce29a883c822b512c007c00f268e1d74007882501a604540ec84f5292d0456007946f264503461238b9e801f003c20882ec801f122c069800f0ce605cc1b280250036045406280d103be14d4422806b00ce49cc26c93231062070c7c38d6718ee1e9c1248d8882e7034c0358069062a190c0b9400f89160e34443848b071a009400d8115018a03440ef800f0646136486d8890871b122c068802511e2060c33580d3018a01b40348f690c96134c27c81df06460e32250c01b004e0874069834b0036009c872869686af362c63e82491af50c86069806900ce07640ba42e180d649dc6ca41e781a60c6c18b801900da01a4422822b064214d446084d710ee209424c91cb1145034e06982e12046079a0fdc52d0d2d079e25081e7105e019c0fd8cbf06ae33620fdc1fb105e092c47441fb83ce20bc0358e4b06ae3a120f3c2e103ce07ea250c0270942006c45b822083f7128443082e101a601a4033802703f6245467e888c83f72184417806b00d2019c0fd8c91028a050444182471925245687585e5064d23a6430882f00d623a40a18e5d04923a12474c06b00d237441248dd690c3218417088bb8bce209245bc5e510c122d62a2920890c30b8419380d2905f21844178852911b01a40338ca0905f179ca2544a185c2209425080d1018a01a40338025003620ba430c0d30cea0b84193482f83ba044c67b8d4e85c320bc170435780d6019c126824719910b86170835718ea221a417c48b06af0064420882f041e22ac2eb82e105960b8400c8841105e083c455865104122184102806b00d20d5c1a683130c820c842d98db322490d5e06982e10632006442088b1105e083c455820910c231d445d83570c22541c45a482f81a60b8418c801900da01ac41786710bae22ac9ad8ebb116920be00c93471162) (ReplayFast.packedGroup 6 0x2b62815c97b038e25525bbc3ed1c4502fe05f894a92a325dc4a846018d0e2dda150c497054110ae215860088eb11d42ff5023954e19e2666c3a909a501f632e822900f919be1dc8b308bab33348fc45938cde164c2ea501fa89a133a803ced313f5400e1f892889ab7204c94483ed0006400c0c28d5aa00b21ac8a750039ada35be1f68d6e98f331e41238c7a9ffb50cc27189409ff3163c2d94f0fa95e241a38bcf0f0e2d331666383eb19893c5608688b12149391e1de8a80905b3c544168e47197d3c567428f151c953fde79b90669f9f0a6416042b7832e0ada754c45127c537860718fce999b37841258ccc9bc33aa46f08ebe9fdf3fbc66442c181d2092c03bc2c1207e01da7f7ce9907da3a727dcc0c901ae077a0e6c0e703993d0e26c83f107de34741268e6c9db303d40444ed393b2106c4f147179da633841f68ed884a71c5c1294d158fba1edc1de85a30c6246b2531c67309ea04cc5314aab8cae19545b94a95849a3dca400d2f310022a5499184e11a292a569798801153a2a54555848715092aae5558a95a5e620049a98a949a2b178c53c4aab8c162004979904727562aac80d480190024bcc7a184871f7234527a1cf43100219441a48f1925e61a247f789090c0e29bc7f9c4e126453fbe2f18f43a5e620042438fef1a2b1a2448448019a2a4bcc33a88012645345697986890cea3d0c884860508f234527a1d2f30d1219f43f387d30c0a3d0a7f7c6050c0e2a0200dc52d00353fb631884a89fd702ac24c94ce9fd30d247f48291812e024c1484fe9869219ac3ad8f1f278253b406e4fe78b0e184499e4fe5a19a15140554fe3892e294266fc3c3078a00da666ccdf19c617bc6664fe1808e0a4a7d7c6891f5d3f7e1d9901c9fb7182480d4fd78c0a181c4b34fd59f563f26107933e9e83092c7a043e587ca17a22aec55f0ab93f1e181887e9f7318243038a029f5f18243e94fa182f24aaa7cad35525622b4a0bec02b02f9359e2c48d668677137419d4a3989e628e209ac6230269079e1a481e6835f03dc0d74b1b80ce2c6a072c29901c93e1e344911e9f070c5c1c54f7380be3f6a35ac0630d693dae30290bc814b0cc405242a18c160a8215fc0e9057d01f6308807c9ed30ee47fc41e98d1207a209ac68d02693d9e075957c9ecb0a9c92f4f638496425a45dd3d711753d5e0d4887e822b0454895488386e60dc44414aaba08e2aaa7a6c37123e93d1e1628aec9e874d4c5484b6ba6a62daa7a0c29924f93cf698e8b6a9e7305fc79685270c9634ca796c17f0a5105f61a48033003e22ec448825d02fa0372792c0ab0a4d3c7e1b98d568aa7154c3544f1d89ca260a5bbc68909ba2dda5b9c4dd16e5068e16981a299fb139467e4f1b8066126ca174a9989ba2a6236ec46b0db9282e78d8a070c0a282a78dc6090c1a2a72555c6870d122aaa68bc6890d1d2be616283bf1a2d04b60968d66945703bc1474a2195f228843038a2a95f318243078af89d7719a48864eb5869e2742756c6511e31390608b80029c171cc439e8f709bbf0d246b4cd690515375e3028f8e9ba30ee45a04db186de36c26d9d1a70515188609986209b2f12746cb484d81fe04044264daf892211fc85d4d9ba34e17f2097c12f06da0c22519c4dd1465365e339947e92ef07040e389769b27500c7d44d69a7060a3a6b3c58d1911351e244847b01b9350e06580d903c50dde33683770aa61a9a6a0c607083643ea680cf79288533fe12a807299fb13744ba4ceb859633aa67bc263069a3712675d4fb27d533669a98a4882e305c40ba8ca180924d0264cc0c701961582090c2cb06b22f8c47c93250241324e0b782f702ed324623e848f01b931d61b5836d01b9189663a8625162d09661458259051d31f623f80dc98eb18943038af4976b06ec06e4b8385960d649938be28503183c1404b1d8d0e2012579c6870d122e0a1b1c36301b92ae61a4948c930b417c4c286a0956706f4a4d4a638a8a350a43bc5370d4121368cb831290834c9418940278cc21a9497381bb090e46f43528027055a0b823c8c66b1081142e3c8850a906319ac88947c78f621f1ca0a481781923ce2403c0cb01b207722aec55d01b91e56109898e894706dc26b406780ce0d7c7c0806706be47d42f443698eb60da21cdcdd509a5019e823839b156a2acc40380670052136426f8f3b0bb6252c18c8ab714c626cc321820f09464cfc8f08d9c80cf201c330864f07362ad40148795155e176c55b89b3041e4d6c55c86a500ce0dbc5588a63092e190a3cac0290c160efc3ca4807a08e0e6c559935315750e6e823839b109a205ca8184d91e76176c21e883115e61d6c26f866100522ed4107847926b621dc4038b05163a0c6424b858315b629e25dac029138a24844e584970632160c56d89a095e700a458689c70b0611e49068605045a289458784a30692098c56d93b914e520c65858b151392137c0e3895d063220c453a86fb0eaa0b141148191204e026c8db8a271b360d24a4c484d902e0e6c82395030eb61984579884d0c0a21dc58289cd041e4ab47c54877a78246f4352837309120372426c0290d621e1443b884c95e719845858b011f161e2c3c1873b10e63e34417895c909b3e2c57f4817a08e0e6c57988170cc2193ca8186a5109a4b9c195802695e700a45858af5038e2bcc513860f2711)) (q (ReplayFast.packedGroup 6 0x1f54927433ba0e61c141af825d29364dfc870887e81db03b41b2833a8987180439a8a02867703b433a825b86be54341a3836909860c8c0ea838e81db096c50780ed0676276c63689fc867719bc9ae8b4884b7283c07681151682096c5798908826b04d43ae8fd6826b1d744bf40ed81da04d433a90730e0a0cec374832304ba151a374d1b10c3e3d6c077888c8a8f0d645f1949b1eb63d5a19dc13501da36640ed833a846708cca4d433b8e8a1f9c7d586550d0e151c80d86050c160cec7e48a848a8f1954343811503a6406a0edc31506b2187a0e9d3531e7903b609a90730e0a03b433a825d03a60c8c1ac8be329361ba40d481db10fe007c86c846d030644942a3863d0a45074e8d881d308fe21fa076c70501da477c83981d929360ab412b8daf1b51283e6cc8134867727a419d89d6933f0d3455c4233839e324209ac115026a08cc51e916929a2267a337c60b29a108ce09a811525e243ea09ac1150cde04d49a9932316de3c742708233163519be09a8115141e28d498b8675059a4c8c3378f64941f43ec3a287e71f564e5a337d3170eba08cc2524135826a045487d899f13ea276c4d883bf0cde26468f09286826b2644555811522d2083c09a8a3d23d2283a555c991022a2a848898a5893ab32dc1f68e62932304543a287e71f5626449988601262d26463a287e70d0e474c3a287e71f564c5c307932e914719d49d48dcc8cdf267c5c889f48c033f24501456d877a19ba25ec99113a91296aa390432a850b36305860f19b104562eb932309b204541a4856d0cea129416691670a6612f46fd42cd894a045499182cd0ada19d455586790fe21d646fd81330c020d342f184d9069251146b383810b6606f45b08fe102dd12962b690b7022a0d246d9856d0ce60b3433a84a5064e486c3f4c2cb06da0dac45144a58ca204541a481fb094a4c8c26c82cd0ada04cc30085e31ace0d342d983b316c23f840b781bd19c21fa497187e715d11fa61c08cfb0eaa1fa433c8657168a181c5c44601869233aa08acdb10c02129433a81151bf7178c9ee4115946604526d8c4a51fca15b42f193231d7a42dc67046018bc6129482c8a3327be18042b6837504d619b43288dfb0266045426c84bd1ace16cca218e070c9636c2519ca3326454166300856d0cda154482c46018bc61802670cb65121118062528ce126462aac519860099c30b342b6813321da13d42d98b611e5e3ccc0b790b10c411806300901a894b0b3433a90f7094a078408685e3290a0c9c9ee84ff19c112962b690f306de129228dc51b0bf5129687b810d076615b42c58651059619cc3268495094a2aac88644a58cfa1f9c3c184a4a1ef44242b6836b06da162ca82949d21ed4426166856d0cea43cc2c583271b364f0a879c58b0ada0b2c6cd93ea9ea7029c6638cba861f191c18747f391f22f8c8d387f2859b178c1664233862a07641194c19862a14fa3f9d32506110b362eb87f284730b3411c47f38fe63d4c60c856c9c0f381ca0350c1a6a6271a60cc673068e430414988f904be067c1a3951706b20b2c3288db32436442418990f301423064a4d50c18ce62f8c47c834706b20b2c99d8311062a0c4c9928499279209ac7dc838e8fe743042b686510b6619243f950ed826613d46b348b58a5a22d23f9c34706b207ec1c5834721fe1fca860c49121da1c142d68f530ada1944897867323720b2c3268347218144be1a381fa9ea7194490c8f530a6615b42c58651225b0b2c90a4f538bae162c6cd856d068e19440fd87f385960d645f193251ea515b6979856d264613842f18029121229bc3038a788adb4bcc08685e307662d846cc91ff0ada138453787f3140144aea0f8f8ca25310648a74b299f7e4eda369c6d31651447e0da80dca2270824966510d8cf24b8c3f34ce19c4e3384a9151099082491a87fd1a727f143f627084e512c93af62708a209ccf113c8a74ce199c2399c1268ebc9407182c3068a029323182c3068990a1f71954343874520361f9c4ea91d30c1626424eac9970c1e275287bc49101b943a6049882d21d143ce474849ea1d334c441b4ffbaa4631927e0d319298d07be7e08ffb03dd135e4b9841b12d505660ac84d6a1cf2bac3048a1ca1cb3c4499284d0a1c311c435450db93b202744ce4cc7814e331c1238cd4a19332442f450c7967e2d6c20d8b80884f109c06e47c78f8e3532860d31320d23c427afcf5f030542ee5628aeb08362b4285ccf4921912ce659c9494a15f03241568d6908b60a3a422c20b26ad1f262c287c9108942ae5b681c715c107f612094af03fa17f2852c3bf166d06ce13181b2a14312649a740c5a09a031284bc2af21a1423620d8748a10753040014245848a1a9283fc01d20fd41662a684f5288d3d9682c8626947b28f47b2507f805e520c24183cca0eb07040c5506f8c161a3a7b2cb410c1e296271fc6870d162d9a6e8cdd11635387e1178b2a98cb32b470f8e3f1c1e38e47198c6507da3d920d9c34303660032834c0d704d606ca78acb2315f6106c58342038b16080c78a4379867a0de40d9c33d03660d0a833caeb069e2aa2830c1c115dd1ea63d4895c96ef328c5bb8e20995f38d471e83ed195d4176a7084e1256d416e34393f6a0b3138468846278c4e2bd43078a26a09f11a41ea504d87720ef459f50438c1a551281fc1c30382) (q (ReplayFast.packedGroup 6 0x1a06cd0a907b63b542de8e8880232f8c47c826706b20d1c00888b7071d00461a388f904d20b2c8718f1d29e6036410f8be306b22cc416e85fb0c761904008869706260c5499285011f12144c08b80ed228235fc6c38d8520961e7c2a140d98b1617eca7983af068e459c5f1851901b2032c244843281b30d1c8b38be30a3253cc1d782cb23b20d6417180d908a210ca171c58b084e0b8a8abd397125d45160e1853715ad45069a8913f93e6082452b513383ce4d42898c1bb110d3c2e3478f0b203544be8839174a23307846b551138cba0b9ca1e87d8a21b137c7035109856a08248f6501784524edc15a901690e7137c94e8872a20f1e0c7d589fd0fa510e621c861ea20308a480b93b69efb0d3457e41f7868e098c839825903ee445a72ed1071049396665a8e5907de39723cbc6070f2d3cae7be8aba892719e43a28657164111b61a482631b950b8e17180cb086610dc55c83ae88730c8c18f81d529350b8e21c846d1f6a0b8a236c4390bc64e0c23684931b722b3a21cc4391e56043287dc31d0cce0c9a87bc8a1068943ce7fa8f2f0b654386a4d834b1455437e0779382a1b32c7c59386111645432632685af231541e6075827503820aea072c1eb01ca091ca78506b932a072464cd0df2a3e082450b4ad589a6133c24c8c98881f103ca424977827a25dc0e18ad4a0d3083c3ca5059969a4e9c4b74f638b7a3d8a719cb5f151e08a44f14d4fa2ca2a7c00b8a0d08ae2ab4343842d21c62a942c1860d1a7e42041de92d29a9b0efc99a4d3f841626ba26ec4e509ba249a66fc4c109923d22262c4c5097e3d2202dccdf00b5334e69f85d71396334c6a7858b1b3641647044d3f9a7e17a469f89cf1392019c4e887450fce1ecc71989cd1a9a483c0229069136646c43ca5069840a34fc4e787450fe21d643ca9169070a0d2467d82930536011c93e8ca29c6734fc4e7806713a227243f793a9131d334e69f8cd31c66273a82cce29229e21ac2de8e229c67268432c906a9a9f273469f89cf0bae334c26c8d4f13a219b43528365069a488c4d94d4f939618447144d3f8cca46a408b8d6a99a7334c4e38e2709ba273a669cd3f090e353c2f08cd29a9f273c24385e9022a35ac8238055040a273c4e887450fce3eac99f89a10b2a046a69fc4870bae334e17983c71c4131ce6a78d3f18e631da663cf43198e0fac6694cad9c6638e41f68cac9ff720b47fd5043a8e2491a5eccbd91371409683c8292a02b41a40c193128fab19743ea4cc7998e39627f2c6e31f01337602f806519b927564ea8e609fc3536c4a04f839d16119c74845d58132025c42b85d512253df65168281856a0a0211cc25f04713d96297844f0e993d5e8418d5f07d6204a7a8d1a7047e03246b44f1da34e517c19e405b80b616ca75ec58f043216ca515ca2b1ad1398e297934c9c0f45b47cc8f8a967b19cc59e4dfba2222ce2167c2cf25bd377e1d98205021936c6a058b5e9b5f016401b4da98ca238fc9fa82cb0b1648526cbcb1b0a6e2c0202dc05b11d135060bc8ce186924eea3f9cf7d032119c61ac87f30ce22e0a636c60d25a1314e29a84ce97b30ef44d94b61841e084c4cd4b49877e248a5a2c213041e246a59ec2cf28a92cc61ac83471f052be63068af895fb0b2c8884af984264d5a2cbc5971911168e2c185a3238a1ee4316930883670d240d94af385960dbc88844278bfa099c21385fa95d3462c7d64aa7803a00bc1e6948295331a9435181bb1a8d280e1ac921a8c0318046294967806a4b52422c60d1089029605283408a8f44cc16d41e7900219d42ce81e712ce46f41a485470fde0dcc1b890c892cf259c0f388010fde2a9c5018a98954f2a9c98b88a38cf21f9c3c18fab13f916662c18a5086f3098c1bc41e78b32120c0f3867522d2373499141e7a08e079c241859883cf259c0f3896711464c8a54cca9926452aae1a585312231283e31d911683cf45a481240d589120da200bc42d002e079c32380d4940744cc966426184c209624b3c4870b31232e0e38cfa904700cc0c148218d0e1a2c4f2459983a604d410292cd100204d41028821140616643f78a828b3304d4102882286ef098c6b441d3826a0814a7e413583a604541bb813526a62cc209ac1d3022a0ddc09a9047168104d61bb81d3022a4bcc54087450fca3c4c3f38fab262e0b6c7a88a350692366459e81351fe618942ee8ceb16760d349b242cd85a216620e9c8cb059a17cc1bb811503a5232e2f982cd022a3fcc2458624859b17cc08a88cb1b320b32465c1151fe6366424586268aa34d4c97b44c38c92445a246c3bf09510dde4b38377141e44045ec43778986259c5078a3d022a17cc3028b4911960dd433683771fe61544535848d01b928f63a287e70f063eac4fe9316941f130c08a8a0f1b3217cc4c28a3c94d7019c57e4a0f822a4c5c6cc92f1097927f616d85a125c126161b792388987261440094d11b32130a4d1c5b50bd126164b392f31345259e30585f29213182c57c45818b0244fa43fc967077225723d4c3bd0f51213616286871f1d17ce48486230c5e40522ccc5990be516560198d968473165411c442b8b2e10aa3eac68713091cd63448d408dd31a2c8e846dd818e377a337c48714d50aa615486dc85a70b4c426412d8b1204b2052c0950149049e07481268c030fb4626454784c6) (ReplayFast.packedGroup 6 0x4046a440599d2603d466180f11a5a00ec07b80df00b2041c74780d91d220aec8fd809f00f212dc2e6409f85763a2c23480d91d2239fc14e80f51986017c0788d2d011603dc70480df0d86027c3d681951be10aee0838e8f01b212cc74840d99b1a03dc704819b01e234b404580f5198611ac06f8e7f053a041c74780591d12017c91b86c71ffe03648fd82bb0812030c60780550976376425784b9050e3d2407c8037074e3a3486e826d1f690aee07a80f70976173206cccc30ee6173425d80d91d15041e02c8e891cfe0a7407a8cc300be03c4696803b011603dc70480df07e2414436181071d2211ac0cd87ac820f03d40788d2d01ee382402c8e89198600ec1f89051013e06146f8409f8d8a1b4436180591d1239fc14e80f51986017c0788d2d0076022c07b8e0901be041c7b387ad1d0e065c6ec809f087e3754746409f813e09c419c8e7c820f037c07a80f11a5a03dc70480591d12041c06580c3181e11a42328e8b1d1a0e9c915848510d63d646c684bf0b8e50ec22a41078d961cbc36286d10d8e39fc14e8cc300be33447218c7104ea363421f818505763a346f881bf020248dc941846b1d21016673f829d01ea330c02f80f11a5a00ec04580f71c12037c60783f71d1611a402c8e8f07de414436186cb0ec63d9c3d6872f1d0e066c0ca81971d2237c46ec81071c8609d40df8cd10575041e08380f501ee030c1c990cb0ce60bfc66f88f08727041c06184c909820f541c984548813022c661805f0f5a1ca401d8e7f19a2390c83c8f7280b303dc70480590336065c74884b71bb101661fb8e8b08d239fc14e80f5198603c4696803b011603dc06f80c700b23dcc09e85cd13f2363409b905680b3102407a80c319a216c402c84c50066164c2f48d8d091213eca4744c58ba636321fbce7f053a03d466180f11a5a00ec04580f71c12037c06580c3181e0fdc1cf8f59098a12cc25d84af1d2237642e6846b03363dcc1438cd101f23d246d744c587ee032c1cf8f591e6639fc14e80f5198603c4696803b011603dc7048c0f1d1e051450184c71bb213142328e8d089e175c9808d8c898b065c1cf80df01863dcc1438cd101f213146d74a0381ea330c07b8e091d1e39fc14e805f01e234b404580df018e3a442b2846b033603040c2850121ca37c24fcc5cd211236324bbca5f2325254632892188eff25dc4a840d5892e423a00dc0d515ce006c0cf8b71038e1dfc9d288eb261a05e404d89f9154a4b043448db9170d27e6165924919c2454c1a693f5270103be3bf80ef00362a94a8392c10d122e1a3bfc0ef0036541c06a8ae7033e2dc40e3801b01de0d245c38607168627e43bf820504360b6c39c8fab0dfe1d4c98692ab070a0e0404d8179069a0a3c9248891234e0c7c64f92a91b1a178c079824b18fd1dfe06a8ae7033e2dc40e3801b01de0d242f18b1f09b6115c3c587af1f16129c2b48b5f092a14d429794e688af1c049b4930c81df006c0778b7d16e2280c5c58a5b1686115c3bf8b8694b7280c5c5868726ed280e5b8801b01aa2b9c3bf8b8715e62a947c687390dfe36e404d930c8eff03545738b71038e006c344860527024b04475834d154a154e0bc924888af006c06a8ae704c6005c5af85370d6e2a941658bdd22a61e64501419f81de006e52d80d515ce006c0cf856703221bec37f93a51ef61d5c16d82770709067e52d801b08ae2e1c304819f1029115e06a8ae7038e2dc452d801b241a2df422b860f1fd9115e7298ddf1029006e06a8ae70d0e1a2c346862d0c5e1a245c58b5f274a0b5c5c387390f12129c26c8457037a071c00d8b7088af45bc22b8b42889b1d1c2ff444586e6154a077c48b090e2d0c65980ef208e2e2a077c687163e2d0c1dc87fd089a1dfc04d84451b7210645c390cd1b61035648580ef01aa2dc442fc49108fe22aa06ac0d501de0d6c485835d1a8e2d0c6488b1f06be2e2c343885e81ab03bc1ad890b06ba03546a38b431967182c3038b7d2a0e2e1a077c0d501de187c19180d529360d2c0e7861f03b227e40b4815303aa03bc552890b15722e1ca098b7d0ca2178c65982df203d32ce6a3815f04ba0a3a0bec17d01ba060c12e8cb29a2f070c88647f39f1a070c3f940d594b6361468b8b7d0ca203bc5528a5b0b1603545a180af0c1e0274001829f020604149a7884d1715035675a8b711216178c06a8b1f171645945af91292269345e0778aa5058a296c30694291d6e0b645a1873b1a2e2e1c34786870d162e2c22b8b5e9a2f296c3068d169d6b3ad47f6c48716853ad675a8b7d2852296c30680ef154a0b1475bc43d1d6e3c762d582d89e0b1e247f64eb59d6a2d7c2438b4328462e2c52d860f01de2a9446c8497058a3dec3c2879d05b24fb43bd4ed58a62486275aca5b01de2a9475a912722aa05e49ce8b429d6b296c6c2cb870c121a240778d85154936d630786b09b0b1ac47bd93b713f1280e0bc8a4c833f08244fc40ef8ce6067c47c8be306b20d1c4fc91a714060c54077838f17c605e40de84b5896a0b6a077c2050412083c52d8b7d29361c148b380ef1b6935fe29a84631e092ed675a89a094431334267849d20ed22de2f080668f3f197c32d8aac8927178c2eb8493144240622fdcb2f07722c1a2a1c9d9041228ea1edc47117690446323864902210b8e3418de281db070c2b7400789fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c85881130fc219342cd85db059e51b418f842505a701246ac42cf8fc200dc851842505a60b3a212c801063e450466889d5139d102604b8d4687f714bc160842d01460f5434b80ab0c7e4c4c13280971a66351a1eac51f01550b0629782c10d2e0ccc3a642c1812e028c297863d0c763cb4877852303020ce4160845d090611ec24495350ed6109c31d86390c7e193c2f49333098e0c4c5e5880122810b0631e90ef0672060429785231e5a18fc349864f012e028c35c928f090e120c23d84891f3a351c3b58039052a0f540f181df06f60e2c9f9813d02d22e545e782c117f630c4899905c87ab1a4c1c7863b0c9e17a499984c7096605bca9740a38a5e0d241fd8f3922ce479405182b70515028e1fd852f06921a5c8b391e5002e3ce41ea8893040a028c15bc25d1a8d028e31d863f0692479429a828f1b8a028c1a68487090611ec6a38c751156220c40b82af081216d4999831f098e2f9c614800d17e230f461082b718851026400840910a23512204c80100361e7c9fa8409170a2e3459386051a291026395811d101231ac54b4355860a0d52201caef038e2de21fdc3d5069214bc28f84250d2e0d2431f8d33248e0d0c244888687ab005c7f543c19a9e2a3a034c4db00d2325a0e5c1cb0add0e761a3825d06b60d021c9c179069a49221b4c04f26950bfe114800c857703a488e803d0e3d08f62988892846f229c671417583f240920b1d49b0c3e0c8c0ea836882b7176c7f2414d89be271a097c3f11e66395a096c93b041224a2092c5310269041e2c589fb020b182434492c0820735f46d0824d18fd03662bb944c8107017c7de9050802b1ffc7b38728801b363400a800d1bb203fc06c8e8901063a3c0a68cc307e2041a00ac00d1bb2036474480831d1e00542b182bb0d921e3c0a68cc307e213bc0068dd9002a03fc7d68059890e04d2006c00d1d16303c02c803302060414089c46f0739016606c8e8901063a3c02c811307d20fc42424113823e04946f8812d022654f466141139c12020c0378175022504b60928df1057601648438f550d92041c81e8cc2820f0aec083412580c2049474881a5025a08f408b815b198614040068e8b00b211bc007811b052a00542b1804f1a5a022c07080c108d63a4a096c083023e00347458059025a05d408b4125823e0034745808300b2045c0928175025b01243f141258aee005204fc3491e6900360068487002900360418e8f0576016411b8d2d013e3a340068dd9029a0e4a006c09f1d1a118402c82371a5a0364744843f00860e540418e8f07d600542b182bb21520bfc20f87650ed2330c280875f1eaa1e3c81d83c1210e13bc6f881e7025e003204fc059046e34b41e88015013e37640928f830aee38240c294d71be1027e0418e8f01b23a241f580150576053466187730d861d8c9228e910aee06e404f8e08824b020c74780d91d120fac00a8563057642a43b48f550f1e421c2778df1026a04060808fac81b3036474580831d1e3cbc66183ef1e5e330c3a88d2d00ae0aec3b986c30dc2046c07f810107aa376206cd53501b21d4469640d981fe37640808df1073e0aec06c83e907f620cc66140d9820a040c607846f0b95020e00a84f5022d00560418059002a114c11b401581b2330c20a801481b334b40928e89002a0ffc745839507d20aec3b986c30ec6413c749408380b2020c0408cc31d1a00541f482bb07fe3a2c06c804f2092020e74681251d1200541f482bb00b2376420883ff082a3a3c7458cc3007e0bfc7678d2d0ed21db411b8f550d9a10f48439051083e37c40418e08824b102c00a40d985fe34b2041c501047900560969305025a13640418e89057613fc79f816302a238246618dd901ce00fc06c8079002a1b0c370812501f203f46088fad1c8616848d740d9825a3cfc70484ff02a237640cb81630106303c8fd846f096603647488e931cfe040c235829d1986039c7d6928f081234b200ac03f01ce0aec02c80790d861b143b186e10ebe049400a83c1087a4264a268e8b1f0642a2096ce8f236a020c744840319860fc409680672882110ca22844909ce11561628e0b1f1911268da8e8f28e64f72221c0831d123a3c2018cc307e204b48da905d27ba14fc0f389cf041e2ba4721412da36a3a3c60884af025a373402c85d11f76390c13d8d2c825b020c7448e8f0806330c1f891b527ba0aec1368455288a11242d9812d251e110c69644499d1e46d49ee8c0f040a0b6c398873d1f5a323c0818b3d025a4d3c2738449288111560418e891d1e100c66183f1007e46d49ee82bb236239fc0a580e91bb2359c03c84550d86427c6f844afa7ba3e3c96082c31f62139a242cdf91985020e041953481bf037c2f441078ee64a3c6964083890a3a2c15d80ff02023dbc6ec8df1210e3d542578e8f0972330c041810689731b2415d83ef0ee6116469644af820237c47b7917f095e3cfc083ce0908b2041a257cc0f0cca16b4a1d448580ae303c83d84851be254d407c810301fe3764257858925d112be0ce839f057621aca2e8e8d1d22421c28186f2890b015c951445582020a7a201c0591bf10fde13a86d287ab421c6f8439399860fbc17fc39908c2426c3b942bbaa6236320cac6eb0291044e089804f020f0614696409f813e363206fc5b119a1036620184b9095e200a04fc1851be2) (ReplayFast.packedGroup 6 0x55c0248119a64a356204fc651013d016e02d801d005a121c07786510bc215342eb85710232449410e81148233242c48c86111225037e2eb85e301e6165409990ed053e43cc0b7405b8ca215c490c85710aea03cc8dd85e10bae03bc02d8801033e0c7c2b885750922178c243865121b2153c17091250226037c1578f09048200840188035030643da06fc0ad001a16f475c8d3501be436c83282470bf1044e0938fb52185037e38b8d3501be436a02dc5e10bc615d423f85d70922044c06b86730b2a060c02d82af0556484202dc2cb00b5044e248847f023103ce243857b12a215dc2be849108fe044c2f180f30b62175c2f0820501de4d7c7da90c3046a089438b831f0c420c9a112c5e3044908d622286a906de3edc1b8831f1002175406e42258052041e2f18493020d044e2f08112824f430c79983ab0b65044e2bb908b01de121c09390cd0225049e9be93cb0b1a16ca089c651024e089479b81d10aee15f40c18f11264a0cc40198113099d08960778127090e04542eb82250af615dc7924225a7ea067c2bb857d08fe122c243822516ce2e342c394470f3e0354556422583b215dc2be81bd044a2bac8819447155108960ec8577033e4fd42be85870c2208945688ac52176181c2f894470f9629b4113c4970f39089630881bd044a511c8298a86844b18442c3865b0c0e1cd44028f87069a4e3412a9210824f049c328857b2431077675f8e69049a338a093c487022a40242bb847f0922175c18181dd001e06b40d586a906060c9c0938cd1061227fc4df892f272a26ba093c243234e4842077c48701dd04662a780dc820f041c4e740a395f628b404e80a30231041e0148f2b15f50416141902e820752c44b540ef8b1652748a780ef0866541c1d740ef8b1619440fd9127066617f2051c01f006643c49c3405b98ea51b2003c4870a5e001c051821f0ca248648b285af0bae1784896880121aa041418f801b05fe041a003c15b22ca14bc0ad86512432028c003805b0302175c40085e101de0c7c2438105020e08a40068241020600848514107900229b45548a0d152e0ad40e38faf2765040e18f82410b1e0a7c0814105900226bc4fd81051339016e297815b0ca2486400388010bc6175c0518f250bc20c7c077805b044a191c320858d27e251740068127135e041c4ce42259eca16ca093c2490bf1016e0ad852f0ca2486479285e12162001c297815b0ca2486418f805b0bc6175c30d90c3100203bc7b28ff9048208dc16990a280b714bc229874c800f001c165852f02b6194490c847b0912016ca4185b318ea19042f0946c80b70b2c297815b22ce4f2c1e183c509325204877833303024f4c01b4007859614bc0ad86512432175c05191a7044a099404a817f0302001c2918647053e16cc6a3907d1e5e08d402d4007812a17842eb91a7044e14bc2f186510a0210f429a851d1a8e0dd411a8487216219cc90a858d0b5a517422e928f0d720c14093800709a6136418693230651001e17c8133000d049e2ce81271ace532c17c93dd1c4d049e27f813d06560aec0938cab083e32a2093c3551c3a049c70a4355872e107c93280e91c350aee6538e191c2238d4718824d0bde0aea195ccaf0656329c70c8e111c6203a41269182865735bc63b43058ce6469c113830505f2134c26c832b1c0638046ff8c9d07da107a195c30d158e0ca600d840304462034152430d861a21645c6430d8d0e0c340e390391f46439a186d32316e90c168af8dfd1c9a1fe2132c52f0a4e48441b781bb06d619ba112d1a70ca20ebc05586e7075a48441b5835482b714bc1328225061a10a405586e7075a0b0490c832902b60cac1659211060a0daca5b8354865702ac1d6832b2162114c1ed432b85820cac32286630dc60d12195c5db27e1056e194852f04ca089418680ab08521b9c160921901460cac400914102b61092196d4b51316084c4d4432984ca089418680ab0aae028c1328225065214bc18680ab08521b9c16092190656449c64c832f0d0e14d4196442599320cbc3438535090e0cb64ca84090ad61e947cb8f1324fe282a195c265044a0c3405584290dce0cac196432f850a27d41048a5886530994112830d085202ac373832b06520cb6908832d06d6351a194c32f065614bc1328225061a02ac21486e705821a5c90c83ad065a120c6a390b105620ca43f0864d07b6176c2cd8f790042046c6aa43db863e37a46fe432f88a60c32195c265044a0c342ac80aa861b0994196852f061a122406b817f06560f6c293432d8a5e41fa186c265044a028c29784870912351c186832f068e078c7a683470e9a0cb4212823b056110962ed8801063e45046fe8e5f1c9a419c201432f84ca089429780a311261a5c965832f06b60c7c40083fba2822ff2186c52f0e9a0c3431f83310d2d0c3629780a304ca120c6a387e10e9a122423d83d50bd2193c449832d05620c3412080211f3a429c22e430d890e14bc3a68893065a028c13282250912078c1fd830d0d060c64804811718e604b46b287f926b63e52096cb4502590fee17c83fb0d0910264ca81c719310fee25b90ce87ab22ac6ae432f8d2e18fc19e432b82fe49d479642cf9a7e2a7a160c6930c7e0d0a132c2c1085a02ac2ac83fb068e0cac1978693058210b41ea80ab075a028c1888429012e1024132848308a6)) (q (ReplayFast.packedGroup 6 0x3c2483941138c3e1b8c006410198ea2bf2079c34906f103be1a486a5215e2a6206bc01106b2187c9f440ad841e0ad4210825281470eec305820f0b563f2204fc2cf1419020e4c0807d841e24ba02dc0071f3d008e2438651004607ec07790cd069211fc21a40338596545448a4023890e00cc0118b330229008e2438033022a008c02d80f301de11fc24884d90afe1a541e8807d00f22004165833f264a133a03ec02d003a477410e407998ea2002019c5e101de121c2f185d7033e00cc01d807900fa2c8c55483b916c6125c895407d8c0e020c2fd83b90836273c03e8a7a8107027c7198a8f054a20ac3df4079807600cc2f085d7033e178c0778079139e278c4fd83b9013d01e607785e30bc2175c01180330076121c02d808300f1027e20d877b231e1e5a041c67305960d1c5f18359170643fc420407987a201e45918aeb077218844c384e300ea020a03cc607033e1cd42fd8e528077121c2f08b2f092e175c0cf803301de2d1c308858713b2196c9e8803b150e08a416290548077178424380230bae178c57d819f006603bc5a3861113b20f44056805b0c42045c4b58075191500ce2f084870066411c5a540338bc203bc0199047171900ce0198255007617848238b670772106c03c408383824e4203cc5e116ce125c01183d100b603cc077912b155a188405588f9131241840ee403b8bc2175c0cf80ef27a2178c02d848701e62c1c5918b270b0e00ec26c857f09221a543518d690c8241c4051403b892e3e2c3c08a51107900ce2f085d7033e178c0779047171a2d9c59385870c0e0ee420d85f5262a1f3a011c03b0bc6175c2f080ad00b6121c07980ef0ca2124423f8127218616bc0198023093602a4041807923d6027c7d6816f264a04c41e48113073a0c7a04fcfad02ed01e62bf86950936369c03c93fd0c9a0c8c86a84cb24e200344008949033e08a449740799b4e528403c811881070a241a48fb480f30c8c17790328077016c24380ef0076117c21b8078807717842eb803b0106178c02d848701de2b3c080809f1d8e3c5480380d7234e029c2d8823481af3b347658eab0bde2d1c5b1850307720fcc0a28df2813f040402f80f3015a035c0778acf0076175c2f0805b090e027c71b8e3b1c7a024480381a1053a0934125900d1c0238343d08fb7234e38ac709869b0fad027e08080ef159e00ec04185d70bc2016c243809f1df6401c126824b1cf23a7c76d8fb721aa0c54775837d2175027e080805f01e602b406b80ef159e121c2f0803b0bae067c041813d0bc6016c2b181a1013e3bf414e81571d36092c42a819913f5055e02f91a71d661f0468d87070d8e0734066837d1cea3edc773409f833e158c78a9007049a092c04f8237168e2d8c1dc8156813f39ec7508edd1f6e435418a809f217508de048805f053a0666308949282af140c27a84cf264a37d42d88dea820303cc05680ef159e00ec2eb85e10bc6016c2438ca919ea33bc78a81571da617bc66791a702023d4a0abccf3168e2d8c28183b919360fcc0a2d32525c9035e06b8ca901d6335201dc05b01e605140ab80790076035e07480e71c3501e603c846308d63bf203ccefb08ca3c0a01dc487022a055c11b814500be020c09e85d700b603cc2b1803b01ae38ec74f8ecb1f6e3bac0cc837d1ece1c0c0e6403b890e04540ab8237028a158c079805b010604f42d8803b007e03bc03c81a11c7606640cb8edb1dd6379417b8800846f022c04893191a7501e609e82bf00f20a9c76641a181e6066c0d081a51bce4c946e7407980be04f43d682bf0d8601e411aceb91a3a05946d240d78ac603cc243805b010604f408a85b1028a055c01d85af015a175c3288237234e468486a829701ae4c6411a82f105f619346478f11102508de01f805f1d3638347418ea10122066c14e90f51ee61c0c0e69319056a4374697403b80be3bbc7798ec31c5e3bd4048846301d6066c14e90f50e06073498c837d1a6e3b8c768803b205a0afc74b415781de2b3a0a2c487022a02b40798ca902034c6463781851906040464d40838bc202b42f1805b090e03cc077859d0ac608dc5678157022a16c498c8145010633bc67884e10449020e3ba82431c6e3bec77e8ef91d8e3bbc69d819b08d60a741f8803f0116020a121c2250e2e347412192e507e23f746db424381221dd402f8ef11a7a3bfc71c8f01007e10fc0cd8d7f053a3dcc36782b51bc10516121814509da32b469e8185027e37dc9928de2828b0514048805f09ca3bc469e8eff1c723c04764803f072e10fc0cd8d7f0ec20022121c4e519e1055e0ab824319de33c42718f148487051478a8075200d051671b81451df1055e4b1896b02ae24bc1dc8cef1d8e093477785b11ce908de2bc81170bc2194490c83271b5908d669a8ed719ba388c76d8eaf1d723b44231819b230108964ac89610836255a0eec1171ae1055e26b8986820f25cc2718b0681bf0ee495740ad9fea016c87986410bae178c09390090c8e4caa04fce3d06fa3bb202dc65100b615c490c405b890e03bc04f85d70a9a2d942f0805b0aea02b40ab82050b62041c24585e10226037c8fe415780b6027c24380ef27fe175c2f0848b015a15d408a812702ae037e19380df063d055e6718edd1dbe39a477081dd07de206c2a140ad8922121c05680f320121c4485190f328ee) (q (ReplayFast.packedGroup 6 0xe02194c687044e247c9c0874b069a2474924817911d501a6113891f0bce01a401d43058bce00ea113c305125e089c498830f86be3e02113c687060a24bc17d8929044e246c306868f0e762cc45c8891c844f1a1c182892f05f624a47318925061e24b430285850d62089c598891c861f0bec0fb430585f624a41828a3d12610c3688387e6860b0bec494830386ca079a034c2fb1252540c49292e7092e14d403442fb804617844979353124d0b866848f8c85a7136c75183b924f10b460d48fc680b7016c9be42cfa3b20f5215dc5910b2d0536320814c854b183c28a429780224e6a013c06b004d0016078800481b303dc06c415982b213fa141c03d152908ae04b90e882e3126c666414d8c760c3a090c2f121fd02de1f48ffc81370044090404d84ea09dc9d8403b816e087404d89a100760c648da403b8076271c02689b31242078408b814d254d02de05b804d136600ec4e384d929164a743d340b7809a26cc01d89c7038e087405b84fb03c21a0c66940b7816e274401d89c70a6e271424c85350136268402689b3038e47ac49081e1022e05346b9409b809a26cc01d89c7038e02dc88189d0807702dc4e8804d1366087441f8843005200ec49093af13422ed47c6910308aa1cc47d581bf038a3c4c3a987d9266e0dfc23582a71e424834115403b809a04f410e91ef063a08740268a3923de26cc0e0802902e20b2c01d905f274a23ac1a6819102f2159c04d403b843a00ec1a4823d050500ee10e8675131e1e54307803b0081026e923898e809b087402684f3009a136405b89d1043a00a44e384fb1242345c4e293210136398c141c9c30c16099204dc98f0c12183c30689cd13864594020404d843a49ec02689c7043a3e9c4d08f8d0e621cdc3db80290046176c02089cb0b06294404d828320d21692141c21d0c9e0d2c0fd84971389026e01180410c1a1814305898f139a2aac4e1404d843a3e9c4d08921016e274402687f301361784382804118da263a026c04d016f22dc10e404d93a2087407680b7043a210c41f820502e22684136804d13660c6c014828310290136a0b943923da411422a9103034a11ac153804c8507087418e8283139a0a262f081f685070874302826482e30b6c7d587530e721bfc10e802906320c5c49089b3038241d40c88381102a05e413c834d2492263a05bc21d116e274405b821d040a199c2f082db0d0a1ce426c8789255e3e2c1798007138902de34c821d134202dc1a68bb51366187c076c5e1043d02de10282c505b21ce43d587310e7a197410e8171124207e408b82e9016e47bc07689c682e308740b8927b136505c610e9103253241140de89c7023e13f40b842658bc20102115c023008108764e7822b13a21d143f3821d138e00a40118235a20e0102115c21d138e008c033421d8ac643044e74211964e4d4c58941a184124bea079c041004629cc2f0935314f501060208a2701e62ad41088b3114ea502401487391ef61e24358821101e62ad41a380410c4e001c11e8b01161606847c5421196362c64809822a81e701045138b1b005208d421e8007043a2c040798b190caa1d1480d92930fce18247d587830f2642fc23282db25c2084491f40f38082289c4e482b501e6257441287531f5608aa079c0f3105d08d602080290c4e1ac47bd822b8082289c7bb82da843b001c6cb8487161503ce58d834f0082289c01480f30c4e4a844e440f3890e08d458d404181e62ad41328b1903ee2c5c327804114ea0d2458d8f8d0e6e1f341158b0b047a07ec57a8b0108361e5c10e422b81e62ad40208a7504ca2c647c687390f1207dc162802903423e3c7c5822b0c49099658d87450fce3eac0208f8d14e908de168825881e7010411b8b1900ce0dec40084c3141e44941a480f3215e444211bc261046e189458b8af50692193c58d804114ea099458581fb16021cd410e426596360d3c4294237808229d41a48b1b047a08d694c8b0a808308d40208ab4846b076c598895d0eba2c62020c2cb06922c6c11a8b150cb6010411b8261162e18442c38265069a0cf412a8f8684cb2c6c014880484c30d240cfc26304c101061658b19008233dc0cf4237846a2c5416583490c9e08dc585823d03f618946cc826322a64d8c129d18b030508de1a48893059608dc131911122a60d341298bdd1021094e58d8d0d1602090e28c85fe846f2c6c32d8b170c4a18440038b01038e08c426f838c846b1fbc2ed804180822c62115c007160101060cf834d249205e458d86550cf21f9c3c9822b0c4a01040038b0b149a2c02115d317163508762ed8b148343137c115404196364c5c0d08b1b0caa19e43f38fab00822c0400381dda57a04d20d0c349090e189a020c2cb0fd20cfc58d93170caa19e43f387930f063eac37c88a9115a05e487c9501031e0b6c16392e1088201041cb86ac833f067c55a81a116160d2458d86550cf21f9c01487d3090e12441bb86248343232c58d419f86b22f8c47c81db24c2097407b800f033311fc7ad4145a58e2a5a089c1450226175c2f0801b152e197c4f58229058a0d340abc2e7023320ac39f41138bc617842eb8145152e006c4f5822902260c8c08c8b11293605a40ae81671b2a31ec6c583f1049a363c2d88d78828b175c0a285e30cae3fcc6a88a72828b178c7f98b0c826308a40894119a1aa) (ReplayFast.packedGroup 6 0x475c222860d10d91186046808b08be45aa194c7130bc2223a0c4c18906521136279805086530624194844d1222442c8a187ce889b0d1c226886d08c606240468091011607ec23044638116023c32888ff22861c9c389444d8312022c047834b04c611340fd82c1176e06049478bd0889b0234048844c88c3238487c845f909e1e62224c6ff031d0ca601188fe83130244046818908920ca4226c8e121f21e64380913a86530ca493d808b10522cc43f9887c8893062447988d30653014426c9136831311240c48fa50a5e014426c808d0116063c37d8785095613dc93d8329104d0626598805109b20234045844d03864a7c0c4444d811a022c92988808893445448b8687011a022c22491d710da1824307860d1222233c8b288fe8893445448b8687088b023404591d7000e233c303860b1222541c47f435b86b63ee4930436389fe4f7461f436186c20d8a221cac5038e2cda220c37104ba0d020eac66b069242b41af93d7278215740ea9262868322ec4118340887f40dc149440faa061e421e7c85705fe22121e1c9bf038e27aa1c4c9bf13fe23544f54387a07e40aa11fc23f23423fe218dc58310890c165ea869683eb07d40f98f5f1ed9056e4ca81c302590426455833e81db26445c8405180a2178407691b5063601a41e18fa702120d24731815b1352277c8e5823d13cd056e1de83048213179c8da821f063601a47d3803b09c60ef44d482e102b6277a076d1b50636045c03480ed1b76138c18240eda36a0c6c1e18fa70cca193c1d985db02120e2418d806901da0e1a1c4d4690932434ca53919b1e6242d47bc813a870f277c4d28dc3058a264c576834909be08f44ee40eda8d2125c89589a91b861c8c076898b04c626b2084c5db236a0c6c332840f00d20f0c7d3811718e60e1c1c48109073e0fe41f384871eb5042608484d30c960cfa1e1d1b5063601a408b85e10bce00ec1e382f30ced0d0e1e78631091901462ed805080a70f34029829285470ef406a4109a8d21acc26740518bce0142076c34706860a8c1a0408789323c42028d1b51f4e014478490d70dc63572028c665236a0c6c7d3864f010e03b421f8051285e134c08483c280a3014424e844106963e72220cfa7236a0c6c449844120ee402c1c744418f36133a21fd1b50636045c76c835682771274a1a40ed9f4e46d418d8665022e3b6432783570276110421f84cf099a192c076443fa36a19947d3831b022e3c6c22185b1088a43c4a1790b50a3a10fa222c6650b5e16c48da831b1f4e3c6c327834923ba3af410d88c0888746d418d8fa7043e462c1a4828f293642d450d8339087d110633291b506363e9c3278441144110fe639843f017d11061c4857281db193c3328fa7236a0c6c1e1849d20ee402c1c7834b01d90f0e864942e8277045c1ab80c7078604ec24e810921910f0e063835709a6192c24c8f1108860f0c22080be888716c48c8444181ee356a043d1b50636045c0438357218617844b3443fa106400c6af40878112021c0659538886f070c6824435841e10ce30583bf1e3910a627184df1619109e24c847328c91096162865f0e7a1ef452882eb0b86125408f8fb2883f3fbc66283f107de3a5a20dc41b1e023bdc1f68cf88837106c77a83ef19d9106e1f583f119e90fce371838a87b7008c31243d59e7a4c743058b348787402407b8c7286af0d5c63c824d049635e21d6c9bd038e27a21d5c75b24990e761238cb8871b0b14a0b834f24d2091c88943799a3a19fa1bbc5cf21a90c9617b832482af0b140ab42d1900e0b421aac58315f10cc6a6a806886530ee405f42fb8b063f2410791e2844b25dc9f041f9817e07e4327859d0bb624f4034821f168a199482384f312864024343865b044a121c49a83c7077632e47a18e70844b24f42ce886b08de43341f38937090e0ea425282c3092e203a0fcc069017e083c2ce8225078e0ef408b85db1b56360434181f912ce36ec64083ef218636da112c64f1d89035610782db045a3c1439c40bf81aa258c05f804100464f7499140d584ca02fe05f8355126502fe05f894b0b3a08940fb8960817f0ca401480bf1e1a24ca05fc32905f6258c2ce8067044a258401487ef12be160c05f89570c164d5a05fc965044a25843f7895f0cb60d24131837b0052001c11e811712b2256c05f81e101aa14dc4a28d750596113217dc3290b3a019c4b2865506f608944b093a9259a24cc4a2834915fa0d343f480bf2245089611282fb0662019c4b2861106f10896112895b06ee0cc40338965071a252c0208605005207a43e9868f04aa202499b894505962f72112c37705f6193c1a48331008217ac0fd8f19044a48821c6c33106ee0d2c02082fb00d22cc44a287c906f3176c4af4377866224cc020835580524832198c5e105f50ca6107806885f7258c03482fb12ca019c011935312b50bee9a9895b004601043028585041e4aca113c60b08f1074e3d9820f0e6501a60e9806905f624a45a489230c16176c2d1892a83a724bc17d892900d2074c4914069844e01a449782fb125245a448d8117264654bc76284dc80d3193c03489270a62449419489310d0e0bec494891b025a3c32194c069208e249a034c06905f624a449886870652483448d4329844e158ca9189310d0e247c17d892906521814496910725321d4c48e832b9efa)))) (q (q (ReplayFast.packedGroup 6 0xad401d433186620e84014806714462bc408a860f040a3c2a1d0c5e3043e04d21c3ca8b16ae0bfc4ef436986924ee4165836f0cda17748d3946c86631e4405c42d1a6a62d42129c25317c50a96152833116cd0a961528b5d26a60b42091d35305b6048c7df434184523f5410784b0866317841528b5c85a3008c5aa42a5854a27942f382a316110a965b393530246228c2f9427184e209d47274281841e2e0213fc471223d05f65ad82e1153d04c60118b38817b4f5c0be40838306007c1a0407d8106261c03e89410c121a24347873b22ad01f609881030106261c34480bd12aa0d2c03e820505b61ce439d87890d1e18144c086510bc61a5c9ee852f1f1625ca046c3b30ef501f604189870d1202344c086050d1e1cec03e82da811b02f44aa834b026202348b341318106261c4b586071ca625ac1df83b91302178c4b141038046260403e80231302040c4b580830e42261a081c531020602f44aa83471d5a260413f9125022e04c213fc083130e02f44aa83471d5a26044a08fe105b61cdc3db8330826301f45e541038106261c01189810c0a08143448814810704c44a0808312d6040c4c080bd12aa443c008898912921a1c9368db48207020c13f8db90206390213fc083026202ba041c27f010609fc1028e67021909fe05e895500d204c44a0910f000e00444b98e3f12924cfc02e87390c1a1e244c082d11f1504c603480bd12aa1fbc008801b12920c8c09840bd8502261c15289810c0a09fc4b9868b0d621e1405e8d4d12d502f624380bc83130da434740bd86f60a044c382a51302181413f89730d161a3c3ac8189070e0e1414d80bd087a25ec1b4c701102a4c34107870a8653499c686428184fe25cc345837b092e0a044c0920d12820d2413187ef0036160c56d8949130a0c9e9b192cb1b32462c236428185020b462f1802327b90a0613f89731f161e2c39d82db040a3664168894084ff09fc4c4806b05010b46104892e84ff09fc152c02305030dec13ec32704f909fe003896b0d0e4ddc4c0427d822e07841c38d6a831b4444131834d17ba10320c4c955070e0e020c3c687050102f64b58981130e01f439040bb9f722182048c6090801001604880bd000a451c3f386790cae111c05d85dd00cd02f600291470fce19e432b84470cfa1d14270926a817700148a387e709c219f205cc985100102468a48091000902c617893fa8123175c96d8446811f1444055408d88b61c12045c3af00b500963288be306b20d1ca4d81db03523fda002c08d0116063c37e872503120094002885d04fe022c0478328800b0014012827f0122219488281c70df61bb4058881f106a34142f38862816300940028835004a001413f80b107b2216a058c025000a024443291050df63dec13f8fc90bc221a2048c005004a09fc05880bd017202ec01188690122207c9d7885b0bb620d42238fc9041e08a432f85830e6e1edc38c87c31b3a09442e183ed0db102460028025004621a4046808b0382061c37d8f7b23aa0b6a002c08b011e024400281c7108e44f437e872500461c4c4254005811a022c0c686fb1ef60244002883b04fe2e442f0884a8123082415a808d0116023c13e84490e4d001613f85e1000a084c104884a800b09fc24285db004a087c13f80910116023c22380051a42349c8d38d1f1a5616f469285e710d50016012821f054a06240468091011e1ae40028ded1ca20da416891a72a32392466b881c800b009400242a584fe0094048808b0632176c2f38bff1cca348c43583a10d7227549068040804b111413f82a50cc200940c4844b08c2234c44588731051112e13f83d9004a0234045818f08c21bec95f887c888b09fc152808d012244f437d86f71ef63dfc22282a5004a3e3485b887c888b142429a92e6854b0a94012844508c2234a222c023004a494423088d70692009413f823d089622fa152c189004a0234048808b054a239444f81c7092e142a152c02504fe0234048808f054a441437e86f70f9a3dfc89c845f11b64a6c2fb844511ad117e012808d01220a9488286f71efe44e437f8757038e4a64195887c854b00940c4808d0122022c445845f22710096012808d0116494a012c2a5004a062444f827f0c9e023423188f5220a071c37d91251ef61e14475852f25c227f446883b91206179445e44638692118c13f402584fe01ac239888106de0092239c27f0c9e06241a491250a5e11cc43a887b05a6179c43c4473a776144c9b6444b8122022c30583bf0fba1df422542a5854a11cc13f44858bc209fa121c263048511ce3278263224a445c32482438486454a231c52d112511162ec8446854b111415283490d0e09fc23188c9112614b447691050e021a3c30585e111f5118e343827f0c9e118c2398607229911ce7a788c288c709fc23186070c0a1784462446384fe02440478463221617dc22385df0bb223147b4804088c71f443809104888b0a943438189011a022c44b88890c0e475a152c34904fe14bc449427f8312226c22288f3220a1bdc7bf827f22d6238213fc1891136111447991050e02001c467846311fe09fc48886890c0e1a3a13fc8cf0dfa1df439280910116023ca83858b10da183c13f931b0549118e0c4889b088a23cc8828007119e1bfc30587fd0d0e540c48b444588c2238403589170d0e008c47f808d0116) (ReplayFast.packedGroup 6 0x1cdc39d8f7b0f6e1a3c15e868b0c560efc04c85a5041e2d8406989d6839f3e3416d820f1359068e7d593a30fa502e605c80a1208e073c0d1898526a62a447538b68839f26140f341a38346028405c41a38bba3fcc033408382de1f9c04187d28327190488b416d8b06161c5c0412787822aa2050c033075d023e321868d05f5014e50d805280b700ec01189af00b6278ca2c82e080b7008c4f582d3000e2762021c1c70d7500ce32880a10b5e541c01991250086023c41890a1066e46fa021c0230ca2449402d8532806702842d782190436194401980a11fea17840509507004a20042eb805b0b6208641a48f51063e003401180df028a4fd4136804304da437c70b8ca31c4200fc09340438bc6008c6c985e11002175c18f800d0046037c0a28d19194638840218e17024f3d0412583f10422352c4df411d82de408a02dc05b014216bc10c821b0ca200ca02dd50700b60b0c00380a10bae43542f08025063e003410285e30046200400d8e33023a0bfc2738448823b5164224405b800e0d2405085d721aa1784012831f001a16c410d85e300461944a83880101be09f409e805b023a049c45993252546122483281e302d9049e063819320ca003c7148ca31c42389470b8465007e0afa08ec3490fd63c7c00383490882351a02dc00700b602ac917866b0e8d037e08e83c2801f0d2440b8d43001e078c821836d067d028605086510692057c7e940a18692175c06f8db30bc6008c01281150bc209f40e785b30c924fac32886970a6604cc6b388e702ca3f4c3238291034623a40508c750aaa049c8b1421193b2181c4fd41cf81be008c1a486510b5a1a5c16592150a65047600d81450452071c5364113808e3f4a06fcfd30ea2175c2f081150bc600940118ebd04820c7c7e980471b26095c66883c31ad502f62c385be81530084054843e804b00942f0802301be0d2c32886970226187ca4d84390646073c299847b0179044e08982ad01be19441a586970046477c1ae8d470a65044e01180df069619442a4834b051e19440af40df8bc619441a586971f12124c328834b0d2e12e41a680231f12058c8ef85e12a0e0cd4012808f0672097c089950b0a6a1e6c3828205043616bc24f865301be130408e8210898351042738f911f25037e26d811d1eea037c5a544bf9d520ce4a8544b98bc60d2c3288f892936187c01184a3a80603dc06c90991e8a077a0b1d1df0bc20d7c0b144939f8241ca11dd33724fe11ac1a782c50eb21cec35f837f07024cfc7b880eb0336124a11cc2390b120b2ca8a86510476245224ec99f1f09126e2af84a31aad11fe1628904884f00541d7d14f075e541448390d11e3e52941568d468473086411c43a780521ac21b5c16f0fce1f4c98b868b054908ee10d92c9022905be25f84b902de08ec24584c0847712fc25c867d09b21d142ee90e321fa04cc11d836b090e109a1b5ca6321c6532c24384d48477126c1d394ca82df05bc2ee84b9097e008c33c86570c52188c3a28b7f1bae2e220b7c2cb097e12e433e84d90e8a130c260848721fa45a411d849108fe0dac06e8c7527d6153c0e8813323d6188424e81351f5a043c0b7436baa2a21c211dc2cb06d608ec9f544c38972008c33e84e10081130633c86570cfa1d142708b20897f411c25cc9850cfa19e432b87450cea51042ee8b7285570aac188949b092206a463e40838c4618bc7f840158cd60d1c85686f506be44549e0855f030644840414005800a0052141c005050512de00292ba8553001415442bf800a0afa004c005001112c60028f728183001406044af800a1ad2252c0051fa1124e0028d52850f0014143448d800a3722242c005246111ce0028fc488db00147e54463800a1b7a230c00520c5117e00287ac88bb0014800445b800a3c820b6d27102da01f221ac3bf041e182c21a86330c6a16a4996848c82c700940b144499a120b621a0d1b1111a120c515430f8772391a097c12f2979026604c9311061e0d043068525118d0d061a086990132112498892c50605112634c830309b23cec18c893709d2411c51f43418d3202644c993110b3a087c18785830606176c7f28a051faa0bfc32f834104521efc34185c307de392a1d5c6610c9e0eaa187c5db061e026434c83030b3a2b345218213043e278405682b500de39543418e81025e3962222c60d042641020f6c1ed242d026622286610132112435281bb25cd112e22581c303822b22225c94d038e25b204cc59d012602648de91e511ba1a547ef845c88931114223cd470c9e3e04156834902be0a3a222d047069214cc44944018d060142198c4e315d90c0e15283030802019c22285e70bba443c4c281fd0661111615283030802019c2f38b6316b64d744f1440d96a64ed456844018bc622dc58343a1813a4c32198c01b13c60c7c17f8a8e860719d41988303074222942eb8b030cae100410e92db0fca1cf40128a71058a08a4173834d02c5100633a8a23043a0824966836514e10e8619885e306070e84181935316990e86011848b00cd0e1e9a98c9486630cc41d08349070e3ab42f1935315fd0e1e1d080670cea0e1c1b4880087430e84033838710020dbc8fa8401262245a49ad8a44880329045ab8b592822195c7ed43878cea17744c281fd03ce0c7c1c343a18bc6008c5118ab115fe175c58186571b7a)) (q (ReplayFast.packedGroup 6 0x1040c6803b01e6193c55b8043069a0d3c53b93af017e07040148a29224a492457e853102f20f6c4754029805248340f1404381e62adc01d818d008629dc9d780bf005207041c0821b046a1d4a021c0f3156e0104457803b0ac6063433a865d1f1a4e5488187310e723eac0df8f130f121d4c51c8f930d3e0dfc581853b1f1600243c684ee808303cc0c681c3116e2c8201dc1c3008600ec10c80be8077086c03380f3164200ec5818043161a06342148e0703922cc455b403b83aa070c0c6804300820c6405f803b062e03cc59088af161a2adc21481c924164a743a987a71f36409c0e5856905960d3451482a9222208f2020c18d0bc2010c079818d0052010410881c3161a2adc883920d038e1d4c5148381069a12641a48afd251633ac1859118842301040c685db007606340798029241a089c5148e6315ed078e10d8040808706342ed80f314ee078c55b821b008207545908b0d008600ea0fac7d30d1e202411d4043858a0d3c107804283c7086c02080f314ee03cc0c6805109b200a4906937714522bdc1708e63160503ce108818d04ca0874079818d00a2078c1a686830c3d078e0fa80f3043a093c01d80290b3a11e431281e3101206347318b051a1a121c5874211831a1784121804081e700ec108824f03ea16d40c680f3058a097c39f87bf286e51ec355826484bf0844079818d1f563f241324211849e196c0fa821d042208f60c6803b0bc20104014847926ba18941a48007047a2c145878537220e1a72108c18d0bc2010401d824f03ea0874014861108f218941a48007047a2c141088b0e81e707d453c935d01e5093e0c6826503aa07d459282438052181412741f5843a366410e834904be098c9b192cb03ea0754121821b008200a401d918b1b9611e4003860b14d5097e01d81f503aa29f432f821b008208747e487310e7a1272121c21b008207d40ea821d048629ac3058029049f1f743db8d610075090e0c6805109b2398c18182e1166229f20fac18d043a0a240c685e10082093c121821d0692098c12f860b155e001c8c581f504b1097e0c685e10082093c10288c70f6a0e9a127cd990439090e01d824f04ae090a127c3490439090e01d818d0bc20104127818d0bc201042c1865b043a06342f08041040a00a49ab860b1126462c148824304be2bc2121c2cb04850a460c685e10082193c014823d1f12097c57f9107038e0a063a9832a84bf00a424b82db0e6218dc161915315fa0db40c142119a2e0842127c18d0c9e00a423c860b14de08f47c48a7314e2071c88385370f4e15aa10ec18d0bc20754020821d005200ec18d8a2f031a11e4107821f0c4e093c12b8a010502097c6c34281831a08441078e5c84bf00a42438a2504be1a6c1be856b220e1e9a12fc18d07b202fc6c487531f35095e1148454843b087401d818d0bc2063402880290082087c1078355049e1a0c6be421d8052284410d8041063600ea10dc5e1031908661ec818c84230f6405f41d5916e06320e1c5db031b070c020818d03aa079a0f1c029220d07560e1818d00520104186816e838706340e1816f0fce3eac0ea93970075070e0e181d5831a008c01993531449070e0c6859d01e61964594803a831b078c0c68be302f20d640ea8b070ce24c9418a80bf04222c440e18ad70a6a14dc6d18b268423078c0c688f904aa0044591803b17c60d6416588b9004642dc155804128ae083c86c87c6831b00a40c68023008208449068a2c842307540c6802300ce01040f18219164618141088e5284330d240118263064d06360f18abb0596075458380291622071c10c803300ce01045938537031a2c8c3028f96831b1fbc0c6865b003508665168abb1622071c9cc803a83c7078c0ea8b070076086453d82c5008200a424b864300361fbc6eb8b228433078c0208a2d04322c8c2c2821314f60b140338b270cba07545838029092e487210cc1e30082084c53d82c50c1a019c59381d5160e00ec9df82fb0e6e1cc400d87b71efe438c20c91f30b4a18c49018b110423121c06241e394f607545838023162200cc51682c503c60ebc593803b277e1cc47bf912925d9078e51680291646182402e821c83ab0754516802903c629ec162800715f6183c7c741e383aa28b401d820903c62aec0ea8a2d0052001c47c8cff15f5078e0ea8a2d130a00ec1048b27030e001c57d41d583aa2c8c0198041000e2bec06287db0f724dbc3dd41d5800e2beca8380410c161fbc00d80290fba1edc6b0821c839f034c2ce81cf00ce075402884d9077a4abc102833b16c107562ce8067077a02e45ba92b513f60a0495741cf81a6073c0ea8014839f02e42f38b7507d201f4a9f89fb0b3a1a64140843505b62d1c39c86ff0f124e9c7c581790cf60c0a0d1c00727a1034e2ce81cf0346034c2f38067077a03540f184db13d1078e1de860b0b3a4abc5768205058a282c7f48a84839f068c069868d0b3a02e45ba8aeb1552071c7c691070e621d4c1c0834d23ea20c400d8b6302da3f8a0d1c0d30d1a167405c866b03462dd45759421038e441c3a987a707020d34353853529160da442841a38b3a19ac2f38067077a03544f489bd10e60f6449640d38172068c3a980d316ea446c57540d3839e034c0f1820f27ca11e20f1c2d7075a18bc90688eb1a82266a069c64f01a5073e32781cf01a7) (q (ReplayFast.packedGroup 6 0xfc405d83c705be2f6c0788dc31b9a013c03340bb80a600a4020863909b218f402183ef016e134c23883f101762f6c5e9845921221b949c785b504762f2a05dc0530052010402183ef016e0fc431c84d90c9e18f4269865120ba00a427193dd1b86373402794ff04222fa46288c39053a05740338bf308a602ec62540b78c9e4f742638bdf029e30ea020c05300822e5c12480b680832e8c02984d9023e2ec414e804308e218e40208577017e15142438b9b176603ac0a08bab08ca0a1c7e680f903062e62020c053172a2e8c014811f00822e9c5d8829d174a2e3c328864f27ba138c82e84e102ba41345cd920d1b9a013c0338453175602ee08d846501f20a1a033c6510d261b52027c693009e4b3a020c05309b2194431c863d09a601045ca405380a62e940298bad0086193c2ba825909fd014e328805300ce02ec626839f0ba62f8205dc4b30085019e029804300ce12cc618406780a6010c34886510d26019c21e8aa7090e12cc26380cd10d6114c2da85cf1782305c12580e5180e087c1eb826d00aa1b4c639813d01750336021805300ce12cc2638beb18be0a74244843d01d219443278c57072e17a4232804308ee16d42e78779182e17bc41c8c252262311a033c02901d2010c02984770a6a18e406c84b317ea131c62f8beb053a04fc03380bf0a8a2ecc62b84651f9a0a1c5f780f90305019e328864f019a4132029c029008614d4328864f00ce0f1c0298077209a15d4066c90d0ad901de0148651078e014c021864f0aea13fc0858c3880cf121c24480430c9e19443488aa70c7618e403390d10aba0abca9d4067808611c431f8693000e34cc2b040438c7218f403b80430999014e30083f107de3122021c0e700ee010c066802900ce03fc348865100a6158c24384910afe0f1c0a883f10c7218f4268814b17b50546074805f0c7218f462f829d08d613440a98325188e069c34d90c508c1014e07380ff019a01dc0298067008611bc0a886510c9e0f920a8c0290c72193c31e83e709a216d42e7815107e24f740a78bda82a303a402f864f189a305c62f803f0552311c17b8323063e04f41bd8fce80a701dc06686510d260e7c2e98a1b00a62f2c11a8be081cf01dc066802901fe19443498c3107de08f461683c7073e1b945fd848700a608d203bc0cd0ca201dc033863d0c72193c1e3848702b20e7c2278f3321c641ec010869300a645fc34885230c7e405203bc067019a010c07f807701ce121c328864f0052524482640e7819a019c127864f09fe05945e38067019a193c27f8165027a18f431c8159097603fc02180e703362f145e98be5053a11ac1418473091a2f2c16e8377179d01de3278077021613fa03bc07708d6314203bc24f17e6158c03b8c5109762fa409f8563033630ac074805f0c9e0a7422f8703039a0deca334077849e2fcc0cd8c2b01d2017c624846718a20a7423187a300ee090c085c16517b501de5f9819b0a821a6c622903517b5010e066802900ce03fc32886390c9e18f40218bed00ee317425d815904ca315203bcc33019a00a407f865107e20fbc6278c55078e116423786e5271e10f45e18c0901a206aa021c6390c7a047c268811f186619443278043049617a460d85cf19b5010e1278bf7027e065c6198c61053a03a4014864f0086313c01f83ed096201dc62a846506f63164435810b0b6a306c84a8f06808730cc14e8651078e113c22c8c5900862f0a0a5c14f022d019e03380cd882253d2033c06701fe194401480cd0296121c1e38c3907da12ec61d414b8d221a4c327836302a20c12066c029019a03fc34886510c9e30fc2bf83f107de0d8c61c8c3b008205da066c0ff00ce033461486510eee30fc0a5802907e20fbc61c8c3b078e11bc372843d03aa4e3c5fe8cd10357138c1fb414b835603dc24581e502962f52066c1c3019a122c1c880f70d260e2c0db81de83870e44328864f005203341b184870afa0f1c12f8c3e819b1a443498219060901de074807680cf18e431e84d119b60ff407f8c410c9e2f9c61481a518860a7423580cd027a54ac03340cd80be30a4074845f0d861a4434980cd091a2ff418281c3001909961f68487078e313a12fc3f1187103fe31c863d01fe134426c80ff0ca2193c66d83d107fa00a412f848709ea0f1c5d38ba5018a0c8c0b7877107e9097e1fe864f09fe2e9412cc165172903fe5d7864f049202dc5d684bb01fe104427f40ff9752119c0328ba30ca2193c24584870afa0f1c5cd8ba703360e545d880091ffe268c1ee40b797461a4c3278b9501fe50148108b9305262e7413a949f016e0936245802884932e940a78b948433053c0a58390839b066c0e640d1843203445ce824b17f1034612680d084332e8c5fd8249181907c6328869303e20862127c64f0601090e32784ff0aea336a11ecba307e230aa11dcbcf01ca000a11ac02909c2538a10dc21b186908765d38ba9173a0bb45cf421b985630b45fd82ed1819038607480e1177107260e48ba7008a2e7210cc259043d0846328908483c7396c4d741d5987211645dd41c9807e00f460041c380aa1b6a033c06717cd0636328864f043e0fea079c4f9299502fe34894dd29d102063288cfd22d224e2033cba5027e2fc202bc08117a9010e23286028083015c83d403b973e2ea42de8bb08053063401d844d0386) (ReplayFast.packedGroup 6 0x34142f38028812b1bac37786f90fa61d5c9d3930d04f20e040bc92f5148102460298089010201542f0869901320c0c5a6896f13be13a421b86f10f5e340c9b640898102015402985e101121a6404c866106062d344b78a8b09d2342c7c64089854a0244343808100aa014c04a8a89128e179c0149419241a441c16986050ea6022204ac081009e112c152910300a90246040805500a617844b793951515020602a80530bc202045a681c707b22a2c04892990549024616285e113be176c5ab865f045250042a5408180a60f640298099054a1a1c040873b0d1e02047d587530e621cf4789805301320a9402a86050c1a182c04482c5069e197493f933722b63dc41c0837f295211ac0d282a701d600fc22d82570c39022602a8a89151a281453f81c707020d341a48263222210ac05240819f1a0b6c10789a480ab013c02985e11596179c01482a31369014e027805315924d4c568405380a62d4c05c82a526461a1c27080290bba2d3c2f18b4d220e0c82029c03926a6015404080a10b160a9494c8a8f0ce60b2c326849500a6071c46f84db05a6129c3c587830eb21c0439d87a713c60e041c2930d05b615a40e5820d204e0acc1a985390d9d020602a9353009e4f445b18033148e18240404055a6a6013c5ad805527a22d8c30286b1081a4e043c2829b1a9a062202ad35300aa2d6a040d4630819015602a8a47241a18bc05a40558072071c4718055151e4a6448482a5165e44940c980ee80ab261457e8e3f069a44ba027c089009e020402a910f054a024451f93a900ee2d32027c0391daa02542f58091009e020402a816f0fce3eac09a820505aa0b0c1a388f903e643c480a40958122020402a804f221e0a940118011148a4ea45ac40918122025404dc0391d890256027809117c6020402a81350e3606a4011825281230224027808100aa05bc88782a50d0e1f9c01291071699022602780110ac6013c339808100aa05bc3f386f9221e0a9434382cb06b22f8c1a38c19170605e4992831302424fec11c82d126e64162040cb31009d015602a804f17c605e41ac802529362d6c4f181bd041e12d202ac04f148e015400d801111f20d945b18255054a278c048820925f61f2a02ac09b009f02040278055151e2d6c162808916a60254014890909062cba05ac60d04260b6439d809527420c0a04ac4db077a2bb2044c04f151e3e3439b87390f6e1e241a18487165d015604081e700aa2a2a040c077009e008c5a98025148e2a3c04082a50bc6197401484db151e0b144f18f8d15da082439b87390e321f0c3c485d7094e006c719863104a20fb42e14081804a109a03bc5e300cf3fcc0144055858a0e1a029c5e30051013e02884f324f6179c014805109b2014c54482c515da0ef4027405380ce179c014805109b2014c02a85e70052269416283bd0661019e02885e7005213644a382c515da0ef402bc5e112dd01562f089de80a710dc94e86ea809f17845a64043840a168422b868e8083387c117860d146100fe3a787a108c6121403182e4807b03ac0cd845a80770efc84040398072105401d8039079600fc5e586930072011c01f8293007a1944327914100b208d201dc029007a00e401d8c3b07d63cbc61c403b807203d40208029007611bc61c8ff518522ff401c803d021e003412381eb027a1364328863b0c7218fc349864f0c7a3ec402b8be709a202d461b81bb110e17f41458c21100209bc1de8a56808300e49098bd4807b00e407a8415007202240428049007a1a4c3488304807b00e40b5803c807f53dc01c403d82c22f8201dc0390ca2537a01cc043007606ec01c804108e2123c44382c0807718fc01c8693067d00e60218039009e18e431e839b008213c401c8419008614d428f83e91b8e1a6418184d90a0900e602080770072072402980d1007e010c04a804f07d2123c241827f052a00ec838826d24fa086a01dc05301a2013c02083e901c200f42028c2d1806019c5de4039808200ec01f805307d219443499031043e0f5c136803900aa2f4c7a08bce80ef102c020403d80a6034402083e9185e30546028bbf053200f4033c27524f900fe01d804108160104027805307d200fc068821d176100fe328869320620f5c02a8b948077010c0da80950082013c02985dd07d2193c205848f04fe0ac401d80b906ea0d9c611952d063e00fc0c68c29001a09b47a0403b8082122c02184710822014c02783e90c7218f42b084d30a0200ec03b8067183e309c60584691ec5019e02084110816014c0338c4b185e316c62b8c15049652fa03bc04f17be40d461d40678082102c02983e907323b3c3b2876d0ece1b343fd8c3518a2307401f88488077014c0278ba917562e845d8803b0bde108a029c06700a6010402786390c7a126c2ee8245005a425c64840678082122c247804308e2013c34886390c7e1a4c31e806709a606e43b580cf055e0cf2033c4110081014e34980410bba469c0f8828b0822122c02786390c7a134c07982f9187e02040c6404f87fe01060218041098e019a020c04f00a600a402083f1090e01da033c053005201041f88651009e121c1e38be9008615dc5f98197047a314414e814301d211dc26c86390a8a2ecc6258465091a11cc1418c1305ba0ddc600404f8c72014c26c864f0c7a010c014804107de02dc269865120ba))))) (q (q (q (ReplayFast.packedGroup 6 0x27482381bd013a07640f392f31542299c4008067135205042ee8a9a82834b6c3f88cfb0eb20d348138ab9140d035e2ee8066813b079c2a8405d8bc2411c26c84e300a2176c26d82a300ba29245698975202e0f64548405d8bc22da2027c3b90051006600c8153000e057200cc153170a009c00c807d009e345c5b6404f804e013c5708153170a1a1c0b5805d02a21fdc9608b3f1efe2a7c0088be3170205e478b405d803201f452b804f15c20d1c0798b3f013a017454f8f8d0e721bfc0c881bd0e621cf41628153170a19741c7834d05d205040be405d868e035c0088be305960d6433993fb108100660278ae118322a7c0a98b850d0e017400c816d14ae343c0af416d809e2b8460c8a9f058a054c5c2868702a204c47c74019804e01745c0804f15c2306454f82c502a62e143438b6d0ede006424b8177037a381c82e85dd003605b40b841778cba526c1a68c6280bb013c570834702ee026429981f700b905de0278ae1068e02640278ae103ee14c40278ae118322a7c1628153170a1a1c6888f8e809f05dc0a9804f170a1a1c243818882ef013c52b815306f62e143438b6d215601320acc34f0fa9013e027817704c6054c0ac802706f62e145b6876f21561adc56b8a9f02f2544a0bbcb8102a60564013837b170a013c5b6876f2156125c7938e07167e120c82e404f82a605640138b850136013c59f415382ee054c0c180cf2a0614ca0bbc183167e054c5b6817715c2295c68893a50741054e0c1806b004e19ac34581890f222ce435292c102a5062668891411029060e335890127823c7c6a3404d809a159c9d8417786ca096a0b8d3612366088a0aec17116da05645708b850d0e057403e81771a2207dc59c4177a5824e9454f93ad274d05760ac8ae1170a1a1c0ae8c1902ed05760ac8ae102ba34420bbd2c1153d05c60b88007091603147294159970a05640bb834f153e0b2c1a6837b21562db43438183009a001c6fd8a56830723ac40a8179249245020bbc37b21561a1c1c087530df23eac3c1837b21562db49c08007167e1fd4970404d84f24c3437d86ff1ef61d5c16d804d070905c629680cf000e34420b5c4871a22098459c415d83ee2e143438b390d1e1cec0ed8f8d153d01768878b85068e03cc00380270ede00640088a9f0cba295c34389f300ba3e34162815d0e61006624b8b811a1e004c46c801902f22f8c54f865d20b617b43ce415f80ba27ca0aec6871efe0d1c687800701e6009c5b6849725da160431b404f869227cc47e843d02ba1d4c0af838106fe06fc0e282b3009e067c098404f8d0e20547c78e5323ce081c10682c9076e013a0afc50106920d341a78a9f05962bf4924833d1702431c098817904aa1d220aecfab2a12151c5c0415993e614b4067800714ae44fc0c38b3e82a70dbc54f41518a6203320a5ce6119720f2c6c041439e5e03d404280491b0104ae0958cb8827728e40134111822223a2095ce6d07de39c2091ccbb07d632fa085c379005a025c0498fd90456042c41b8c6907de0fc41388d36821f3214641410b883e20b47a98cc71e860fac1ce4039807204ea083c0392171040e01c8170820300e40fd40ff80723fda07cc0391a0103ce01c8f1881d300e40af40e780720bf2072c039214d038601c943a81a300e490c40cf80724492066c0391eb902fe01c86bc817700e40ff40b780720ea205ac0390749026601c8696812300e43264089902a4b04196408184ce0b3a02bd51504c611d408040538a5e009a027c53b0949010e075845a80830b141a786ba804f010c01390470549009e02180230112009c5ad8053275e176c4ef80b50081009e021802700a6022402789e3275e02644d288212581013e0138089041e013c02b801b0a4a358202bc2a30bba00a2027c099054a1a1c01384788083009c02980890086013c56893af14ca008c2ed8acb159a0bec4da40278086009c02b84870081015e01385e10112010c523860d0121009e04480430136009c597860b0121009e021809b0102014c9d785e1004e015c2ed80b50c1629fc12b8b2c816b2a2c12b8b56810302240278ad1157a182c04040578086277c305848713a5009e1528099004e121c595860716b1014e04480530086040c02b80530112010c0818099054a1a1c2f3920d03f102961de80288113022409a820502450226243804280a71d7402940818bc22b2a029c0530052179c01c8043011214c48928080812b070482f8393240102060408b5b00a60c0c343920d148d022602180890123008c5ad4089965e014c181804f15a207049ca8a8f0d0e41bc3058701025602240c5834d0aa6291a044d16f165d0206011804280a704f402983e9009e0204568810703824a743758978810313b49914053827a045c02983e9010201d427180548103178409e811700a6010c1f489df09c60ef49628dbb2622026c1e340559db2321a029c4f300870244152804f00a6022404080550bc2112c021896f00d2083c343881505b618143068fab12e20a0449b40438102013c2258053011201542f08043169a2774165820f05b61ce47d586ff0ea60e04813834d147e491c0bc90748087014c0448081009e112c02a8091054a02540528029016a13a4343920d13260d2496282050086115c3c584aa816b083ca078436814b179c02940958d0e17844ef82cb012a) (ReplayFast.packedGroup 6 0x15e01291df10bd009602b8067004a526c251861e804b015c033834b013214cc0128d69289a12fa012c02500ae019c06283c7069603c407b828f0e0a10fc19c90eb2105019e02b834b004a026422884a1069600940338705013214bc013868b040a003c9ac800880cf0d2c074405780ae002401281f680af120c02b848f08fa0d2c1a0861e80af122c23e848f00ae477c19188ab21c2123c23e91df1156097411940578bd60d2c8ef83612936187c18a8d6903be3ee40d480a9249500562ee801a80130024013801500ae001c0d04057806600540048027000e06ea00ac01503461a3c39d80571f1a058a02bc067024a00540d1805702d600240138077012a298c03e407780ce049400a81a300ae1a3c0b5834900ee081422b815e80cf01dc1048066801300240ae80e30312005403c8501034e057c24b805702d6068c37481b787264e020c4c01500f2057c02b816b02c60d3c32e887682bb05740db801500f2140400481a702be015c0b581c71a2e01f41a481dd02c6062400d8ceb069a0ca41c041dd80ae05ac00a906d00f10626004815f002a01e402b816b038e381c2ee92b482bb00cc071c12500ae05ac004815f002a068c00cc1c7009900260048019004606da00cc009024a008c007821300ed002624b801500ae05ac03c81a30012058c1a7865d00321b040fa87f7058a2c742dc8d6280330d2400c40098692002400cc0f3026100261a4826d0ac6015c0b5801503461fdc7bf8f130596125c03c815d00ee3e3c7298629008a00241a6835306a20cfc0bc90f923ae23ac28680e32a6500267c786290d1e1cec16395011ca6125c8d78f2920be479c58e80eb053a06fc0e0853b001212943c683b50311003e007801883b7003c0f14127801e049a06fc00f01bd0766007827c83af003ca2c405b801e016a098c00f026101f6007807c83ab003c1e141d1801e0e220e7c00f0885073600783ce813f003c04f4145801e05120e5c00f0805006e007801a8393003c8a041c3801e436a0dec00f1b5106ee0078b388373003c85240c5801e03120dbc00f1a1d06ce0078d108357003c6ee41a7801e4b620d1c00f27e9068600793c4833f003c442418d801e23ba0c4c00f09dd060e0078ad882fb003c5434177801e28ea0b8c00f158905be0078b3682db003c466416b801e2baa0b1c00f1551057e0078b7482bb003c4874155801e29b20a8c00f13fd05060078a4e826b003c50e4125801e297208ec00f14c10456007886e81b7003c54b40d7801e2bba069c00f169502f60078b788173003c556409d801e2832048c00f13b101fe007899c80f3003c5c64073801e26fa035c00f135d015e007806b004e125c00a8b8d00ae01cc041815125b22dd403f82c50cba0d2c9fa89131f1a44ac170873107664ad47bf80790c6e4bb432586450c92167c20c801907624b2447b4073801e01ca041c00f010501ce03f82c5002a01ca041c025167101fe007805715520d64559800f1552015c00a8b8d00d6009c5f18179183201f48a28b7502a204c447540799efe3c4c28387d880ef003c00a93f5102901ce9fa8f8e80d7003c02b834b002a4fd40128019013214bc5a38b392689015e007805716ea008c00780670032015c5ba834701e610d45a34067801e27ea02bc00f14ba015c47c8be306b209541888067062a0c2499289fb001e00549fa820900e6001c5a34067801e015c5f1817914ba01f49d389fb03421bea02bc00f15520b1400a93f500ae4f147c74057801e2aa400a8a5d27ea001c013920d05c200642f192b4802b003c02b8aeb002a003c02c805702c62baa02cc00f003227ec02c8b7500ce121c0984067801e015c57590b715520bec75d801a80b3003c00c8563039d015e4c2800f15523e3439c878900ae2dd403580270ef6003c0118019077e121c5a34057801e2aa47c687390dfe071c02b8a5d22de01340d18b4680af003c1bd856301a600cc00c401785960242007c07700f2019c00792f3002e1f9c7d58546802f035c02c92db1535003e0b787e71f5607740338079001e05bc3f387830692016400b80f3004e33f47c5400f810605bc3f38fab00ce01e404e800f00fe101c02b9338813b01e4033801705ae0b0c0d9400f8266003c814407980f2027410480b901ae4bbc08e409d80ee087c09a805919b23fcc2408028810719d406b85e88103036c0404067810602740338033146620040b787e70f06178c0038029004e13847c540839002019c05e8115040a020a05ec0b91002001c1b5409d8046019e05c809d00ce122c02c9317252d027604e80bd00b233643048b6a817b121c290409d81720274033848b00b24a5a04ec09d00b22dac7f9824c813b02743a287e71f56033c95e8124813b1d143f687c300f201649a9809d00ce2a447f385dd16d102761a48067013a0f5498b409d85961d143f687c30caa016400380272296404429a8975026646641e883e316d2184405e4079a6a601dc02c89e7090e01e40b787e71f56077203cc07700b24bcc4d4405983ce05bc3f387831f5627f42f9400f801e15dc04e800f14c6074433984f521ca04cca50862103ae01e410f805880f30d248ee9153248e01e41f08066801f0274339800f183205547d4400f813a003c0b787e71f564d4c0a0400f813a0b2c18a80b901ee003a0a9c34923b905064ca82da813b)) (q (ReplayFast.packedGroup 6 0x16a00bc673002d00a61e9802882030fb401440ef87de00a2038c071005103b61f8802880eb01d401440e989c600a2073c3eb0051038e26d802881b3140429940278a52009a064c52b004d03162168026818710bc01340ad82fe009a051c431004d028628c80268127145c01340918ab2009a045c181004d020e2968026810312640134079868e0422039c65f1f090176064808080b3045c5eb40578b3a1ea2026c1b71a25012604181a0808f05bc0b881cf009a1a1c00e80d2805f071c09a402b805e015c2ed8711082a402427d80290bc203d400e805d090e011c01585e1097a0bcc028801d009227d44d489b90cb60d3c8d580590d4101262f084bd0091016640c8c52809346d440c8681003a22d441091c4808f00742f0802f00ae176c79784151fea40248518021009213ec02e848700a20904023802900f236540458229012201cc02c408b861e52d47384079803a178401780570bb63cbc38884151fea40248518021009213ec02e848700a20904014808b012201e450392ff146901e60148f2f00f208a421d82b519322afc1dc8e4480f300a4187807881232a6c5298b7f15ba2cec343834f27dd022e2438f2f005e015c2ed84151fea428c01082410052178403783bd01160164105814a8117428c02484151fea3cbc03b8079865a050a03bc2291b1d0176388805c80e70ef469c405da146012420a80470052402479780f50cca46ac40c816709a6133c24c84710ac206d47ab40599412294c0518a3680af10547fa8112805f0f64804401daa06024c02c80570bc2007402e904700b2024c4c2910f21a20d3402b85e1003a01cc0178027041e022c03c80768117083c26c8a69058a112203cd04700b2024c4c2910f21a20d3402b85e1003a01cc2108753005e0ad41c184fb0efd00be00e80570bc243441a6910f130a024c02c805d005e01ce54d8a5308fe2b72017d04700b2024c02b85e1003a0174017806f21a20d344c2820f00e602b403bca4b1412071c9de40738126443c02b8661130a01642f0801d00ba43441b885e7005229a444a80a315322b0202ec0270d16266490689ee805f015c4c2801d0bce00a404985e1043e01647f2805d005726644d589ef077a03b200ec0570bce00a404985e1043e01644c28fe50cc2434488790470d4601cc016801d005600bc061923d010a01dc34283cd021501de00e802f00521a0c27d83cd00f101ce02b86610d4614d42f090d1069a024c887904700e6265464c840907021d5c3d5856a80e7015c33086a30bce00a404985e1043e01644c28fe521a20dc41b9910f00e628544358477079212cc26383ab230a0cdc19a813d00b24a0407b80f100ee02440458def1c0a0614694409180c609cc6468cbd1972319c2db8cc1196a119486e408b87e204bc7398dff1cde374c2328197091901de7228cb107e2392a039c98521a20dcc02b85e100b23f94049821f0bce0dc401486610d4601cc6a383c680e74a044ea8683083604ac091841f0b7a0fc473b4057930a43441b8910f01260164823801b2116015c03b80a10116178c0628f23047e00240e68029001a01cc06f8e4d1f6a3fd4a2e886116ed01de02c85e9012243441b8807680af434402c801b221e261404980d901c60fe4371805681c7434402c80d90bd102464c2809300b246f404840d980b2006c88789850bc603142d886e3142a01cc44e40cd877600a2062d10f130a178418f40a9822e07847ca8d72812f191c28d40938126064c8de80cf01de103a049c66b02a6024c3528373088e001a049c0cf208e14cc41880cf208e14cc2ad815306e64f0406e80cf069200cc02c80f10d465444149850f066a259c0834091803600240078115033e161c2224079843e06bc8048b7719a22754835806880bb017441640738066178c02c801b063e019c02dc05b00e5019e10482ff013901668fa835f0bae47d402c85db000d016603391bd0bb606ac007935b00b1019e2ee807900ce47d490b9047012242cc94040918bb6072403381b3043e47d490b80d9196e00a45ff86690122334403a85c90b9e01f407389d50746174c256409186de076a03cc5db23ea0dbc18f406780ce47d40f6847b0912176c2eb8887001e3d8400486890c0a161403c828f03924d5a03cc5d703da177434a8f4d154e351a033c66903da024c9e08d4680af087c0e4831f113900ee1098176800f0d24033828b000e015c1a682050076103c004803303761a2401280788077001c0338057069a02440198025040a025c007803b0c1605c40e7912e812f1a1c31780d703961aea01dcf610036003c2c18205004a025c01d8170812f3d8400d8583040a420434781b9222e19245ee409180ae00941028007069a002401981a3037601e6007872100f1001e24180070066003a003c029000e009c033809100123d8400d8583077a366410285a70f721e243bd409582a210d4069406780ce00a4131800901231a24019800f0c0a1ac47bd8785077a4b8203cc1cf20be05c2033c2630066003c156809700ae0d34012806700ef0dcc648406780121814344847903a1015e1a4802301360404007802700ce098c02b406780ce0d240678023051601dc8c5870c80ef0d2411b40678046003c04d86dd04c6122c062901d0011015e004868b00ae083c150809080af04c420b4025804a015ca4d857b0199) (q (ReplayFast.packedGroup 6 0xf7a006c00308020032013c5e100050036023800300a2009c08b8045082631fc1a38b3107e600341258da0808f0d1c001801d0bc2011c0138117043e35f419780590066224c001805109b24a743d3815b132a45b402984bd2641011e013834b2362187c0d680fe808b176c001403b814a035201bc9b1014a3d1a019d1ef000500ae0158002805f420c40981012511009e93d8002804b179c0014023a53a065200dc0e120ad005600a801b19ce03b4774401b81ce040467440159dca33940778ee2802746d400140119372279c4d4929913e9003e001805103c23fea004c60b019a4712003c2c9095d000e00e8003004a004c0408033001e005400486050346004c00b86b10f0a00440038ccb003601dc16592491a9a371405682b702dd006e00780090c0a4c840048605002e1a3c39d87010fee3c4c26c8023288a137c03e80270446006c1f194cb1f1a0552013c5350aca009a011c0090c0a1a3c38081c7004614d4013c0ab019205e40c54023838e3e5a008c0130022005e04180ce802302f400b8033001e005400486050346004200bc0d70066003c00a80090c0a068c02640138066003c00a80090c0a068c1a4801702f2009c079801301ae344c05e4013804e00cc00780150012181400b8179069203cc0d187f71efe00bc013800700460b2c6e282550066003c00a80090c0a005c0bc834901e607a430a858522b210740d187f71efe09b40098a4d0a7a1a6c0c68f2920be03ac22d8037102900be5268182804f001c01182cb1b8a095400b81790066003c00a80090c0a068c136802701a605c434786b103d21c043c286130c2a05b43bd818b031e205402281bf038a1b3a013c6052119008e00b81790066003c00a80090c0a068c1a4802301e601dc34780110a6e1cec8a886e880471614302868f0d62004439d91511bb601e200bc033001e00540048605000e0d2419f82c303463e3a00ac0071571004696080b88007000c24380030046003c00e80110366005c00a80b9013e0efc34384330c66420200ac2c5109a005408e401782fa034c01d90bc802b084c2194003802a005c01380490366034406c85d70005009e00b83470132005406c8027005e178c02d402f803a1a1c0d180950bba0282013c01d0022005c1a3802725821a1c08e8151288208240334015802e0d1c04c80530022009c7c684970d161cdc39887390e321e243bd8f8b005e178c0078599002900be0528dcd01c6075c076800f041209442eb8144804f0274017817d0132014c24b80270c1a003c2f184e7263e01aa013c01d01721a1c01386b0805f007405c8687013a36d4013cf7b00d5005e008801701b6055404e801d01721a1c00c4017802200747c687391f561bfc3a9805d005e011c06b80bd002e00641d092ab0102068c0698179018a009a023c01d1f1a3eac3a9805d1ef61a1c9608db50c1a1824023800f0012028c2f182e1002e511202ec11d026a4ae40a0402f9f1a3dec00e802f01ae1a1c9068db5001e05c42f18053288a0b82017cf8d0e721bfc7bd801d002e014c02383a1014e36d200bc01d0d16006490680bd001e175c88180df08a9004633982cb002e0d1c0088be311f20a5c1ac80b1062604dc09c94b90102017405d8084802f01fc1658673003a008c0de81d9026602bc01782db0e721e243d585e3002e02340048609026a05046e68ea2811b175c086808d0005005e03f80230bc600bc16d87390f121cdc38c85af002e125425484a71b9a5114076946b03ad00be03f85e300fe175c33982cb003a06f401181d9026602bc06183b3016a0374a3e8495010212a43c587010206373401740dd876601fc2eb8673059600740de802303b204cc05784d909561e2c38080dd002e02040178103841209ec0ea8190805f04740a0802f1c0d03760a6858b02ca00240d08609078a045409a81411f420442061c2050bae006c0998023003a16cc086814d1ace00240b481650c1204740a08611005e35da057c7fd1f1e20543c48635040a129c25485d709b20ecc08185e3191216ca03fc00f03920b6c39b8f7b0f6e495c007860d036601fc06a8483014901ae03582da814f1a1c05e40a3818a453a050c003001d0246162865d0a9501ae04e820900d5022e4cb898b0e2a266a042cc1911f200441ad826a80f31e740be4077817a213406d4067a64218b4983405d8106034202dc1c91029015e02b887e806f083c007401f814e03bc41640038102178400d858b0046005c01985e3006e007c802805b01a2014c14f80af00ba070c001405d8b16007c14f8f0f00ce0434102804b00ba013c0be822918f604046c8405d80ee0172033c3b30b62019c1048dcd15da0b1404e406780ba08a46bc405d89ce4aba02dc5e31e1e178400d805b0bd6007418f806705fe027409380a0806f178c2c58081002e3c3c2f09505003a00cc00d805d018e01e48a7886b018a028c042805b285602440458037059a081418f82ff013a02860be80b9030e0552048c8b3068a041418f8067113902161a380d10142424c9c34079aa0a01e202ed50500ba01e645080a3229d01760489505010a017403c80ad01b90246061914e810b162c04080171e1e00cc0428091205e17f2048c0812a0a043416682031162099c06e80ad01220322042c5e3010a162c040801700b63c3c01985e121e20c7c668405b8bc2) (ReplayFast.packedGroup 6 0x165a004c025001218443438027007a00b44f8403d804e00f4308800900ca087c042403d8c220024035893f004e31b44bf4009807a1844035804d0d0e09b40248009016201a4013897f0216089c4b480430d36040c16580cf248e014c0bc8ad68087016c0818e2d194a0e0407681d30ea500262da803d00921844026800900ea010c02a91a71b8900263438008809301ac0284043809a010c2de80e91991010e01e806b009a16d4074807b19e251746d38c86807b18441a680590092012c021803c80c332c42de8cba80870094013806b01920134030821f00860194042c075009a295407482091b06328465f40438162010c4bf4061804e01ac030897f00cb029444c4063814a08b2030c07500d60d240ba806b0b6a045c0878c73016e06641f34043844a24fa01ec04d0d0e009401389f1001200b61aa899a8013009c4f8806b00d200244eb80a501d2394c04d80fa8017083c54e40018c2e186432d8687058a00042c1800b009a0324016834f00ca018c114803d22b6047c04880430a6a1d4c3ef849509a100b6000802d011e002c2ce8611015e0984042402d8192013400580010b061844343802d0b7a10943988f8c805b1254064804d0b060b1432d85b50d0e025421285c30f621f1435f82e705d60d3408f802d00c20094a3e8d9d1b8202ba04ac58304520094052859d0102081406f8d99015d0206094933e80c30094052402d8b7602e455c808080174e2c000c6110002002c01380c504da0b1416e85b5009a009410f80df017a0b5411487370e320944037802d02f6090400f400b8cb6002c95f865b0c32185c00080630b7204648ad834f058a1a1c3aa880b07020dfc93f819b05721ac413b82d50e6218dc07e846d1f36125c060400b869e055a000c611000208a422a8027018a098404640018002009c05e4001858a186432d834f012a0184000800b016652a48228741042e1d54384872d06fd02561a782c50c2e186432d803d22b6010c3a98fab05ad010e1c0804306fd024683692690087065c021403d8d7e1d0440887551f260e0401e837e80cb160c162834f0cb60244173911303361cfc3a187411f561f0c3aa8fc90b860dfc0328042800704240014093820e000a045c1210005021e86b800280db0be4001406b81ae000a02cc2f5000501561788002809b0274001404b85ee000a024c2ef000500e607182e0806b01ac02d40338146000a00ac00301a6035c0248c9f0ba61a2c0a7828d019205848238045191251f41f38039002a323c267928f004215c41208fd3012e14840198159065e045401b40338006035c1968814805f00d48238033005e09b408b8027004a087c025803701d21a1c0e0804d00aa09dc13a930a80ab01ac6c1404d83820e1494e875280970094019802f00ea07040748a1f204d00d6019802f022e016c013804b009a09b40ad8034809b09b410f82091ac9012e136821f01ba2f246b28019132900d602d826d043e2f346b28f0d01fd00ce0178069056a08241368117004e087c6bd402f805e01a4012803b004e02d2017c033005e082416d87390dde009403a80e902924abc052802701fd00be001803300b6045c06e802f014100ce1368033004a03a401380df020a4aba019c209004a0b6c39c878901d23e2c024403180d60152017c4df013a35ca009c0a51ba1000e0138003002600cc0178117009a00ec07f401381a2004a017c11700b603cc6b5401581c2046a007d0650096088407a80cb006a01141f380f70062008400e80270922546c07880930692046c0648095005a005406c8c9305ea003a016c031005a008403682690bf90056013951b019600d402283e7002a03dc0188021023603c401780c7010e024c0188333019600d402283e7004e546c1a480f7003a124406480950042046c10f80f1017e003c06b805901c620b46328d310222022a02cc21f00b226540898115069e0282007c21f001e03a410f811c812700d406380310042026409188bb112252e406480930175048e0658035008a0f9c248801d01b2033404a82f715a90476034812d022b3d4c41680ef01ce32e2089c357134d006e18385ad0035004600e8036801b003400840a9801a02a2088c00d08110436006877e800746ac001410b83f2000a084c00d21f5041e1718002820b00345ec4103801a1fe207fc00d1f2903ee00686d681e70034a9140df801a326206ec00d2a49036e00681ae81b30034a1540d78632000a069c4fd0005034627b8002819b199c00140c98cca000a062c00d15bd030e0068ae4817b00344dc40b9801a2b0a05ac00d129d02c60068952815f00344de40ad801a2b72055c00d14d1029e0068a668147003418e40a1801a26da04fc00d137502763418002812b1a14001408d801a285a042c00d1319020e0068a1881030034509407f801a2b8a03ec5b1213901ce34387f70e7a0d3c03981f480f3067484380fb0de5017627d800280b700340f04037800601744f685e113ea016c03485e707b2038c01b407781c6013c2558f991d45017624389db004e01744fa406b89e6000a033c2e10091016e02d89db00bb182c1df8e5280b7003400189c1027a045c0e0805b13da078426f8d0680b7000c2f380a501d24abc04d828480b3000c2f08b6f014a03544f64051869205d2026c003001a47bc88c40498006003409d4047a3a6)))) (q (q (ReplayFast.packedGroup 5 0x9c03f90171541001e003802500c9001e0168069003a00dc01580250002196c2c180a501d212ac3c387810f6e1f0c78985a70b7e170410a802915da001c34f402d803a00dc000865b0d0e00ac2c1859d00d60094052920d203a262c4d691070f7e17040f78d9904c642745748d9e80570094052802b1056000432f85830f7e20242df83d122560324026849522ba1332015c0a50b06007401b820f0101008601280e8803f0d3c7c684550e623eac789873d0ea64cdc93f915b06fe0e04000846b053a069407584b7007e3dac30e401b8382008a007c0c922b649fc08f900e80174c84316862f2399001602280050002003c4f7800b003609845bd401b800202b41c680cf00e6181c59d809b00a614dc5b4400f800a0004007801b04c227dc302884c8037003c0008005003e181400d82610185006e00d8004803f1a1c7a58fc8801f0004002800f0036020c7e487370f6e009405291f280370d3c00082c51f92083c1c68731008247b4235873d03360a74075803f04021872007d39f1331002e4f780ad2212294a002c001000a00260228a9a800b00040228687135600145498487044e2a0a002c9ab01561a1c0e3804726ba28241308aa2800300940138611000200140058001000a00244d4801b0d0e0d546cc898a8013006c2da80050012003c0fe806f009a007a007c5b5004a18440008005001d002601285b50c2200040028009001f009c0bd800b935a2a748c680628013009c0058009040a00140008611001e26b2005c0270012001400086110016002410280050002003e6cc832c8013002401285b50c220004002800f21aa009c0108a9d00fa02940b94021804e006e130821e801f0134013800e8013001401280c9009a00ac01385b5197e018465d8241010e039c01080e51971001602685b500d600240168005004a009c01e821f02f6006c034812d0092010c0304049843e03b40778e6d1ea6469c2ff844f078d006e01280e9000b0094016800900d601342da8005004e04b410f801b02f639da00dc04d0b6a16f40218e4a800b0024002803d009a01d42da817b00910016004803d009a16d40bd804900e200b4013821f00d6032402680010c22185c30c865b000a014402c804b00aa16f40808e990036365202ac21f1cee3a7404980df22fa04fc7e18381090a1aba002c05f001200b4013821f009a000430b86190b6a1a6c0028e7701be0d4c22e870f22fa010c74e400580be01ac02685b50b7a010c75280db1d0a00147074051809a16d47748e6b0b7a3b0474a871d234e3ac2024ccf10b7a3324021c06d0576366a01ec06b201100b60048025009a16d457e91170096) (ReplayFast.packedGroup 4 0x545b7809b002e2d043bd8025009d00567c687390dfe4aac03c80250071002e001801d004e0044003898300420062001c027001a001c0018fab0f063e3497082d70c6a129c005806b004a008402b80e3013625d2005c027004a038c0278a9101362a02001c0010cb6009c006800710124cdc34f800300d6033c0058025002a2a4403b81c70462014c540401580ba01ac04d8a81078e00540278dba8017196c00088090d3e001c0019337001a01ac013802501c62a4404d8a81078e00540278dbe80070d340138011001a001c2da80030066002c010802501c60d2416580cf01162bf49238975062603e40d894c880170d34013800b00320d2416580cf01162bf4923831312fe03e40d888671fad006600d802500e9004600680070b6a004401380bd003226a4066806b00d200840e083490596022c94e86eb0ea6051c94283808033009c05e800109d64cda006c00700320044013801d0d0e265c017806b001a022424384bc8033001c013801d00322964046802504ae281c035893b0053008403a801a80330094017806b000e009c014865b0002006415a80a704524edca6c87370e7218c43e187892256129c07385c4803300bc0358027000e006488080a68033001c017806b005200043438209004e50e40c380191502121c5484029803a)) (q (ReplayFast.packedGroup 3 0x1ac0038001001a01340544011800e0004001801d002200240228b7f25322da2004c001001100460008007001a019c004400d81c601142438b68800f000c0228487009a0074003806b001700ec0008037003e26aa003c001014a045c02d810d01aa35cc07480688007000c00380250075001e0008045013d000e000804501590006013800d0022000c0038f8d0e6e1ce43e18789003a01fc00080250452197c005400d800600440038027014e01ac05a81170042009403a8023006203fa005c5c10b8a18c425380e70951000e008800d000e009c00e8003001604f40358aa1058a197c1148f8d0e621ce439e878905d6) (q (ReplayFast.packedGroup 2 0x1400e806b008a002a002c001000e0f1c0018117014a00ec03481c101d235b401a8dba80030014000800d00060004014804513dd0016003800300d600740048f8d001e1cc40098f13000a4cda007c00300020b147c6912b15da1cc424a84d91e261cf4022800f16fd001e2438006801b01144be40078022) (ReplayFast.packedGroup 0 0x9401380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33637 : (runProg 6 (evenMask 217) (s33637,get4 s33637 0) p33637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h84 h90 h93 h104 h106 h107 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1851 104),Z6370,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7404,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z188 u84 84),Z4343,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),Z5458,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 Z2067 104),(R Z6740 u10 10),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u116 Z3106 116),(R Z7580 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4688,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z5681,Z1381,Z1381⟩,⟨Z2295,(R Z6887 u10 10),Z2295,Z2295⟩,⟨Z3458,(R Z7829 u119 119),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z644 93),Z4892,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5858,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z7087 u10 10),Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5247,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z6454 u28 28),Z1894,Z1894⟩,⟨(R Z2850 u56 56),(R Z7445 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z285,Z4470,Z285,Z285⟩,⟨(R u7 Z1143 7),Z5498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6782 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R Z7617 u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z499,(R Z4756 u84 84),Z499,Z499⟩,⟨(R Z1443 u90 90),Z5701,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2339,Z6947,Z2339,Z2339⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R Z5090 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,(R (R (R Z7118 u10 10) u28 28) u88 88),Z2579,Z2579⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z5286,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R Z6558 u28 28),Z1934,Z1934⟩,⟨(R u121 Z2955 121),(R Z7490 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4526,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z5603,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2228 107),(R Z6805 u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3341,(R Z7701 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z553,Z4782,Z553,Z553⟩,⟨(R (R u93 Z1497 93) u125 125),Z5742,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2426 u43 43),(R Z7039 u10 10),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3575⟩,⟨⟨(R u14 Z770 14),(R Z5126 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R Z7152 u10 10),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5312,Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R Z6706 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z7523 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨(R u42 Z2256 42),(R Z6844 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3422,(R (R Z7765 u28 28) u119 119),Z3422,Z3422⟩⟩,⟨⟨Z586,Z4845,Z586,Z586⟩,⟨Z1584,Z5831,Z1584,Z1584⟩,⟨Z2451,(R Z7065 u10 10),Z2451,Z2451⟩,Z3635⟩,⟨⟨(R Z807 u78 78),(R Z5167 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u107 Z1796 107),(R Z6154 u10 10),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7250 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),Z5217,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 Z1855 104),Z6390,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2781 62),(R Z7413 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4427,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1119,Z5481,Z1119,Z1119⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6745 u10 10),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5686,Z1388,Z1388⟩,⟨(R Z2319 u46 46),(R (R Z6891 u10 10) u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3491⟩,⟨⟨(R (R u14 (R Z674 u10 10) 14) u46 46),Z4903,(R (R u14 (R Z674 u10 10) 14) u46 46),(R (R u14 (R Z674 u10 10) 14) u46 46)⟩,⟨Z1644,Z5865,Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z7095 u10 10),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z5253,Z926,Z926⟩,⟨Z1902,(R (R Z6494 u28 28) u88 88),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R (R Z7452 u28 28) u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4489,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z5504,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),Z6786,(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z7633 u28 28) u88 88),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4762 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1474 93),Z5725,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2346 u125 125),Z6955,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),(R Z5096 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u58 58),(R (R (R Z7127 u10 10) u88 88) u119 119),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4166 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z5292,Z973,Z973⟩,⟨(R (R Z1948 u40 40) u46 46),Z6602,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2962 121),Z7495,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4539,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5625,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2234 107),Z6814,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3355,(R Z7714 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4811,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5749,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2430,(R Z7045 u10 10),Z2430,Z2430⟩,Z3609⟩,⟨⟨Z777,(R Z5132 u84 84),Z777,Z777⟩,⟨(R Z1760 u106 106),(R Z6111 u10 10),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2643 116),(R Z7160 u10 10),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1067 93),Z5438,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),Z6719,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),(R (R Z7530 u28 28) u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5646,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z6852,Z2260,Z2260⟩,⟨Z3430,Z7778,Z3430,Z3430⟩⟩,⟨⟨Z591,Z4855,Z591,Z591⟩,⟨Z1589,Z5838,Z1589,Z1589⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7070 u10 10),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨Z811,(R Z5174 u84 84),Z811,Z811⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7310 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z881 26),Z5235,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6411 u28 28),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2836,Z7426,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),Z5488,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6750,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3205 126),(R Z7594 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,Z4715,Z436,Z436⟩,⟨Z1392,Z5691,Z1392,Z1392⟩,⟨Z2323,(R Z6895 u10 10),Z2323,Z2323⟩,Z3503⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R Z5062 u84 84),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5883 u10 10),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2544 121),(R Z7100 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5260,Z942,Z942⟩,⟨Z1914,(R Z6518 u88 88),Z1914,Z1914⟩,⟨(R u57 Z2945 57),Z7462,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4494,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5590,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u107 Z2219 107),Z6793,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3319,Z7656,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z526 107),(R Z4767 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u93 Z1479 93),Z5732,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2388 126),Z6978,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R Z5101 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z6026 u119 119),Z1706,Z1706⟩,⟨(R u116 Z2602 116),(R (R Z7133 u10 10) u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5297,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1952 104),(R Z6626 u119 119),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7506,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4551,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5630,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2238 107),(R (R Z6829 u28 28) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3373,(R Z7741 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z576,Z4833,Z576,Z576⟩,⟨Z1562,Z5819,Z1562,Z1562⟩,⟨Z2435,(R Z7050 u10 10),Z2435,Z2435⟩,Z3614⟩,⟨⟨Z791,(R Z5137 u84 84),Z791,Z791⟩,⟨Z1765,(R Z6122 u10 10),Z1765,Z1765⟩,⟨Z2655,(R Z7204 u88 88),Z2655,Z2655⟩,Z3809⟩⟩,⟨⟨⟨Z159,Z4252,Z159,Z159⟩,⟨Z1079,Z5446,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6725,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3059 121),Z7542,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4666,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1369,Z5655,Z1369,Z1369⟩,⟨(R u107 Z2273 107),Z6865,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3439,Z7799,Z3439,Z3439⟩⟩,⟨⟨Z595,Z4879,Z595,Z595⟩,⟨(R u93 Z1594 93),Z5845,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u104 Z2482 104),(R Z7076 u10 10),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R Z5179 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z6310 u28 28),Z1833,Z1833⟩,⟨Z2740,(R Z7322 u28 28),Z2740,Z2740⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3967,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5242,Z897,Z897⟩,⟨Z1871,Z6435,Z1871,Z1871⟩,⟨Z2843,(R Z7436 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4462,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5493,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6764,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3211,Z7608,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4732,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1430,Z5696,Z1430,Z1430⟩,⟨Z2330,(R Z6936 u28 28),Z2330,Z2330⟩,Z3512⟩,⟨⟨(R u7 Z713 7),(R Z5068 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5966,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R (R Z7106 u10 10) u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R Z4130 u84 84),Z35,Z35⟩,⟨Z958,Z5264,Z958,Z958⟩,⟨Z1922,(R Z6538 u28 28),Z1922,Z1922⟩,⟨(R u121 Z2949 121),Z7470,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4508,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1196,Z5594,Z1196,Z1196⟩,⟨(R u107 Z2223 107),Z6798,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3328,(R (R Z7690 u28 28) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z538 107),Z4777,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1487 93),Z5737,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,Z7012,Z2409,Z2409⟩,Z3569⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u42 Z1723 42),(R Z6058 u88 88),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2626,(R Z7146 u10 10),Z2626,Z2626⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4187 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5302,Z1046,Z1046⟩,⟨(R u104 Z1963 104),Z6662,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3022 57),(R Z7515 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5636,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2242,(R Z6835 u88 88),Z2242,Z2242⟩,⟨Z3385,(R Z7750 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z582,Z4841,Z582,Z582⟩,⟨(R u93 Z1580 93),Z5824,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2440 107),(R (R Z7058 u10 10) u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3619⟩,⟨⟨Z803,(R Z5146 u84 84),Z803,Z803⟩,⟨(R Z1789 u43 43),(R Z6134 u10 10),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2694 116),(R Z7217 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3825⟩⟩,⟨⟨⟨Z163,Z4323,Z163,Z163⟩,⟨Z1092,Z5450,Z1092,Z1092⟩,⟨(R u104 Z2057 104),(R Z6734 u10 10),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7549,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨Z1375,Z5659,Z1375,Z1375⟩,⟨(R u107 Z2277 107),(R Z6880 u119 119),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3452,Z7819,Z3452,Z3452⟩⟩,⟨⟨Z599,Z4885,Z599,Z599⟩,⟨Z1604,Z5852,Z1604,Z1604⟩,⟨(R u104 Z2491 104),(R Z7082 u10 10),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3668⟩,⟨⟨(R u65 Z849 65),(R Z5185 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1847 116),Z6350,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2764,Z7398,Z2764,Z2764⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5211,Z859,Z859⟩,⟨(R u116 Z1852 116),Z6374,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7405,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z189,Z4362,Z189,Z189⟩,⟨Z1107,Z5459,Z1107,Z1107⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6741 u10 10),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u116 Z3117 116),(R Z7581 u88 88),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4691,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5682,Z1384,Z1384⟩,⟨Z2310,(R Z6888 u10 10),Z2310,Z2310⟩,⟨Z3469,(R Z7831 u119 119),Z3469,Z3469⟩⟩,⟨⟨(R Z647 u78 78),Z4893,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5859,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7091 u10 10),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),Z5250,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z6462,Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z7446 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z289,Z4482,Z289,Z289⟩,⟨(R u7 Z1145 7),Z5499,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u42 Z2138 42),(R Z6783 u28 28),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7619,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z514,(R Z4757 u84 84),Z514,Z514⟩,⟨(R (R Z1444 u84 84) u90 90),Z5703,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),(R Z6949 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3525⟩,⟨⟨(R u7 Z722 7),(R Z5091 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5986 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z7120 u10 10) u88 88),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4143 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z5287,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1943,(R (R Z6566 u28 28) u119 119),Z1943,Z1943⟩,⟨(R u121 Z2956 121),(R Z7491 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4527,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5604,Z1235,Z1235⟩,⟨(R u107 Z2230 107),(R Z6808 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3351,(R Z7705 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z555,Z4783,Z555,Z555⟩,⟨(R (R u93 Z1498 93) u125 125),Z5745,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2427 u43 43),(R Z7040 u10 10),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3577⟩,⟨⟨(R u14 Z771 14),(R Z5127 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,Z6090,Z1744,Z1744⟩,⟨(R Z2637 u52 52),(R Z7154 u10 10),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4207,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),Z5431,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),(R Z6713 u10 10),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7524 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1359,Z5642,Z1359,Z1359⟩,⟨(R u42 Z2257 42),(R (R Z6847 u28 28) u119 119),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3425,Z7769,Z3425,Z3425⟩⟩,⟨⟨Z587,Z4847,Z587,Z587⟩,⟨Z1585,Z5833,Z1585,Z1585⟩,⟨Z2454,(R (R Z7067 u10 10) u119 119),Z2454,Z2454⟩,Z3642⟩,⟨⟨(R Z808 u78 78),(R Z5170 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u107 Z1799 107),(R Z6158 u10 10),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7274,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z877,Z5218,Z877,Z877⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6402,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u62 Z2789 62),Z7415,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4439,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5482,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6747 u10 10) u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5687,Z1389,Z1389⟩,⟨(R Z2320 u46 46),(R Z6892 u10 10),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3498⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R Z5058 u84 84),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5868,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2538 121),(R (R Z7096 u10 10) u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5254,Z935,Z935⟩,⟨Z1903,(R Z6502 u88 88),Z1903,Z1903⟩,⟨(R u57 Z2942 57),Z7454,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z296,Z4490,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5505,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),Z6787,(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7636 u88 88),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4763 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1475 93),Z5726,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2347 u125 125),(R Z6958 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u71 Z736 71),(R Z5097 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z6006,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z7129 u10 10) u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,Z5293,Z976,Z976⟩,⟨(R Z1949 u46 46),Z6606,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2963 121),Z7497,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4540,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5626,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2235 107),(R Z6818 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3357,(R Z7715 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z573,Z4826,Z573,Z573⟩,⟨(R u126 Z1541 126),Z5752,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2432 107),(R Z7046 u10 10),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3610⟩,⟨⟨Z778,(R Z5133 u84 84),Z778,Z778⟩,⟨Z1761,(R Z6114 u10 10),Z1761,Z1761⟩,⟨(R u116 Z2647 116),(R (R Z7162 u10 10) u119 119),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5439,Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z6720 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7535,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4655,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z5648,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,Z6856,Z2261,Z2261⟩,⟨Z3433,Z7779,Z3433,Z3433⟩⟩,⟨⟨Z592,Z4857,Z592,Z592⟩,⟨(R u93 Z1590 93),Z5839,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z7072 u10 10) u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R Z5176 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z6218,Z1820,Z1820⟩,⟨Z2719,Z7313,Z2719,Z2719⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),Z5236,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 Z1862 104),Z6418,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2839,Z7427,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4451,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5489,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u104 Z2078 104),Z6751,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3206 126),(R (R Z7596 u28 28) u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4716,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,Z5692,Z1393,Z1393⟩,⟨Z2325,(R Z6897 u10 10),Z2325,Z2325⟩,Z3505⟩,⟨⟨Z705,(R Z5065 u84 84),Z705,Z705⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z7101 u10 10),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5261,Z943,Z943⟩,⟨Z1919,(R Z6522 u88 88),Z1919,Z1919⟩,⟨(R u57 Z2946 57),Z7464,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4495,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1187,Z5591,Z1187,Z1187⟩,⟨(R u107 Z2220 107),Z6794,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3322,Z7667,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z529 107),Z4772,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u93 Z1481 93),Z5733,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6988 u88 88),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R Z5115 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R Z6030 u10 10),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R (R (R Z7136 u10 10) u28 28) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4182 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5298,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z1954 104),Z6638,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7508,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4623,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5632,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2239 107),(R Z6831 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,(R Z7744 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z578,Z4834,Z578,Z578⟩,⟨Z1563,Z5821,Z1563,Z1563⟩,⟨Z2437,(R (R Z7052 u10 10) u119 119),Z2437,Z2437⟩,Z3615⟩,⟨⟨Z794,(R Z5140 u84 84),Z794,Z794⟩,⟨Z1768,(R (R Z6126 u10 10) u88 88),Z1768,Z1768⟩,⟨Z2659,Z7207,Z2659,Z2659⟩,Z3818⟩⟩,⟨⟨⟨Z160,Z4318,Z160,Z160⟩,⟨Z1082,Z5447,Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6731 u10 10),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7545 u119 119),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4667,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,Z5656,Z1370,Z1370⟩,⟨(R u107 Z2274 107),Z6866,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3445,Z7800,Z3445,Z3445⟩⟩,⟨⟨Z596,Z4881,Z596,Z596⟩,⟨(R u93 Z1595 93),Z5846,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2484,(R Z7078 u10 10),Z2484,Z2484⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R Z5181 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6318,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2741,(R Z7346 u88 88),Z2741,Z2741⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3978 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5243,Z909,Z909⟩,⟨Z1879,Z6438,Z1879,Z1879⟩,⟨(R Z2847 u56 56),(R Z7437 u88 88),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z247,Z4463,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3231,Z7612,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4751 u84 84),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1439,Z5697,Z1439,Z1439⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R Z5069 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z5970,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2556,(R (R Z7107 u10 10) u88 88),Z2556,Z2556⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4131 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,Z5266,Z961,Z961⟩,⟨Z1923,(R Z6542 u28 28),Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z7471,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4510,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,Z5596,Z1203,Z1203⟩,⟨(R u107 Z2224 107),Z6799,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3333,(R (R Z7691 u28 28) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z540,Z4778,Z540,Z540⟩,⟨(R u93 Z1490 93),Z5738,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2415,Z7016,Z2415,Z2415⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z6062 u28 28),Z1724,Z1724⟩,⟨Z2630,(R Z7148 u10 10),Z2630,Z2630⟩,Z3783⟩⟩,⟨⟨⟨Z87,Z4195,Z87,Z87⟩,⟨(R Z1049 u29 29),Z5305,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 Z1965 104),(R Z6670 u119 119),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3029 57),(R Z7516 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4635,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5637,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2253 42),(R Z6840 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3386,(R Z7751 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z583,Z4842,Z583,Z583⟩,⟨(R u93 Z1581 93),Z5826,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2441,(R Z7060 u10 10),Z2441,Z2441⟩,Z3620⟩,⟨⟨Z804,(R Z5147 u84 84),Z804,Z804⟩,⟨(R Z1790 u43 43),(R Z6138 u10 10),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7223,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨Z164,Z4327,Z164,Z164⟩,⟨Z1095,Z5452,Z1095,Z1095⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6735 u10 10),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7551 u119 119),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5661,Z1376,Z1376⟩,⟨(R u107 Z2278 107),(R Z6884 u10 10),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3454,Z7820,Z3454,Z3454⟩⟩,⟨⟨(R Z625 u29 29),Z4887,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨(R u104 Z2495 104),(R (R Z7084 u10 10) u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3674⟩,⟨⟨(R u65 Z851 65),(R Z5188 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z6358 u88 88),Z1848,Z1848⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7400 u88 88),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5214,Z864,Z864⟩,⟨Z1853,Z6378,Z1853,Z1853⟩,⟨(R u62 Z2777 62),Z7407,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,Z5460,Z1108,Z1108⟩,⟨(R u104 Z2069 104),(R Z6742 u10 10),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z3120 u128 128),(R Z7584 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4695,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z5683,Z1385,Z1385⟩,⟨(R Z2316 u46 46),(R Z6889 u10 10),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3471,Z7837,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z654 14),Z4896,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5862,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z7092 u10 10),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5251,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,Z6478,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z7447 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,Z4484,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5501,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6784,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7627,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4760 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1445 u84 84),Z5704,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2344 u125 125),Z6952,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R u7 Z723 7),(R Z5094 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5990 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z7121 u10 10) u88 88),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5288,Z969,Z969⟩,⟨(R (R Z1945 u40 40) u46 46),Z6570,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2957 121),Z7493,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5606,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2232 107),Z6810,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,(R Z7708 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z564,Z4801,Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),Z5746,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2428 107),(R Z7041 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3579⟩,⟨⟨(R u14 Z772 14),(R Z5130 u84 84),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1757,(R Z6102 u10 10),Z1757,Z1757⟩,⟨(R Z2638 u52 52),(R Z7155 u10 10),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1060 93),Z5435,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7525 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4647,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),Z5643,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u42 Z2258 42),Z6848,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3427,Z7772,Z3427,Z3427⟩⟩,⟨⟨Z588,Z4848,Z588,Z588⟩,⟨Z1586,Z5834,Z1586,Z1586⟩,⟨Z2461,(R Z7068 u10 10),Z2461,Z2461⟩,Z3644⟩,⟨⟨Z809,(R Z5171 u84 84),Z809,Z809⟩,⟨(R u107 Z1805 107),(R (R Z6166 u10 10) u119 119),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2706 116),Z7275,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z878 26),Z5220,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u104 Z1857 104),(R Z6406 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2790 62),Z7416,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4446,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5484,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u104 Z2074 104),Z6748,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 Z3181 62),(R Z7591 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5688,Z1390,Z1390⟩,⟨Z2321,(R Z6893 u10 10),Z2321,Z2321⟩,Z3500⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5060 u84 84),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1655 u128 128),Z5871,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z7097 u10 10) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4026,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5256,Z938,Z938⟩,⟨Z1905,(R Z6506 u88 88),Z1905,Z1905⟩,⟨(R u57 Z2943 57),Z7457,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4491,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),Z5508,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),Z6789,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3317,(R Z7639 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z523 107),(R Z4764 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1476 93),Z5727,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2377 126),(R Z6961 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u71 Z739 71),(R Z5098 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6014,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),(R (R Z7130 u10 10) u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4170 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5294,Z982,Z982⟩,⟨(R (R Z1950 u40 40) u46 46),Z6614,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7502 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4545,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5627,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2236 107),(R Z6819 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3359,(R (R Z7717 u88 88) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z574,Z4830,Z574,Z574⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R u107 Z2433 107),(R Z7047 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3611⟩,⟨⟨Z783,(R Z5134 u84 84),Z783,Z783⟩,⟨(R Z1762 u106 106),(R Z6115 u10 10),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2648 116),(R Z7167 u10 10),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6721 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3057 121),Z7539,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4659,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),Z5649,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2262,(R Z6862 u119 119),Z2262,Z2262⟩,⟨Z3434,(R Z7781 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z593,Z4876,Z593,Z593⟩,⟨(R u93 Z1591 93),Z5841,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7074 u10 10),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R Z5177 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6222,Z1822,Z1822⟩,⟨Z2731,Z7314,Z2731,Z2731⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z884 26),Z5240,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6426,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2840,Z7428,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4452,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5490,Z1129,Z1129⟩,⟨Z2083,(R Z6753 u88 88),Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z7601,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4730,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1426,Z5693,Z1426,Z1426⟩,⟨Z2326,(R Z6898 u10 10),Z2326,Z2326⟩,Z3506⟩,⟨⟨(R u7 Z707 7),(R Z5066 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5958 u10 10),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7103 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4123 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z5262,Z954,Z954⟩,⟨Z1920,(R (R Z6530 u88 88) u119 119),Z1920,Z1920⟩,⟨(R u57 Z2947 57),(R Z7467 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4498,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5592,Z1193,Z1193⟩,⟨(R u107 Z2221 107),(R Z6795 u88 88),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3325,(R Z7672 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2401,(R Z6994 u28 28),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u71 Z746 71),(R Z5119 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u42 Z1714 42),(R Z6031 u10 10),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2613,(R Z7138 u10 10),Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4183 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z1957,Z6642,Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R (R Z7512 u28 28) u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5633,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2240 107),(R Z6832 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3382,(R (R Z7747 u28 28) u119 119),Z3382,Z3382⟩⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨(R Z1574 u29 29),Z5822,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2438 107),(R Z7054 u10 10),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3616⟩,⟨⟨Z801,(R Z5142 u84 84),Z801,Z801⟩,⟨(R Z1787 u43 43),(R (R Z6130 u10 10) u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2665 u119 119),Z7211,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4319,Z161,Z161⟩,⟨Z1088,Z5448,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6732 u10 10),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7546,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4671,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1372,Z5657,Z1372,Z1372⟩,⟨(R u107 Z2275 107),(R Z6868 u119 119),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3446,(R Z7802 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z597,Z4883,Z597,Z597⟩,⟨Z1597,Z5848,Z1597,Z1597⟩,⟨(R u104 Z2485 104),(R Z7079 u10 10),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R Z5182 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6334,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2744,Z7370,Z2744,Z2744⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3979 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5245,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z6446 u119 119),Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R Z7438 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4466,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1139 7),Z5495,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6779,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3232 u64 64),Z7614,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4753 u84 84),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5698,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2334,Z6940,Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5974,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,(R (R Z7108 u10 10) u28 28),Z2560,Z2560⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z5267,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,(R Z6546 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z7473 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4511,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1205 u56 56),Z5600,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2225 107),Z6800,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3337,(R (R Z7693 u28 28) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z546,Z4779,Z546,Z546⟩,⟨(R (R u93 Z1495 93) u125 125),Z5739,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2417,Z7018,Z2417,Z2417⟩,Z3572⟩,⟨⟨Z758,(R Z5123 u84 84),Z758,Z758⟩,⟨(R u42 Z1726 42),Z6074,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2632,(R Z7149 u10 10),Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨(R u93 Z1051 93),Z5308,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1975 u118 118),Z6690,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3031 57),(R Z7518 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4636,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u42 Z2254 42),(R Z6841 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3388,(R (R Z7753 u28 28) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z584,Z4843,Z584,Z584⟩,⟨(R u93 Z1582 93),Z5827,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2444 107),(R Z7061 u10 10),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3632⟩,⟨⟨(R Z805 u78 78),(R Z5165 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1791 u43 43),(R Z6139 u10 10),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7244 u88 88),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨Z166,Z4339,Z166,Z166⟩,⟨(R Z1097 u30 30),Z5453,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z6737 u10 10) u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7568 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4685,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1378,Z5662,Z1378,Z1378⟩,⟨Z2287,(R Z6885 u10 10),Z2287,Z2287⟩,⟨Z3455,(R Z7822 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z637 93),Z4889,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,⟨(R u104 Z2498 104),(R (R Z7085 u10 10) u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3675⟩,⟨⟨(R u65 Z853 65),(R Z5189 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1849 104),(R Z6362 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7401 u28 28),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z866 26),Z5216,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u116 Z1854 116),Z6386,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2780 62),(R Z7412 u88 88),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z191 u84 84),Z4422,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1110,Z5462,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6744 u10 10),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5685,Z1387,Z1387⟩,⟨(R Z2318 u46 46),(R (R Z6890 u10 10) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,(R Z7839 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),Z4899,(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,⟨Z1638,Z5864,Z1638,Z1638⟩,⟨(R u57 Z2518 57),(R (R Z7094 u10 10) u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨Z1900,(R Z6490 u119 119),Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R Z7449 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4486,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),Z5502,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),Z6785,(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7629 u119 119),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4761 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5707,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6953,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3533⟩,⟨⟨(R u7 Z725 7),(R Z5095 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5998,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7122 u10 10) u88 88),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4163 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨(R (R Z1946 u40 40) u46 46),Z6586,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5607,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u107 Z2233 107),Z6811,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3353,(R Z7712 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4805,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5748,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2429,(R (R Z7043 u10 10) u28 28),Z2429,Z2429⟩,Z3606⟩,⟨⟨(R u14 Z774 14),(R Z5131 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1759 u106 106),(R Z6110 u10 10),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2642 116),(R (R Z7157 u10 10) u119 119),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4230,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1064 93),Z5437,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z7527 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5645,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6849,Z2259,Z2259⟩,⟨Z3428,Z7776,Z3428,Z3428⟩⟩,⟨⟨Z589,Z4853,Z589,Z589⟩,⟨Z1588,Z5837,Z1588,Z1588⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7069 u10 10),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R Z810 u78 78),(R Z5172 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1814,(R Z6194 u28 28),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7300,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z879 26),Z5221,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1860 116),(R Z6410 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2792 62),Z7419,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5486,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6749,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4713,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5689,Z1391,Z1391⟩,⟨Z2322,(R Z6894 u10 10),Z2322,Z2322⟩,Z3501⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R Z5061 u84 84),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5875,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7099 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5257,Z940,Z940⟩,⟨Z1911,(R Z6510 u88 88),Z1911,Z1911⟩,⟨(R u57 Z2944 57),Z7461,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4493,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),Z5587,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2217 107),(R Z6792 u119 119),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3318,(R Z7645 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z525,(R Z4766 u84 84),Z525,Z525⟩,⟨(R u93 Z1478 93),Z5730,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u126 Z2382 126),Z6964,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨(R u71 Z740 71),(R Z5100 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z6018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),(R (R Z7131 u10 10) u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5296,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z1951 104),Z6618,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7505,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4547,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5628,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2237 107),Z6822,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R Z7737 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z575,Z4832,Z575,Z575⟩,⟨Z1560,Z5818,Z1560,Z1560⟩,⟨(R u107 Z2434 107),(R Z7049 u10 10),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3613⟩,⟨⟨Z790,(R Z5136 u84 84),Z790,Z790⟩,⟨(R Z1764 u106 106),(R Z6118 u10 10),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2649 116),Z7195,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3808⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨Z1077,Z5443,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6724,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7540,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4665,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,Z5652,Z1368,Z1368⟩,⟨(R Z2267 u43 43),Z6863,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3437,Z7797,Z3437,Z3437⟩⟩,⟨⟨Z594,Z4877,Z594,Z594⟩,⟨(R u93 Z1592 93),Z5842,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7075 u10 10),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3653⟩,⟨⟨(R u1 Z823 1),(R Z5178 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,Z6278,Z1827,Z1827⟩,⟨Z2735,Z7316,Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5241,Z887,Z887⟩,⟨(R u116 Z1864 116),Z6434,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2842,(R (R Z7434 u28 28) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4455,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5492,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6754 u28 28),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7605,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4731,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1427,Z5694,Z1427,Z1427⟩,⟨Z2328,(R (R Z6900 u10 10) u119 119),Z2328,Z2328⟩,Z3509⟩,⟨⟨(R u7 Z710 7),(R Z5067 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z7104 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z956,Z5263,Z956,Z956⟩,⟨Z1921,(R Z6534 u28 28),Z1921,Z1921⟩,⟨(R (R u57 Z2948 57) u58 58),Z7468,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z4506,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,Z5593,Z1194,Z1194⟩,⟨(R u107 Z2222 107),(R Z6796 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3326,(R (R Z7689 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z535 107),Z4776,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1485 93),Z5736,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2404,Z7009,Z2404,Z2404⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z5120 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u42 Z1717 42),Z6054,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2625,(R Z7145 u10 10),Z2625,Z2625⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),Z5301,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1961 104),Z6658,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3020 57),(R Z7514 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4627,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5634,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),(R Z6833 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3384,(R Z7748 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z580,Z4838,Z580,Z580⟩,⟨(R Z1579 u29 29),Z5823,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2439 107),(R Z7055 u10 10),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3618⟩,⟨⟨Z802,(R Z5144 u84 84),Z802,Z802⟩,⟨Z1788,(R (R Z6131 u10 10) u28 28),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7216 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3824⟩⟩,⟨⟨⟨Z162,Z4322,Z162,Z162⟩,⟨Z1089,Z5449,Z1089,Z1089⟩,⟨(R u71 Z2021 71),(R Z6733 u10 10),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7548,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4674,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1373,Z5658,Z1373,Z1373⟩,⟨(R u107 Z2276 107),Z6878,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3451,(R Z7814 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z598,Z4884,Z598,Z598⟩,⟨Z1598,Z5849,Z1598,Z1598⟩,⟨(R u104 Z2489 104),(R (R Z7081 u10 10) u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R Z5183 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1845 104),Z6338,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2745,Z7379,Z2745,Z2745⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5246,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z6450 u88 88),Z1893,Z1893⟩,⟨(R Z2849 u56 56),(R Z7440 u88 88),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z270,Z4467,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5497,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),Z7615,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R Z4755 u84 84),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z5700,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6946,Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z5072 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2566,(R Z7110 u10 10),Z2566,Z2566⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4141 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5285,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z6554 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z7485 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4523,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z5602,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2226 107),Z6802,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3339,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3339,Z3339⟩⟩,⟨⟨Z551,Z4780,Z551,Z551⟩,⟨(R (R u93 Z1496 93) u125 125),Z5741,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2423 u43 43),(R Z7038 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨(R u14 Z761 14),(R Z5125 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u42 Z1729 42),Z6078,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2634 u52 52),(R (R Z7151 u10 10) u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4205,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),Z5309,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,(R Z6698 u119 119),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7522 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4641,Z334,Z334⟩,⟨Z1352,Z5639,Z1352,Z1352⟩,⟨(R u42 Z2255 42),(R Z6842 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3390,(R (R Z7758 u28 28) u119 119),Z3390,Z3390⟩⟩,⟨⟨Z585,Z4844,Z585,Z585⟩,⟨(R u93 Z1583 93),Z5830,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2446 107),(R Z7064 u10 10),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3633⟩,⟨⟨(R Z806 u78 78),(R Z5166 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1793 107),(R Z6142 u10 10),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2700 116),(R Z7249 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3835⟩⟩,⟨⟨⟨Z185,Z4342,Z185,Z185⟩,⟨(R Z1101 u30 30),Z5456,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z6738 u10 10) u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u116 Z3105 116),(R (R Z7578 u28 28) u88 88),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4687,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5680,Z1379,Z1379⟩,⟨(R Z2294 u106 106),(R Z6886 u10 10),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3456,Z7827,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z641 93),Z4890,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5856,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),(R Z7086 u10 10),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3677⟩,⟨⟨(R u65 Z854 65),(R Z5192 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6363 u28 28),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7403,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33637 ok33637)
