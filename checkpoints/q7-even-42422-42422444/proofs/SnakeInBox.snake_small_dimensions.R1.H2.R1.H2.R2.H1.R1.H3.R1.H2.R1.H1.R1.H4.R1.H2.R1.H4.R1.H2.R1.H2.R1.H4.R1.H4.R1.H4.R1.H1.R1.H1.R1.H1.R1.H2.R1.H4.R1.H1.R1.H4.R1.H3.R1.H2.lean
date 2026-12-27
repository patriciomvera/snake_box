import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s36985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 1144024264971190283) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 1008908577555447866) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 5460866824533992112136) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 25841543503907) (lf 1144040758250029158) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698537163) (lf 1035937872303718472) (lf 14698537163) (lf 14698537163)) (node (lf 1958063) (lf 909801898499457032) (lf 1958063) (lf 1958063))) (node (node (lf 12013707411) (lf 102263909990452) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352199) (lf 8486529214475047567450) (lf 14564352199) (lf 14564352199)) (node (lf 2023607) (lf 7231862351899992031258) (lf 2023607) (lf 2023607))) (node (node (lf 10404224882845061103626) (lf 102263641702458) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846779546229620890) (lf 8264979114614571089974) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 1103489670912180246) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8781559997477323096102) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 136347495530507) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 9150593969139103825978) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 7453160220494521352200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 3539321) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 7305577262904345001996) (lf 958547) (lf 958547))) (node (node (lf 14295408787) (lf 123154362794036) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 1026922976333217844) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 134700510175258) (lf 53332287332425) (lf 53332287332425)) (node (lf 958573) (lf 7453232291282698944544) (lf 958573) (lf 958573))) (node (node (lf 10403094669) (lf 1116994970222805003) (lf 10403094669) (lf 10403094669)) (node (lf 106115691405487) (lf 8265042165009354391606) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 1103489671583268896) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 7453376415266868084784) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 1144030862041055243) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893181639) (lf 954868679756578880) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720617126) (lf 6494001586253917896712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 109960223064075) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 8043645201829859950636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843407) (lf 1035947767908483148) (lf 1843407) (lf 1843407)) (node (lf 2007219) (lf 972854492306014220) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 837769590141796363) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 1144024264971190324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622493385) (lf 1103489669972656136) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953199) (lf 882806693040783396) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 990895282450497676) (lf 1008911876090232843) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9371810785588751548590) (lf 9371900852629469298742) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332690051105) (lf 101166210834470) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 118759604682840) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 1117015861950873696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 9150566950839874437184) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973761226) (lf 7969786148149640167432) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879456909) (lf 1008900883591462956) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1144008871808434220) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 1026920779659116598) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 1117012562409111604) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 1103466581033435156) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 882806693175001126) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966595743) (lf 954873077803057159) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 864793388137316410) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (lf 3440941)))) (node (node (node (node (lf 286727) (lf 3211583) (lf 286727) (lf 286727)) (node (lf 12953329809) (lf 116557561364556) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021443) (lf 8043735281518988918842) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 7305541231908302716936) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 1144050653250650123) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 8781623031379431981064) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 5100699655) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 900819985864507444) (lf 12953460909) (lf 12953460909)) (node (lf 16577667271) (lf 9371981937213971415130) (lf 16577667271) (lf 16577667271)) (node (lf 1693419988264583256) (lf 7305658335394219212826) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671579283) (lf 954865381221548043) (lf 10671579283) (lf 10671579283)) (node (lf 1548475) (lf 7379562420672666271798) (lf 1548475) (lf 1548475)) (node (lf 1843421) (lf 1103472078994309146) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 909828291207708714) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 981901273039798283) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 9371972912422530613306) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 7010456377123196321800) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 3391869) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 9150404810258172526636) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 9371972920119112007752) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 666609717644263436) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 125353386082356) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 105558217064500) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346960968) (lf 16442679400) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105565) (lf 7453340377673756033056) (lf 2105565) (lf 2105565))) (node (node (lf 14832328845) (lf 1144016569262653498) (lf 14832328845) (lf 14832328845)) (node (lf 106115691372703) (lf 9371846809433940754486) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 1103475378200330276) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 891817192172601406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1026940571136852058) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 1035933474257207360) (lf 15503843527) (lf 15503843527)) (node (lf 7047274597) (lf 7305658325498614562824) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695903) (lf 819749693805658123) (lf 1695903) (lf 1695903)) (node (lf 846773498580074636) (lf 900814488574951468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123159128375440) (lf 1035951066443415628) (lf 123159128375440) (lf 123159128375440)) (node (lf 1859795) (lf 7453250299084138692628) (lf 1859795) (lf 1859795))) (node (node (lf 10134659209) (lf 900819990092513334) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 125351037075508) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 134699302060040) (lf 15101272265) (lf 15101272265)) (node (lf 141304358756543) (lf 891802893152731172) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214846487) (lf 1026926274868150283) (lf 2214846487) (lf 2214846487)) (node (lf 9371806279240076607646) (lf 9371927874227233570870) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12986944728738600517664) (lf 1103500667102363686) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 2617548809) (lf 1035953267681312868) (lf 2617548809) (lf 2617548809)) (node (lf 13490512009) (lf 9150593972437638709312) (lf 13490512009) (lf 13490512009)) (node (lf 130857051963562) (lf 909828288926007304) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187977) (lf 1026915279751708683) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 8486457131592242069548) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 9150593983432754987092) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 738672809240461334) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942537) (lf 1035927976698888203) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 1117015860944044084) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1103475377126588436) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 999900283486847014) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 981894679258415176) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595480224) (lf 8412580091001303466042) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13060754226330580041762) (lf 118759604838488) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 123151745384459) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9371900854828492554298) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 6124985639985762959368) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217707533) (lf 3539315) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 900814488306352172) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551661581) (lf 9371900862525073948744) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 5903624713299868942348) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801122323) (lf 116553870114823) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 1008906378532012084) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 9371972933313251541088) (lf 14966907031) (lf 14966907031)) (node (lf 9445854497302812229816) (lf 7453277323980437848090) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 1008908580172857402) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1103492969715548186) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 7453367404769078444074) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 1026937272601968724) (lf 3557072931) (lf 3557072931)) (node (lf 1026937276696404100) (lf 900825483691229248) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786292772) (lf 8043618180232095678508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1958095) (lf 981901273039798348) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 7453178237092054122508) (lf 1007667) (lf 1007667))) (node (node (lf 1252030384766599174) (lf 126450682724363) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11363716796102272647188) (lf 1026926274868150324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711885013) (lf 1103466580228128776) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 7453232293481722200100) (lf 1810621) (lf 1810621))) (node (node (lf 12684894349) (lf 105558217064459) (lf 12684894349) (lf 12684894349)) (node (lf 105015911309487) (lf 1026920777310109750) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587355) (lf 1103486373316771876) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 891820490707484740) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 1117012563684425818) (lf 6912663591) (lf 6912663591)) (node (lf 57729259987013) (lf 8265096213702441074752) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 747672311913824264) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 9150485875051465343020) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1117018059967332428) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 12416458903) (lf 954863185621057590) (lf 12416458903) (lf 12416458903)) (node (lf 105015642742935) (lf 1008922871206674484) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 1103472078054785036) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061708850118846) (lf 828755801064947750) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112411) (lf 1035933476740448320) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 9371954895824997842998) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321433) (lf 134701583761450) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 972886378143219782) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 7046750217) (lf 1117018059967332363) (lf 7046750217) (lf 7046750217)) (node (lf 119310502109321) (lf 9371972915721065496640) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 7969849198544423469064) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 9371972926716181774420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490509791368) (lf 1116992772475125814) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909018) (lf 1144039658134208564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 990912328639266970) (lf 1103489670777962516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 7453340380972290916390) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 1026930675532202056) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1103490773510832196) (lf 15369789603) (lf 15369789603)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 125353654517836) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853827) (lf 9150566947541339553850) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788124324) (lf 8191020976244990836744) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1008900880973856812) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 9150566955237920948296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248936113) (lf 6493920523659648335884) (lf 17248936113) (lf 17248936113))) (node (node (lf 10182981059645083369476) (lf 119855827861556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187603) (lf 102259682132020) (lf 3557187603) (lf 3557187603)) (node (lf 1108004269683425430) (lf 9150621013826612281444) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1007707) (lf 7453340374375221149722) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 1035930177937129530) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 1103473178908606496) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 972878686393663536) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 6778429477) (lf 1117009264881107028) (lf 6778429477) (lf 6778429477)) (node (lf 12027736542807803314182) (lf 8412616123096857378880) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805189808295) (lf 7010501413119470108680) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 9371783753541599313964) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1117009263874179148) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 855785093665898508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 136348770959412) (lf 1237139) (lf 1237139)) (node (lf 11437260579116744491030) (lf 981894675969933364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843417) (lf 1103475376321282056) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529118) (lf 828755800930730020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 846764701211852940) (lf 954868683447631936) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866527) (lf 8265096208204882935862) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 1103512761596231716) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 108864000032838) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 1026943869403299936) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 7969759126551875895304) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 954857688331354156) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1008900880974053420) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 1144050653250650188) (lf 1728707) (lf 1728707)) (node (lf 958517) (lf 891794097059708948) (lf 958517) (lf 958517))) (node (node (lf 14564139159) (lf 981884780365135883) (lf 14564139159) (lf 14564139159)) (node (lf 9076626847213796245654) (lf 1144030862041055284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 1103489670241091596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 828759099599880230) (lf 2105599) (lf 2105599))) (node (node (lf 6375858207) (lf 1144019867529101376) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 9150620988537844842550) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305049) (lf 1103490772168654896) (lf 15101305049) (lf 15101305049)) (lf 3309867))) (node (node (node (lf 13490069641) (lf 3539301) (lf 13490069641) (lf 13490069641)) (node (lf 7046832137) (lf 1144039659006836836) (lf 7046832137) (lf 7046832137)) (node (lf 50033081294923) (lf 954873077803089992) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538181550126) (lf 7453376393276635529224) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570207763) (lf 100064618266676) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 8412724198492798189612) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 8412724223781565628506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 8191210135125922136086) (lf 2089207) (lf 2089207))) (node (node (lf 972878685320413320) (lf 864793392365174842) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 1103466581167652886) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 1117002667811340360) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 9150485882748046737466) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 134703462809670) (lf 1859779) (lf 1859779)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 1319057) (lf 1144024265844047944) (lf 1319057) (lf 1319057)) (node (lf 15235375299) (lf 1026922976333365306) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 6124949611188743929864) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 1144040757645852683) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504387) (lf 1117002666804346952) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 8781559980984648679432) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 105562176487476) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 14967054535) (lf 9150612001129799385178) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 102259682131979) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855786745484361882) (lf 8412553067204515938358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 1103500666028621846) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 972868785957175334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 136348770959436) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 9371954898024021098554) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 675614717875765256) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 59926672416811) (lf 819749695282135084) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9371954905720602493000) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 7453151215494289850380) (lf 958515) (lf 958515))) (node (node (lf 1220741) (lf 123151745187851) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 1116994970222805044) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 134701181263908) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 7453250305681208459296) (lf 893021) (lf 893021))) (node (node (lf 12684845205) (lf 1116994971498381370) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405471) (lf 8412616117599299239990) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862875) (lf 1103500666699710496) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 7969903263730184568880) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 1008926172627337306) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 981890277923455040) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 828753600028393480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 136348770959367) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8265006130714777223212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843401) (lf 1117012562409111628) (lf 1843401) (lf 1843401)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 837769595577647158) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 116553870311476) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1103490769484300296) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953183) (lf 909828290805055524) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 990895282853150860) (lf 1008911878976176192) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9371810785588751548574) (lf 8412697182392592056374) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690018337) (lf 1103486373450989606) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 130854232637544) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 1117015860944044043) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512069) (lf 9371927879724791709760) (lf 13490512069) (lf 13490512069)) (node (lf 15973761194) (lf 792708308187611144) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187981) (lf 1008900883859898412) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 9371927890719907987540) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 7453178242589612261398) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563844233) (lf 1026920777309929483) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 1144034160575987764) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1103469879568367636) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 891813892429758502) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579287) (lf 954873081225707592) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 7822284280641524072506) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 119852807847947) (lf 15100813457) (lf 15100813457)) (node (lf 46734412161093) (lf 8265096210403906191418) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 7453115184498247565320) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 10994520702001000833034) (lf 1144050654123114616) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132458688525) (lf 8412670170690432434248) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718383) (lf 1071931485487693832) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 9060319284) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 100060658843700) (lf 11879686289) (lf 11879686289)) (node (lf 14564253847) (lf 9372063002007264231514) (lf 14564253847) (lf 14564253847)) (node (lf 1693419988130267224) (lf 7453232287984164061210) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12550660251) (lf 954865384912748602) (lf 12550660251) (lf 12550660251)) (node (lf 12953559213) (lf 864791189114060854) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 1103473178505953306) (lf 1810645) (lf 1810645)) (node (lf 3178765) (lf 972878685991010346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1008922874092453972) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 9150620990736868098106) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 7453178234893030866952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647179) (lf 3416479) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 7379535393577343860780) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 9150620998433449492552) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 125351036878859) (lf 1237015) (lf 1237015)) (node (lf 837769598262853778) (lf 954868679756480564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486494280) (lf 1103458883646619656) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 2105533) (lf 909815092638990368) (lf 2105533) (lf 2105533))) (node (node (lf 10805747853) (lf 900825487650652224) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117047) (lf 954863182198439990) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 1103478676735262756) (lf 15101321375) (lf 15101321375)) (node (lf 3211543) (lf 909831590682116158) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 1035947767908483083) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 1116998268757835840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 7453232278088559411208) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 819749699509993516) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 7822320301741961707564) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1117015860944044108) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7453277320681902964756) (lf 1859763) (lf 1859763))) (node (node (lf 12416376981) (lf 900819990360948790) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 136347495530548) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 1103512759717183496) (lf 16711950553) (lf 16711950553)) (node (lf 140204310257855) (lf 8191327236412815376420) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228128799) (lf 1026926277485690944) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 134701315325990) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 972885278631592004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3539297) (lf 1122439) (lf 1122439)) (node (lf 7046750245) (lf 1035953265466703883) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125705) (lf 9371954901322555981888) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693645) (lf 999900281473581064) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 9150539918246993887276) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 9371954912317672259668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139169) (lf 1035927979182309430) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115739) (lf 1144037459110920244) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253867210) (lf 1103478675661520916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 101166210678822) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1008916276754251848) (lf 14966579351) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 8486367067296275890234) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 16443179112) (lf 15504023779) (lf 15504023779)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 123154631229516) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 8265123232001670463546) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370116) (lf 7231790284410349322248) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 42334217674757) (lf 3252619) (lf 42334217674757) (lf 42334217674757)) (node (lf 11611234467) (lf 94563100688428) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285601153092) (lf 8265123239698251857992) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718415) (lf 6051198665889813790732) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122309) (lf 116557292929076) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 1026920777309929524) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060294) (lf 9150621011627589025888) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531563521802424) (lf 909828290133966874) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698373275) (lf 1008908580441292858) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 909811795379175450) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 7969903260431649685546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1035944471588290644) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 6272631650169745866760) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 8264979109117012951084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1008922871206674508) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091))) (node (node (lf 1252030385236402182) (lf 126453166161972) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1387172460461588500) (lf 1116998268757737524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777877) (lf 1103469878763061256) (lf 1777877) (lf 1777877)) (node (lf 140753864720572) (lf 7969741127546529169444) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14832377997) (lf 105562445021248) (lf 14832377997) (lf 14832377997)) (node (lf 105015911309471) (lf 1035927976699068470) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 1103489671851704356) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 999906881764573252) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 1144034160575987723) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 8781397851398063046664) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 94563100622859) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 9371846803936382615596) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1144039658134208588) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 882786897804951572) (lf 991349) (lf 991349))) (node (node (lf 14563942551) (lf 954863182198259723) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 1026937269984591924) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278171) (lf 1103475376589717516) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061708849987774) (lf 7010528451209908797478) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8486529194683838267446) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821471) (lf 134702523875376) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 999907975907491910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 1117018061242564708) (lf 3288637449) (lf 3288637449)) (node (lf 14564270217) (lf 9150620994035402981440) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291535) (lf 7305793433487435923464) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 8486484153190006341676) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 9150621005030519259220) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 909828289865531414) (lf 2040055) (lf 2040055))) (node (node (lf 972878685320429716) (lf 1144014369970962486) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957843482) (lf 1117019159478976564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 1103490770289606676) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 8191210143922015158310) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293649) (lf 1035937874518523976) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 1103500669115629636) (lf 1892579) (lf 1892579)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 126452897726540) (lf 3422904355) (lf 3422904355)) (node (lf 125907571876035) (lf 9371927876426256826426) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 666607518621007880) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 1026915279751774252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601103884) (lf 9371927884122838220872) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958065) (lf 828743704692031500) (lf 1958065) (lf 1958065))) (node (node (lf 1243039680132456452) (lf 119852807651339) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 3959873587) (lf 954865381221548084) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568620961942) (lf 9371981942711529554020) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007675) (lf 8191210137324945391642) (lf 1007675) (lf 1007675))) (node (node (lf 10805797013) (lf 1035930175722176523) (lf 10805797013) (lf 10805797013)) (node (lf 96111964126363120197550110) (lf 900819986133090358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932668928030) (lf 1103478676466827296) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260687) (lf 101166881767472) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1117009263874179083) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347334) (lf 8486403099391829803072) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846534) (lf 7305649318299359805448) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 3441023) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 7379562415175108132908) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1144030862041055308) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 972878683977744396) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 139647037456436) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1008916274136809524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1103478674856214536) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 828759099465662500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990879889287708812) (lf 981890277923356683) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551833775) (lf 8412670160794827784246) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 1103478676869480486) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 1071965575314260038) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 1035951068658057312) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 8265123235300205346880) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040878251) (lf 828759097586614280) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288604689) (lf 981879282806915079) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1026915279751970860) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 8265123246295321624660) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 909808495569223700) (lf 2040053) (lf 2040053))) (node (node (lf 10805747849) (lf 981884783653765174) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 1008926169741606964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1103500665357533196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067233) (lf 7453277330577507614758) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829787) (lf 1144019866924613643) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 9371981917422762115126) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821465) (lf 1103500667773452336) (lf 17248821465) (lf 17248821465)) (lf 3326251))) (node (node (node (lf 900799099506311300) (lf 3457383) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333091880531165192) (lf 1117019160485757030) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 50032947060803) (lf 981894675969966152) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958119) (lf 7969885227341442498568) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 100059182432267) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 9150593961442522431532) (lf 4362477613) (lf 4362477613)) (node (lf 9002984002601856041108) (lf 8486511200076538052698) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 972859989864153110) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 900822189115768890) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 837769591349788726) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 1103469879702585366) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 891803992664358950) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 1117002666804314123) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 9371846811632964010042) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 134704670769240) (lf 1859747) (lf 1859747)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 1581217) (lf 116557292929100) (lf 1581217) (lf 1581217)) (node (lf 1613893) (lf 1116994970222952506) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 7010393326728413020168) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 1144040758518464614) (lf 32438613270563) (lf 32438613270563)) (node (lf 981897982089117834) (lf 1144024264971223112) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 8191327221019652587528) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 105557411659787) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 9150620983040286703660) (lf 12953460911) (lf 12953460911)) (node (lf 16577716441) (lf 9371972930014716657754) (lf 16577716441) (lf 16577716441)) (node (lf 13872496543863466164312) (lf 828753601236353050) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404369013426299748362) (lf 102263910137914) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953559227) (lf 8486340043499488362550) (lf 12953559227) (lf 12953559227)) (node (lf 1810651) (lf 134700241584150) (lf 1810651) (lf 1810651)) (node (lf 3227913) (lf 7453277332776530870314) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 139647305891916) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 8486529196882861523002) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 6051225685288554807304) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 7822239236948668891180) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8486529204579442917448) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735))) (node (node (lf 1745045) (lf 123154631229492) (lf 1745045) (lf 1745045)) (node (lf 12282388627) (lf 1144016568389681204) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 134701315481638) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711434936395595868) (lf 972878685319921696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14832328853) (lf 1144016568994218042) (lf 14832328853) (lf 14832328853)) (node (lf 140200686117051) (lf 8486403093894271664182) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195679) (lf 134700912672800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 909823888732012592) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1026940570868416602) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 1008911876090331200) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 7010510420318724866056) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 94561490010123) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 8412580083304722071596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1646737) (lf 1144034160575987788) (lf 1646737) (lf 1646737)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 12282224791) (lf 864791193073483830) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 119852807847988) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 1103492968507588616) (lf 136903762026697) (lf 136903762026697)) (node (lf 141304358887647) (lf 101166076461092) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302559) (lf 1026926274868150279) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 8486484158687564480566) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332555800609) (lf 1103489671985922086) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277089) (lf 7969876249829001691198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1144037459715145824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 8412724209487914467392) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973564586) (lf 882806691161735176) (lf 15973564586) (lf 15973564586))) (node (node (lf 10805715081) (lf 1026915279751708679) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 8412724220483030745172) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 8191048005539336503318) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139157) (lf 1026920779927552054) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 1026943867054456884) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1103472078591655956) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105569) (lf 909828290939273254) (lf 2105569) (lf 2105569))) (node (node (lf 12819095707) (lf 954873081494143048) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 8043645209526441345082) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806339) (lf 134703463465030) (lf 6778806339) (lf 6778806339)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 119856096297036) (lf 15101075617) (lf 15101075617)) (node (lf 55530505183301) (lf 8412670162993851039802) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 7969624018563054534664) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 819749693805723692) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710733) (lf 8486457146985404858440) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 5534689831825006821388) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 5100699659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 954863182198259764) (lf 12953460881) (lf 12953460881)) (node (lf 14967005383) (lf 8486529217773582450784) (lf 14967005383) (lf 14967005383)) (node (lf 1153058410315284696) (lf 8191102050933888303130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698143899) (lf 981886979388424203) (lf 14698143899) (lf 14698143899)) (node (lf 1581245) (lf 7822284278442500816950) (lf 1581245) (lf 1581245)) (node (lf 1826911) (lf 765696607303057434) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 101166479114282) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1026937272333533268) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 9371981919621785370682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 693629116385280008) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 59926672416805) (lf 837764093791649836) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695943) (lf 9371981927318366765128) (lf 1695943) (lf 1695943)) (node (lf 1007715) (lf 7453160222693544607756) (lf 1007715) (lf 1007715))) (node (node (lf 10256632915856606773254) (lf 125353654517812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272277) (lf 1103463281693196296) (lf 15101272277) (lf 15101272277)) (node (lf 2007261) (lf 6494001601647080685604) (lf 2007261) (lf 2007261))) (node (node (lf 12684894357) (lf 900825487919087680) (lf 12684894357) (lf 12684894357)) (node (lf 140200686117039) (lf 981884780365316150) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 134702523777060) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 972881985465417790) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1117012563415990362) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1144019866924712000) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 7969741112153366380552) (lf 8121032807) (lf 8121032807))) (node (node (lf 7600842271574581133446) (lf 837764092583575563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8265042159511796252716) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1144037459110920268) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 909828289731313684) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 100064618446902) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 139646433067060) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1103463281961631756) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 972867686445547556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375612447) (lf 1035933476472012864) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323098144) (lf 1103478677137915946) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408169) (lf 909835983359918150) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3228003) (lf 1237127) (lf 1237127)) (node (lf 3288653833) (lf 1035953267949748324) (lf 3288653833) (lf 3288653833)) (node (lf 14564270277) (lf 8486529200181396406336) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 101164197412872) (lf 7315693613) (lf 7315693613))) (node (node (lf 1319057) (lf 1035922481355735084) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 9371900847131911159852) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 8486529211176512684116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 7453232285785140805654) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139145) (lf 1116992772206690358) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 1035953265466703924) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 134702523645972) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 1008916277022687304) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 9150449853951027707962) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1103500668712976446) (lf 1876195) (lf 1876195)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 125353386082380) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 8412697184591615311930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155788370084) (lf 7305577260705321746440) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 954857684640104492) (lf 12550774955) (lf 12550774955)) (node (lf 12249052438445024641036) (lf 8412697192288196706376) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718383) (lf 6124985642184786214924) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243022085866012676) (lf 116553870114827) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3959857203) (lf 1116992771199516724) (lf 3959857203) (lf 3959857203)) (node (lf 999917878626533526) (lf 9371981940512506298464) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410180837560) (lf 972878684917268506) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073901723) (lf 1026922976333217803) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 8486367065097252634678) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1103500666297057306) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 855785096081817648) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 1035944469373550603) (lf 3557138469) (lf 3557138469)) (node (lf 12027628456416746422278) (lf 8043681241621995257920) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786243596) (lf 8412553061706957799468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 1026937269984591948) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 136348502523956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 109956263641140) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1103472077786349576) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 8191102056431446442020) (lf 2089087) (lf 2089087))) (node (node (lf 12684796045) (lf 954868683179196480) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 1116992771199696950) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612319) (lf 1103500666968145956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162395) (lf 107764488405060) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1144034161448697946) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 8486457142587358347328) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 7010528434717234380808) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473613) (lf 94567328743468) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 954857684640301100) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1117019159478976588) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 7969885233938512265236) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 954863185889493046) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 1035944469373550644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708313116862) (lf 7453250308979743342630) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228112407) (lf 1116998268757737483) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 9150611981338590085174) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321377) (lf 1103486374122078256) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 972888577166475338) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7046832165) (lf 1144039658738401380) (lf 7046832165) (lf 7046832165)) (node (lf 972888033719779464) (lf 9371981922920320254016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438291503) (lf 7969876220142187741192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 9150566939844758159404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 9371981933915436531796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 101165136936982) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684649324680) (lf 864793392096739386) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104749883086422042) (lf 1144040757645852724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 1103500665894404116) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 882796793409601574) (lf 3318163) (lf 3318163))) (node (node (lf 1297071879269629968) (lf 1035937872303685643) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13356277955) (lf 8265042167208377647162) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 126450682920971) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 8412724206189379584058) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273482311) (lf 6124994647185017716744) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11610988677) (lf 3473785) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 1116987273641361452) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 2105521) (lf 7010429357724455305228) (lf 2105521) (lf 2105521))) (node (node (lf 1220755) (lf 119856096297012) (lf 1220755) (lf 1220755)) (node (lf 3959840803) (lf 981886979388424244) (lf 3959840803) (lf 3959840803)) (node (lf 1108007568218308758) (lf 9372063007504822370404) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007725) (lf 6125057710773940551712) (lf 1007725) (lf 1007725))) (node (node (lf 10805797005) (lf 1035930178205564986) (lf 10805797005) (lf 10805797005)) (node (lf 96114251522628260181950494) (lf 7822320307239519846454) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 134702523744288) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293455) (lf 7453340386469849055280) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 9150485886046581620800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720846502) (lf 738665112659066888) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433739) (lf 3506559) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 864785691555921964) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1008926169741606988) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 101164465848332) (lf 2007267) (lf 2007267))) (node (node (lf 1302679) (lf 139646432870411) (lf 1302679) (lf 1302679)) (node (lf 11437512784544503578646) (lf 1026930672914726964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777865) (lf 134702523547656) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902398014) (lf 792723701350400036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282853200020) (lf 981890281211904064) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551833759) (lf 8486457137089800208438) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 101166210785318) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 972888582535184458) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 1035951066443415563) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 8412697187890150195264) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040681643) (lf 7305703361494888349704) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 981879282806915083) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1035922479140929580) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8412697198885266473044) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 972858890352525332) (lf 2007269) (lf 2007269))) (node (node (lf 12416458901) (lf 1008906381149601846) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1026940568519524404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 134699570495500) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067201) (lf 792724800862027814) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805829783) (lf 109960223096904) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 9372062982216054931510) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101272225) (lf 1103503966308384816) (lf 15101272225) (lf 15101272225)) (lf 3375405))) (node (node (node (lf 1138699) (lf 3539303) (lf 1138699) (lf 1138699)) (node (lf 1333122667527847972) (lf 1117019159478976523) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12175202411205714526218) (lf 1008916274136842312) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089199) (lf 891787499989942280) (lf 2089199) (lf 2089199))) (node (node (lf 10134659219) (lf 102263641554996) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 9371954890327439704108) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 9150593986731289870426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 7453205266386399789082) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 900822189384204346) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 7822257256844736544822) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321741) (lf 1103473178237517846) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 8191264187117543702566) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 1117002668079775816) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 954865381221695546) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 118755511042136) (lf 1876069) (lf 1876069)) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3162431) (lf 155655) (lf 155655)) (node (lf 1843361) (lf 116553870311435) (lf 1843361) (lf 1843361)) (node (lf 46734143692867) (lf 1144016568389828666) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304280644) (lf 7231754255613330292744) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1144050653854679160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 8043735289215570313288) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 972852293282758664) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 109960223064116) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 9372062976718496792620) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054487) (lf 9150621008329054142554) (lf 14967054487) (lf 14967054487)) (node (lf 1693419988264583272) (lf 7010510430214329516058) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897410068490) (lf 954865384644313146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1103469879971020826) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 855785095679164458) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 981901276059746388) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404162) (lf 9150611983537613340730) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808136231) (lf 6125012661583527231496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (node (lf 59926403964965) (lf 8412535047308448284716) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 125351036878855) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 900825483422728244) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 134703328747588) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105589) (lf 101165808025632) (lf 2105589) (lf 2105589))) (node (node (lf 12684845197) (lf 1144016568389681163) (lf 12684845197) (lf 12684845197)) (node (lf 106115691372719) (lf 9150485880549023481910) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 1103473179177041956) (lf 15101321423) (lf 15101321423)) (node (lf 3277077) (lf 972874283515314224) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 1026940568519524363) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 1026926274868248640) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 7231871349203642138632) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 94567328546860) (lf 1433759) (lf 1433759)) (node (lf 846771849111306380) (lf 9150449846254446313516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843345) (lf 1026943867054456908) (lf 1843345) (lf 1843345)) (node (lf 2023603) (lf 7453232284685629177876) (lf 2023603) (lf 2023603))) (node (node (lf 10805764245) (lf 864791188308672523) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 123151745384500) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1103500665089097736) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 7969849213937586257956) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214846491) (lf 1026926277217255488) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588483047582) (lf 9150566945342316298294) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348696) (lf 1103490771497566246) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 909834883848290372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 3288653861) (lf 1144037459110920203) (lf 3288653861) (lf 3288653861)) (node (lf 14564270279) (lf 8486511185782886891584) (lf 14564270279) (lf 14564270279)) (node (lf 15168258218) (lf 891813890416492552) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879456905) (lf 1026915282100977708) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076821) (lf 8486511196778003169364) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 7453205264187376533526) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 1035927978913873974) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 1035951066443415604) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 1103473178103300116) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 972878685722574886) (lf 2105537) (lf 2105537))) (node (node (lf 14966579355) (lf 981894678989979720) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545760) (lf 8265006138411358617658) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778806307) (lf 134704671424600) (lf 6778806307) (lf 6778806307)) (lf 3375413)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 15101075617) (lf 123151745384455) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 9150539925943575281722) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 630578721601978376) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 864785690750517292) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 9150539933640156676168) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 9328754740) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 981884780365135924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577716423) (lf 9150612004428334268512) (lf 16577716423) (lf 16577716423)) (node (lf 1153058410315284664) (lf 7453250302382673575962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 981886982677020730) (lf 12550627475) (lf 12550627475)) (node (lf 1548461) (lf 8043645207327418089526) (lf 1548461) (lf 1548461)) (node (lf 53332690034767) (lf 1103478676064174106) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1026937269984591883) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 9372062984415078187066) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 720650714149552136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 7822257251347178405932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827023) (lf 9372062992111659581512) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 6125012663782550487052) (lf 1007699) (lf 1007699))) (node (node (lf 1252017190627065862) (lf 126452897726516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1387172460461703188) (lf 1008911876090232884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368585) (lf 1103464381204840456) (lf 14564368585) (lf 14564368585)) (node (lf 2007229) (lf 828753601907441700) (lf 2007229) (lf 2007229))) (node (node (lf 14832378005) (lf 105562176585792) (lf 14832378005) (lf 14832378005)) (node (lf 140200686117023) (lf 1008906378532192310) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 101166076616740) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 104465953521726) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 3691307043) (lf 1117012562409111563) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964805) (lf 8043735284817523802176) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 8191102041038283653128) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 837764098019508268) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 1035953265466703948) (lf 1745107) (lf 1745107)) (node (lf 1108019663920054450) (lf 7453340371076686266388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805764233) (lf 100064886882358) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 981901273039798324) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1103466580496564236) (lf 1794139) (lf 1794139)) (node (lf 1153061708850118878) (lf 8781623046772594769956) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2080595991) (lf 1035933474257109003) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 9150593966940080570422) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 1103500667370799146) (lf 15101321437) (lf 15101321437)) (node (lf 3457321) (lf 8191327255104513048646) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 7046832167) (lf 1117018060974129252) (lf 7046832167) (lf 7046832167)) (node (lf 13490495625) (lf 9150611986836148224064) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 7453340364479616499720) (lf 7315497005) (lf 7315497005))) (node (node (lf 1450129) (lf 1035922479140667403) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 9150611997831264501844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800375) (lf 7453250300183650320406) (lf 17114800375) (lf 17114800375))) (node (node (lf 828750302433935496) (lf 1116992771199516683) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11585104751532957909034) (lf 1117018059967332404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253801626) (lf 1103486372243030036) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227907) (lf 7305766428382346068006) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 1026930675263766600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 900822185156345914) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 134702925938750) (lf 15369789635) (lf 15369789635)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 125351037075467) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115941660810297348) (lf 8486484160886587736122) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 7453151213295266594824) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 981879282806980652) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601153036) (lf 8486484168583169130568) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2105583) (lf 6272559594774731063308) (lf 2105583) (lf 2105583))) (node (node (lf 1243039678052057092) (lf 116557561364532) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3557187619) (lf 900822184887795764) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568621060246) (lf 9372063005305799114848) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1040507) (lf 101165405372442) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 1026922978950807610) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 9150449851752004452406) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 1103472079396962336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 6778363941) (lf 1035944471856726100) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 828752500516749320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 9150422824656682041388) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1035944469373550668) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 136347495333899) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 954873077803057204) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1103473177297993736) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 747687705076613156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832279693) (lf 954868679756480523) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866543) (lf 1144014369366573110) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587343) (lf 134701181108260) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 999907981276201030) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 1026943867054456839) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964745) (lf 9150539929242110165056) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 7453250292487068925960) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214731785) (lf 954857684640038923) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 981879282807177260) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 1144040757645852748) (lf 1794259) (lf 1794259)) (node (lf 958549) (lf 8191246162823429537812) (lf 958549) (lf 958549))) (node (node (lf 14563860617) (lf 981884783385329718) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925142) (lf 1117009263874179124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 134702523580428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067257) (lf 8191120071929467584550) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 9371972910223507357750) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 1103489672657010736) (lf 141302345490593) (lf 141302345490593)) (lf 3260715))) (node (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (node (lf 7046733833) (lf 1144039658134208523) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 9372062987713613070400) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 882780300735184904) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3422724115) (lf 1116987274916986924) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 9372062998708729348180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 7453340372176197894166) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878685320429704) (lf 864793387331960843) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276715) (lf 1144050653250650164) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869909) (lf 134700107366420) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 1297089471455674384) (lf 1117002666804314119) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624713411) (lf 8412616119798322495546) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1103500669249847366) (lf 15504007331) (lf 15504007331)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 136348502523980) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 8486511182484352008250) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273482279) (lf 7305586267904576503816) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 1144008871808237612) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8486511190180933402696) (lf 5302214727) (lf 5302214727)) (node (lf 17181819056) (lf 7231790286609372577804) (lf 17181819056) (lf 17181819056))) (node (node (lf 14295408787) (lf 123151745187847) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 1008908577555300404) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 9372063008604333998182) (lf 1777753) (lf 1777753)) (node (lf 1007709) (lf 828753601639006240) (lf 1007709) (lf 1007709))) (node (node (lf 12684894363) (lf 1116994971229945914) (lf 12684894363) (lf 12684894363)) (node (lf 106115691405495) (lf 8043681236124437119030) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 1103486373048336416) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 7453367408067613327408) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1144030862645379156) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512067) (lf 9371846814931498893376) (lf 13490512067) (lf 13490512067)) (node (lf 1108012517094375590) (lf 6272640657369000624136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 3539327) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695945) (lf 1026940568519524428) (lf 1695945) (lf 1695945)) (node (lf 2007251) (lf 7453340366678639755276) (lf 2007251) (lf 2007251))) (node (node (lf 1499287) (lf 837769595309211702) (lf 1499287) (lf 1499287)) (node (lf 11437512780695877238806) (lf 1117002666804314164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040025) (lf 1103486371437723656) (lf 2040025) (lf 2040025)) (node (lf 14093884496544365527102) (lf 855785095276511268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282853200012) (lf 1008911878707740736) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7084410014100092207262) (lf 9150539923744552026166) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690051161) (lf 134702523793446) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178785) (lf 111063023288394) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 1035951068926492768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 8486484164185122619456) (lf 57729259970569) (lf 57729259970569)) (node (lf 15235375275) (lf 7453277314084833198088) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715085) (lf 981879286095626284) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 1116987273641558060) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 8486484175180238897236) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 999880488116797460) (lf 2007253) (lf 2007253))) (node (node (lf 14563942549) (lf 1008906381418037302) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 1035947767908483124) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 1103464382010146836) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105593) (lf 855785095410728998) (lf 2105593) (lf 2105593))) (node (node (lf 12819112095) (lf 109960491532360) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 7379562422871689527354) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191840) (lf 134701986414640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391789))) (node (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117019160754192486) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1026930672914759752) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 8191264170624869285896) (lf 1958095) (lf 1958095))) (node (node (lf 10403094675) (lf 102258474123275) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 8486529189186280128556) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834291348) (lf 9371954915616207143002) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 828752501724708890) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 102259682131975) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844155546) (lf 8043618185729653817398) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241820749) (lf 134702523662358) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 909818391173873702) (lf 3383707) (lf 3383707))) (node (node (lf 12953329823) (lf 1144024265575612488) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 981886979388571706) (lf 15235342531) (lf 15235342531)) (node (lf 57731139264549) (lf 134705073422430) (lf 57731139264549) (lf 57731139264549)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p36985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c8b5ce2b04da3c428b4d0f10519459e1c3837ea2cb16ec26b8570a2c719f43aac7590ea943c687887baa2c30cdc778826d1c41202e42f880aa2bf3e5c734c26d1cd145767b283371de51ed645187b4a2b703cc09651598112079c8a1515788d214628aac2391fd9454e0ee80cca2a300cc217514f843a091a8a6c13702191e6e2228518815f02bc3cd888310ba16628a5c06b009e01ea8a4c79b015d451e07a8180a23b019c88e514581de12b4066514381de44a625780cc8f4f220c3d3479980c602bc031879911261eb4894812ca2830f340fa508f87e6423a89fc0830ee144f64108780a277206440b83d2a2734244411513781de44d2417c8a5105d44d604582e10199209618580cc8f2b02bc3ca87991146224c3c0882500ea001421a513380de0b8c066513183a2020407d83370ee144be01c8098a25b038c164479f8f3e02ba895c737073944a619a825ca24f0a340088180a24b1e54057488d9156223435c512386da0e6a890c063007e117c03a511f80c604ca88ec0fb039e020c1b683370302440488dd0a10f71423600a80af211a1db288cc85f0fb1444e0e880812225207e449881ea22f090c1239115843e0b12415c80d1055444e1cd81811016217c3de511180aa0aec887c21f04811e5e3cb80aea21b0384187510b8f8607d2884c34507d1441e18482c4a20b018c068809500ea440e3c2878ea20303ec096428786da0a1a87fc53d02e141ee037907aa1fb0b941e247cfa1be09f43e7889ca1bf1b4c86f50fb85f60f4a87cc395079d43de0eb81d520d20dc487ac8b90ffb22ac3fe50f3a1421f0a878c8830fad43be04a90ed8fb2217c3c950eb9132204a874c0550381439e171825ca1cb1c1c871c725112e22ac45447cf91121f3a870c20507cd1dee3bd8840a0f70b8c83d502ba056172286fc6e30e0d43761449081a1021f5286dc8b9109f22ac42750d98dce1c1c19d826f079d435e17b90598ce21a7a3fdd0590ff5226644d88988f3b1e74057483b915620ea86ac5390bbd434e36c8315065d43461e7905fa0be1fea867c315065943360f283c8a19719147f650c986360e641b848b5916e22d483447a38f4622943c150c789620332862c4bd0b75430e10e8240a1731b6418a90b8a183019c3cd87c9015e19cc12a50bf851202bc84687d28fa3228c3e850bd8ba214623e3c8930f8d42ee3e1878591261e12097c065025d1dc60328770a1730cb48248370a16f22dc3fd50b581920f227f8c6d9065a419c383478d914a1e323bfc6b90e4a3fc4445473d8efe1cf2859c6d30efe41a2858c8a50fa542be10683eaa15b012c02681c08eef20ac05787770f3d42ae3cc80aea153224c41250a787e610f2852c08d214712ac06650a191261eb23b8c0af0f3204d63b887ad0269427e02a8240a13b228c3d4508580ca421283ec0af20fa1e0284dc8830f754266231842aa12f20843df5095839e04b2849c2ef06b1424645287b69043228c410508f815e1e643b88825086942364528796a1170f6c1e250898f7e07da843c0b5061d421607d9083815e1e64840c7710f5a04ba3d7c7af11061f2283fc7a911461e023e5c7c10eeb22943d1424b8eea1f2a121c243003a092a0ccc089020a066283ec8a30f2941ee10e825ca0f301bc177821d04bd41de371873b1fc61c1283ac03304813ffe0288ffea0e71cec3bfc8b50efe229e45387249fcb02240cc43c38dc63f921e0c3c3018e0f02838c7590d061d423fcc70106be04fc19183568efb1df43fc5049a0921fea113c22704521b3a3bdc77b113d41be36f8732a0db04fc1ac506b8dca192c38250698dc6413281fd03f0ff5419e44b87e991561fa23bcc8990ef2204c1e7506585ee0f3a828c7250b964144454470d8db61d7c38650638db60d8c3af8710a0c3403401a505f8efe203a82ec0550489416e375873ca0b31dfc40783d0a0af0f4419e9055901e1fce45b87f2a0a7171c41d90519156218a827c6df099e14cc2c5812509f1413638b873c8fd71fac1e887791025412e45a9049916e1f9a823c58b0e654116197900f8e4a403c3f547098da61c22821c7632075223e44786b8907b226c41e50418dde1d42426c8b7109940fe45b8894a07b03ac187503b8db61c3281cc7790fee0cf281bc89b0fd540d61f49033861a0c140665031871a1cca817c2eb053540b62e3902b9132226c43246138dba184a814c7570e1d409e37583970675409600d80310851408e110821f070140861d2837c8a370ff428d501f870e0e0280ec6f30e25201e4518806a0370e2c399501980e21bf42255017904e405644187aea02702fc0628034a0231c94439900f913622b2806c22104461b3a805c6f30e19402625e80cca00f16442e547158db61c52802c06b01ce01ea28dc08d0966121228ac51b0d8a1452801c5d30b9e1cca7fcc08d07ee3fe2800c4ad00e2118c1fa844a9fff01ac074846f00f53ff60f085d5095e16ea7fdc06b095a11a42254ff9895612127fbc725079e22a445588109feb0e3c3994ff38aae1c944268ff1916e229a7f7c22505353fb636987070c123fae44b8871915621c27f4c2b10e4a1f8c44488ae9fcf15d42ac4fe58e0e1cec7f1c8951fc322dc45a4fdf8da6195c293870a9fbb1b4c37387089fb7134c26a80349fb31b4c38486ab06593f5e38d831b07260dba382c6d30e09) (ReplayFast.packedGroup 6 0x10b2776c1610371010e02182150f5b025487682888377036c0e382cd01060554776806501f61eb4798914b0376420a3d6c2cd053e08548408288837706ec0f687ad1ef942ce850812ea14f1c9440b83d0a13f0fec1fc86cea05f40bc3c9c7931c951d1e1798747078d42563ad86f90b521d3a83bd09d025d416e3f987e6a05f059c7b250299152219c2e3501d871e2242805c0ed09914016249883711511f263e4901502593e961388fa49fdf1c041ae4809a16220221adc7c9202a3e021aac3550d8e0d6a7f3c03901291e6603787989f3b074c842473d8e2e1cf27c7c2dd21813e260e790f6850f020c1434ecd85b644c245bc4a1214d22ce38b90b2916301fc88243c38e2e0f0a457c6db201522b636d901c915707248ad48a580e24512451c07f225d226e38d90b891271c6c864489180b20902447c71720ed222638b905a80eb018c03a455b8e32156a2abc7190aad182e36a860a8c1b1b5430641818102060204cc07f01310a260418288830702040c141878102061a21cc069087110de0348436812b01fc04a447d810a11f221ac069086910f6034843c887701a421d425580ce0952098c065026104ce0328132825b0194096409780fe025a198c6d906610cbe36c832e86671b6419944f18dae13c2277c6d709dd13b636b84ec865b1b64196428d81060a32383c6d30e0d1ce638b873886df1c6c1b7455d8e3215722acc7190ab1221e38c8fe686eb1c6c1ba43738e360dca1b8c71b06e11c2e369870a89d71b5c275473b8e2e1cea39fc7170e7d0a2e041828a830b02040c2460f8daa183a303c6d50c0d182636a8608910b1b6c76648839136223a3fbc89b0fed21ce44d887290ff22ac4484833915620ca3efc8ab0fbd17a644985e88edf224c3b748479126211a3d2c8930f4921a645191248ed7228c3b5482d914621fa40cc8a31059205e40c8816900b206440247f190321fc23f2c8190fc9219e434886690ab21a442a484190d2210241bc869106d21ee444887a906b222441a4875911221d23b9c8b70ee52036406888690c32034430484b901a212a42fc85f11092176441885c9093220c42447c591061f123b6c8a50ed92076452881c8e4b22cc39248a991621c92448c8a90e49222e457872490db22b439246b991221ae23b9c88b0d7117a643685e8802b1dcc00a476f8ede00523b6c76d00291dae3b5801487370db40e882d707353e0607d806521293dfe0e382fe9eef01bc8734f298db2433a78cc08b205d3c4e36d9028890b0234242409f810e027a30ac6dd0c290976037825c84cb01bc132426180de098212fc06f04bd098e03782628537022c14d4ef781163fba27cc6df09f1112e038844a8c331b7430c46178dba185a27fc6df09fd13ee36f84fa89ef1b7c27b44fd8dbe13f203dc06b00f51c3e36d870e8e271b6c38947118db61c42779c6f10e193bc602790049cdf1d6c39947a985e6431a0ddc06b093a03341798f81094e1ea209ac13503763dc47ce8e6f02aa3eaa3ecc0831d6e3b1c15080f51de506ee09a81bb1e223d6c7c2808103a20db416d8217051a1f6442f87bd1f2e0bfc0a58eca85ff02048a341bb83760bfc75fd1711ea939a62fc80348fc71fb43dbc8890fc50bfe0dd81351cd20bfc3db8e2b84da38aa3dbc7b71d7e052c8af42ff85a2392c7858f2101b207441b683cd05fd1ede168821701ea1eda75fc26d1c2d0bfe17f81f49cd306ec09a8ebf02a239a2767c38b05813afe09a81511ec91e4e13c8f7e837704d40dd8f111eb63e1416d82170f6e03d40a48eca837704d43c98ebf1d9d06e60dd873103713b3e0aa8f889d9b14ec8054ebf9d7e05547894ebf842e0b443db80f502aa052476647b7810607441b6916903011e4e0aa8f6485ff020c3e287c1110622943eb87b7224d04d609a82ff1ee23e7478c8f8f1dee0b3c04082171de23ca406d8f771d7e0a8414487d910be1e4c04a80411d9e05847d54f779e3203ec0e780811eee1eee02580dd0f753dde10b82cf00ce4372778c1671f550bfe17f8f111eb63e1488e8ef09de70a2c3ec885f0f7a06023d6c4a50f5311a47bb42ffa13e0bfc7878eef03a243bc3d488a30f7e1eb479187d381b645023d6c1671f110bfe17f8ee30fa61eb406d8efc8f5b0cdc0ea87d31dfa0f3488588931e26019c3d6915b1dcf058476147d382ce3c4a17fc21701060b440e8836d051a1f543e98893114a1eb43e088092202036c773833705fe448a773cef302ce3b9a880c1d121de3bcc0b391411dcd43be0e88067066e440284fcf551e163bb40e8909f21de036c7908eed01f60db404182d105160bf4889816722b943be07d908180ca420284fcf551dda03ec03281d106da020c0c087b90f6e224c45287ad0f8244048ae816722823c8209ac13522dd1eee043829d013d04d609a90ef1eb63d547858eed01060db40e880fb03020db404182d10f76220c3eb828d0516084410a829d213e3cc2877d16122e645aa09ad16f026a45847ad8f551c963c2c75b82d101060db406c8039054243bc1454135a2da45bc04081d122e63d6c7aa8e4b1dda3adc168836d00c603ec1508135051545ce0e8808100ce0b6c8b98f851de20db410b80fb051a04d609a87d4a2e70b6c03381d1010245c41b68217051a1f5444987ad04da4404710517184da395a8b7cf711f3a39be1368e6ea2db)) (q (ReplayFast.packedGroup 6 0x1cca4e7c5ed0cc125a61c885810d422a0c1c4819306fa1b04190873312d21da41cb89cea25f0204041912ea30f08341f3517587220df2432c125146a148c0878865021e049451a8523232a461c52585c70b1a465c44b87fd107613b435b8081010645d28c8c5852321465e3508a83024a28d42919182a32b461c26b8a4aa3271c0409f85330a2d46460c9856ca31f107c309518d8b22156a8c5c081010a132c268855d14954626420889f0e11461e0408085222613344289185907a13b28bac58506ea45d42b651838dc61c228c0c2eb078945fe44b8708a2fb1d9c399486590c6219441d889909da1aa438446a18eb21a828bdc32f126145e62f885ef006945de0f885cca2eb064c4cd5173832645c626b856c8d431a8452e85a922e120961818824a2e319f4790516d870e1cca889c5772225446e34586892235451634580cc841743ac1e841fd841607f406648ef8a3e1c22401c12509f11a8e04080850ae616042c391708d431a8439186a311de200c42a8081010a162c2c2917091df45b453586a10df202040418a1d0cde23bc2f6867d0ea2198c1c88295228945c65259113146945be1c883d0a2db45043505161852a198a351c6a10d4629ac8a0c66b14391a8e35086dd0e660e3c477866f14391a86040807f01061a842b9857b146a1b7c399838f071224c4477899b062a0dd48b088008d4345043508a4b0d46266c1c487330d7e064c2d8856ca2d705940de51698e4a1a9438451618f6e08d4159515f8bda1852351c6a30e360204041893122bb229c18a90b706e9451e2d887529dc7438c38246a38db224c2350c71922821be404080850d46444c2ad855d146a163435086df0ea61ccc1c88ee3228d1a8e040808310ae213440288a70d461b441ba873322b70e244cd5153852a0dea8a3c08101060e248a2c37313354506040808500fe162c2c28a35149628748898853106a125a898c67d0ea144be4989127862a0dd22a2c5450e19449687187088e971d2c1be512391321c2288ec4af2237131c0665113899a1572866c2eb06f2433278dc085094621a277cc01b04810e761b6839c9dcb01641234ee19dc2073c77c4ee19dca3b840eb8f1a9dcb07540e881d91dc93be60e981d11df1442e0f080ed2251441603288b7202e04b2881c04100ca034c04a88ab213a1e2a880c6dd048d43de2f98660a1e716240e150ef807e114c21b90eda27a01d2873c5af09ae15aa72bc0951cae07da001c78d2162000a86ec1b10e65433e1c483809cd317ec73450c1895a112a004d0c10011432626784f6a1831a6c332508985ca03ac1ed830ea10313342ab50778ece0f9a817c06d03d20332804c3df0e653f5637c875b0b521d4a7e6c0751f8f440c04b46998d321cca7d2c1b103661a72349c6930e9d3e8e1eb83be9f4317b43094f9f8cfa1992787c3c5078e0e247874f9780da454a7c9c2d921553d6e3ae87509e5707b41df4f2386da0b5c3da87d11e4600441464f2386da07440c04f0f86420e0277ec3a301991a7634e87329d5b0b947564eed83da3882773c5f30ccd3ac61f784349d5b07b48a14135871e0b1a004c13500123e5a3d4c1e900da1ea272fc1f7012e395e3c687c09c5715fc3924e2185e640223d3c5ed0ccd163e3d2878e8013002486481358f4e04d47ad858f1dda397a3d6c7b50305163e0b38e5e826b1e9c09a80091dfa163c71582cf1e1e3ac410b8ee701b601043d6458f84da163a70bc31506dd382e794904906dd163e2c78f231cad163e2c78ead1e46382c71080410296385a756c58f042e07c41678f2b1d5a3e460a581b88b1f085c16780671e4603ec0e3808101b6382c1508289205e0da42c74f2382c23c8a795c0db0f593c8e0f881b88f5b0a843d64efd80123c8c77e81671c553c8e0048f2b1e46059c8b84e838f02427476340099e1600247aa47a78f4e3a0c7ad8e5f9f4a397a7c2c033048d3c4619687e91ddf20441e74ec3825e405400a4ebf895a1322741c7a71d7e1e9c7618e828b1f1f542c790a1066a3e02771d0b7114d3b2e1fa84289d9300cc2154ec384da09bc74047bb913604523d3c0dd00961eec7ad8f111f0a019c10b808102c205b47658fa301ea3ffc03d8f9f08d2012427487a71f411eee02580dd0f763c3c0b38f23038e05840b681551d923e4c77780f51d8601ea76dd0f3025d3b0e23790771f211eee1668e83042e3b6c0b38efd02c2055476187bb1dc603cc14481c921013b6e741821700ce020c02580dd04de3ffc03d816102da11a476d8fd51f8e43047e64e8380123c2a73fc4e9022d39e643490888faf04bc88d81828b1f071c3ea87d72162428484d87c50f2e060c0fb81f50b1e0f2c73f83c10e9a3a0c253812f1cf214447105077809213a408b90770f41430602484e901ea1e9e1f781170f4e0052795c00904de3cac86090c984de3efa860c26f04da059c74050b986d20efa817c18121e20a32790c6f90e9d3b1e0e780fb025d3ade40b87248fb3010404a47938482088c33341bb8e9a0bcc1e34043a0221832004c135205e3c843c980091ec9000e04a8003051100260dd8161059a036c75b82a10086071c0418ec70fb203d402080950f1e1e2c3c887a50f6a1f443e28117022a060c14481f7099a15dc79480090fce21a4426858f0aad06ee04380dd03751ae63be86b89efb038c04f4f3187ea) (q (ReplayFast.packedGroup 6 0x15d426684ed1082227c7ee48c78b52177a3c9c08d011619b44b247158b221562154c2a90256021c044920f0f261c544a788c70e521cac4b8494f8e2a1b4c05d904f05521c6c09580bd011a021c045808907220efc1c68205129606e40df810f0ae616144e1895512be253c4ad84cd0a4613b442088a90cd625963d3896493871b4c38d808d01160c6c37389c3122e249448e84cd0a4613b441c87730bc2199a4e1c6e706360cbc82d833c930b284c2918a08918f231c1c690e092e306fc0a381c0918f0234369904f0e36021c0458985118e0e3c16282c712960bdc1178de912e23ae47d58de10e660f3c2b988111fee1fa42468f29121d26b64aa852312bd25c64dc85231385252e04380890b12081c0df48c7930a413c4a588c71372148c29289c3098626b2463c6e70636021c0458089072625c47c38eb9067a07c43fa87f703721fa4409810f079e0cbc15088c69297413c4aa85230a4a257c261894a9bd337a429189b9072625526f4c9c30726257a4c2c08b01123c547c5836d1f5925c6373831b0726415a38ac0bb0f26483c15480bd130a1cac1c7838d077e1c523c9c087011205447c84715811a021c00c808b0e2a25c44eb88f707263e1c75c82a50f263cfa4c2c0bb241e413c154871b017a02340438089130a07c4102814702a20efc0e087290ae61c545118971147a275c36b83931d723eac1e8848d1d6d2616907904f010e02240dc81bf021e052c39485730b0a1c545118a51147a24e4266808d0116434c3f78841120313bc20887a714e50aa60438089241e0aa40a581471202268c38a87290e5606fa480c2a9028e043c827898b1286021c04486e7120206fc2b985850b12263c4c984cd0a464622480c0bb055224044a186e70626043c827898b025602f41c6832f077e25e43f387f10fe6228419e8fdd072e148c90142a9a41e413c4c586d71286021c04580890372054410389930af62614395838f119e1c544d185231fba3aec7c58de9112e0aa443f4985810e02240e087290b0a26144c787191f7a1c544d14fbd8af61b5c04680870a463f7475d8fbd112e123443f520f810e02240a681530371483644188baa4170e2c18483eaa30b148c266918510d948264fa84eaa40f1b4c382889710e221fc35686088ec71bcc388c53f0ec61c42902c8a10e0d480e4c98fd513514806174822504bd47fe890907f025947f617191f8a3f7015c04f422b845608b436751f9843a097a8fbc38f1ef947d607583e1061d47ce313843aa3e302142508868a3df09e47b551ed85b6076485540e181c20ae404f51eb8dd21cea8f4c0eb23cf077c06651e581d6478e0f080cca3c30b8415b821f053522d645a88949fd73fac38351df887e00d28ecc06d23b14776373870493bb47744ee840f14294776208840b13dd476e36990e31fb943b68768434a3b301c428a434189761d3a19cc3390d560d028ebc2e5077d39fe0248e7ea3ab022c17580cca3a73fe475150dd836643723d1c45d09d21e8c03a51d181e603ec74747a38f46045a841c0652105473e0e790b30f7206028e6c05d0069472e3ad874ea3930b3410a829f0511471e2538621086d471606580b904be007403d517b896645ea8e1c1e506f20bac1df51c186f23c628dfc52d0a6a10a28dec0e1013d46ee81b8812a3730e7c190837aa36f0e647ee8fe3209946d675683eaa367178c304454b8a9616242ef51b18ec61cca8d7c5870e6529f62c384f694bb1d7c3874495a35e125453e875f14b928d63358a34a35f125429f8a7ca35b0bac1e3518b89a213da8a0c6db228145ee1fe844a88631ad43064427884e007c21851418ebe1cca541c05714d70fdc2144a5d892a22bc53e4a1d86261fc419649f5908222a24b4c1f10bbd1a8e2c885750b911a862c184d109f1125635188970d422a0c86f84950ca629aa351c49514d645043508a830da61c5c43f89f514ba1d9442786a30ffa287439986df12d127d64fa86a115061b4c8adc71710fd44be41d88710c0e1acc2754a4b8afe28d6208849891df133c29684f8892b125452e876511de225c427849514ba1a8c36e873311de225c3fe8a1da25e456a498c39506e5219636e919c892b12542028fa0892b219447788971066213c24a8a350af6148c41d84eb0d6e1fa42f68615045e0cb449844958d422a0c040808500fe27d48c5918d1496160c27e8405092a28724fac57d143923be47789f50d422a0c371917b14ba149c38451ab827e46a6380851ca34f1c041ab48ef8d422a0c37188ef22f6297443286a115061b8c3848523146a469620f91a3899e13ea8bdc4c322f5466e1898397067945ee3508a830dc627d48bd870887f31b2430a861300ba0fe4214517b90ca147c2928a350b0e266e26784f890cb21940928969946a15fc50e4865821e219452e8969149645ec498919b133644bc8d0c7ff206e434a8cdc5890712466c51a919f8dbe46763b28732a3371a8454186e30102021488984cd10a240dc44c883d06661c1c277822f0c02101430c8a6aa32b1c0409f8356a2f725a4525810f0d422a0c369871701020214453886d109a40dc2ae86b722f525a626b919510ca25a452e5199852a407a4b4c5810d422a0c3698717114e42dc897899b12d2064c45991978b1a15b28c4d18909d9465626b886514ba16042cf856d228229ac36e87650346) (ReplayFast.packedGroup 6 0x3b5e44b87e924313b5644b883b09e1384670892c300d601c470a8ed71db2118476a85d12522298432592ca9c23113406280b31c22116422b8edd1dbe17442644e11a522384270cc6f30a6e1d8481d4e1180d601bc7088e1925864b245308e1b0c4a4b2e3288a5b24e62962964c06d00d6175429c8170a58f1dec38252c5904e42a480a90ab001604ba961c5bd25694b062f58614a57f1b243618518a5074a0c72852bd871645f295dc5e30c0d48f63b3923ca5731fa419952b7a56e117c2298fb8a56f3ec422c8fb4a56b1134959c0c501661322958c6dd0e6549ce37e9272a55f1b8c39c52ad8dfa17cc32146418dee1902955c39520d14aa61c483c4a54f1be494752a5912e4a8e3f4832ca54308e4794529f8ece40c22c7c0970b1e045a945cf1325154a762bd85c8a5030e24940476386ca1d8a913c66d244d4a6e2ba873ca5331e04410843486c31bd41b08710a0871bcc8214f1186263c42877c3ef21dd4a5e4818239138d4a56038806d0a314a4e90f832ca51b0314060807100da4a342dd52918a7e1bcc386528f80e201b42678518a51b135c28c47c98f920952945c0c3018201bc03683550dea0d64388832107894a261cb8889250f0f3c942c817117d4a0e1338e62a50316140c981bc8c8301c403786830c8138d61378e34a4ff19f434f527d874a0e141f4527b8b0a1cca93cc06f00da0ed493bc32106b93c4e3778f12a4eb09b41348f3aa4e701c403792718bd618fa937c06f00da0eac1aa526d8ac21212935c65d0cbe18ea934c32124cf0e1c1be52658b0a070a931c3ef089e10d2809d0130895498625d844aa4bf17cc334525d8eb21a4a92dc68f24b317cc31d525787ee121292ac6fb0ea115962b28fe4a4a70e942d88fe4a4a315540c3512b83b20b7c895524f80ca075c3ce524d8ace146a925c2d504a949260ea812c8faf073c07d87d6a48f037403d47db85121f6c4068676a48b109402c8616a48705ec1b851b9870a46e2920c06f04be00ac066523f912e21c4303523d870a1cca91dc6830dee1d3a91cc6e50e0948de38086cea46319ac918501b8ed2406a91ac6b5066148ce09f8701243648ca908c6a90d564842919c4d70ad645ec28e5231881a1944303522f83be475290bc6e30e09139635984e50c194816029809ea31317ac3094837906e21da535c6150c2601745354f438bda0a3c3314f41911620d424d4f398e02144a77fc5750b22155a773c41b084600d2759c66d046e0bec15a4a51872e0f424c5c08d01163b9a480c6d9240923be7218f6108a63d8a461c2511ed51e4e2f58479888a18fa0bfcf15012105f643690370659024e43f86af09d90246048918913461b4c4a188cf11de0aa44c28993242e024c44b887f0e2e3ae44d440938af615d44c58f87131d02463c9918912023d045118f8714a223dc461808d010e01f400c808b005602243d38a731272092411d8eff1d663d0c79c817d02fe024c0488283050a11e2838c6f720e13d0648087932312023404587a7144628f447b802d003200ac539842f048a104411b8f40a44f08dc307518992021d8a4d6c5e30daa1dfa4afc08d0112243e2c2856e919700ac12e479391961e4c4c2895f123a243a4aac84109d51e4e4658793123b162c1c692268f271e4c2de890f86361b4c38d808701120e3410281bf037215cc2c2810f121e0cbc3f88725122f19bc48e47938b7a1b4c38d808701121e4c1c68917135a25542bd88a9108208140df81b90b0a043c8c4522d8ce21cea915c67b0d3d486e29e8516922f021c044858b071a486a480c3651202245c78a88caa4530e447ea52278dbe45f2471c08d0116489a46fc32f11b31fc445087089197232c373838d130a487447188d90af6148c3848897107608140438089037e06e42c2810f2406237a913c66b0f4e23aa912c0870032022c0158247058d488e043808b05894886304921f90ea1fb278ac38b1e294866189832e922f0d9448082a9122e250c1c689851326485c90e88972432262a90ec0870112162c90dc125038126161c680870112261290cc83b071a23bc369857b0a4621fc04380890e321abc4c784ed0b0a043c0e052178dce3f747ef87070a3e148c4be864d13162674267908d8dfa1e6a477c08d011619b43d3899688f7161c477447988f211ec846491786ca245c48052158da60e641e152138c9a194c5365205a01e3ca28c2c8970fd23ca250cc235046e24b24c2c589041a06fa48ec08d011619b450c4917871a021c0448205129606e40df810f024a15cc2c2890f21a61fbc3f88841122e261450492031419245e38d86d32409243e38d86d3124a243c48b891d0cde4612902c66f0e49480e26684eca31313b4266895a9f0f02340448583240924064d18901240646247c388f6a313023400c808b00560a743d382449203021c044918911ee480c2b9858b0b0a28f45118a510dae484c480810f040a06e2480c4cd011a022c48052138cde1c6c4fa521189da0cbc907c7f1108548162688570a4070e340438089040a06fa8c4c38d220f021c04582c6a0af14fc4565039911621d43034fbd858e3eae00c802b048d3e4619e8f8b92ca1c1a7c3c7311e2b021c045910694331e9c50c4ebb8e3621fa75cc08d01163e7a4b8c6e712e13ade81c88ba9bd3259419e49c38fe248124b8c33d0e1225963be88a0929f)))) (q (q (ReplayFast.packedGroup 6 0xf4a99dc6510ba545563299154a673007c1235337860e0b228d8c6db2361449e89390491e514cd641282c8a66722d43845331872a309a76bced71fb94cbe1058fdca65b226486f532ba06e0cba994c6d30dae2d5a993c1db01994c9643f889721bd4c8e1af8354a6430e5444d531f912e485a483c0b3120d4c762908523194d4c6e28f91d8a6331bcc3675317912e1c1298ac0b313c54c4e23392aca6230e6444990f50e754c3e27686b7065d457638d915ca61b1c5c3719124a617438c385530986ce379a983c5210a462cfa8dbc6eb236d395e0698e56a54f1914953523389ae48ca929c1e724a5230e32688c2a3db019c8f6510583ae44121cec2d707393e2638b8f889c43021c7104e2d81ea38b2928c1d324a1152e103854aa3e7129c8f951e985ca47a2463c75b118d473e07d91cea31b15d48c6428785ae0a1a45bc069116d22c601c88b087871b4c1e150078aea401a966c1e725990af623d82bca4171d9c9055305872e22220ddc1ed037545ce2c291729157019445548a381a2228a810c38520414bb63ae92ec8acb079c2b24e618eae3982471c66f11c54c0e3ac923aa48f012c92350418eae410277bc2e91ded4c060c992ff8ada1b341c050c98a5e432297ec0810106449a97dc4bd25f30bb406652f78e2e222a97ac23b05654bce0878332a5e3064c96a52ef843a0972976c3ab24a94bae29e8514a5d3192411b866d23654b9e1718262a1db00bc00d82468f2b1e54000800f21d93d6e37c8f5aa5cb0e241bd52e3843a0982970c6cd06b110e61f78438a5bf12f40f6874d0b75492e10b924aa5bb16c48b852db8eb61d4a96cc6ff0bd618ea96bccf3082233522b2c10b0ac9388603580dd1c41091610f8244a5ab13442b652d38bee00d2968c3c9078e0e141c052cf83ca0de41758347020a0efc86681591fca135c92986f90a254b3625a85670b754b2e2c4838f23394b2637e863aa5870a5416052b785c6097a95ac66b0c0d4a9e37285e3247e1c1a93cc3130efd49de3358feca43f162c27e51bf8aee13342754e81912e15dc2668e80a1671ce47f18708a10b043c23d501d8ef21c2a804c67b25593f4e35f86bb0a393f4612086169db71d643a74e4d83ee07240798eda8cf319e41eb8e4c816702cc2268539256520663c5881908f93a0641d84ea857b01b40388515018a030435092a70b7502ce15e810f00da01ac0b8844d018a02cc74084c89f9f1d643994fc990ce20527d8c6c50d9a0d727bdc1c91ef303cc0974edf839a07da76cc1d7025d3b4e7fc8ed18d4210a2745c1d702593a062ea91d89cfb117c6f84e7b89c2045a73bc08f037139d6036806b02dd39ce39681c29cd703cc85945db8bb2176a732c0d703ed398e0e481f69cbb010406980969c9b1cd41e34e2f8b16266a716c041022d385608b87a50f71384e24480968b1f0104069858e857b38bc716807100d60af47328e66857b38bc15e807100d6384c0b28e148bb7176c3994e1b80e201bc37e863e9c2738b47178e13057928162268a049c27386c035845102ca384a70dc06b02ca386a717ce4d08be38bc71682bd00e24adc03881651db1396637e851c9c9b01c47168e2f1f620af40b28ed09c5f38b403892b7057a38b4229845902ca3b4a716c2bd089a009c00b80c5016646fc26443e387c64022711c823105f20bc23e4e11871e4ac23bdc77b0e153836038806d0d921b0c28e48ed8fe20cca448c6cd0d8e147215ec2bd0b1a476227ac70707bf419c19742bd9c224ad473583df11223834226845308ae13d447684590eca1ccc0378025057a3d34707c2691f0513d627a85cf1f91383673583df1122115c22c806f1f0609b47d34e09a43e183a476cedf1be5224673583df00e201bc4768f7904e23f4215ec2bd112123b61ef8461256a384473588ed0b9e1d940388df90e6601c40378f7b04d23a047a44e0784fe3f5a476c0711f9e11847e945d3916a437a27ac027002e13d421443dfa56a39ac8ec806d00d617540bb92b51c2239ac8ec844d00e201ac013801707be174c22a845b1ce6049421445d387be11342e985cf00e201ac4768e0d203a4214704844f1c0d38360358edf210a383a476c06f00d639441ef807100d6383473e844d1dbe400c03f85d500da01ac0308e231c5e07240698e2d0d363a2c16e84a70c4e23b2716c06b1cc601ac2ea8e2f01a6068c716859f1ff13836038806b1cfa113c73b48eda1064b14009843c87bf01c40358e7b1cea01ac2e785d3089a351c8428e0d004e005c2158e870b9e174c93b838f00d6173c2e992771a8e030c05988ed07be0c3c72e48ed80de01ac72680711cf61894061802511da0a8472c8389053523b693988eca4ef01ac6a38732a10b005c8fb8732a03b01c40358d471a86113c6a04a7d899e29f2740c02520393976038806b1cb93986377903a9c5b01bc036806b08aa388c7288e2f1d0238b416781c9010a127c84243df80e201ac80183df1cbb398c72e84551cc13b7e01380170dbe1b742164e6ba56a38440358edf0ba20594735520383260c841be4a0593ba28142068a2c9f6f1bec93c4fb38aee480a76fd2b51c223b7c22980710ba23eca76fd2b51c22174476f48d991b2434a7d9c1651f6d3b7e226852d1dbe05947d94e659cda11447324e759cea11447434edf804e005c2144edd872a25744c8870124ed) (ReplayFast.packedGroup 6 0x14bc4cd54df86261bac44154dd8fbe2042a6dc23b224953663ac868326063ab434f54d78eb21d42a6ac75924a945fe373917ea9a709fc158520fa41e13baa68c411081e31f2a5fc75f297d533e11d94caa9230e24a48540b8476502aa66c17b0379532e11c8a9ea993178c44650638a7e418aa63c23b298b0bec15854c38ebe1bc4a60c3630e1d52fe3798531207552f635488868a7714ec38954bb880a1832a5cc57b15c552de98294b5a0964eea9aac23b26aa0acaa59c40f237d52c60a58151037952be2078b34a95b153438654ab8a2e146425c85baa953184c02e8240a94f1c247f1873aa94b1bdc3a854a389b24e3a986c6d3261922163af8884a9431364367537d88ee4df2a4fc775104552764268558a937102c2909053a0a646faa4cc851107a46faa4bc6b72881525606f949380ae0702a48c5852281523e2059208a91b3b9c309507580ba41d421451ad870246b41be516b82d645aaa45c2fd05f24522a44c57d0af62d0aa43c87f11721ce2049c57b0b8e218c41d8092a90b21fc45c873ea907227443d862aa90316342e3547f8bd651d2a1ec17b287911e637e8478a8fb0bc412e5475888a4b229f3d3e728e9512637c9448907f148420584eb092620d441f547b881646fa816d02d0e1151e6266888681bf06f40e080df013d51de09f8feea8eb51d42be8575196151d6659857919b551ce3549208a2d331e42be8c88a24b45a43f8832d0d621aac8924715899a1c52a37c64d28dd51c62d89172a8df195c646546d99d6149c648546b979e14845d3546986261b9c19d5463a8c63142a33c6e516e9519617d83cea60f4c1c59f8b690a422d5a983d465260e149c59b5465967614945a854638a4e30caa30cbb90a4a2e82a2fc0890042514aa2ed44f06f5516e37186e70dca2f6aa2cc1df0379515e369930aa8ab15f42ba8b44a8a70df41bf808b289d5146044808b06fd513e19383290069513604480870381411636c9044a2d322848b4544b86f6196c36747cb822e1f2c0fb54498eba0e943a954478dba3f3aa22c58b2191510e10483e8a7f704949fd5287a50e1ceaa20c235065950fe178863e8abb05ec2ae5355a6aa1f82a1ec1f1037950ee19083b506f950e611a93baa7331b9c9cc53ed8e324fb29e0c5eb0c2d4cae3ab93c091bf4cac35286b111bd50de86f94359fda225c35a92a2a5271aac949543391423f72a18c3910ef150be2be8575197d50b6171869ea857340c2ba8d0ea8532d1c2bc8b5aa6571b4c99554278da64492a12c6b71dfd508e663857919f13b8e3698ee2a8431b2c1bd502ba0561c22a0dd03710e60cc4a0d860ca83f160c26884f70d420fdc02d842aa6574e6443686ab2655507629984f8a837101408784fca8330c841d8837aa82f151c27c45c5872e505c2e285bf07a24a144445417872e3f749c488950b823f8444454159a2215f46695413a0d245d60bd9174943b1b6450e5411872e3fdaa07c2fb1fed503667292e915c9502e81b93ba95c72b8c2ba8ae4a8131b6443f47798ef21c1aa03c321070550161cb8f10a80719b443f495592aa21daa00c5770afe32fa9ffc5770afe2d129fec85f10514fee10281c2a7f3097432153f78fe24fa29fac66b082248229f9c521081e13aa9f8c5770afe33129f7c6e527314fb62669208a2ff0c4c446917ea7d7104489753e98d560cb29f3c5770afe15ec65e53e58a462f2a9f1c6c70d9618ea0bec6d902f94f862bf888a832b06541dc856d0d8a1d4a9efc1f122dd432e2f186e521954f7618986ed0ee54f6e2918b66a7b31c5c3719398a7af17841178614915f14fc45753d5a2f6144a904c6d724114f4e11d92a5a54a3f729dac38903264ed29e8c7170e494f3e26b93cd8e0204fc28b53cb8e0204fc90d53c985ee3fda9e3c5251fb94f1637e84450a254f0e26b8512a7831bbc3a753bf8dda1b5432290e4a7431b949d053bd84764eee189832ca60316141c4930091db23b439253b984760cca7e8c033003e3f429dbc0ef061d4ed62b686bf0e65287650e8724a7670e14190839f06f94ec608792109fa3100c1fb8fd0a75f21dc43c87f110824ea69d48330a75b0bdc16053ab8a464842987c64524714846908930ea7531adc277531fa25e4c7a9d3c391079d4e9626f81970ad94e8e11c91b2a7431914383539f8fde1fc442087250d5e13ba9cec66b254d4e6e1da86fb0ea54e6636c912493eb27d4278539786420ecc1bd5011a0221822952c31325494e560468fdb09ee13e41fb812100694e4e06483c6a7231aa4826538f8df21b3a891c7ff0dc6448a9c6c6d30daa2dba9c5c0b313f126ae05989aaa7130e5c99753878da61b6449a538583ca0f129c1c0e900f54e061898330a6ff04fc975537d82f6444a9bdc6b706594de637583970e754dde0fc80cca6eb05ec0e0537390aa22f439c53718dfa190a824d0491c2d4dbe1ca90df207e385a9b6c84110ed4dae37b8642a6d30fdc3095367845a087c30a532da65a22ea9b2c4db00694d8e825873aa61f1c2444b87e910764c3a9b0d2a50e154c9638b9324a6bf225c383535d912e1c2a9adc5eb26ad4d664fa84eea6af1bc431d5355a06e0cca9a9c7e706594d4695c8896a69f133477f534d806a0ca49a5c4db0d9d4d260828514a68f44bc44b53458d9245329a1c1432683136c086533f8b22174a99ed2192376)) (q (ReplayFast.packedGroup 6 0xd9a0c4c189037a0774086519b8dd6466aabecc2f07262f72abdc39507a155e642987b7055d55de8258f28aaeb51948dd8f28aae717b44e78667043e556247ec5ed11fa184a82dd3bb20b6466aab8c18d0ad9054e42181210712063c0868153037955be33d89ceaadb2e745d08523174d5506aa0869e9bd31b8c6f49182aad71bfca5386ce972f55745cb5569872a2de293ac03b00e926664cc8e3724ea3cba13ec23504f9559e2938bf0aacb08d4794556398ae0e54607410786b2041c367555b83da1452aa5c701269523f647e954aaab3199c340829aaa97552c02b9550aaab2b342918acaaaa317b4333910f0c29529e19194a6aa6301bc06195309efb015c7be554f95a22bec2908aea9cb7135caa649999332396aaa5d15f05761844aa4d54b0cc5550625884c8a94f0c9401a546f895e1322a36c2f104bd4c6637194a6a1671b8c85951818d5213aa7ecc57d0b992e5e5f68399172d3e9e0c885709f3315ec2be8cba9e4b1b5caa8499984e6099c72148fda09e2a0a195c18d03f206f2081c38f0cfe19ecaa58293051e022c13f92ff0bda0a74081861505762214195825f0c2a08bc30986711e4a3e6447e95452092267c32689989e4b55047cc432b8c261b74a99832b1e4a3e667738c631f0713140664f258a3e03042dd91d886570cac3094ed59cda3e6c1368f6a98c7062408e81f9037128fe51f8a870a462992195cc63065601ac03c816102ce3b9c066818903713b0638084db064a1b3a631c46d1f810cae226846d1d81040e36e838f2a6619fc33d954b05260a3c97f85ed020645042c5861307f2097c81284c9016a46047f2954f06564c62081c6dd071e040c2c595489087162c7ed8035024213e2081c6dd071e54cc33f867b2a960a4c147867125fe17b4309861507f20aec12f805d08520fd4117827f0206210ca31888f260e318c76a90491842303c2908bf89dab51bc82485250a462fd2631d307111e518c13f84c9016a46042dd8f3906ce5554aae8fae90874f9c8f0822f204a101476a8843099202d407691810b763f940dc810f18c63e0c792955906cd3e0e9f38f8298c71b8c6314f839f3231a2421c843195e193c68f4843a8de210c8df864d1a11210e42188410fe2227c7ec8b6b1fbe2d02793c1c3038207e47f24ed59f063e9c7ff826d1d0d040e12f805d08520fd48f0851f080a09fc7ff84c9016a03b48c085bb23560d9caa9810298c71c2476a946e82070d9c0818f9b1f5e3c9c1e68c62a0d71634996488fa0d6223ca365559827e4f3428a84d908953fbe96f85bb03d63fba836c13b02e13a06380906c8207040c7405557827e0d528aec6d922b951aea358bbeaaab4dbc1e1839728c2148c5be5463a8c630f462b852118d1518ea3185250a4630da835ccaf19ee148468b488f8a4a148c65141038206223c45c87fd20d62efc7eb8c0e911f4de444795378dd22f62835c7fd107646fc60c8fd7178d223e9bc955b0e75040e90b8103111d3e66aab95369d035554aab9559242e225c41d91bf171e48545f24c6398ee31d461f8c5918c63a048354f259f5a3e641e68f24aac30e541b74e5b9eb249d472d479580d21e52aafcbe307322e32aaec3972ab70e545c35559971a48545f1555798c216446345555a7ce4cb4a9b8c68aa4b1fdc45d4103aa4a225c1ca883b16fa46fc5bf41018202040c367537784064ddaaa9d3691eb209c472d40938dae024aaa8c57f22b9553e37a83630e260d54387814d02a61ca40de4ec19d0e22c4760554d8b0a15aa824cf29072a4122aa5c38f0bda1b7433384b70c260fdc24285852a931a5c39955478c9a296aaa2c9d32a8719344e65541950e1934540553f8b1a48caa9ed18521bd52d6a5a9378aa7729844ae88c314b523f647e893b120624bc1ca91eb117622643fb953b11f254c41b189350c9a519aa9dc31b2a73094481355379896318462b949b18794d8618a852326c154d636e95338b124672a98c06d01820f141aa552f813606faa96c4df0ad954ae2928b58a8cf1c1c86f9466a9df0e4c788536984de09e472152ff871e17b414a866329de4da40c9858525fe0dfc179874d03da3c3a9b4c5ed052a198c33384b726d21212996d32d255d54a63e887beaa4f026c1625525872e223aa77c6dd29de0a542f686670cc612dca8f838f011a12140138efd06fe062ca91c68101993bf61d08efcaa43062c1bf501b8b12406aa8fc38f01360c1c162551d802e009c0358071085e11d2a4ec4cd0aee5272a8dc6fd0c795466704832ca86f08eca1b5517960a08ec5b955158b120e248ce551385ca0f1aa88d4d920e1543e1da9070aa1b0e5c1e754fd882253f2a78c10f29e1542e2d49302aa1314e410388c6aa0f168c8c855058b3e45ca9bdc7f126f55276a4e88a6aa074a1439d5501aa0215dc2bc8cb8aa0333842bf8cc2a9ff0e241dc818b06f953f62078c82a9f7103432a9226a9f30edc3458750a9ef1d6c88d874ea9eb162c27c54f38ece0fa2a75c31329d64e62a78c08f038553be2c2923ca9db1d9c81983eaa9d7147c27c94e9821e4112949d2930c114b4e37e86cf0bea4b4aa5dc66d2975536e36a866d29b5539e36a94daa9cb1334a09c897112a213c7f094130ab14cce3719332a9c70e240c994e322e552ee36a823b10da21cc81b8333065a043c35a94bb09f9538e2d991aca9c3) (q (ReplayFast.packedGroup 6 0x29d6037806d264529962c58125282d285618a837092cf0c6c19d496181ae07d485d8074929b05ec44943df8b1640c215ec6f314ca0f7c49a86f30e0225b418988e10df22a1c38b80c501824e2c29791d9057a287c2dd810f0afa462c20f8a6f0cd641121efca650df21bf438086c511c2031406094c901660f7c540896713e61c5c29791d9143616ec2be918b0b06107c534866b29d50f7e53286fd0df253241ef92b291cf16444f343df91c21be438080c5018214bc8ec82bd0b76043c8c58405083e253418988e7142a0f7c9d048e78b061aec362857d273a29d438b94eb0cde4af4473494d929a4e744b054c9818a0304497853323b216ec8c58929880a241c20f890b273a24a2815c1f11dbb15ec291902a94cb031437c80c114ca476476e85baa74f08140b84a658de629949afc53d27152996532853d120d299638080b314ca14f44a44a658dc2147c384889701661bcc9c386f90dfa0c4c5328edd26be1c6429e89e302061334a6489eea6bf02cc29e89e69dbb0e3435d858522f92996059853d13e5296e37c807100da135c52d4a618a5e4a3a52dc5b10a3927ae36586c306b123864708a61016622144f5499186360e4c19d4921845e09fc16048e1ac26296c372954726be24844c888e114b319f44ae48e1932224843ac88712c26296c062802711c24ba452c86dd071a1ccc2c28485137f19f44e74991924219f4b09954714b61b9438187071142205c4df875900de1a7c17b899106ce54ea4c8d3a724a92486438961314b61b94aa3806f00da299438388951fc2248452c92e911c2585c2c6932d0ba619c41c8895d137e4c1476e495d8ece0c2434f4921ac26551c3f485ed0c2a08bcb0b86dd14ca0314060858d0b764cb42e98671139e157cb0c895d246e24841908f291321586636e8397073226fc91e8990ac2f02cc4f5961580e201b4975561380e201bc8045611870e454ab07d161052a5082b06c41f231153e631b946c873b07441ce52c38eb253e2710c1ed1c411d861c392c28a971d842a547d981a61f62aefc5812bbd54b62c2952c98371c5c60d518b8b06462a9c6c6d9271949e636c9278a1b31b4c86c560b864e4b927cec0811f394b1603292c4a8071b54a0149f58dae27d2b04c30706020332b03c57910d9451607690c68417082c38346898d124512b02c2e723c9580e1d783ad019922d645a9216ac031644444533781364cdaaffc6631dee190aafec089011a15c2afdc14306b157e6a53954aabef04fc9e686cd234d1a1634292c8a8bf0bc434f54558d8a1b1c0864f0f8712022404580bb017a3c3ca2f514da89e00d408e818f09b64532a14c0dd013d17bea2a9428883b17bc20e8612abbb5774621857f189d51862c29460a7db15dc9f655f5872a2c5aaf9c7010a3157c68488782abdf0e3410690f2aa9b16342ef546b83da0f12a30d54d0ae2439c0f380cca2d345a42bd857f18f93d3e37f863e82a7513c0a94f4ba8c251aa7a3cf471e963d3a081d04f0205054e2c58fdb02a600d2af6c5f1047a1852ab7c5eb14d655baaf5c3251fc957a61378faeaafb55f463b55b383be06e2081d5b302060e3c36e85ed0e6629ac34b89cea94300d40c79452a29b04e40864f4d86423a02081c1031f413a1e38094a091fb04748a6410391fa1614ad98e8707ee040a743d5e92b65383e7a68e0f1d0d2d6e5a891bf16b5040e08189ceabd310a4af3c23f22bd57962c8941289f3049410385430bbe06e42b284f8a93352649a755d5a3124b042f5805d2ba94d8e1ca93631e51578e98a80b30a4627aaaf0c6810cc525a62c6896907a1067e2cf95df033e177aaefc59f22e14ffe9ff8b4f0af22d0aaeec5770af2310286bd0d7079d576e18a95b6aaeb08d4aba55d9853e0f3aaebc5390b3e177a60dc7190e36306aaead10f2ba719ec33155d1853e385aad9d04f2b65573e13f8e16a6971bf49a555cd9dee546aae5c08901160e02ae4c3952ae9571e39581c2ab8b0e54a3255c3ab8633a42be8cb8ab8715ec2bf8ccaab83048c02f55bf872251da7cccf9919d615fc6665595811a5652adec5bb259a56ee0f6837cab731cac34f55b7872a0dc27a5c7371e9556d60df815d038156ce2f68a6b2aa156c62bd85ccab5f16348b855ad8af615f462055ab816202f418755a9a94e48daa96c1912a5948de26b9236ab4f45942b754a9819652a2ad1c2e105ce198aad0c5ed258219ec8f08662a0eb462483a92c0ab3b094462f55518bda1854acb9550a10f031c843558bab16561e88785ed2b2d52a605c830e91fb1b741c695330ece0e3436e90470ece0e3436e88fd0e6508863658221295123f647e82090ece561cace48fd91fa5684ad1838d06120b143b383e905d6482c1af83c9016a5502ad2c1e51fc9568e8af95a30246090401985f10852184aad1c5852b42457c1c6876711fa06e477c8fe503ca0fa48f0958a9df300bc77c55a1a5fe5672acfc6e3230622547f090590e7556762f685852b37457cac59599a21e565e02e8612ab2b0fdc01a559389561212ac8d56717ea149460555678a46559aac7c25119cd56360058868ab1717b433186670cfe3f44242558986120b22ac3c3092a8156163b3838d256110062008484aa9317b4aa45461a8c2149cab647eb8fd60cb2a9bd04d111254da994c6d92651560e177825eab0312e4225557f86ba) (ReplayFast.packedGroup 6 0x147c39386bf088a34642e593cd2d062f5412890011b89172e36d86dd0986343c2c685112d1a07c41028c6f08d2118c2e58d4110d609e489d568d88d205c2a1fc51f1462043c39686dd0e5e148c326943f2d1e1444b468c9d040e070c9238170ad1b1934b46568f8a3e5a3cb46c4452d195a3e39686dd0e4e327410385dea87f147c087872d0dba1af435d872f0d7e1464289806d03d650fc64e8ca5027e169c31d863f040e070c34380e3119550fe35f86bb0a3e144c28c81eb0d7a13142578f83287e5a3636e86db0dbe130cb1b4f8380da043c396872f289a0332518c6dd0d7a1aec36d86df0d7e5a3c5188cef145a193432b8ced19165a347c1568f8d7a1aec36d86df0d7e1924329865519e628e451e8c8f088a3e0e28c863b0a2607ac25e86871f055a3636e86df19161114676568b88921452b44c6ff06b95a1e2f98662ad0b08e4a9e50418eae410434f5683a8a64b9c34f56819ed63bd419b8faeacff17cc3468662a75b0e4c7eb83cf04fe4eb2b3ec3932cf71c6c7fb56798dbe0e3c8234e0b862a382ab3bc23b22fd44be8979316869b1b3c3218227069950fea1f863a9d930074764434d85de0d3412e56758d061bdc222863aace708e48bf56718d1a4bb2afcd5f90069581625e9604acdf1be42dc8752acdb0e64373864d12ce259486f531f881615fc3358651263d59ae25e84b521ed56ee0f395baacd31bdc346863ca507135c200496784a2259a65ec5890b0a32f279ecf3d250638f279ed66904da09a479e56699e6e09cc7ae4e1f80c601940348e1e9ca309d41338e50accf087477254378dc619b4a1b5665899e1c0409f8518acc71b7c2c18732a0834cac7569040a55f164495756618082034c04a866f1cb91f2e07981c90f9558962c59624a853012ca145193899e464ab2fc47b0b0e14b402d84f6acbb0e6418d836eaba717ccae9565b8cf643dab2cc08b05da45127d4c72f0e5a06f25f5cfa90c4a3d7a5cacc7517d60e645ca50d18dda09444c84f9b9fae0e4c8684f3b9e763d147cd82671ed53cee79d827504d63d6279dcf3b04de3cbaa5ec5911fc22134a5e8738acaf103495a5285a50a2942b2ac01f00f5594e11a823716dd2a365468b13046a2a9a546c239046e2a32465c8cb0199594601e8074ac9f098c12f834b044d593607d8182ac970e340df564984560a6ab23c4b524ad0fee1fd842a9e3308ac78c5645866e04cab21c787109214a2b20c3f3093e10dab1fc03900e958f600d963c86e30c6c1b850758c2241d2b1ec031085558ee0278613048d58e611282e904b958de6868ced0a463462b1ac0ef2c6711a403d53fda7fa19dab18c4a90b8d58be0328067067d52fe2c085a30ad9514e1788262a86b0e142b68571096a0fdc77e9452a52704fc0bb517fa2fe1a9c949517fa86a1c1a8a8c6d922fd430e02e9151049141d602e824895bb41d456f864d0ca6195c56e8adb1592111437e85eb2312430c9605075a97e221483a50c38846430c31f50759592193c32a8add20ea2b6a29dc6f30a7558b62c69288ac5717d4223863ea40f1b5490386a70d4a4042906d20d209958a625a848490b31b3436385168b3316640c1909110b1589e2f9863cac4b3f6c27b5623895619fc3305621890615aab0fc4db0a31587631b8474a9e70e2c18494f2ac370174aca505b8dd6416ab0cc6270c463ee275bc6eb1d6e2222b0bd10b095a144a851c1db011203b4851508b83be422ab0ac22704c157c601d80f501ae060caf88074ac27075c7bc5547894a498a08cc7ab0eea0462a9dc0e900d607b489454eb81160ba406654c9893e0fcc21a541781ea071c0c14fcd88ba12247e6422d853608b4330535f8b86073473247a380761e8a96ac47301d21744a37526f8bda198a921c35f24dd462e33e86629f5b160c96a496183962582543c78700e928fe2f9916092a31b341be49298af64eaa282d18b06b90af637988e10a0a2a1c29182bd12a21be44944951a09e26d2494c8e10a0a2a1c291851f0e021bf48ec858d147e25447d68907125e244c494944492a3413c4a84fad872e4a24a5b82750ba528fe8278a3e950f141428f82bd0d8e238406280c100da01ac49d89351f5a07c42e186f902e22a1c921810f0b761c04a71896d133e4c14825d04b21a53eb615e893b0d8e031406086f9150e490c2c685bb0e02538c4b6899f260a4a14abd474b8d8e1b140c9919107121d2a473c58503260e248b54505857a239c49d92910186030492185050e021be44b68a87078e0e5c1b38faca4874d7c8ec493b8de6274a473c2bd11ce24ec2c6807100da4bac4d548e79276238405992430b1a01c4036941725d6239a921c5850dc2490c38488970ffa02cc49d858d0d8a01c4036856d02f653aca9d92eb299154ee1c98a14a9d71634059870100e201b49758948a99346444bd541780e201b437c92eb13fd490e49d89a5120d2a0618d9242934b1634b0a49738afa21fa49dc2bd0d8e0314060807100da1c0437c893b128a26ac4ec92eb266616ec1cc94e312e924ee38080c1057a1be437e86e10e1222547f080b30d8e0314038806d127626944a4897325d60e542dd94e3127d269606280c100e201b4982839313fe269497594e30b7524ee38488950fe64ccc4b98a8112760944a34532383264af61c4837ca56711dc33048038b16200a8c5c3912665))))) (q (q (q (ReplayFast.packedGroup 6 0x44ccabf4433977e258408285cb0a3e1af435d87270db61b7c35f844d01664c1c69285190a2e12e407281671a9211746fa80ed252a400435c869f226618f210cc0f30261084e10982190659039628f810f0e5e05d407292472d5601ec6d6801900a2378c274933508652efe08281510b9637aa4b0c20702090cfe37389c3277504162e586dd0dbe0cfc274810509860d062138df4820b147c08796a502e204fc19f81050682258436d86df260e08bc274851f021e5a940b8806d02f2172c35d872f0e4e1afc1b3861d2d2e04f428984af2c120fa416082c901c647524b0c6dd0db625842918b6f046e2a724b0c6dd0b4f2d9411b8a988683043c28f96a502e2172c36e813f06820cfc27485cb0b4e1b7436f84c31bea36dc02e8f850859169e28f810f2d4a05c40bc833f0b4e13a436d8367021e1cb436e872f0dbe070c7d4809d12c200ec6a08d351f0a10ba2d3c6db020a1b7c983810f2d4a0cfc274872d0e5e070c36e86df013a10fc2178dc4820b0cfc274851f021e5a940b881790b961cb436e872f0db61b7c089903506ce070c7d485a7020a2efc04e89611b8a4b3e1fa842e9b8b1b746e249618dba25846e2cdb31a820afc1238dd7043a09b46e2496187961b7439786df085e109c019844d048e25841eb92cf05812efe36e8341848636da082c51f02e23ea40f181050e5e1cb40e1861d0db605e41b3806d0d761c9c35f834107d22efca5885132066494e35e969e977f1cb435d86c10e5e1afcb0482b906f63f942d7856b0966144a1a0c22f03c61b6c1b3806d0a3e1aec39787270d7e0f5c5df851329620b049298341219952c636e91530a465a5caae52538e5e4cdc8ea82c0a2a708e411a8af8977f041435e851124a64b3c96686668b4f041430e86db06ce01b439687270bbe2efc07185a70b3e3bf4ad25035821e147cb528dc7827e05c241bc66b093620dc3074bbf8e4e1cbc36d836707d204f430e806d0e5a177c2d3903292c334d46cb89611b6121f635a832c867f147c08796a502e201b40bc85cb0e5a1aec39786db0dbe1afc19f887d1b8e04fc1b3861d177e04e409e85130b1a40d41c885d329622f0281ac6df0dba2eec36d8bbf0d761b04397872707d240d43a88bc12d0a50dc5be91531549371e36f813f161921f628f85cb021e5a940bc81712d5a0cfc036812b0d7a1aec360872f0db61b7c35f833506ce187443e8b57027a144c373858d0e0e22547f087f31b8e5abc5ac906907324cb458d86712d455abe393872f07d21aec81a87509b8f1b7c36d8b570dce0e442e9833d16b20c6c1d28b1a90fb147c08796a502e205e4b56833f10fa1afc35d851f0a26163436d86df027a04e418983350c3a0d9c036812b0e5a1cbc6e383911d6e33dca58d2532961371e35f86bb0a3e144c2c686db0dbe0cd435e86c10e5e1c9c1f490350ea233dc75b8dc72d470df49668660a06b0b9c8a1487d8626147c08796a502e20cd436d817906ce172c09586e70e0e225c44a87e90fe60cf41c893bb29e610ce11a86dd0dbe5a8a19fd6ad0a3e043cb52817100da04ac0bc85cb0dba1cbc39386db0dbe10ccb57813d027e0d9c30e96b119d233945a88bb90dce0c4c19f84491f160cf41c89034867f339cac785e30c5a0cfc3be887cad6336942e18dfead5f147c08796a50a2205c2b56c51f021e5a940b887270e5a177c2de85112d4a172c6d28d491bf200ec06b84572c87590c03a56a58b965a940aa8deaad4b147c35d86bf0a3211a4b5256ab8dba013c123821f04861cbc9238ef105895aa64108844ad4f1aec35f8518ad4b043c396872f248e070ab51c23915cd5a860c993b2ad3f12d425e8660a7fb4ff421d513da27a5322871d0e3274159de3369676ad3b08342ef569b8d761afc2d981450a2d5a663c68e5cad2f118c6fa569583aa3de2b49c0eb059116ae3968727040216ac2ef55e18d7a5782b48c72d0e4e08040f685dead1f1b9c105525d8b6e4972b46cd250c7e1aec35f96170199557636d86df260e1b74aa7823b2a4733bc98e8d0e9f0714947c1551d8dba1b6c36f943f993a4c7464552958d7a44ee045808d0ccd3e0e2938ce49e631b7436f8f309b8f1b6c36f8bbf19ee0e646074d258d761afc0f081dd0a2d21ae35d86bf027a145c0f081708c3b1b04397861c8c7f1aec35f92948c3b572c15445cb8a3e138c2748a3089cf11a492344e38a3e28c427384e30c92194c32a861d021e1b7435d86c10e5e1c9c36d86df0da212fc262951d0b9629fc66a866b10d6033431f869f05ee44d489982e5060a1d44a3b837b18e6347c615955d2cf521ae35d86bf027a07e4b4685188c7f1b6c53f95228b971af435d86bf088a146431d863f027e04f42e5461d821e1af435d87270db627e44fe8cab0c3a07e410186b925921a7c31e844922651ae634391448c3b1cb439786db0386491c0bc8171027e04f41b3872701c618742249033019a1a1c34f461d8d7a1aec35f85130c7618fc25785cb8d0e232a271c51f1462043c36e872f0db61b7c271844d0a4a14842308d0f040e43cc92384271a81138e28f8a3109ce138c087872d0dba1af435d872f0db61afca1f8a6f194e29cc2e585190a2604ac0f5813f0c3a18ec31f84bd05e23e0c07193770385187636d86dd16de2f5418987270da23464b4182510dda371c692833f0c3a1ae22e5c6db0dba) (ReplayFast.packedGroup 6 0x113435e86bb0d821cbc04c8d431bee1a6c0b696ab248e055c31d835924020b1a04cc33500060c0c34d88a51c7204ec04c4e398d7a36ce15c86629a531b6c1b38dea914734946c1448f889a0a7423088a3091e0afc71c82771b65228e3d5878d01a23f9a247c30b1a4a356a04cc1c509c6080409980991aba117c69542019a5e117c6c24099808a138c22686dd0db61b7c368830b053a1eac3c680990922123c205840d19de195c6948d4908ba4c2a04cc0991146034c69982011d7d349629c8ebe89c7113435e86bb0e5e0c2c181829d2d56491c03d804d058e006400f80511c7634946ac8d710d362294860813d0c7a138c6c096391be60cd40b491031b41349614e8303089a0c2c03d804d0e5e491cb5582c70032007c71d845b00f6007c00c804d248e1af435d869b114a430409e863d2c720cd471f8d5b1aea34946c191031b4538fe03d804d248e1cb43978169038538ee92386bd0d7635746bb869b114a430409e863d1b0a58e407283351bf6440c0b48da49c73015c7984e378de238d633d96269c67420c9628013086938c67148f451ed609a47364e299c5209c41358e369c533cbc13b8e429c4f4b9cb1c95d29c4b554c76a42218442090a70ec0e328dd3816365865b25a1290e1ca8397170123c62dd802d0199002679e8a4311e20022701c60319152a161cb956894db2f04608839318b1290e79e827504ee09ac7204a198cde0aca509d5a3141b1a0434f49d18e2e1c6c5fd49cb8cd62b224d4c6f52981267663c866b10fd265e535842680073e14001498f88c6184a4bcc3912791000e04595d300051dfe2ff877e92d73f7481f8fd692b7162473748cb91961b2c89d49439286284c2ba8a0c928715e42be8a42826b021c04581348007484c0014383a50a4c12001c003070524ce20f90c8805b02fc05d808d0112569a001c003005a00a400c802b1266221480949338de214fc81d87130e521caca26890f810e02240ae81be91970e14ae54711805a0064787439d84ba18f2010c08d0116497a001c003070600840bfc6f520c500860108e6120ae021c04487108043008405d80bf016202f4465817f003200ac1e3839d22ce0c3c12088f0873b0e74a58808d0112243c2c28570921f135ca58439d811a0224487817f004202ec05f80b1017a232c138839d078e0234045808912663c0c7aa8f530aaa263c4de839312b524ce0bf8021017602fc05880bd119609c41ce82a901120f1c7708063011a021c03e89331e163c247578f070942116406882d7211d24ce0bf80bd01760f1c1388021017e02c4465808d12863dc47b7855508b222144f4439d817a02ec1e3808b01123d5c7b989431e1905fe1b0817f017602f41b0808b01124cd41d292d10d8e0e72478c27104f209dc796438381163e141c18a7290b742a4a6448098642572a388c16502d606e21cec3650e21000e7c28003073a02c400c888500f5172e74986031d3d0e76539808b07071924ae98a7e8007022c044800307060e741da9406873b0e0c001898b1c76172c72486210c4a1cd419a80bd010e0064045802b01123c4c12f82471c6238fc7138e031ca60854152885b1c8a0e74404828690b71cd41a3874d1c3a216c72745cb817a0064045802b011229b453f899d06c2274412f8247126608e47948e251c6638c43f4836d04de3bba1c1c003131602f405d83830b9629fc542899d06c20f144e88395017a0064015825f048e39141358e388b970e0c001898b1c76189432480bd017600ac5398a79132e0d841e289cb072a097c72243838006262c71d80bd0032022c01580890642407c12483830c4a19244758a1904be38c21c1c0190056022c0448321203e09248dc80bd016229b449988f10476097c18780099c6a38c2001c98b1c763ae44bc86251c8e2a144b586eb017a00ac132806901760234043807d01160224338913b00121b2c24f92d126a20e0c4e8899d072e4de42e58e051c52395445f81c701a60b5440b879728ca000a4bcc0bd0056099405d808b011238fc713913b0d964b4472293510706250e1b6897912860e5c4d44e47811a022c332485b8112389c0e7808d1c960fcc24f802d003215542ce885b215210d422684510856391aa58c0bf017638642dd4a5d8de229729a8c17f266b022c0449138a2cf022c0449166a2730e141bf48b7916e44e49284e3b931638ea92cc6f70d064962724c64914e538ee05e80190056097c724826b048e38ea951c65304724d4486f40938126147cab3852120762fe28bfc723206b194cb394fa98bda00c414a832922c21e9c80f84b7032e12127c2c08b011a1e9a6e2c5b11e41172e1ca95032af504c6179866281d703ac5ab40918d821cbc04580872b960b140484105843a53e2075c4111695039607585cb01ca37aa075c51f0c7d03960728bbf020a147c08786bb0d7e04c46928519088203aa4b0c8710d734a8c35a860a8867110428c43e18cd645fa098c10502ce10cc5df85cb0db635246c28ddf007603cc06c813081d71cb439780eb289a0f82072c5cb020a2efc28f863f0db6258436f93071a4a1aec35f85170a3212e435c80e4826301d43c0909d2d2a04c46f7833507b20d9a35ccd850d76147c35f86df0db6145c28c84b91a4a1b0439380ed252a5a341f0869f1dda0bc46f7835d1b960cdc7a543e18d761b0436d91e907c2)) (q (ReplayFast.packedGroup 6 0x1404367450f8a1a143c113490f972e55f2455cfdd17ad228e5c8839917cd21ae5838afd0a462bb204cc0990c6e0bc432c917b07fa02ec03794f904c60074233851b2d3656a2300c5b306ad138e55f8ac30a462b1a235d4a7234d0e76380851686af1614ab842018eb259ba04cd4f90452199a049c03304521854217403d807a024c04c8d3309c600f469e80998132024c100816702da358c0728da28403024c6ce820102d2379a100cdb30133024c0b0815b1b39024e01e830b0612024c19a8201013201340a4807b02c61aec35f915682770fbc8e3409986121b6c049833506ce35b414e80991aae00f4100813b1afe055c5df8df082771f643c790a11ef5026618486db01260cd41b38d6d007a0804185804b01ca21ac6f84093812611ac01e86bd0d760c0c34d80990a1618ec1318157069234f204cc093061602642338d2481331a6c049846b00de00f435e86bb0d821cbc35f83030c7647f41ce920104be098c043821101320d5c756851c813305b40b28d2f1a86387c69a8d391a5a011c04180f311561eac3b683ef07e635047228d44812711ac0f886bd0d76024c04c869b027605cc02696350c7638ea09dc69b00de1af435d83031a56228c30084bf08d238e431d813b04c5228e34d806f0d7a0c0c1848df11bf604ec0018e39114a12fc96491c48d0b36cc6f3444388861a12300c6db0dbe04fc7a5409983e2352c0bb409388d607c401e872d0dba1cbc36d830906ce0d241a288a31a5e05c469f890f2cce34d404c839d20e2024a04cc29d057234e40d082151af234c2049c03d1a92026434d8d3503e205c40878d470d7a1aec397830306120e7431d88a50d761b0439787270db61b7c35f85ab0a2e28c422294632a3a223c2c695bb0c020e540498bf491470c2436d836708d61af435d872f060605844518d750d363ffc04c8d771ae2000c6a8839d0c76096423488a52c7616ac6b286032a39354618486db06ce0d2435d86bf009658d428c48a382c21b6c184846b06ce0d141a4829d01ca360c6a88ded11560ae415f87ab1b9e36d4858821505ae0a22273c6dd229d11ae01e846b1a6e139c6e48dbf02c2228a273c16d1b7d11ae23584e71a970c2401e813f0401139e235814902aa35b4235815702aa139a695c06d0e5a1c9c2ef84c103d638e2273c0e51bcd11ae14e846b1a56139c6a5816d1afe440c0b1816d1ad9352e0b68d5689cf139cb534d2b89ce00f46978d43039204cc3d9882b0d3602648f98d4a89cf11ac01e872d0d761b0439786db06120a74273836706ba356c6978d2b220634b4487816500e21afc75693cc9ab71aec35e830b0d3612b4234863d00f6007c2254d519ab6360c8818d7489cf00f435d86c106160c2414e83590402355c6bf91031ada0134b19446b807a1aec36083091aba11ac1ac84e7040111ae15f803d08d6139c6a8446b9a6a491c23581611b6a03946b24d5d857e00f46ae924708e65a9a6aecd351aa309ac6a4403d9ac2035c72483090db60d9c01e8347068a0cd46ae8d51013259443c0909d04d235f44558f811ace06846c54d619c920c2436d8367007a0d146b08d5104d2366201ecd611aa200f413b8da4807b392401e81591ad2354413b8d849ad3035c6a883090db639241b383350392371a01ecd5d0572354401e82771ba100f66ae80730db60c247248d611aa20d9c6b48d6f02e2068419a829d042a361c06b803c9b0f367c6bd8d791b0d00f636d83091c9235441b38d691ade00f413b8dee9af337dc7c0403d9aa208546ae80731ac205c40d0803d053a393c6bc82870faa1e146ca4e4f8396354418486db1c920d9c19a8dc7807a04cc80a87871b2b026403a4d6f82960d247274d699ac20c2436d8e4906ce01cc0878dc69ac3392436d830902a205741b38d5d057235446ca8d691abe06746b091cf06da35bc1a28e4f84d2359a6fbc7ab21620a1a6cace490db60c240a8816b06ce0cd46ae82b91aa203946e78d83042a03cc6fb812d0f5642c415c8dcf0d7a1b04181829d033a407c6ca82871bda462c8454e499c923542725c1c90265392613b8dea9abb02646a8829d116209dc6ae4e4180ba10ba6a8cd51056e39226a8ce4b053a39046a84e4580ae1b7436f8e449c970ae4724c6bd1c8f1a6c3314e4587ee10ba720c099116138fe01f8fcc9c7748043314e398dba1cbc1858825226a021c7de4df783aa09a46f683451b9137c636d93089b6703946b648a381ca359a435c53d00f5138e0b5815d0683351c0728d2c84031b6c1b38d3c81330c2404c82010682113435e86bb0d821cbc34d863b09c637d46f8845508b237cc6a0816d248e055c1ce835889c71134247c6dd0dbe109a1ced20123fa0b1a1a0c6db06ce34a46f28de308b23ffc69e42018132113435e86bb0db60c0c184869b04020d9c6f18f31200200741ce42018606080400188a509c60264226830b06823504798805b1a4a21aa1a0c3030402000c452820108c2071419a8099089a0c2c0a288a3091e04ca100c099089a1b7436f834081331af4184829d013201cc22e845f1bf634a434d83351bee05640b2816b040235dc6d291031b6635726fbc09908be37aa04cc44d0d7a1aec360872f061202646a48d290d365aac92384e30c760b1c6fc9201089e37ec0b6815706b1026636d830908a202641b38de509c634f204cc45b08a2) (q (ReplayFast.packedGroup 6 0x33425784ab1d4e4414751439b805e12e41cd85cb256e3a621cdc17b09720e6c017880b0a1d0e6e0008ea1027200bc2538eab05e20e6c13244b989723aa2699c4a70a1f04e47468081039e03c41678770897305ec0008139004600a400284b905e234cc24e850f019934ce09c800102f612e41788d871d1a073c0408065059e452480a8d9f1f0112e6a2a93e30c761b24086400189723a5401481391d1a368c19b8e9d0002380469980051b4a229474c4da58002360e1368e009a670b9469944b9800238046d18335005e3ddc6d940018002111409c8031003612e403d80b92032136c6a88516950f04e47468023005200146c1400182723a340788031095a112c2348e01000202b4053812f20fe3692000c031095a112c2348e0102723aa47468023005200145438ea703ae000406780d9019a371e74c82e31ad12a1e2568da302723a340118029000a2a1c74c8d839d5a03bc74e9133066e3a52543c031095a112c2348d831c01000601884ad0896113409c8e8d059e03c40979083202a00045434da3895a006c6d18dc7270638026e3cdb30062368c2258023000a03bc89a95d29b4711a47008da31b67360c74c4da588c63aa48908e9e9b4704e474680f11b460b9c17182e505c23aac74a8e9d1d2e3aa431192490f5f1ebc9254da3805200144524d9f805e362a405c33504c10e6e1929340850f1ef44059119042e0cdc14382fb0735361e0118029000a033c863465b8c6618e4367450f81de03a46c342cf859e367c28783251a9a0b7c16b8eab1d2e196caa54d9f859e0b2c017825c9b3b494475142cf80463a5416e8eab000a12c41674d958e9e1b0c3304d7585ce431a6b6c0d700e9359e16c82889a97352c74c8ea901d2452c13a8e929a9712bc07480051d52000c899826b1d2934be9628434897312e40749654897312e46978e951d52000c00280e9229644cc6b7426b84d609bc7498ef11d3134be6ad8e910972144474681c92b02186c035800501d234bc7558d4b1d523a740018337019a04cc17687b11d2e3576125924a9a5f356c6978e908453020c0428d66800b001474a80b51ada38046ad8e911d5209ac74d8e93229605546ba8e8d104e40540028e951c9608a46ae4d759d5235b470080051d2a1134234846f1d423a7c31284389adb3aa40028d6984e23a526aec3371d39217632e8ea28b97036c06c8d691d2108a60e281e903ca08a4746450f9aba3a72114d1d1025d00161148e8d1a620012114c2290b960012114c0c704ba007405a800500f611a4063825d043a3a4c1148ea904ea143a114c0c704ba08a496482628b97217412c812b1d52172c74c82751d26013c12385eb1ffe58ea42ecd5b1d2202d406391f904be098c74983351d5209d474d8e9902da0d7c1878ea51aea3a8472587b3105635b434d84a71d5500167548e01018e09dc13c8e931d363a6497791f906920d1474680051d2247d415b95d28f3307a4aad459baa8e166c42e88268947003c74b843d0c364802002ce0101ae3a740e280c7018202ec6a684a31d56361c13b8e931d36087497791fd1b2a0d2c1a183350c3618c475086cf08b21e6475381e71d1e47447c091ff0f66405474f882b0f0e35e403a84df000a10dc24f91d29b0f361c7004d9984f23802251ce010946361e13c8e988947380406b84a31d1e079c75384a91b0e3a740e280c7018202ec0318d4d04ee3a4c74d821d25de1e648fe833506960d0c75086330d9e042c6bc8e9f224247fcac687809b2b031c31b91f88f33035c0e28459094a1e5416f82d11d56143e34d8e988947361c70084a31d42129c3cc8277043a3a4a251c1f1025605ec0f78d4d0a1e03ec6c38e010f32128c7518d9507fa071406380c1000638046a692ef066a47fc74f805d20025654a5386332a951e6607d8081038a031c3cc4d879c020b6416f82d31d2e3a7474c8d871b2b09dc7494d8b866a09726c3d07b076647823e4c4bf2265172e74682e304be172c073807b089a356c7488ea9066a3ffcb1a869b1d3e3a8475583ef1c96405c8e345cb85c601bc74d834506863aa40288e9f02da3a9422d8e9d009e4f042e580e700060d7c03b830f18721a6ca888eab19521cdc1ca8ea717ee456493347c788d259547fd425583aa019419b800b21561dc43e3801104a9002e005800d0f910d6e16582e305ca3a5474e8217066e0d6c12a4d858392072c74683511d39360e13c8ea89a8b3e8c74d4d2f80d63a340e48d451ffe3a7c6c2846908e63aa4750851504de34bc74c88271d5a360a6c2c0e922963a4c1358ea89b074054b228e9c9aff01ac07380cc9afb020c16b90aa859f0b3c16a8e99226e3a5a6bcd09f239935d6112821d05860074b1a4d6f9d2609d474c4d39894a34e47534d6da4c63ffc74f4d699ab638026b3cea30cba3a5a6b0c27104ee3a549778e928fb70b643ed4d5d868a3a6a6adc1671d35355e1378ea89aa305b474d4d4b80d603a47768d4580063aa269cc49f1d460234a9d4d3585e61d347024d3384da3a62698c1551d3534be31383ef094e10f2696d1a1142934ae1c7809b03853496a3291bb288130b692e80cc97cf19b43358ae097b731942918c52977f4cc46374b9798a60e546064b95972a30b41c98bda97232f5c638839318512e165c28b9307322fa25c2c397072a2e0a518cb95072e0e545c245098a12) (ReplayFast.packedGroup 6 0x172e1c283e68b3b0c84af5450fa8da198a25cc769071a461a251c30907c912767428e890e6e39c21fdc9cf07f6198221ec533133510de15787e306590ffe85b95ce873750e45a8435ba01e50e21a9d65d11260a24878818286971b0c363829505d24df41c0433791260e640bd919726650ba614a8666859f0e24143c6df208d09ae38c86d72939095617991e68453036c114424b871a0fa20eac7292b8d04ce0f295b28217015caca40cf86f247047f285851a55001605b825c80030004077810b1b663802000cea90002042c6cc40019d323aa4000861b026500060858e01000201bc6b440018006042c7008001000a353413882771d2a3a4c74d913320f608741a58349093a0d0c0678d791d3e12b48778ea08267042c700827104ee3a548fe8e9282173aa40ea81331d56000c03580050216002c74c41d582663aac754800300d6001417880e9218d04ce75481330c361884750818781d21f1a099c1331d42129c7548fff1d3e11441f784371052092c0c381d51d2a0954074800300d600146ab8e991a623a3419b8e9d05ca12fc066425581d23aa40358005249609bc74b8e99097e44d20eac1d5092a061c0998ea1094e3aa47ff8e9f08a20fbc21b882b01d201a40018d5b1d2200149008e9705b209546c2879f0b961f2474c42559d524b9c9718d6e83ab04cc7548671000601ac00092ad03aa013c10e80350bea4b220eac67102660754956422985a642aa0eacea9030e03a400180050f9235ba0c3c1331aa2352c74d81550a2904ce2568ea9000601ac00081331d3209bc13a8e951d26013c10e803507ea0ffcb1d41339d52000c00280e722663a54234826a825b03bc89940cf9d1a000c2e58e99000a01cc09688a51d42116405380a30266033c21d806f0c4a3a52099c827202a04cc19a8d60825b38042e58dc6819f001406780030b963a646ba8eab114a033475084ab01420fcc75140a188b2471a011c1cd23e1002e0778d74800300c40008ea1030e3a3c005849d094a127c7538ea30ace1212005c00b1d4e0284011410b9aae3a52050c0a11d2a000475081391d1a0b3c096810b1d56189c12a8e9d05ca34ca096c0cb01423a540058ea700023a8409c8e8d01e2028c2e58e99150e0b9c170812d1d563a5c3d886271ab9042e0508e9502723a3416780f105e60bb474e8e9703aa0cdc89f40a181420ba474b8083059e0b8c74c85cb02723a341778e9d03aa0a1a050c00b1d4e008e05081391d1a008c0148005221612bc74880cd039203a4700800b1d4e061c74780011d4204e474682cf01e2420c3ca808508a63a8c74f85671ff102860118029000a033c894400b805e002c74a80a105de362c0058e9501420bbc09c8e8d03ae000475081871d1e042c08482cf01e200bc6a68e8b0f6620ac1148771010602140078e971d4610f430d82650cbe0d4c3674229805e0d6a050c00b1d2a00bc05082290b963a64171835b8972186c12f42299d3a08a40008ea101e204e474680a11d161ecc41590a100163a540eb81871d1e042403282cf005e1dc46be800f1d2e10f4174861b234e0992114c0011d4203c409c8e8d01423a2c3d9882b2142002c74a81d700ca0b3c11487711afa128a114c1871d1e042c6a685cb1d320b8cb27861b097102860058e95066a04e4000858d030e3a3c085802f1cb20982005cd571d32000475082291d56189c28781391d1a075c0c38e8f059e00141ad80830142002c74b8255066a3a7474d83d706f20efa1adcd571d32000475082291d56189c28781391d1a00141cd835b09720cd419b8d451d39143e09c8e8d01e20b841728e971d3a0cdc3d78e8a8737061c0c78e8e845308a46ab8e9905ce361c1adc1391d1a075c167828781e2420a0c3c18706b63aac0118029000a0b9c14380ef01990a1e1ad84b11d55061e1ad8eab09623a642e581391d1a073c167808100ca19e43cf886107363a5414383371d3a0cd40c3835b1d5605eca2a80310036008c01480051a9a1a54753880b0a1e04e474681cf00621cd42ce854f0aaa1214751480b82723a346a6800502f651541ad8eab1d32061c143833507363a5419b8e9d0d2a3a9c2e581cf059e020403286790f3e21843cb909101e2202c39a859d0aaa2172405c005079219741b48d9c8d2b00a40118031003600bc3a68d35269a0f2233cc1391d1a0e6c74a8287066e3a7419a8e99030e0d6c755817b00023a84018801b004600a400284a5093e3a9c751874d0cba143e1e4944f25a10a1e74c818707363a540008ea1050e3a742878d391b05143e74c85cb0a1d0a1e0c385cb07363a5409c8e8d1d9a008c0148005093a03340748d82830f172c1ad8eab07363a5409c817b28aa3a340e780011d4203c400282f305da3a7474b833706da0a1c2878187094a153c7538695218a136c85e435b87363a54699867900023a841cd8e950c4e04e474682e106b63a5a33cc0011d420e6c74a862702723a340788023005200144058679019e172c25c80cd1d320cdc25784ab1d3a3a6c7538ea307ae42e445b467987363a5433c8d339aae3a6233cc1391d1a0e6c74a8d331d360cdc74e80011d42129c0e782cf010201943ce885f1016189c00286789a6700046998ea09017000475084a707363a5431381391d1a073c04082cf01e20cd43b884b980023a8409c8e8d01e2008c0148005019e)))) (q (q (ReplayFast.packedGroup 6 0x16002807aa4bf08dca65525d80a210ba928c4d70a2d3f0e7e196191ed5492e2b686c90cc519a605f84810ade15c477686c90cd149263648660a47f06e40e185852b4948d63ae927ca4631d6493f5131a26257b47735213852a49ba31ec6c70d9618f28ffd1ff19a219bc58051ff8cda19ac56f51fd8cda19ac56e51f3845e3ca2323c6470bc6595a8f8c6490c1547be2c88fcca09b1ba42c8904c9c9339241e851e38cfa4caa8efc4772cb51fee1c987fb223d10f6087843ca3a71b9c27a44f7899e10f4299907f023e0fd427b51d1950a2fea8e6c5231f653b8e328866b1dc54716372864d0e0d46d61ca90ea8ef719443bd90bca35f16445c851a786ce05ca8d2c39306361fd4408889721b1465e84e8f7aa30f12dc24251258e621cac40888b907a244949555167816625241c189fea1d70f4487590dea26344c4309514f84fe5a1a89fc66b1be144de3659344a26709fcae95131a2f208fc30c512fabda5232894c70306cd424e28d84010a3111ae05e94a70e02424c23548c78ea63a54463512583e25532891d2ab21ea576a88fc39306e144665fe85231801445e89195daa20b2e5c6784e919d22460a6e8c3930636374498242db8b1a4cca16bc2db05ae3d42881c2bd251d43a63638518a097412c95550e58dd24d8a5c8c39526652e165c28b90a1c30af49464dc58cfa3712864c3991111047e08f812700693d160e38f449d4319ac7504e9581da3a523cdc6fd0f35431e0e395f09a9b00fc6a650bf8392447a85ec57b27e542ee1c69442a173194cb424e5184e6394284cc38d266d067e2c4819ea0031c5c8004fe79fce41c27b7c26d23dd3aa62338f6e8a8f151c7544e9b8ed23a6a69cc7671a7115361b1854c9c3b1d6489844478dfa111a2e7c5cf1c39423e2f99668a0eb088c83a45ab8a7216aa845c0d12c7d3b3e1848ecea0ff14ccb32507b8dfa58aa831c06f29d5418629791a4a0ab1be492e5047899e597a0ccc1e3033140fe25a95bca0770e24a505031a0d254da083c325020d3fbe25e8feea0271b64892500f8dae4e7a27cc58909f1067e395819ea01751c4a7150018db2537a7f8c66d25e93fb633693549fcf1904a6c4fcd8af6526a41fc57b107d3ef62c593949f470e2cac4432b8b0a0caa7b9c5bd29711c562bb8714832b16d40ca4f718b0a4ed27b7c4ad1ca93d6e330866709764be27abc4631d7d3d568bd85010cb6546a7a9c05920c13d1606981f69e7b0a847f34f3983ca4752798c4670a36577c75f413b88a204ea796c6c525c13c3e17782629e1b0fd484c4f0b8afa1044291912e9aa31b4c2918d509dc71b4c4368ee310e61a9c9184d51899a22a49f688551aa2155a784c8710da615f4918866b0d5a21fa783d3470e153c0e3fb833a9af31d746bc4eef8dda259a770c309222e562276ac6f126b649c496082f125dd3b3677187050d5a48fa75bc38d0ece598a757c38f22813aae2688a649ac30e346b04ea9824e108427d4ea7a4020dea25cc769071a46d425c4ea58a86200a751c10f29993a862bf93ea9d3f15fca474e9d8da64c9274dc5892d393a6610790d49d2f1494a3d4e9589620952749c17b2bbd202e36f880a9d2343acabd4e8f8a4a4c7a746c5a32655128e1c5876709453a2637e8518916b07340e588b49d0b51842408601019939c634690f69cdf1b5436b8c8a9cb3020c85f4e558bba402a729cf5106da3d7a727c2ef04c9392e2f187ae9af335e43a94e49a0aa0cea722c39f0642465271dc6e71c731b4c8724e1f8b624f3a6f8c2391be11a567ad866307221a52702d5570ff251b2700c6d90e2e21fc45993d91022170c1e84df18db2222c39288750fe237c26fbc66d047621c43f48df190fa18226f6c5e10d4e48b433145c1872a4c348c193331142170440b957a9ba33adc45c87fd0fae56da6e7d18523051dde03487769b9304dc1ae4da3a0661d9c1254d9f9cd2199a457c8af06cd367623884269b330bcc0f6874d1b3236740448da3223a12f4179874d1b3207b46ce8d9f071a368c04494ed218a064c1af83c89b8f10446c345c78afa171a6d1c2f303da1d346cc8d9d1b3e368c862819307924a7c03786c106be3a026d1cda31b32367c6d9c7692061367e6cc82f30e9a07b41e283891b3a064c96f8d9f1b4654ca6d2c0b327160f0c4ff4da38a7218fa6cfc2f303da1d346cc8d9d078a064c96f8089223936760df964b255136662c2858925bd362e3658325064652326c3c3152a313616b0182010d11360e32286e51fe10e761ce8f390286477a6bcc75d07ce0f94b0287509aeb2cf46b7cb351ad3104459b4d6186be43826aec5ed108f566430a48458cfa4bb2053c529108a211c41087c3086a02b405381f69ab712942e184352d5214a26abc393073230fa6a8c4872051353622e935f217635b23d1c0f50f45352e0df80530379351602c90e88c0f21b435686069a730e2cb314d358ca632a23cdc53d0f3534ce33e8d318df2535a543c66f0cd62bc24cdc667116f12dc92b45a58b4a0d5a3bbc13b094e1dda430c295070e0b1a42ec8710fd248d4304482984720c547f8480b8eca46ba3f1c6d91fed1f265ae8a9725d22d7a389d65b2ba6146c935454d8a9a1bd438947c78cf628fa3d8c681218d1ebe20892b48ee31ab47f6469584fe0dba2fac38f0379111e2fa84470c7519e604684b523c5) (ReplayFast.packedGroup 6 0x18a61c492028c4f153c24243638a9e060a062c3932bb23f5a060c1bd23ee06e2030c0c10a7a0182060c0c501821c3c1b186270eda1c3c06083630c520184378807120fe28e426b8a4d0aee1c640628a6f126a37c43358a1e8c53189c38780c500c201c4037806d238a225c427870d25d641fc38086f109ae4afc2c68a2d09961b34522835d0aee155c23b862b0c511c3631391c5112e21c42f186e50e1e01c483f862b0e1a244c3d7890a8c4f031431380c10e1e0d8c534892f14f640d43358a1a8edb19343248a6e8e1b1c3c03080c1135e3edc1b185e304721c34304866b143e20a44c0470d90f221d43f8889d254247144cf462b89860182062c70f0e0203121aac22f22bd03168af870f00c2005c0128241018a1b2437840c580de01b4387835506ba018436e80c500e21b3c97584d7071e4a0c8018629a5be19821aac70f06aa0182313c0610c82130c4d743558d9a1bc2030c0c10e1e0d8c9c5890700c202cc11c89ef045e1c34037806d00d6394430a92c10d961b0c4f9835d0c9a1b94a18406181821c3c4838363271602cc19a8017004a230c4f9864d238a1b9444b889d10e21fa443d832d1e521ad41888317063225ec7db89ff00c2457c12086270c520d5431546278ce2484a1aac0b31f6e27cc03786272b7e3692030c0b30c9a241c460807100de01b40358061002e00944f7824723e23d2471e8f371dd200fc1f783550eda1eac74548c380e201bc2f98f4e8e1f02cc461870f252227e24e6c7192c0d271e18991d2936b1c94356860c935f0af4038806d0a7a4a3497549aba2ee05c24bac0a300e924ee3ad94a4920719ac78548c381820d9ca5684c305791c3e89480c08de301c4036853d2be514ee036806b0a75030606081ad8a7a01b4035863f23b205dc0ba81af035a081c7e790e08a77081c0bb43558c4e189499640c186aa39d408780c1271601b403589070a764c540bb851f120514ee1aa806d00d614cc0bb43558e1a03049c5806f00da01ac37893150a760d5479683910e1e2384af1857b12ea241c9d881748e1f230c29dc1f101824e2c059870d129224ec29d851f0e1d24ee060938b0de207c438695e30a77241c7ee88a1102e4a941e9822f05ee14ea378c1f1016624ec4a486f10a66403a4bac51f262a07c4038820711c246ac2c683d11f924a7249dc07120fd240e908857b0a722382387d1d90b1a16a48b346f1821e03049c586e70e1a01bc0358907062613d49b4933c81834a2c060453b80de01ac4cc40c393ba28144f140c18a76030c0608f13078e1c34789807100de02cc4a489ff072e1d7c49d870f0de22fac4f948c380da01bc79680711e9a46ac2d495308e1b230c4e6870d002e009493982468e1b1c34037806b1c61230e30d89030e06551438688c300e201bc7e149458bc6520a461c06d0e1a01bc4ba839106aa2514461890292eb19c4386807100de01b44ba894506aa3cb44d589af0e9a46a24d7c903078627624d5c61b2a86240a4bac9030e1a01bc461493b80de01b4b40490393a61d7c386893b0e1d1c369be88e11356271c15e870d13a6240c4d789d90c822734037806b0c9a47141b388971f6e1fa44ba90d31e52043c117929720c226d42918e0e938f14f44d549afa6fa26ac470888513a626ac4d7857d0dc6413c4da85230e1240b444b858d23b238342368e1b0c2627344e386451d414df626189aaa6cb0824a97536385320e029adc05b29254d6614a919906fe1b04365832103da1ccc3a39160a2a7454c68c86551955454e3278649194d403e035806d02e90cbe807832f0d621adc9ac51438ce252d22f8c5f1043a1852719c3bd0401361637c92c30eb234c434f874f0772450a4b3cd852c0634c24b2c39312ce25948e2488d862a1fa479493d7111918e62918a94804303a4010804d809a01ea010c0e9089218e431b91531c6600ac00c80bd004138ce7199153089205a49ad80e900d64d8c8f3c25b23ce57da9b1c6370c6658e4331535b81d211240f0935aa2a703a42249153027a4d6e83195d2a2a738cc074844902e614e426445a7a2a6169a99bc38f05810086035814f02d2008401a80cd09b6078428b532781124c9a719ce330c72135c38952fba4fa553a96ccd030b22343a739c4b3250538ce7198e732c720d0c32d4e738c6618dc3314e33a48e059c0b083f58e5e39ca002c06b009e0874273933700f6001405880b723f238cc31992fb07ea57e2719c04f266e01ec05b91f90cf6013c99b807b016e47e410e92d9000934be719800f1a5d167607f85670b394b962b184b5080116762ce92e51fc94d561c3837aa6a31c0428c92bf0d9a4d029a3c6d50dae33ba9a2cfdb09f94d0674395f8a66f3ffc10e933725f60874027806b25c6097c09b8247017a45e4b1d533788e63ffc10e8469257e58ea998c11f09f54cae1b68bec882f13a40248416a64b1b3c984c4df26114c7e3cd84d926c94c2e10385890be94c2626e8034a5f7013c12385eb2c754be628a84d70b754b6610e92d9048d3bee09f8efa918f1d6c46352f585d212dc8b052ed80aa091a970c7170e3630ba968c66b22b94b1610b82d505114aa62fd82930cc54a7e1c382950589043626f810ca51f022c97d5285990232dc2078ccea3e3178c11c91f0a30b4614382527f870a0dea7f1cfdd1fc64de293ec5250a462b32933c7171439)) (q (ReplayFast.packedGroup 6 0x252433e843d052a45840d686c30e9d065600b85890eb2168c3a5819529ed26060bd855892fb4fb4649497b8bf2528a4b6c58d24a1255e30b9160929f15dc2bf8c7a929319b44e5493f8cfa1d648b1874f0d8a1b0c37d856d2386462a31fc0170df64b6c1de94f685231d5c148443d8cfa168c21e863f22c61b1437d918b238652fa49ac38d0b0a46c2497d2090d52509a48cc57f0822240c35386a912aa4ad2489cea1262d242e11c85e306264f749a949078722387247cd59117f123ce7f38c9e91c3148c80948dfa63a3272461c5f32bfd1bde33e909489cf005c88e448785d608b42988f1885234a4414841ad9f3e06b48c542919cde121c63c8c7b17de0a441a6c017260641c40f686830dee1d642f9965b2ba659ac28d8531090a47549b595ff069a007c18584e70e5e44b2148c0c3190631fc2668c8105222e6c4ef875910c719f4431923085231b942f1831b0521121e34984868cbf17ccb2d966b0a36197c2424693802e3ae482a8967061a48c232fc03327f1121e73780c3090e32546438c990cd615fc43688990cfa42546498523261e197c64b4487890e19ac2bc86931cde030c4618c8f0e4a201446f8c8d2606596c83895d30b1a11dc1c8827f00e21adc1b748df8186438a461c487082219ac2bc8e6f0186155c401c4772009155e00b867d0eb248c475c8d950cc23ab43618e1c890f1a4c7378c8b1872329c33e8557090e197c65244878af2230c32684868aaf4c7440144878cfa13342bc87592472225c3fe883b109e46fc24385570b1a1d3c36186fb2316381c5d148c38cfa27c43ac923105ee218cb3e8ba290c7005c37d92551d5a1d3a401d09519391a4e5fb8bf917e210443358bf317e219f49f690952b21197e92c851b1ce114c6362840125ca1a4a148c773112a4e82061c7170e32030c1488c9b0326005c38b8291018614c438c8c9b1406200c2c185ed09a2218c2b88483289e433c00b87170e320a4464d80c3140614c4401858309a215c424185ed10c60a6432f903a90070a4438b87191936161414887170e32326c26b87170522030c38c8c9b03261c5c14885310bda1c6464d8a6b0ae11ac61c393588a631c5c14880c30e32326c0c987170522030c38c8c9b1006160c2688ca90ae2507c28f853116821ac41bf9407070e2ea456993d3252232ba358c7170522030c38c8c9b1006160c36f923d187e134465486b10e3a1ab413f829515a608eca0d87e1298d14c628f87170e320a4464d88030b063eb406186df247a32a438f871d0cbe230c8cc8ad31682539c2988cae91871b2c19081bb0cc5197e7d681ed0b0613442b886df247a0a5c1bb865f246e0f1a448c29528420ba2401c2910e2e1c6464d84d7084e0a4438b8c91195232142088d270e32326c06194912a2a4644657888f194616344018b4090c7109492284fc90071c5c38c82911936030c3528803021e40ac94048038e3e48423b6c38924f51d5e3ac8dc48ddf323ca7e8ca68c83005c9849621006918fe2c085a30d921b0c2b586590879185e00b8e6885230a44a3880c28a7714cc35044ed8d1a28fa21ec5a323950f8e095925085b710446194291802e1c6433e89e91b0a030a0d6c5f92c51030e38d8b170e360a445fc86b1035a1fa419682350e321c6c5f9858513a21d5c36d80c30e6506b638d81ad17ea1c7c43182db0a3e520438d89d10522478c5fc42db8e360a445fc8e6113a106b638d8291035a2fe2148c2910e361c7c35786a50e3a138416d959120261c241178897107613ac202861917ee10445f742db8e361c645f989d1057b1604a8442918e321c6c5f9871f0e3a2fc4268829111be147c40142918e321c6c5f98bf10b0610f20d6c0170e321c6c5f9858113a2168c4be86ef1d1a14dc46340c387120e3c55540b3802e4c048c88291261101c638c8ff2802f4a4400b406f8cd62732036c22f1b9d01ae36690e880c31da41c690ae802f06b400b938a804f1d9cb3c40258b1a3a6a00bc061002e1da429c863f071a16243994017804a06b4030807100de01b405995e3002e25241af8a7524863cb48d5839105b627fa00bc8e1262a15ecaf180b300c201c40368027002e3f7444b87e91076241c15e838d00d63834448851d0996135c27589e70852030c30b822f1e5225eca2495e513fd01ae470857b0dce16348164025804a14cc88140258b0e01843b486df00de01ac29d802507c600220d6c4c3135e296c26181ad00c20d7c15e876d0ae6238453084ed126a244c47c89190a463f7444b889f1076219c8e6810f0a7a01b403589aa89db4e1c3b6806100da01ac3208a4d11e61f9c3f79037109a21044618719147213342b984ed09de4c6c2c6855710da121c50f48f3835a01841af864112da0c4c26189af288223cc102890b21a6267c1d294f292170184102806d00d6043c87f4641934a1902461c10f0a7a4e9a320c0610eda130c0d6835f0ae623843208957144e1b9c460c52320591906030876d098608144d781ad06be0af4470857300c201c4036806b0a7a05c428c81a5021e1b348108641130e24fc291894e8c83434c9d587f1114219048e28a32912301c403688909053164476e476d80c2130c4d7875d071a14f431f8732804b005c012824100c20e2c00b802522021cca29dc5430a751c3e32492ba8e1b16048ce46f1807a4b2a315c17b223d) (q (ReplayFast.packedGroup 6 0x30c5d48ba316f22e74ab68ba1230615ec44b84f10722500c550877f840a53ca278c195175255b48c188970ffa2e84999858d0b222e7c2c2917102f62854584449b8bfe0e342c4919f0bfe1dfc459849b0732237c278851f0ca6009246fd66d194a13c428f8e9b0b3e236637e871289e346dc2c685391d35126e106819517ee126c1c894f31556194ca1b8b1689372fc424d865317bd126e1068589071a460c44b883310762fbc33584110afe126ca7884f0916706545fd8ca91922194c5a08c85047219ac6e3477f832a2ea45d18f9f16f11a4624186608bff413c34886e7032a2a142ff877f1166237c46c9463186e46dc384858d0b22225c61a87fd0b0a2a048b848d99736322446c894f0b1a170c2c887fb190e05ec2c29170973723642918b89a1722cea46fcc8b1872237c46c48b38efe065454286910bfe1b9c36987650b1222cc5c482071736147c2ef859f0b1a5774618866b0e792e6e3b291b70b1a43525c4c5890eca081c46c851f0bbe16344a7c6530ba5236618d8fdd236e3f8c7488971112e228425487fd102e5974adb90f9059a3e72459c5890eca322c61c8b3d040e22cc46c851f0bbe16348259123296e4a24087817b055a4c2c56748d98dce3f7488b92a511b2225c450817b021e1ff440b930b018a2b3a459c765018622cc4a7851f0bbe16346e8494f8dce030ca1388f98afe31fa459c6d30aee21fc8d2477f832a2a1434885ff17ee2fc43bf88f917ea15ec58b88b327b11dfe3bf88b38cd62fba3bfc5890eca1dfc28f82070bbe16342cf894f11651dfe37380c3284e15fc5f745ff8dce06540618bfb195232442ff888f194615ec3bf94268bff1d945a085ff0eff19ac64245ff840e162406185ff2bae326a2ffc6e7099a15dc71d89010bfe49e2348c19517522e8c5bc904f17123fcc2c48b09040e2e6c3b295d7062a2e7437186d301862e7c34884cd1d3a1dfc4804ff3aada2e842e08b9b8cd62e6a7edc59125353f268a78e169f3b036c7ce4fc3ac72546a7dec769041a092a7dbc769215d3e7e85c8b089eb7081c0de4f538afe3a7225cc20d130a12e474d4bdf8a3e56445fd8025804a174a348cb9d0aee2e7a347c68f0d220332542ca8517be2e226abc589040e43cc0de9247033205c25efca851aae2f7a7a4c68f24b612cc87b4a85a3a20e4c5428ba89e730b1480692ec9e6f1b5481c44878eb219f42438e1c9e330bac0d64f13846e432a785c75907bd3bf61898d8287bf1b7c1ef474b8df21d2a776c7592cf13ba63268ca48e971d643a54ee78df2451a243c487035935e637d835f1af1231e463874e9d4b062c52d45b78b6e0332730c235046e2cf26bacbf90aca226a4cecfe52c9525f620291a2832b413c0ca45658aca2cfa4b3c1e90a39159611d8ad089f30794a2c42918b1613e475281250a86081c8d185df00ae15940604195852206541a5c3a5266a1c3c186834a8e1f0e9499a875d21760d2e82a8966832b065428f8e610696322c6478b3718f2168e3359034832b0d2c59b85a3032a322c73780c322d231e4335886d206e21cc11c870f27763234a618b9c8b47065436d951505210656737834b1916323c148897d112e0654061916913390656148834b1916323c4be88991cde279463c85a3139a0654643497d9fba4c3c5ce950f19190d2e948834a8e1f192438791b3047235d21a5c6f712fa0d2c9834017802e479a756c01726893a5600b928e9d1b005c9934e85802e4d4273ac017264939c600b9308918f005c4634e69802e4d0271ec0172661386e00b931e89ef005c27b4e0d802e3d4a08fc017023d381e00b91308cd3005c334446b802e11aa6e2c0171eb5369600b912e9b47005c7424d9f802e3a526cac0171e7112e600b84b89af3005c6bc4d8b802e367a6c2c0171b1519e600b86789aa3005c969439d802e0e7264bc0171b451ec600b87b092cf005c4b34c93802e4292085c017021530fe00b961a8017005c0054255802e0952616c01718592fae00b956a974b005c8bc48f1802e23c253dc017269929d600b904094df005cb124a69802e5962530c01728b9296e00b9608949b005cb014a45802e451251cc017286928ce00b90a2945b005cb0b4689802e1a22513c0172075287e00b914c9437005c9bb4153802e054a502c0172b29280e00b95a893ff005c77e4843802e210a4fcc017294d27ce00b94ec93df005ca2749e7802e3ef24f1c0171dcd277e00b922e93bb005c89a49d9802e47924e9c01723a9274600b91e8904b005c41241fd802e07f24e5c017223526be00b910a9357005c77649a5802e3ab24cfc01722b1261e00b9032819b005c0664035802e00d2479c0171fb50d2e47988df052239bc0618ca10af6320c33588a910aa21b481b86f9071251c464c8e1d06960ed497d93bd1e9523ce46f82910a4627b48b48c7d29a219ac9ce88f3133d25f64be8ca70522320c377866b27da51c464c497d8dee0a44737916913561be43ac838928e225f43a5894892fb030c4be886d11323f7498789870b1a26941da943b20e205ec1358c96934b2c245cd89a5173d25f6a68897c93571be43ac8c9d18fe2cf4a388c95134a19bc567874b8cfa0a543a549a581864e649f78d510b1a261a479c0c3277e23ca4cfcba12a1e327a4c3c75926064e6c5d2434b8eb219f414a834b0e9706b43a745a38eb2) (ReplayFast.packedGroup 6 0x186430a842517492e5e905800313f325746cf84a292e7040c00b47538df60ef42d687528a87460c4508817112e1ff41ca8dcf2ba243e2148c5870dbe1d9409282070a860a448d1838922da3df40e1496d821e210a431c00508e921663ac800310c5210e5fd862888331064421412d8cd625ca00bc0170c62130c09644478642111a286c29507224d52096c12d0a1a1a0e1da865b8df63872286c12d0712005c329864d13f229f419086310e061c0409f853d209e1a0cb1b93330722111e7539476825b04b400b84c30c6104b60968017088e19f453e4447825a19c428680170e06194c3268c6d184a0e5498c904f2c6d04b600b86310986005c0018631025a140453e86e30ca627e432d857d0e02413c09f853d088e1a0e2c6859124a21934680412d802e535453e86e3002e18c428680030e02413c09f853d172e1a0c1c7812d0b1a111e329870313f240b40f7c64d2c6d04b629e813f097e145442c846928ee48040f784f1025a095c22341ef818e07e40f7906d23f2068416346839aa22e5c651896d0d052e5e3298b7913f11a0e37187170da621b4986873d206e1a0c2918b9699474f9c37187170da621b4986903710e61a0c2918ca31fb62e5e3298b969947328c3228cde9aeb19346364d35a40247e4160450d802e18c4286839f276646e400184bf098a0a5c0c58e8d192d29f63298a7c99472bc460a95650f9118ce1c693fa8a1b000c651850d0c66005c69a4d51a3fa196c337864d15fd34d61af8e049947005c3184c878afe339253ec64d1a35196e3268cce8c671d9c00b80030c6212fc32d863293f3193468646838b4e194c5b28f291839196e31884c5097e257406389d90cb61b2435e868293b307ec1c68585031a24a66a5809f2c95180626b86008d071b0c2fc9649090a199232dc6610cc6121431ec033053518de0fd83e68c63194c32b8ee8845b08b4332417782e601340bb4017802e1bfc31893b3031618da31dc767059d18de3b380031e9219ec319c9870d3d18c600b86ff2ba619ec71a895d1ded18be1c692648a770e2c77044fb899e13ea286c3a9074e13c2280c3bd077613c227dc52f09f513de36f84d10d9d13c625f84c5019912761d883b30199111e1c7811e802f005c215c67b088a14321a7c66b1839047e16092ed0589008626080cc802f005c0108671023e1a0c1a790b30b1a464a010c017088e00848c9853309ed0086823852d085629f200bc0170b1a047c01086710d0642cc1a74021827e140412d8447000612749f189f90686112401084f0893b005c37f8505027e140424e85030a1b17cc96445058d92143431d449d9d121124319849d0d9d140600b811f0dfe000c956863d0a0a3f9c1a7c6571a69005e33d86ff0006111c00b813f1b8e096c1a7863b0a021124010849d17d6196c1a184f19436048c0b7449d80061c9c34f812d028b00f484340179b8e111c001813f2d1614540108145068a4a4c0768016828b000c6e3813f088e1454010968b04b64c0c24e811f028a286c0b84145821e599c0a28ca31aa224a4643449d8a72049a1a7c6c90c6614720a2c49d04ee3d1a093c6ff09e1047e28f80031c1a3a4c36f84cf1d5a13dc341814520f641fc3178127218a3fbc0f0832313f238f408f805120d9049e36f853b024e280a0a2c6370c623a240a2834f246e431227bc003088e04fc83f84491d0a096c12c802109ee047c0b889d91ae93a1609f84cf0dfe000c742951b03da17dc27b85831fce52aa756ce0d23263a4e38186570ca650fa278c13f09e13a1631e94769c1b371c12d851f0dfe000c26384c1019a0514278c4f10e25371e37f8e349af31b8c2ba8591205935d6394869e8a0b1634288850489fb383427e4d51968219445b84ca39a2219446514c87992219446784c3583da03325fdd3df25012f7e0a18e84918f16a446345cb873e172a5d4cf29237643e2463c75b118d15261af854909712e862d084810ad52e7e1da8628973b09647a7410d832204325cdc12100690eae1d58d78971304847564b798afa15ec65a4aa18e2e41ca542c3a901992a061c3960e929f13646a848dfa8722b3a2b2c7f328d10a1e2b28767066e2fe41c688df19420a1c59f8c8f0af6329c0618c830cd608e448048df8aca1d9c19b8195194e253c14888de929f32bc5fc8b3f174e0e644a78e931ae9253e10694f325961afc2d283c905e6257246fc337191e2fe459f8c9911be1bbc45948df866e06546578ca717f2159459f820d0b120e345d38399021e06f40bd8d7529e6569486690ed1d9d22ce2bb84cd241e434a2b2c3370aca32840ca8caf187a2fe45d38ca71166413c64748b38daa15ec45983990dd6030c7ed88a70e7a326485b858d0b0a18ac8b84565866e329c459876505221592459c66b1905159619b8c8f187a2fe45d38ca70aca17fe2bf8c828acb2cfc18d86d50186229c50e9045216e1594087911f02f64c2a278c59f24a10cde2ff891d066d126e3b38286866f126c27888b3066e5644a1f90b9260d0cde24d84f11166460c44a8fe111be0e644a78b892c022a042c29183112a3f841cc8b892c022a0444b87fd09ae0cda540d0b91671253e8db858d0732460c44a8fe1112e1ff464e9601192a16148b8817b142a2cf246fc49b17ee2fc45fa865312322fba459c1951952223c5a08239254913c624d85ff032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c14782c0a487162c8208ee896b72d445a38b3b08162d6a91fc39129e548ee33e926ea0cf50e483391c4a4730e4470b522f83ce033253dc6fd14f5483e11a833e95df2bbc43f520d8a4a46fa667c66b0cda2a8a127c39921be22543f988970ffa0f0c2e984a90dc659b418d965d067609fc12795d30fb619bc667520b980619bc55a46258c4a146cb2d499b8526266a901c52315cd14760ac851ca3fb45ec9308664a3ef35fc0b851f18cfa1a428f4c2b129ba51928f3c297019947966a280dea3c71d1434851db8afa15ec56a42bf80aa0afa78ccbcb1772244c5d74e4f8cfa1d6437c8d331c9e3c643a74f918dce0c6c7c84c1784a2305a8ecc237202125ae13f896aa37b34cc1d683af09e146e62f8826092770584707475b99d21044665468d8eb61a34b43923b12760a3c8ec508fa372423a795c2f3239929b636186c5237a4732377ca6d0ddd010e36a8042977f2efc68e42ef85de40b2727c7590cfa3cac70e47518e321c6c5f2426584ca393c3a851d98b5a0efa8eac6630cca17e42424f2b9e561d3a8e9d6290cc147463d88662a34b2f9c8d251cda70a51ac2b651cb806a120c6c5469193f2022c30b8691006946f617982eb0cc546ee3539010918f14e446351b99dee59fa243c7590cfa1be43ab8486a36f1d6433e8487890e1d3a878c1c701f6060c87892c497a315fc6054a438cd61c92451cbd11486228a8d4c66b0cda2b628d2ccd30cde2c0a8c9c7170e32342a8b3ca87197d3d1e2bf93f48b4b169406643c786f60f1c1bd81e50701112e8bd844b0066459a65aca6d196a192c7a34ecd8d4a3b328bcd17907320e5c5f0517996f60e545c551778326161426e84830ae127d6065939289cb222c4fa920910ea13925e8cc2318d60e4c5e851678bf2459a781c6eb0e763c0c45d4f83a87e3e0ca914ced8e2e521a65ac64b0ca233b263fc39728c5245e48b866b0cda2b524a4c94918fe19bc5674a6da2ee45e4677491795ce19bc65a48e394da557c1ca839716f9235648b88e311a945e6205840f19a145de206840f197145a63d889f8a0231b54808444b889649848bd80cb0459459eaac8660a2c71b1c36681ed12cd456689d8e68a1cf120487351538e3630a285ad45b0e0d253e4c585f32696253c01a411981e604647bc4fc383c243120eac1d5247e0fa27ddc58b084d230e33d8fc32ba5189633d88c2854b0a9490546218c42188c3128fba8c433d8c3108f6c93f3198c332808d0c2d0a9678a89f880733cbc75a82a51ea1000601d8039000118fe06590b48b5316a431f514d8b0a4ac20fec1fd1a95451e0ca8b40a28b31142088c50a26b1c6c43651318eca177a3a8c2f10ea144be2028f40a25b4f945dd46078e0e225c44c88710c0d44a635984eea2471494489511da48e390a88dc4c302050b6e20682daa22f04d4412912d0199017e03b805e92873e1c4a1510b8afe2b62881c57d17f943a61c48864a1c709fcb2e50e184724eea090c12902422e92698c26328a60bbc6984a8f847208dc5474d9f9b3e2daa2dbc5b90b6d3a16337857f08163a1271fc195192128b60658a2c92bf034471f45058dfa141219bc703066d231e37c88c68167257c05949198a462462867c38b26c918c6318915292cb1b944b24f3d81a23cf23b8c6a50ee1024e10e809291230e1c4484ca9832a32a23a9c75b0ea542ee36993469337266c33146078daa181a51cd5fd147142ce38b920c819f07940674a2d817e28b22ccc1d30b31368e26b8da28ee31c743b84093803a024a2cdc4a50b3542be36c93dc92031c6c48050a3a146553a852c66d298d2986a288a60a147555493e852715c9427ea179422a12b427c02d842e9f670e5c7d74b89881e10345fe44258006107c2c5841d084a2e2401a40ff841a1624af780ff2c951c56092858b0be91a8e7d986a31efe1c524ecc0b513b141fe3c9947d28fd41ee39582c0857f0afc8de504b8fe250e2823c9a50e9d410620f86188e8f07943a34f218b723c8281dc817275940ce5b2852316a52e5679493bb170528c65188b94a05b1d64b3786891a6140aea008cb50af23372810cc0d0afe300a100c3b90401321e329864d18492de65bc8c87198d35d63298d74a01f33d42918d14a00b4f6c5aa41ef8ca61c0c0f74ff3a9122d442bf8b469f3f334c2bf8cf0992f325c5d7857f1771325e2be857b1755082605b80b5017208241e48c969f3b148c98647938dfa1e4a7b9c66f27313d3e4ff83e89e8f102c9424ee9a88e040a770d5272a813ab626794ba9d4f0e3c4054e93983a15f46014e898dc61cea584d1db16113a16577892e9c7b1f9c3f9902695df1abc27545439fce040a1f3c543154d0f963f4943883ff1d9c1f283e703fe261a571cf7315c615dc57744fda40213f2431c86324e1383602a80590385381650d81c29267162c499468b93c6462200bc859002d04de1dd868b29a9043609b811d021936ce2c48db29b9339c42b54bfb8d86372227ec25f05c60b02212c01b084a2fec20e86dd0006184c36486c309f9373e36e85ed1d81371e620866f157d367e58f8395165d143e900850e92e7278c5d28612802f367c00b89730006361438086dd000617b47d08ec11b4a1b3c2119551221e4a0c25b86629b3f457c00b4d5184be51b4a1644338a7a10ca66fc25f28da3d0a651c76707220f5cacf4bfb8006) (ReplayFast.packedGroup 6 0x3f8440b90d70e752e8638b915294b710ac0f744ef882213ba3a9c7650df61d4c33e8eb914b52e5e0ca8c8495f30e44548c2f70ef1296e09b84e70e9d27662a7851a8d1b13b4346498584fe55824bec7571c9d1a9613f936e8c0f1b4c30386a70d4a40e2485c5271215252e06382eb23a124ee663866f15f116de2db9448921719ac485492d8476481a485cee3081a3b32481cb6b11d72d6448c8b4c91c34c345ba48778cda19ac54947c98aee539232fc67b0cbd1dee1ca91248eef5134702466988a21dda320c6d9121518e674c86408b3b079c2ce46338a461dea2d2c0b90cd1018604d8632804b1a4c012402d84720cfa012d15f005a009403084f7172e1d9c184895d07be18bc33d81ef1945126e261895d0cf618c2127c51f12f900961278025005a0e2c2d280610aba126c2e5cf990b96168c6038625847224022e5c66b199a301c65d823926c116961278025005a457c0308d110ece0c24767876104fe30a41ef8cf10a461c2c317889707221ff470b4587930a16245d085a48a5b15fc296455d86121d822a4c2e925ea1212296c66b281113de53e83c98cf62572012c025005a457c5b88b4d0ca601845b58919004e2d62030c02d06120e2c7db8060804b0094329824e873f0a544489139150212dc7524061a03616241c580611f7a1d8416082eb219a0f248b59690849f00b418487670c5e0e4482c83c2804b00b48af80250c9a257433d8b6c804b00b4012802722be03fc5b290331af22d744968a5a81ff0e2c1848fb6804b457c5a4915f004a2d94016915f162603fc92d4025a2be2d248af8b13049e1b7c2c3923d16420e642968024849f00b48af8b1301fe3d4c5a940ffa2be093c1848761164100b68af802d09ee03fc8d2903481ff457c07f802d09ee469400b8b4d24be0e7c5b5857d09731dc48dd8e38873f13dc07f915f005a0a4400b84b9073e59dc570439f8972005c1cf967715210e7e8d284b9299e005c3b49677002e2bb42088d87073e2ae225cc01716b22a7c5a684111232489c5b588771082152428f835f097115262bf84112302244a27bc91d01fe00b48af84f7002e50dc85c86390cd61d9c1cf8aac89ef13dc2a4801721be225c7f987172805152627b801721be225c3368237098624ea27bc01721be225c43886e315262a5433587c90a92240a016c0ff22be00b48d28b711606334c11a84f70aba5054809851f24e515768af80ff005a46946698b0316e208d44ec84f796e233c42bf835f1b5a36cc4708d10805b03fc00b915f0e2e1b8c86f88970fd2213c01685cb0aba13dc3128e3911d6559474948eba2be157400b90df112e1fa47074625802e437c44b87e9109e172c2ae84f7002e276474d455d802e437c44b87e91aad13de37f87230cde17ccb2d8b4908ee5104ab286b70622482c27b93b30aba459a2e5c8eb0dfe1d9c1af820524f2172c4a58624805b03fc8af802d123a35a2749c63b1d253a6e5a4925b16c9383e11a9085066535a600b90df112e1fa48af8d579aae3a7481596a1204255945a4857f16a5355e00b90df112e1fa4337876716925594905839f873e3582016c91d15fe005c86f88951fc2355c261876715f2358493c8391005a41345784d5795b62b9c00b8427159e102c1af8fb481ff03fc461c5f311852ba6825887895232bf4570891915d9240e48184110b4e183a4ecc76907bd24ee4388df70c1e24eca578b42927753ec6b4485d8822183a3e4c4111d1e183c11c8a908c7340d474e8a950afe2a4a07fc91d01fd171e29385c6841f2a9cb368ab481ff457c07f820f14fa07bc8c188970fd2194c3268aff16da50e45e9420f81fe516c8af820f251e3fac90186390c1e46cc802900f21be225ca1b885d09d22ba231cc5a7046e08e431c462f840a092a107d15f01fe083c49d87c9005a18ba3e4d45b0e0a225c43888d528ae1c6435687c922aa3412317c767071a08141f5824b1e1e0814004816d0c5d24ee8af80ff11aa083c74e402d8b0a00b44a548d596f245fc7f9462f9f82383c49d94290c5d167e7878f3a841f457c07f91a5041e08142cf420fa8b61c1444b87e9041e23548d2894b13b1083e3368ccf0cd6083a4ecc705112e1fa48b38d790b4e4a3478c494b861a1d9c4ec914d130e1ec435e92608b3f1d9c1c6824b19460faa2c0c2391df9083e8708a9281ff0e344a5820f0b021da426192970a3e3a6c26384c11252079c2cf80ff240a355a94bc70322be130c3188539071a3a6c6fd90029e9f0bcc1f44e99811202342b7459f870a261c7a745818b02167c3b48e98a40744b438388970fd240cca1c920315f14a3e48b87070a46225c2d391a90fd244b4946d3bb16c945361c6927a9f0f0e3c8a64beb9f0e13445f54aef8afe14942058aeea4fb161493e4dc9940a372280ec09d2b81048e1c882f72039017e04e812300bd4a2e33892b2a50b17b433388b724dd2bbe3698aef112e1c14352947295df20ec577527d8b6248ca298c5310cc149e61c6835f040a0faa939c35f024a0814319942902f13c9e2c5801b02523c9a319c58b0c6524a61068589071a24a2722c35f1c8926761c6953481ff08342c480ff13393ede1af8fb6a4e304fc0b95265840a0d7c94952618902198292dc57d1d3949662c29584a4a30c6c1ba4171823a05c2922cc13237e302a52dc601213216141c790e71b46)) (q (ReplayFast.packedGroup 6 0x229c39290b70fe218fa3bfd5df1a0d1bc6378869e875b09fc1179048861b1c5c6798cab19aa102c2bf86d71e82023c94f422d845a30ac1d6830d14fe0ffe4ae84b1075f3b344ff43ad8efe0c32116cb73061a081491f830d0fde08b468f8f0b19e60e2c36e895b1a261d747c38d07040a335453f94f3075a0ebc2788cab081614848df923b07fe20e2116c30d0fde0e2c53f822d19e624a62c581211dd108b63f786dd045a463c683422d845a2f641cc87ef1252344cb0088b90ffa213cb2e934f04fe11dc3d349298e6a446c3f7cb73136a344c4948d07061a1d9cb3c8cf3099a0c2468c822d17b229fc31790e107221f9c3f78fe11082580485e8d1f237a32aa4dac30d0ece59e468c8b7319aa4b5c11c84c30cd618c46c34929861a24a469c8cf292532dcc68c8cd50cd615fc31243a98dd60e647ed433186624ebc3f7860d108244a2186cb73160a08b45ec83a91a32502c66a8b050cde413c679857f0db20c3489a8c2a861b0c345828cd50cde1b64a8289cd1a0d0ea64ce830d960a2dcc36c8cd50cde40441168bd9061a346436e83a928711f662c8934f251633b21d4c7f1206e1c944e687171a0e442c68f430d923a2c145b986d919aa19bc808822d17b2545c96b93bd0fda1fc443a89b4845b1d9c7228c2b16e60c544228d1f040a0d7c1c68a7f1ac20ea41f58391074e0c244f9830d160a08d4a20889b0fce05ec42687b107be412c1168cf31252570c68384771a26164484046ed88f633ca246c7172821122e36c8eba85031bb41404099a4020262140c6e917b908ce2b3962883eb1e44245848d0942021406987d9229207d4119828129163fa261ac4af18692516372894527413e4e0418f92a43f4834b29823915394836b298b00a4171c0c8279306a40f12a416981cd05fa39e2902d5d10ef1480e375833b2a4a22228f4c22f00493bbe1cc8eee94eb19f453a4223870a0a541848ecf253e047c876871500aa088c8118d8b25ea49b28edc7150a91476600b943695230e44548811ea37732bc61e839517f146ceafa8b26a31f1d9c8a65181956e19bc6024f43847e08f401a4e8b81e63a2a0a0cfa1230211b423184ab24ae3d0c0a093c28d8b478434f4141a30213142f68fa122be12ac92b8f43011a1b140a0821f06ae47420a0c4630d8a11b42559257011a30fc9a4856d0e52284c27881410a2946066998102a2a71b3c8068109187d3d0e699810322a6457c2f6808d098a13c43d891d11e8628328a9c4ab1f4216cc92b512580d2021424f90aa951f2a3c59882351589093e303824f28ad411e00b84b8941b561c121493ba35224ea2dac5b50e561ca477482428b6b087c2da82cf141a3e841214a0da04a109c61f8557020516d610f829b23c22832100c67d0eb23ae42ab923101de12ac10085b523161b0c49fd0471c3916d64ee85b50b0a24fa100c557095648c4077867d2b26475401982e113ba080414d43a5874a0e7a885c75d2299261635a89851bd9407e0c9927b0d82407a476c6d727c1231e2c488c6877f1b6447640b78c92178c31640b5816e02d41df4d69912e22544278fe11ad143d66698bb1072e311a819c2fb23d10b0eb1c92e70585399e03180691ccd270e4e1833285ab3d8c2528f68842f005c1e141438846106c0a189e28373085c16a8e58819f033c0dc446ba402560c1bd4143828640cc235825ea0671c0481945ff8bfe323a86bc325268541861c883950c5230aa090d18f02424182866c41f1fe537162598dc4a10b1c5c38c8d04a0d708742874e698c26185402e8e68a0b332a42c88c94a0971204116412d8daa04b277bc6ff2ba63bdc71a50398e2e1c6c55c44e58daa103c2725033864a57ea815c52f0a8e106231bc58b02524d6c90f43a9871a0ea431b50119a2615f466a4feb881e2d0a4aac6fb0a023872356c66d0d591abe19096108d5b08ec80844e589ca1ab435789550c193cb666c841119ed3c9e8ed910b15c91e6e19083b52c210086077802084b304fc3cd8e1b04b23cb2496c66d12593aae33890f694cb0a4c104499b827e4a4c026817291e7136401a4421a88a3aac53284210d92266c4794f19813a3c9a77ec40f081a3102771c6c12a653b262bf8c5094df1b347344419883229ba751c01b0322047406f4e5f918618c2530c7e90ffa18fa52cc5f30d1e51d227bc0d31cbd126e0c7838084131614a96863880c3018438185fd0412126c752420980c2000c2fe8ea50d261d9cb3c895d041219c433d87b103f653cc1c881ef263213da513c18f023a06f21cfc39f253d1c5601993388c7f434c7518a1482173b24b1e810a8b97298451340618bfa01842c3ca591d3501863b385fd0b0e1b7c2c580251d3643b47d583091a7248f431780610c7e56944ae82550e29161e2fe838d1d4a48941848767004a18bc1c885870412550477186710cfe0f0c4ff85cb12053b8e876838d244a0c2495484bf048e047c4ff809d00b2277c0ea420984123b3614a951e8b0f43b41c692250b1208349658e0d0d7e1af4880853b2c4600cc954829301361a046c585870909328e6518cd69d4b17f474d4aafacee2aba74dc24300493a4e33691d89c9f1b54336823b1fd1383e87a8e169c0b0a541e34a61853229826b4d2af25163bfa6abc67120d5328e68a891919e93216207920c8a631b24298496b92d6574a39dc8951142) (q (ReplayFast.packedGroup 6 0x11547b54c2b87e6127c94c908a85570a7415082ab1ea216d47974bd985420aac7a88a0d1e5d2f460ad8f1e96f3142c7b14b7383363c7a582cd6d0f0e1f147324ae38a223baa53fc54f24ad25f64be8f6c94cb3d8422f8f6a942b390c7b189f388b23daa4e5c4611ed526d6150897d8cba3d424adc5031ed1241e1bc8f5090b307340e48f690a0e3baa077c0e91c8603bc7b78f588be317c4a3e40b5816a274a41ccd770e65159626b853d278914c611a95c8877b0ef429895c31fe608d44ad8c97002e20e2298c3bd0a6208d47f945319fe60ef42b2885905f64f9c391895b192e1bd44be8531175255d44838f9892fb0e2419081930c520e041c8827f2065256e1de856510b20bec9f38723287253bc78887ed0a620e443db83890326534c1bf48398aca21649f383bd0e0659dc4ad8b79112e22848af87e9102e08bc1998f29021e210c29845658aca0ef42b9958516f2018400b96771fe515962b9838d2362570a1dec3bd1e4e15cc75795c31072005c4ad88970fd215942988ff311ab47a479448398ae60184ac28b788acb4f9cb50806125fe2de21dec3bd1e4e1594ae193e712fa23545cf86291f320e442e9858d1071235629883bd1e4e15944be895b11aa225a4add3e72b86437c385895b1f3123563f495c31fe63ca4117915f11a925f69f3854f10b20ef4ae18f270aca15cc64b86e70e0e225c44a87fd0fe60a9c29883931f223f5c88f899121e25a3a153c193052a0a9a4adc51f1c3d15962b295c290e739c47d380348acb216400b8c970ca62de48af92ff1fe608bc29893bb29de0e4c3f3826f0ac9219600b85d290b356b47648c448a6314c45e88c008a6315ec881443d871e0b24160809d14c90ef636d85730ebe0ef4757927b15c50ef61c78f26876f0bdcadc430d82f649a2153c6b1260108b65b9843d076e347c38b822d18e60a9c582830d04fe28348af8d1905f6393a186c2a7160a0edc68f830d1a2614c468385910db210f438b87ef1a3219b411d83bd114e1c94338884d0fe21994196847728491fbe9428fa0877b1b6438b866d04761c949fb8cec854f0a9c61583b71a3e0c3468985311a0e16441168c7325fe346411c94b717b229fc14a838928320ef49cb84f08edb4b7c81f86648a630edc1538c2b045a16140c98531160a1ac43f74531854e30ac66a81930b0a1b6421e83b71a3e1c5c1c4829d0cde1c943f885311a32457c11792f323c914c61168c73087a1b641db8d1f0e2e0a9c6158cd50cde1c943f8823b277a21cc8308bd8887b0c3480843bd876e040c68c8d1f0e2e0c345b9863119aa404489f43b78eb20a9c61583b71a321b743b685ed0cfa0ddc298938e876f2dcc36c8759054e30ac69983b517b20edc3b68cd51a0e1d2c33589cd28162c121dbcb73054e30ac18683891a660ed45ec8313076e19f46898759059e33cc2bd8a7f0d761af4396874f2316458433084b5141a0de458295171436348c0de866d29d10dde3658d3306ee462a186cb73061a0ef442c8d06877b0e441538c2b045a31cc99186290d9a2f64a8383971a3d0c3642c8d07077a16241538c2b071208b4639830d10ca2c148ff8d19047621cc38b843d1a3d21ce36c90a70e4a07c43f892f3250121661de86d90e32335442c8d190cd61c9443687f110e60c34a8b832d0d6a183420684c3195521662c482a721d230aa1deccd5054e30ac2bc95051a0d0a9e11682a71a3e0ef41b4897c8eff1ca41c7809b2d2634aa376c6d90e361c944028901045e1f8c70b865b85ee09fc99b43bd854e347c37d86ed16e629fc32d83bb077a0e3c3bf830d202224041179117017230b23bfc2a71a3e196c1de83bb0df61bb41538d1f14fe0c343ac867d1dda344c3a78cf319aa16343358d191f0e341c2788fcd1955196e153865b1a3d16762ce81be8ddb0a9c68f875916e61bb468c95171e521fb43db8875160a19b41b4822d18e6429413f867d2316178436186091c3a1d3c42c81ed23ae48c2376cb05054e347c5b98315045a31cca2087e70cfa48ec85b827f1c2e3f5c1c894d517b10a9e5b9822d18e60e5415386ed1e52412444d87f10fd240dc0bd8811136a344c3bf8cd48ddb08b463983950e6a1bb470b88050ffa20444da8d1312b6545c88d8d1892b708b463983950dda385c40287fd102226d41868d128ddb08bc15382f704fe0a7c99b8b04854f08b46398395079e205c36c822d18e60e5438d83cf175220443f487fd21a6385c087827f0dda1c941538b0519aa19ac4ad46ed99aa40442bf86ec936b08b463986d90e36413c679857b0e4a26d4824822f19aa19ac8af8d18936b08b463990f905ee09fc1518b05071e0b048f98cd5045a31cc1ca871b16e61b643f387f10fd240dc85b88111c2e285487c827f02f61dfc8088725054619ac582895baa9234623bfcb730db2256c4e6877e92b70a8c1868b048fdf1fbc5b94839852a4c023f7c585045a347c639917122e605ec61593212bb60c543ff87fd0fee204491990f917b21bc61339026861b08b4639830d07221bc43f78d1f072e1abc5ec47efa4520c32378c30d072208b46398c2b072a3f5468f430d8eca1bc43f783871d4e1d9453f85891dc65454708803d1a3220e468f84c3061a19ac66a4839a9fe272a197c6d7065d1fbe7538cf30dae1d94615871b071e16247088b731a32081c66a857f0cd6) (ReplayFast.packedGroup 6 0x3d8c06b815b0f021e1c41087c501de06bc7b08f6b02763db434d885903423d6464987d3009906be25580ef07ee11b411984c91ed216f476f415b81ae0114762803b1ec627cc03a40c19ec607c40228ec51e0a03d40e380c11c8600ec06b815b0f861f043c2909100ea060c0b188ee82b707c47b180c11c86035c0228ec500763c140e384ab01de07dc2de84c9089a11b403a8f610f021e14410909d028e3b1c7588eeb03d60b52060cf0509560114077847325aa13247b485d902b63ad402580c082ef011476280f51ece05dc73f8e430347066c7b0414781de324c25580451d8a1ee47bf81471eb227741728e52828f011476280f5038e1ee40c1854f01de324c0d08f6d01b61f4c0fb8f5f05d6051c7b381a31ec60ff423386630be643020d1c1c7010201a42538228828f3fe47b080451d8a03d406a8e7f0b861e847b488210a22051c7b141a185ce0bcc7ac87d31ebd066e1fb805108de3b4a0bbc0451d8a035406b935f0f463da47b085111ff23d8c2a78457218d058e2a78ff881ab07c4022851f02e502be25585bd011a011476280ef0082058c78f85dd03b63a3416580af014607647af82eb04aa27447a88f59054202547a88f67008a1e3c3c590a90fa2551c7b083f71ff21a8493791c91c823cba057cf6700fe12ac046804501de02bc06880d51c863d6400589dd13a23db47af87370b363d841fb8ff90d4249bc92e40af894a01a485580af2152153caa38ff91ec1058e03f84a500d2011476280ef039a034c73c81f705961f0c64990a103c63de4775415b808a3b14020807f094a01a42de80f503a6056c7b385dd1e3e034c7a28e571cf21f0414e82cb2122060c7bf854f06d20a0cac9863d1ea1056e0228ec501ea12942cc854f1ff23d840a6d547293e39fa029d6131dd500fe01f8d6c809b07947af40459b7e01340228eb501de014c092d2cb013d03ee7ff8e42808b03ec78281a302b63c7c0928e43008a3d8402d804d1b7e05342ed8f66829b022406885bd01de05347b1845721161e0c3c3878d0f8a07dc9af81cb1ed23d7c2578d95134a057e7a88f3d1eb105362c484631dd23c3207dc15b1e3e0494721804d0b7a3d143e187852142422c07d89cb1ecd03ee02685d11ed2053477580fb1db1056e103804c824b01147b080ef02c611bc0a4815b02ed011602280d101a62f447214045809a01147b381251dd6058c2de8e430bba3c7c73182ab0f8504961e28045808a3bac0af81251e0a01342de845d21161e1c3e28f451a0d057e0228eeb009a36fc0cd81a31e3e05247218d4d20063da2092c1491c850116026804502be209c3c88125012e3d8c2448f650a36153c0d087d71e09068628d804d1b7e068c386415f809a16f480a87c51d8e398c5b98f04824b0fbc22780450b7a551c21a94c91ed202b42538f650baa3db478f8e570d3626d47ac40fda11603447e3404d824a068475a80fd009a06d478f819b035e057c0ad8f05089a390c23a908b0a361e048b88511213a33ca0dacf6b024a068475a80fd1ec2013422681b51ec60fbc0db8f6702c6390c84588b10f020a7441091c71eda1a6c5ec8f58836f03f47b0804d024a12ac0d081b51ec60fbc0348eb501a63dac022807f089a147c23a81491dd6072494185150a321be49668f0501f63b1c8e78ec30f561ecc3c6882b012a471c142897c836b3ad4226846708d2146c7b38e430a9e422c6a687811ed21ed49268f05038e593457141a181fa3d840268dbf036e06ac0da81a11e3e1ccc34e8f05038e3dac34b8f5901023db406d82d304f219a46554147894e498a092c125028e0f160a68f66828f04940a480fd0a3e013423a81471d6a390c7b081ab1e3e35342888f68828f04940a480fd1c863d844af8f64824b3bac7b28147024a3d9a0a3c04d089a058c2338e43078a3d8a092ceeb1eca03f47b0804d089a04942348f632992208c413878d202a3b1c782819b03423c7c75a804501a6384a092ceeb1eca390c07e8f61007e0134226895f1d6a06ac0d08f1f1e0a3a0c6b640fd809a1134092805b08da11bc2318e431ec603f477581471eca0f1661594c91d6a209c80a81a118e5051e7b583f7095610bc0a08799192d03f67b5800300b6049407780fd028e0fdc2558617085e05044a5902e828f01342318f6308de390c2268f65028e06846158eb4828f03bc0268f6b0006051c78f8f05038e118c7b18f65093e11bc72180d708da3d9c22683c51ed212bc0f580cd05961e521e2cd1326bd04be410909d086a004c097404da0ae0132155c785034b44847b5404d809a347c7b08dbf02be058c0a68f1f1c863bac06b803f1a460f1403a8781213a42fc76383351e0a0a1c1c481a503421a7475a8f59055622c21e2c04d02c6390c68f8a64809b04947b388ad1a3e3d840268e4308ba0f144f289fd0a4627b21e2cf67024a22b468f8f61009a390c22e8d23032a223c0878d6128c60f147a59307062638f490c43c59ece358468f8f61009a390c22e8d23032a03bc4cd813f1e9a555c0ef89eb12960f126b0cd1f1ec23d9c0268d23024a22b47c1926500c21bba691cfa11a3f04940778427099241540814d199eca27cc6154d13a12e5322026c0ef0099341e0a38f1e99e73b1c7754cd5a9923d8a655cf6308d2390a64bc0031ec603bc06687b105963db431084a727f931ce7638f04985b)))) (q (q (ReplayFast.packedGroup 6 0x29c78280371ed2074c0228ec501ea3d9c73f87a10f6a189c0c1409f806e3da47b38f63008a3b140538f0501ea02b475a814d02163d8202bc0371ed202b475a84771b7e390c05080d901ae3d647d28f1e806f12d40228ec5014e3c1407a80ad1d6a3d9c07780571ec200dc04f9429003e390c73f87a3090a1e84051854f0f5900de0228ec500ae3d8402484b5014e3c1407a8081015a3ad47b380ef053a00dc00f804b00aa12147218f2f0a9e018c22e90c71e3e19e4165828f1ea2085414487d50f0a1dbc03a83ef01e23d8a01bc0571ec200dc0228ec5014e3c1407a80ad1d6a3d9c73f87a101aa3c7c0d980fc81ab01147628f67014e3c1407a8e7f0f4a04640f580d481fb0e3c782808d008a03bc6df85f50e6619e41478f511e463d7c4d5874907ba198c4fc91370781015e056810b1d6900de05380ad1d6a3d9c0228ec501de03f42b1855f006e051c2748f6123f6015c0ad403781fa157c2b180a7015a3ad40228ec501de00dc0248f6123f6056e51c86b0828f011476280a71e0a03d470a80fd0a9e0da40228ec5014e3c1407a818481fb0da425a80a71e0a3d9c0228ec501de495c7b0804909d2051c78f80fd0cf1051e07a8e151efd03f60228ec51ece02b475a84b524ae3d84274804906d2029c78280f5011a03bc16582971ea2045c3d087d11e4603f41458f5f0422085414e89ab1e5e49bc82e40fd85960da414b828d1ea1029e0a385691b7e03bc0568eb501fa0d5c0778c93028e36fc07780ad1d6a03f47b48f67011a11dc0ce952d1e3e0734053815b1c86035c050415b8596012ca148035053a0a3c10892a91ea20a24a9481a0814f170c0228ec507da0fdc1fe8f611ec613a422780a6828f36fc07780ad1d6a03f47b484ab1ece011476292570a3612140ce8f611ec60fb478f84e9089e356a07ec08d0ace079c1198031003e17e40d38fe5013e45848018689218902b67b380451d8a03bc0478041015a3c7c06980fd1ed212ac0a38f050ace079c7fc8c931ec213a40ad8eeb0f9616f496686f92125056e2b3819907120a5c87981ad2599051e0568f1f01fa3da40228ec51ece03d40e380d503d604643d28e7f02ee3d843e08ff921220d8a08cc7c3028d02b67b3808d008a3b140568e4301a204647b18457211605d478287a302b6058c7b04175815a390c7b381191ec6115c845878710921e0c40e8781104211dc0cf8f69008a3b142b38ff91ec213a41f79263087214ac20b84a70c8a251208cc477015a067c7b480450a2205d2056c0ad08d206d2056c04503463d8c7b3814f1dd6113c7b58f6307de011476284e900d207c4020807f01de36f46e080f303363da40f081b724c610e405686211ef204647618e950f561ecc18b8f51103a212c10a84171b0614aa0dbc4e90082208c413881d10921054294857d092241420cdd613202e551a07ec477033e01147b380ef1b7e034c0e685c303ee066c3e18f612152551c7b1846901f906d66df80ef01f9067e72180d1014103f6259851b0992067c38640f181e23c7c0778dbf01fa11a47b58e43030303647ac82bf1c5103f625984c90eca4372078c3fd0966035c72184691ff6406471a40a19eca16340228ec51c8600ec07784ab0142132422680750f021e1c410909d105a2124b098eeb01e23d5c7b182d51ed6325c21d81c503d218843ca8f5f0cba0b5a078c4ab01de13242268f67008a3b147b08fa109d2551c7b1851b0d4205e47b5808d01de3e5c16586811eda12a433b861b03de14aa050ce43008a03c47fc86a1014103c62de8f67008a3b1401d8f6108ba13a4b2140a18986265c21386111c61004e89e8074801703ec0228ec5008203f484588b10cde1e043c1829d100e208484e87b50eea06d47ac800b1e0a38b4270907521861a6c0228ec501ea03bc93791e105c20da43308c93038a0602005cf5900ba000c0228ec500161a6c7b6926f1e1a3d8c05083ed002639ec720400b9eb20a7402e822f008a3b1413f824523c2087c8e082e10c220da47af899f1ed203c408a82b10fc240dc9dd8e8b22563bac0058f6c81e3011476280f101e6281477586610017078c00541b5853a0174150910f1ea106be1fb8ed10a35014e0228ec50a16014a085c10b008a38bc077805707ee10bc04691fb035e06d445b926f2222457a0dad52d1e862e9430a41af81de47ec02b83f7085e0234b238da3051e5522085c0ef23f60e3c2368a83021613cc774405188da0fdc0228ec5036a06bc281850b1ed23bac0eb8f79202a1e1c8458e4300a214cc21441b58956013472a8f1e835f06bc22683f7096640648bd804501de36fc73985f322a61324960847b084d06be0d7844d22f617cc28d8fad132d06be22680ef1ff2159caef946e82b7011476280f50f021e0c3da878d02b6060a0afc0451d8a3c1472180d10076018c07a808101de3d843d18f671e623d8c47783ef1162422c7b587810f0620843da876b0f1a0284108815b1eda060432c869706d20a14509829b1ea1056e07781d303a23da47af84b513be27440af41259dd603060e480451d8a03cc03280d3008202140778dbd1b823dec72687ab214240542de878d0eea1f0c72e8117022a12242708f6100a211bc214946f07da3da40fa8014815f3dec775404d9ec612ac0778dbf01820134721847325aa13247b480af1d6a012c092404d8182) (ReplayFast.packedGroup 6 0x3cc03480071e3e02140778dbf04323b1cb4a83351e0a3d7c8a58f2f008e11f4418876f042208547a891c323820f6c1ea83dd21ba0b22011c0371eca0fcc24f8e2280273bac7b180371eca01147628e430076285401194c8801701147628eeb006e3d947b1849f00163d842448eb50026390c47780491d62008e413882b202a1e244ba8f788027011476280f3006e3d9424f80071e3e06740b48f051ece073c2278e7f025e1e82005cf63000e3c7c077800b1d6a004c721816908de14542ea946e802700dc68c400b9dd600dc7b28f63093e001c78f80451d8a36fc7be819d036606c478281cf1f4a3d647ff8e43007603640058f6708da39542588eaf255a3dac77486308017115c03a812f0f01001e00381cd006e3d940228ec500463d840248013001600e4226847308ce390c7b180d700ea1e1489240398016008c7b08007006e3d940228ec500723ad42448e5d0f1e1e34850803f00a63d8a01cc00b0026008c00381cd006e3d940228ec500723d8c02891250096428402088ee8073002c00980371eca001c25081cd010a142c0298eeb202a019401c91488097004c00381cd006e3d94028885b224900fe00980371eca001c25081cd010a01a402887968073035c88e400b80463d840228ec51ece13a401c91a30016001c7b385c30b1a07c46448589226100e601b8f65010a008c7b080070942073400980391c86011476284e907e211342348d5b1ec5004e05280451d8a008c7b08049006e3d9401f8eeb0096390c026850b1ec623bc009404d83e201140bc404b807e3bac003858d006e0114762804d01ea3c140f1804b1cb60662026c03f1dd601347ac80571ea20b6434d8f6c80af00fc775804d1eb20b2c0118f61000e0114762808b0d363db416f8f5f03d222947b1814d02ae3d9a026c0ef05a20b341698f5f1ea23db404587a8807f00dc7b280231ec2011476280071ef600fc72180c11d6a491c0228ec501e600dc7b284a1089a11a402b8f62807f40543c380a5004606947b0402383e201140118fff02dd008e0118fff1c8600fc7b5404b811203bc16580cd09623db416f82d9120e3d7a01fc46108b22de47b34023807e3d9c0258f05011201340f1802302ae390a011c0371eca001c0228ec501de018c01d80d700ea1e044108023059603342568cd4809b01147628eeb009a390c01d80d700ea465c3c0404d80963c1401f8f6708da00dc7b281251d6a06a40d385331dd23672025c03f1ece001c01b8f65008a3b142aa90c7282e390c3dc90a10083055c057403f800e07340228ec50b8603ec01d8b04800f3da402680371eca001c24f8f630a2201140f881728017116c7b54007800e3db40058f5f009a3da40f8804501de00fc025804105ae3a540f5817280973da40348f6300ca2b8a01fc0db007d01060038f6d00163d7c0e580371eca021443487bf0fa600fe34d8f58800f002c7af81cb006e3d9404280451d8a0b7c0038f61007e3ad402080d3009603ec03180a0809701140268f671ed207c40b98511185a3d8a01fc0071ec23da40778dbf00961134257803f1ef9012e0058f5f05be072c01b8f65010a0114762804b1c86018c01d80d7014341f46b6404b800e3d847b480ef1b7e12bc7be846f007f0e3c80184c8800f002c7af82df039601347b380371eca02140228ec5080a13a401c8e43007e001c0348f6301423ad402591a308d22782050c4890b1d00fe01b8f65010a01347b3800b1ebe072c16f80391c860114762803f00963ad406984892d321e5a025c44d248d00fe01b8f65010a01347b3800b1ebe072c16f80391c86011476284e9080a3da401f80d301b63ad47ac8f6b0096206c410813b1ec611a477885cf1e5e186427f8e02809700dc7b283f1008a3b1420b8603057e3cba01fc0371eca02140e582df0072390c1f880451d8a13a402490ab0f2e3c6c3d2881f21621efc20a84891d6a012ca14829d0fa639fc7ac801101c2359c7a8403980c6117406b907d007d002e02681f1008a05e40228ec5009a3d9c0058f6109d23da401b8f6501de00e47b68e2113563ad404484890b1e027e07a8f0480733da40f680ef095e274c01b86710cc9002e07d804d1ece272c06b80451d8a00ec7b481ed01de12bc4e98d6d0f061e3404f8eb5012a00e40058f6a813f1e0c3ba87810fa21e1406b80451d8a00ec03181ed01de12bc4e98f510722021c7be89ab186a269414e8f6d05963d646b38f930516472400881c70f7501367b484af009a174407784c880a3034c06b911d1d6901362818f63006e3d940228ec5089a141ca6480a11dd500de01b804d013e256a026c0511e3e013401b409f80a23c7c0e6809f1d6a011476284ab01a600dc07784670a163bac72685bd0991028680b8f7a813f014478f803701de36fc02684671e62146c75f81a70e1901460288f61006e36fc04f8eb509563aa472a8f6308e601a47218f6b01420b2c0568f6d2626188409d84a7092a43bc05180a6815b1a5c86e40a79c8642a40c090aa814300dc2558e55089a3aa47b180511ec202340228ec501de19e45198f971ed20b547828eeb01ea015a04fc03702d2390c028808d0956027c47788b1053a057c7b581db192d027e754803680af3b643d9882b1d61014601b810b00a23ad201bc045015a3ad402b804b013e00dc7b08465035d00de04f83fd0966)) (q (ReplayFast.packedGroup 6 0x4b0c1bb900b0cbd053e0b98b651532169c0a7866d2ce241c45978391226640ca0a7c1730b4e005c54c8b650cda1c0c5b590df112e1f7cae9814f04fe53145974173924a3f9c8c48b470206457c02e8a990cde17b45b590cd0482087423c8b670c9a3a720a3c703168e1d9c2fe814f16ce051c20883df008105be1de8e9c82d3169c865414f96d2005cb388b6b16ca053c74e8163a09e0ef20a7c66d07922a620a3c1470cd62d1a0a3d2a716d1050e267902a827748ec13f92391a6504be028822c824b1b742f68847229a1fba049cd2b219e043c0bd8d2c805b04bc0928143184200b460e80932c1a0102049c125028630840168c1d231217ac097813b09c241fc0498478805b04ec5c08b1f0ca600b20a1c885025d049609d8b1f025e307c4428124827704bc09d8885184104ee09d842b025d04ee00b813b077a04bc4c981431566051c74e89551845050e0a1812f132625520a1c017183e1b9438388970fd22c7c611814f045e0cb435a83110286307436e823d02bf08fc0adc5ed22b1053e09d83bd002e3a74600915f069d04ee58f812f029e30840ad815f183a04ec00b89932742437c60f8fe71845057e097814f1842005c58f960d2082307c11786e51385056e097899302b6048460e415b825e053c6108b1f22fe04bc0a78c21002e043c29786a11802304c3358719049d053e37a8544829b14f493841478cde30020a1d277180104be9488147183e050c9488c21209e56445fa8147183e192c3728705112e20ec0978103029a49f4922414da09e01045fa840b1801051e09789930a85050e0928b1e8277225c11c92b8825f2c7c0978b8117ea307409c8c00825f04bc0bf8c2082731034335865504723824870412f98022c7c2d18c1c824b0494610864d1702094430d8367067e001c11c91b918390496610864d170204949078ab2824b30845c082510dce19347c5946907221d9c30d8309094653cc0b3833f2d0639447ae411987160c24770410b8fd2438207ecdf908a637d207dc68912ad03ce096889681e3391403040ef908a0182070c4d107f10356acb861481a719bc43640c18dee446a057c6c524dd02b6ad0922a814f3d2c63f888e814b497c581823516e1028e90f8dac814316bc8b9409f8d1e28fa03ac1f32b6101962f682e9047a08fc7d484830069014e2668d6880a30944003404d8282137c8e6404b9de6135c379888527aa396a022c09d05890106948804119ca33a4659866b206a2d42020c041008e33a40228ae500961934673965b02821f1c1e483c0809733a48af822f008e2ee419f8b50808301046728b51008e2ee46748a2b22be08bc19f864d009501060268b51008a2b94028829509da339c020923b19c90146674804717722d4436983bd18161c6c0288c511c760e4c48082752cf501466058b51008e33a41de806119ca0d54480404799d2011c62880511816014c33880570cfa33aa02bc395042d014e674804718a20144605805319d62d4402b8ce5009a33a40238c5100a2302c0298ceb16a2015c81a8ce480af49bc13f915f045e3ca43f394d5216e48e2029c0511816005c0298ce524de1a945a84053802e014460590df112e1fa49508b5080a301145728017077a1e6c3578ceb07223a7410b867124263394026c66b1965011e0288ce9002e211467590df112e2d443f488d4808b011462883bd009a33943368237008e33a48238060808f2d440268ce50cda011c6758717008a31441de836100922ee2026c04d008a314414e8053008a3144026836117721d9cac7968306ca001a029c3610dba3bcc2f592c11daa0884284404d808e33ac0228c5119d2013400b90df112e1fa45a8956500a33914605404d853a57546748bb919ce01348e24047808a31441a588450cfa302c5dc831b008e17b45a895650fce42dc34a4047808a31444228bb9053a28ac7f38ce716a22ba4a064045808e0112026c8970fd20e6a022c2fb252233a43698045177228ac1de848d19d62d44833804b9fce339a024c6d906b501160bf8045008f19bc659404599d2005c0228c0b077a3a743418cea808b4a446748b51002e0da414e8ef719ce1b9438388970fd25592020c64900821c5c38c8ceb0eae336a020c3bd1be100fe2c282a680770e5c9434039827e00e47c287011b0a0d6201cd15f0016113410e80390c36111483f83351cce00ec044808b010e02340018ebd1cda3e347df8fb91e2e0344b20849f104e42a480a8f811dea0d447d781d11af900ee36e80390bd6457c10e907f1d821a2a01cd15f25c647e405e821d0286184c8af92e320f21b2c8ca400ba2be3e14005804f174a11bc30940378dca0a02011c029005e2f7a005cfa108e211940188029027201e4975961f00160474a2a400b83ce08cc3d889ce800f001c7b0800b08c6004a003c013089a008c72180071e3e36fc01b878321163ad47d28e24806f011476280391ece13a40118e43006e3d941f88013007611340038f1f103a1dd420a84891d6a067404f8e7e8073004c233800a8027004c0054023801611a4009c0071e3e03bc1038ebe8017001c78f800b029e3d8c72189f3008a3b1401b8f651ec6001c78f8dbf1856532475a882b0f1249d406c8fa51eb1002e00580371eca3d8c1f9849f002620bc3d54013806e3d947b18eeb0016008ca64844d07e6127c00980451d8a) (q (ReplayFast.packedGroup 6 0x19b4b3b83c4814f0f6c1ec86fd07b203bc03083bd0cda0f743288e3501860934a0187f5014e536c58440a78e06029c90594691e950f76077870307ba482ca1b888e87bb03bc1de866d125a0f161e2801287b710ac1ecc3bd0cda0f6432984b887b308ec1de80ef0cda004c1e28645200a23821e2ce9d11d503be07783c487ab04fc22292bf2ce90f1614e8200874f0e9c542439b86c2091a1b2cf3905810d8e88a82c88287511420f838f244a1b7c2c5814305264aa434083610d32549c6d14361806617ec149835886b719ac37643598cc6461c33343579f4241543ab9257137d0d4639290450fe20c541998235156d06d638086dd088a06d43c985eb28fe006c0f4803913c60d0c1a28349017648dc28a907121890d3e2f186491d250d2e220961f11e61462125c1fb04950cc688483ea85bf27fc1be42d78afe08e4335841106610b564d583e8859b162c828902903e2147c0e191a3011e44ba165c313296e0e5c944826724050b0e3928043057f1fc443e42b19e5200b2092c76702490aae2f186ac854f1aac152c0170e0d0a8681b835527750a6e2f190e104721924910428da92e3a7a145c5910f910a2636c87e312021c9417b822f100a573c16042858aea1644a4242838cd615f46f8428190e208e435c4255872a2614306424f845e06e2011c5251e0d006e00d8022808b0e3c0224245a5c60b0a120ceb912a908ce1c78f1884430e2451342198afe13ba108c32511f907de05e894a83eb44ec8e841e98bee2e720f2c9430779078e38d888c83b71b4c85341d58a4a3a120e8c5ad09cd073e2268cb483930e340ea41c79d3237220e2c6df17d506e61c79116836f0e5c99d41b590c64f020d9c395130906c685b813a835f0d54a0241a98a4635e20d0c3551e51012e02581a1209e39bc06181a90fe2252439241a9967a06a45d1804b11bd06a60258ca90342413c73780c3129221fc44b81a702fe329a0d3c01721bd068682788f91915012e0d08c3900962fdc4f881a586120e1c14a81a5064e047a0d2c3ff2c2105ce14a86c12bc205ca0d0cb3d00962fdc0d08ba319520e5c18987c7194a54e43fb81a5102641920d2c295070e1d8408f822f22864aa20d0c1a5034230e20d2c04b1c8a2fda0d0c1a500962fdc1908ca70a1a06820d2c1a7194a012c5fb86db034a012c5fb838722820c8414a961123320e440d788bf102e0f3c17b81a9253d06be65491eb209a19c464a85610cc9069e02587c717ed0696a8a8c9c80972cf40d3804b02fe2e8a025cca90732012c61c81a50fce3ca411781b10fea1ff470b827f1d9e06ba0d8c1a50fce3ca4117804b187232a41cc86eb062a0cec1268235159e0c247d192470011069619a87f30361012e0d3804b19520cd41b488b9117e1fa43fe8817172a3f5c87c822f018a0692025cca9260a16342a58c9d20b214fc02541b199522e8c77788c31949069e6548ca706d20a1c00b953d045e069c0128c38835f398456741a79952329c3718369050e005c38388a1102e225c3fe953d045e0e549b790f9240a069613f82f7266e2b3a0d1c3130de2499a0d0c01719520e1c1e188650ce2068464e95330d7a45820d0c58d22e641620cfc7fd1f9102be057915e82e32f3468a839718cd05a61848767098a18bc4ae82a506121d9c78a87a907b23e847ff95411c0e11b40b840138242004c1848767245605a45b48b670c9a067c090801306121d9c262895d0ce212c4317816916d2004c4928391149a0f0c5b5419f82d22da45b3864d0dca067c009806116ca05a45b480130ece04841c58ee90b163e1c90592c716b5067e090801303370c243b3927882d31d8c009d04f168e04840098b67124a0ef4020804d16ca104433586d70242004c5b387c7005a1c6c401965a809b574c147867b2552596c2f987c71fce46240568a6b13c61ca402688d8829f3a440164013802619345b4864f02d1004e30d8b2f02420a7448f814f16d61ba40098b6928ce225c44a88a10ffa3f843f9881703362c449bc93050ce219cc2c6819f005a55ec87c8fd71322073406d81b8833f048414a8a8122c227d4364919123a9066e30d8013029e2da4a3388a1102e22547f08b6b0dd22cbc0cd821720d2082c1e786730cea036c49181cd123e39e20cdc12107221abc6cf401382fe22143af861b16225a0c12888af002505ce1c38e04829f053c4928a74829f2da4372817300821c1c44b88710ffa2d1c7258b65029e1bec36e87590bda19f491d86831c3a273c3a7827f005a0e44972836f03030c44367414f8c3634c40a741739dda0486090929116d105a64428b3a829f2c440a3c36700a104860a38a99024219b40ba8b648243053c5b3816902e60ef40a3892522be04842da923a82e705cc0a381759aba48ea0b9c14f16ce2d9432285a70971051e0b98767028e04945b24147828e01820b9ca9902ea2dac0a78b67124a05cc00b8e9d077a05e40b4c16916c905e6090810282e72cbc0b981758cde2d1a0b9cb6b16220e5c38b8b670dca247c491817302ee2d9432293a10ba6225c450858d0ffa205c0ba93be82ef24cc08141758b162c4486580c50bde4bc40164173872e1c5c3698176829f1b4c54c891f124605cc5b2866d029e2c4403086e7165e05d45b58717072e413c0bbc3bd0e7a12348399207214d05d60b98b65029e1bf4030908f2606) (ReplayFast.packedGroup 6 0x24dc16d89a105c308d489342dba52224dc36c800d13aa08cc4b78a63173e18a45108a89072219bc2be8717281d08ce94889372522298c16d88f525220b844d0800d13aa00fc52782330e962a22170d29105bf02040419127144208bc2be915d0cd6457c53842db801a4a444ea82db13420e4caba42dba522298c16d857d14410b6e1c492910db202040428a210cde0b6c5278719139a22a481b885527764ef4889822f14e2490c51d42db853a0e2403e8081010a020c2c2819305b6364c6c684810cba0a5c14c8a1b1d46352c34842dba5222884337829d06261b640699045206e043c9de949523ca18645384233872e0204042918d21b65802106c0810106281c4c492d1122907de8cc829506520dfc1dc80fa82df25dc97e8904812707b4478400fa23e23ea006c00d001e14dc8214021a5ea0eba007c021001a406c35e8937001e0e442c4820d071a01f4b1183af13420b6c049810f03ee13e406640ab818229c2054cff128161f82010c8f5001a2674538800f0b120e343b482370102020c3998937048636a48938d8906f22682007c937001a0834a79800f134200347de82f7071a01f403f808311ea08d421b831106fa49fc0c582e10041003e97e87ff206e003cab288f4801f003410694f2801b01f4040808502de1d8c52782df1476444c428903707b626841c2800d075624dc4b78205246a50e447a8307060216da006c763126e0214040816f04661d8c52782df1476444c42a88bd15120f641ed89a11c8a25bc37587392c020e4442884cd200208141ee94f300fe0204042911310a61edc007800d010623d47f880a90bd22202054c0ab015219da1eec16f04661d8c0408085149e0b7c51d911315120f6c4d08e4512de2144266900110aa22f41ec86eb0e7219c4b0083910bc629c4540812487b70214040816f0ec6293c16f8a3b2226215c40283c287b30214040816f04661d8c52782df1476444c42b88050b1a1644544944913420f0e97e893685bf1d8c16f816f04661d8c49b8a4f010202148c6859110a2215c42a9037100a22f497e89a11c8a25bc37596010e720e443388a81287223d216fcf0b15110b6e8d092fc84671d8c531416f926a05bc0b8c1930b0a0e3403e8081010a01fc3b3923d1ee21b046c88d4f096a038c16f416fa4b229c449b808500fe020c4d092fd10021edc41a8ff111ea34e45108a3b077a28d2085d04f004501d636484d509a2134c1b08549046600d2011c14300c2029c1de817100ea0104a688023175e2b6463e93c70ca2149444b8895114221c441d87f3102e02d42758ccd0d661adca8686f10c15008e03a8041028653441de80a70bfa19ac9ce802302162b32011c6510045042e64f87c7066d01d60b783f102de05c41de8143014e17f40858195172e0cdc56487c700e9042e0b7840f0c661acc32885230e16225c438860b045e05c44508817112a1fcc3fe84cd0d6e018405382db071e0f0c9d6810b07ba0f6c1ec43dd8de254321ecccd70f8e301a1e1cbad016a0f0c5db410b8c661944291870b112e22543f984cd00c2434408581a285b72b5c3ab83ea83472c64549803f168905be0a1816f18f22eac2938fdd112e2eac0858b4282df05bc32881a282df05c40a180a70bfa065419b8acb02de1f1c64641a3877a242a0b8c3bd02860184053870328c605c40d18c41171a19ac16d86e7254e1c2462a88971066477c24941a380c2068c55e89b3171630c41c786e70ca218cc77e87090d66133444b8c4307b621c43fe85850c02439c01f8c4d0c1620945f0822f21c60b020d1c0610bfa19ac16d8919254e194419b8abb0f8e30ea0b8c14300c21c0ca3183bd188a45140208c370cd61944783414387b2050c1ee904f02de10ac0b8416f8cd6018405386d327424e74865889711422264208822f0ffa205c0b78aed17820e3c9d68c11007e2734671416f8c8a05ba0b8d04f07ba050c1ec85fd02e229f46514171877a19ac03083f3179a05c400987170da61f8c392877d03450fce1f983f117790fce33583971c022d541f8c65312310f76827814307b201841ee8c6b18b22464322842b18e90f7603083dd0dc6050c335842b18aa178c030915516550f761de81430cd6018420892a71f3a10ac633414380c20f6405383dd189a311455e8b8b028631042919183112a3f841f68be122f24324b00858d18861594b368c4887db0e3c01f8c430b22014c36587c887bb413c1ee83d9089a029c1de842b07da2edc66b93a1112e1fa48708b4c87db01841f58075196e2eac32293a1072e225c2e987fd0b1a16446588585007e45c44a68bfc80eb01842918075176619141e18d7917590f0e8c188a1102e00fc8bc8b7b07864cccabd90f9016f19c42c681f105ee4aa41f64075a8b6148c7f186712552460c44a8fe1260a164c2c6889f10ce58c41cb96011142205c3f9889d10f64cbc03a950d03e20bdc16983ed1982094405b8d2f06710fb61c78585087a383410443eb95c22b745518ad521be0e5c291889726661ff42c6859115ae161426b919122e2253455643dd87b233342158baf072e283c5088cc90c8a4e842e983c3114212a433a8817079e43ac06d81cd1cf10f6603080b507b10f6e03080b58eb219f482a87571a663c848ea874b01690f660308200878b27bc1c040ef8b8216fc95540a7a09e029c00b83bd01de))))) (q (q (q (ReplayFast.packedGroup 6 0x1d143a1926f139e1a4415d856702020702032c06502e20af401187e9001a0c1c041c083054901960b882bd030201fc3f4807d0f360194183417180fe02a41e5820d007e20cc3fe817107b20e8a0b8c4e100fe008c00680a9079601f40268170841b0214040884f2226138401187e9001a05cc52993bb034e25620c0c0850102213c889807f10661ff405483cb06020ee4159407f8fbe0dd4153820d030201fc8af4375a09e0dd4117915f010a02044279113075620cc3fe800d0da606041dc857f11d20e8c523866f071216140c9887f1a423f3a1d5c22f209e20cc00686d306ea457c0c083b90afe23a453b866f22b50dd611788d7122a08ec8af8a2e854f008c3f4800d118a4eec19682a711910cce47f93bb1281020e3fe87e90102020c3558375065a23fa183c00d02160eaa157c18f0c2d008e8278023140e008c15780850102213c88987fd01520f2c159ca0b007e0f0a157c18122be234c03fc22f0fbe02a403f808305f60aba0c0ca170fbe02a403f8eb311a5008e45088171066021403f8023056615fc0c0830722be23a43378496860f0214040884f22261ff43f487df015208bc10688dd118a4eec97e8333119225b44664181810a020442782b322261ff4180822f03010c0605483cb22be0c1a0c0c7fd0fd2060418093bb25fa258c97f89408603213c3fe80a900fa020c49588fb02e63f5c03288fe83030c0442787fd015201f40408083125605cc36e85ed047e08f497f8e7111fe24c449e83750df60602180c2b3010a020442791130ffa1fa405483cb065a0c441808307948e00fc1d1430180fa08fc11e92ff05c204344b991f102050ace3fe87df145e457c117820d11ae245497e92ff1311083603f80831431008e44a8fe1113220cc3fe87df0152003403f80830cd60ee4106802312a60c1c7eb93790e6a262433882db0566235a16dc0a907960a54540803f05b5083641983b90cd6226400680170602245452083072cee0ef4106879b11ad0c0641983b91142205c3fe80a90796020403f808312622624180803f1086235c0878fed12290c06006866b11321b4c1804307801a1b4c52082bd06032734514416f80fa3f9a054c3dd015205bc006808101060c0403080f1034e2114183430182de003418083ae87bb02a48f4800c860300340b781a7002e0c040548a772ce20f72180d15f02de003403e830102de003406091c5092a17ac1f58a671fbe2804a3a853d08f21a1c0da92ee87d700340d383da87bb1c1c372849487b700341d7d1c511861252183c93d224e269a180cfe702e3471424a416f8152225c18083070ffa05c436f8d390b0605bc91e83a282df1ff43ef807f010605bc33682b3846e0aca0b8c7fd02e20ebc1ed898925fa24521edc7fd10660f661dc83c3921a4bf44c143b9810a01fc3358a4a875f0034b50806082e305c41d14307860e225a1d5c963277624aa183c84f060e247417043a392564bf44ca42e1909e1ff4040808502e60e8c97e82e08747213c3fe898925fa05ca183c00d01e21d9c0408085148e444c1ef8a2e86030c040928767061201f4387862f02060e841d184f086031b7444b884f0102021418083070ece030401688450756269a183c89706021b740608845112e1ff497e80130ece213c0408085127a46348a6891a86030c0436e884f0ffa02040428307134e1d9c060802d075746348a6898c860f4bf404088fb112624f2180c7fd0fd202040418301060e4bf492888fa860f233447f943912810c063ae884f0ffa02040428f0b1f0e05cc97e898905c3444c4c641738102021448a9113123505be00680f1119a4bf446240a985c203044e4890502de251c05488d102e61bdc4ed40a980fe020c05441738e6a0b8406089c902de26c433589050eca162404080831fea59e40b989b71e4a25da0b7c90505c203044e487650b12003403e80170602276ca1b81a711a2225c1c78ff50ffa3b8c35e803d02de588c94f961101361272180c75305c30b841aa89c904722412170c9c1001a020404182e11392042c05388d1120a449c4bb83210d0600fcb0889db13760e442c8886485c3241400689c100fa0204041912712ee0e2497f892911a226dc1de8523202619bc4d842dfa0be43e216dc9f523a908ce36a8a4281570a548cc96110ac20e449168664801b020404292910466162416d87dd109a42dc00683c3149e26848898389233e28ea006d2910102020c11982bd151200344ea82db0fba42dc49889a107121c5c3db80ab018228848ff88ed14761b7c38642dba52202ac47a8233001a275403f80c11d6629c2055c0ab001a00fc9488a21015608cc03e808500fe293c16d857910a620d497f829506c229c416f866b013a1264206841113f628ec2a0841885bf08cc03f80831aa64b2a055d291134228849488233078642dc38d904f14761b5c2bf88a70cd602aa16dd29101020214889904f147508ce9488a63046623d449b82db149e0b7c42b880505c24bf44d042e1a52224dc53182db149e15d438c86d9046623d416f885511524bfc538866b14410b7e04080852226463451d8eed15110b6e0069291046623d416d803f13410b6e948893705be298a119d291126e4a4453182db149e00344ea823312de0204042807f01060b844d086831512463417d82352af10b86040808305c10b6e94880810106) (ReplayFast.packedGroup 6 0x7442f68abf022e31548e288971ad21fa435b9441165502ce0288c5701562afc08b8c5501662f8c8e288970fd2559459540b380a2315c05581d1137201d2055c05118ae0a9462c8041022e3154153858d0b22313c16b822f0156314c11f8b2b0c9a54f40598be285af0a940208c59054e1644627858d13720ace21e85850c02439c41242a780a2315c62c811718aa19348e2932d0ba6225c33883910fd22a045f182b3045e457c1538c52856b0a9c05540518ebe01444d48b8c80a31d7c19a811718aa5a0c457805081570a94055810b2522315a055c6d5054a0ef408b8c5501562afc33692e910f221d43f88b2b2aca4bdc5f1868318b102ae08b8c55056a315c324875f0db6178c152804116563104335860910de21e47f087f11e522f8c19086830d5e45b462c83910dd241340558c4e856b045c62a85e30dca191493b8c4085673ca459542a58182314c15282a784722caa152ce1918ae0a945c6806b112e21c40608c53022e315432285e30c1219ac62042a59c32315c0608c53022e31542c08b2a83a3314c55f866d022e3c4c62a4117854a130c1538b2b18ae0a940608c5313720acc55f811718b242e43e38be2822f41c498181d10776045a159c2a718ae0a940608c531866194459594372a163162152c9b91fce26e4ae9965b0be60a9c62b82a50f8e0a6455f80a718a61b747e880d514f50a9e2f9965b2ba619ec36d8ef314ba38dc9ab96390686119c7aa42a597c6316459583bd1372315c85c8c53258208bc0268dc7120107a62dc89672cdd04de9db869e820301ac44b80170da621fc74e87190201049e293804080d704dc0358127098607a2093c06b002e1c2c28f812684b70c841d8825b28ed07a615286e5002e1c2c86f8cad0a4a413c67a41378dee01ae09b904f00d506d668880a715f901ae00b870b0a3e0a9437286e121be1c0c447900f027e06d4222908d03d24dfc03586bf09ae14148628fc30176386c03b906d212a11d209bc0170e16147c15286e5026e0d5c719904f054e0104292819507aa297c27842a79c660d5c09b80170e16147c15286e521be148c2938e3f07aa28dc27842a1948a25720bfc17f156e005c150802d12322ab2150caab119e16a455c8e8f15590a365578b1a83971c8c1e983cf056a072c27b400d801a3b0a120c00d1cf108a60068228844b00349274219801a47b2106c00d210500560068014841300343cf4201801a45220eec00d0f2d070600690aa836300343ce41a7801a3e3a0c0c0c317de14b45f8417395a62b247a98aca82e3004c705802c82df104411c866b05ae1ad435b860d26da086209dc4d7088216bc289411b9ade02be2068fea80fb045403e80af032a4a443498eb91fce34cc2808d31027502be05784bf0236155a09dc22d06ce01445e341399e2a46f2057c9e914ea326203ec693027202bc59c819500fa2fca057c16f02762d743ac80ae827705bc3ac813b182a02be33e80ae8277130c0b78171027608bc8af8cbf19f250bc1a68d010c9a3404372867d14921c6c3ac87071c72225c4508a870ffa205c1c793ad1786140492a413b82de3ca43f390b702e604ec67c41739e521fc445087e7216e40dc0b7871b0da60d3409d8cbf285e340406986e515e20a9405a417198ba01f68af822f00fa3ca20b7c4c30482042a0adc4c3028504e63a582008237495c7d041178d1a042a080c1011a16045c2a68c9a822b04046858117110a326a080cb6302022bdc36981171936295408a8d050236005c8af8fa112662f242f6841b0846338c1508cc527e20d64069821f143e306a08dc1151a0a040457b86d3022e326c52a80c102f233fc1de8ce30a461c2c44c853d1bfa034c66241018202193446c8d0882030404682915f047e08f411786dd022e326c52a833f179236140ad4117a522342c32b81171a0a2d8c11c83e11989045e226810282032d8c0808b631a16045681a866b198904063af8885193604044d48bc8820304e466240f983ba29a207bcdfb04f2376a054c3fd0806190a04fc2250cf651b204ac78b0f42025472e96610e4a1fc404f80f901ee3a7ca20811a813f045c1468114810b12bc91740838dd64c42040cd1d057a343a010c2950be6027c010952080ff19249d1407d83621f9a03ac389032645dc2f680d5108e0f12032c6d71c5500ee826822c80472fe4ae28c3c801f54ac5a0400d80760034007889700460a94372816f092900ee006800f112e008c00b870b034e413c52085230a4a299c2618a008047003c44b83da801f01fc011800d00ca08bc0c0800f00761e6c0d3904f148100ee032822f00fe003c43087610302008c00680a9079600fc04e81010e12147c3a580a9079600fc1b082f7070e0a5416d867105ce0f1c36582e913ce254c01d8a40801f1ff40548081010601d400788fe80eb020c032822f030201fc01187fd0fd2003403e92fd131225047ee92190a3e043c03a94f481070194117818100fe008c3fe800d034e020c97e89a71dda2622041d04f12290196011800d01061fa40328085209e24549dd895282030034373904f12a5021603f80230fd200343cd81a7054a4fa449e408381061ff43f480a901020ccc88f92fd11f501960328171010a0204427911309c201fc3f482e102e61e6c9dd895880cb05c40c0807f00ca1b742f6823f047a0e3c7c385850412)) (q (ReplayFast.packedGroup 6 0xb4403d417384f237e207bc6bb0d7e144c35d86bf0a2e00f40ac80f7027b377413c8dfe82570d1c30e87a881ef056401e817301ee05bc09580e5027905ce231803d02e65a5c13c8dd682e700f46a680f682df056401e8dd304f237aa0acc6bb0d7e056428b81591fa6119c0aec03d0e4e1a7c33d8d490dba1b6c31840a3814635220accd3d02b2052c1a04157807a370c1368dd482a300f40ec821903820b446dd413d827a05740a58d7a827b358c0a88d5e823700f436e872f043a04f202dc72d0e5e1c9c01180e70236016c072883881a300f406c80d11aa9051601e827104de34ea09ec11f0485046e36e86df259d03f603980a301f9039e230845d1be9031e6f9845f1bf5028e0518e7d1a85028e22884591a8101ee4158208807b01ec063835f00f637ac00b803d0dba1b6c12180a280f7230c03d40c7818e00f40a286db06ce1b741218dad151e2a3416d9513014a0e5c6f040c78d82031c17282e328ed031e01e93b680f71af489d811b0d7a031c03d80e72b4635fa073c0cb24a622947e9407b823605240ab80c7023601ec35d86c10db61afc0c3851324a626944c3947706ce1a12063c11b01ce00f4843813d018e032435d872f0d7e07fc4ff81ed1fa6486c22540c78236039c01e813d018e1cb435d872f0d7e05848fa816d0a2e02140de4153a34a21fa08dc11b00f61b7401e82430db61a6c74d822d243e369c6db86231b71046e35e869b252a046cad1853d0d7a1aec35f84f1027a486c28c85b3087e474a08dc11b0dba1b6c3188d28823700f4360807b28ee42241728e8106be443436e82430e4e1afc09b811b1b324f3208dc6dd0db614f43188dcb1a9209a46db407b807a01ec08d82e304be0074019853d0dba1b6c36f80230c6210b46fa8d492182114c6fc407b85c61aec35f92b701ce0074015807b04c60c3c09f87f908660e9a08dc2e3007a098c90081530d7a0d7c08d866682a71b0494990892329046e171903d221a1cb439786bf027e4f349498249068a167207fc3950b2201c414280f588ee3aaa061c6d70b22030a078c0b30e49030e26690b280474a44011409b813602743578321093a466415792f4809746d40f8815280470a9c02581950046030c030828702160c9c38886bd0982131c2d591e703e9030e8278023054e046c07a806b112a3f8444c8897002e012c36980c3077a03fc436866b172e31f459a816f030203c435787c7007e0e44640904d18f505be01190b91669046e07a806b112a3f8444b8017009606540618589040e0a4407f92cb071e1af401e8fb702de046c8a38b970a5a324208dc04b02e61ff43f488710186046c0a98c310a5a014208dc11b166a2c9c8d98985256905ce0c08b1682df1d8401f91da82a70e5431f40ff832a25240b940f580d6225c00b804b032a029c3368df716823a741488b370afe2cd2011c0ff0eca1624011858d040e4352011c0ff0b1203d41c48023233e323a011c0ff0b1203d41c480c100962cfc0a98ad1047619b40118c99018615dc13583bf02f6043c7ad415381fe03040258b3f01ea008c64c80c3070e202c64784cd0aee4b2c64186ef0cd63d1c072832e81ff008c64c8ca10aea03fc59f86d901ea0c84061838902a62b443418caf02061644025866d047622a40be88550d6e1aac44391751fb5054e6508b3f01ea030c3e392ff0c62012c1418c8281ff2cfc0a980f501fe0a9c4fe816f191e1b7c111923c82df0a9c0118c9901fe2e9c02580f50186133432087c70459054e5d3831301ea03fc1c382a7032a32bc0258023193227dc61e8397059608e42c885970b2a416c3f594b5280a3284114880b2142323c7bd816e81ff2b44153804b167e2e9c336829b118608b207ac153054e2cfc0118c99009603d465085750756320a07ac0ff190606548dd8c3d00962fe459f80f515a2008c64c857906b503fe07a80ff15a103d607a8bf882a70a9c14340f5854e2cfc0118c99009619b411d89010af2320a011cb3f066e2b442a789fd0b0a0a9c025866d0476008c1b4838903260e8c8bb80fb03ee03d4268863702a503d636c80c310da20f439287f1009627dc64786ef084e010c9d48f010bce179407a8113030a426c00a43a38046320c2ff857d0dbe54546504023866e2b44153804b047619b40ca8caf17f23ca43f4881112020e8c1de8eb700450e8e19b8ad1054e012c11d866d17f2240479487e91022065465780230eca16141c6906f0bfd05be0b78c82866f2cfc64183370b0a0e3c77483a300960eae335862517f10e8e64185ff0afa202c6504337870e0a5419b8c3d0ece407a19bc3cb007d0c9e02583372a2a042a124d087295247d4ad591f683ef351412440fb864e4d8a043c389010e026c04e81f7031e062c07d43758026385c01642db8df219f475c82da824f14940934359abba1d4443f434d85ee08bc21e43438c821c7414d417582ea05a42c3417582ea161a199d0ed00490c1e2d382b085cf0b9c7a7430187820504ab942e18ce24392106c1d70419071e9d281c685b71d6449f869e85af01ac85a42b18562004a15ac251162905a60b482a786ae040a152c5270a4233820b4c0c102d107467768174822f17b47d482950f4e369453540b3872e0c4c40b87f10efa0f3c37893ba81570e242e5405180a20ad41ab8c5280a3316415280410166313c0288c570156) (q (ReplayFast.packedGroup 6 0x4f4c9de851f01110046033806b1142205c44a8fe1113a21ec44b87fd002e0cd4371806d0126016c04a8ac111b62ac48da90f900ae4aac0e682d301b612a403481dd1cb24244008821b030656da04ac06700d6024c02d8091012a413c44b871723b24ffca01405b8002413c049806700d6225c38b86d32a2a0ef4048805b10fd025644b87e915e23054ab28b5c8127413c000809300ce005c035806d012a4b2c0518c5d17ca014462d891907d9028e04a809300ce01ac44b87170146031c58e8bff0a5a3022063c361071e019c00b86e3052a2a4435740a380020e3c9658067002e337467c8c1506c2148c14a86af0246047a04ac09301460252034c3952ac20dcc35a831f063a060c3de909b10be069c100867700d218b2051c369071e019c03588970ffa1fa400b873500da1b4c051810106b215cc02540a380da019c0518c5d0cd6310a051c06b112e1ff43f480170dc60e5402587290e750256049806700d622547f088970ffa21c400b806d16ba2cb45a78395130a1ebc5a2409380021cd40818f8522be57b46c2815e80fb437c4508817112a3f8444b87fd2bb64dbc8da92ab21f2015c0e982d901b612a472c406d80fa019c036819b00c101f60338ea500db01b48af81692b1501b60008db300ce3a6c0368c1514920692036cb5d00ce3a6c67c806702ea04540138cdd004a148c0364079a1be225c3fe921500f25972033cb610126340c11c8cc30126340c03e840d00ce02545b0809f022a028c67e8eed012a330c0498d030cd6338415284e4814700049658066813f19ac38b8043057e08ca03ec09500fa330c0498d030cd62d8404f9267178d027e5b08cc30126340c335809500fa240460c871700ce0e3c04a8cc30126340c33586d5052a0d8472286af023e25e46304067812a2d8466180931a0619ac57a823b00ce2f1c4808c190d06464c0be83bf0d6a043c0218405081a104401184fb19c1019e5b080931a062bd411d8095198619ac36a93bb0fe2019c5b080931a062bd411d93bb0fda20d443a8095198619ac20686470926477c11640998002545204ad04f2a01024e04892ff16c2024460c816906ae3184aa4915f075a0452048c5ed2b3502261cb87e70fd23f84408896926090216207802280f72a5c0538b5c80f319c48a74067a7a201f2031d0df1142205c3e7950d2b39016e8b38a870cda2b5a027c0db0cee203442f8209044a019c19c403d86260e5c3738e49240651a42e1877d286500aea348f030fea19c40cf40058dc64a1c5d48f9b251212a410a87da800758e4b4340018056000400180630d7e055435d921b0002000c39780790dba090c027910102c200f41b1815501ba3eac0b3800500c61aec36089ab06ba016a03cc063000211cc03c80e51bf600f403d8ddb04ea36d203dc0e500f3000c000803d0e5a1cbc39381611aca35ac13a883880c700049238001000605841fa800302ce000202dc00100f2000c0aa816d007a1cbc39386db234e024416a40038002000c23980010d761afc342814922ad000e6f5802300021b7436f80031bca11542288de71b3a378a001c003000212ec07484c880071b7436d86df0986008c6f584271bc619ec0e740018006016c000803d0e5a1c9c34f925309861314049400380c6000c0ab8d3e80c7016c000803d0e5a1c9c35f869f098a018cafe85b30f61018e01e805b09861c9c34f86c100f61cbc1be8003000202147fe8fef07d2018a042c05b007a131400186dd205a3eac004407b8002021402d807b09864b3203dc001010a159c35d807b0d7e025428c819903ce022402d92c309e1025602d8535010a000416d92cc810b0254044805b000200f4393869f098a0bb404240958d7a199a015c03d0e4e1a7a001c0950006016c262807b0d7a1aec39386bf03d259d4132802b05de13c204ac05b0986131400084af00f600f439686bb0e4e1afc04a851903d6517c47840958a7a016a031c6dd0db6243c0a18b84800700f4393869f013e1cb400084af00b6130c262809305e219c42c6803d0dba1b0439787270db6046c1bd82c100c6000c00b89af010a487c1988d971b1236ac6d48db1079a4caa031cdb70dba1b6c90f82db00c501ee03d8d49012a051469b409580f63524001805b007a1c9c34f8467012a5874178809909e10256231805a80f700f4393869f00f6377c13b82711b5604146dd407b807a1c9c03d869e81271d34179809280f709e404a4063a65a029202dc6bb00c6147c35f80010046057422b807b0a32118402d407b81ca14446b9814b1bc9018e0318d47018e008c24780a280c71b7436f806300f6031c2138df2818f140c000407b8046117c00080630a0637ea031c0230dba1b7c21380fc800305640318023000201ec07380c680f7018c247400180c61b7436f842702de018c0ac80010046117c229803d0e4e01ec34f8df9012b09b41398dcb020a36da03dc03d1bbd00060b58da1007a375c06c8d270a3e008c35d86df0da21afc29c83bd0a3a142c75f81651b02038c6b88d5900023dec84e809480c705bc0ac803d01ee04f401e87270d3e11b423384c5089a3f4c095807b1bae37646ea83ef094a076421a88232152424403180d701a2366c07c81ab033a37346b58d8f06da0bfa031c1d900c600f46be81511b9a0d24b1c407b80c603640b984a504f237d46f78eb103b2) (ReplayFast.packedGroup 6 0x15d4443943d0b91038600086c914dd036e291830681b3127422340d7914605c2062c2a700c3413c06b8023014a194403080c5021e039c06c80f101c9036608585bd0ca2437c44a88a11fc2205c06c80db2a1a271c0db839726f20b4c54a891107a212a417e81cd0481036608585bd0ca2149474780e11fc606dc25480d881cf000407380a481e30b6c01186510dce1c1c44b87e924322d345ac800f1225031606280e98002039e965810a818b194406280e581b603862928651199e2bbc072935c81b70b6c5868bc1286e2a92062c10b040e0b6c32886e70e0e225c44a88a110e21fcc40b80e7018a1034b2b860f0d6a036c07080112502238c1e782670675036e3289122818b194437387071142205c44b883b0ffa21c416d80db081e32143078011250203a454980c5163103a66fb80b315c1036e5a18df715a903661cb86e70e0e228440b88950fe60364549890914a20f3c45a80db05f20902073c6510dce1c1c44a87f311420b6c5f3891710ee149406c40e5961637dc55140e18ca210342bc860681af413c01180a500c2014420785250216035c15e80dd0ca2109c4898c4d057a14e4a8283c122f23f1206ec6e30dce2e6206bc023014a19440308011209e0b6c0288525190a210444f921723ba2e62068c67d1db502968278061014a008a063d4651605029616d80c700a227145c98b3118e21494189807b1dae225c44a811102261fa43fe883b0fe602945c28be928d24ccc98c8de905ba084c0eb80d6814b149403d88951fc2225c41d80a501a22b1206bc0d7237e101c00640d786a603460ea8c46818f0b6c063892716262dc45a983970a4a4f1c99793332632225c450858d039a12a43fe88172a1a036c16982410b2200448b9858522e218ac59040c785b6031c068838901ae01ec44b8895114220ec3f980dd17762a9c0ea8bb081bb20ec16d80d919e22c0c0ea8cd281b33b5c18986e72c5e205c9c48fe3072e4ccc6f4950d09520b4c0e680db1cd6070206bc0012a66049a068c001018e0b6c5c280d10a3e14940938bbb19e22b9c6068589040e035c3bd919c81af16243f487fd14c22e547eb872b053e58b42ef40d185b62e1403d8897112a22843f487f3102e2e540688bd707ce2e0a068c3cf04ce51a2063c2db071e031c5c280d100f6225c45087e90ffa205c5ca83cf045e0bdc160827f1c2e2e0c0598c2881a3000406840c78002031c068d2cb024d031e16d807b112e22544508fe1014a2eec0598cf0814b20ec01f908500220a542668e9719a62ec487a8ded22a1028e000917c812b00048c7407ba30622aa03ccbd7014a0cfa030ce9b012601e4030817500f62f5c01181751a223f7c44f8867112e20ec3f486570a4e1b9c0128cd3045e3f648c2938103e230a4087904f25020254678407b8046024c82781270002008c0499183112e20ec030876700f645346638041012b3a5c00840938002406a03cc02300c205d45b8865721be225c41d807880f700041c687671af249ec008407980020e343b383df24f62d4c0088e97169101b632b8022800718d40014039802201b401c807909ae01ea03cc00100721be439485ed01aa3e140178e7502124b7201cc5ed007219840a08f8500f23e848af85ed0072198c10f89e308360bac044cf850bda0354738872b0e523e843b391cd038e065c4f795bb1b9e46b201cc08900f21cac39485ed01aa3e848af84d700721d9c79587470376408c0e340899f4201e420d87290bda03548af8f8502821e9c10f887280f3038403c810300f71ca42f680d500f6478c31c407b8002457c9b3900d0e8249ba03cd15f1df21d642f680d51f42409403c802f19be1ca400092ff0bda34e40a08a6d020e0f0203cc031005e1ca47c2887280db004403685ed01aa55bc20e81c5118501b601c87930be2000a008d2910021019e14a9355078e27d4031c2f323a9016e38b86d901e100f604d886080570e54144401180220b6c08a401180ce004402d802b053a02445e1803d182a018cb368d0080c700ac14e803d2ba619ec2f995cc807b016c008802b053a024401e8d012ba619ec87b85f30dfa0a5c14c851b27f100f6000806700560a74048805b2a2a33e403d806700da0044015829d0122016c62e8bc3007a094c031904f19b9018e18983970b8a148c9088de927123f8c999811103e612a4106402b8002016c033806d0022018c965802b00f2022462e8bc319f2305401e87c704a23402044c02b00c601b400887351f0a05dc97f85ed2a924d9c1b3804d16fe143c60b800680f300ac031805b16ba4bfc58e402b8002019c00880632596016c03c802b01122f0c67c904f12ca3374680852312d5022603c806700da004439a8f8502ee0134587896516bd01e602d806700da004439a89bd18ba2e3c0bb804d2cda317a031c05b01222bc2015c39500ce1b8c015953d26de1de4117865a805701b4008873506d20f0401580630c9a019a031c00100b6019c036801115e634045e292cb035e33ec1b3803d04de3eca015c395062a016c03380112ba609fcab090490ffa08bc408915f21f22f0c133802a80b70004033801102164b2ca8a805b156242e454b405b80ce01b4008805b01122c3c596865305f608dc03c806281130044033810b2cee1944034c4c30045016e000806700da004408585892a2a1d945bf8be5163a)))) (q (q (ReplayFast.packedGroup 6 0xe4428f870129563ec4900924101a2095c08f4081a09e014409380230a3e04fc16d83bd0102029c050817501b10286190806b1142205c44b884f027e1c0416d8433007604ec265858d00221564a09817b03022bb2040c321209e014409380230a3e01ac44b884f027e005c16d83bd19e243ac040839102ea5a2c846862906fa163426589810021021e03588971076413c1038041029e036c0508187002211040118525010d036e06d8207209e004c04a806b112e1fa410281f10299036e0a78207027e413c224818701b6147c09392bf0886008a0c3c14f040e413c020809500d6225c41d813f05b60ef410281f10142004426681870b1a145401d851f0046021ea598086830f0c8403588a1102e225c4278559282605ec63581b5030345bc934414f827e413c16d8205040e07e40a7817501b61c4412d8a1a82eb0b6c28f81270046423422292f8829f081c8278013012a01ac44b87e9040a0b6c10181f101b2053615880db0472020206dc207002600b48278041012a01ac44b883b0ffa1fa400b820505b60ef40438ea101b646fc65e8c450096333206dc0130fd200b415886050915036638880d8810f081c097801303e207e4101904f040a025406d806b1142205c09f82db077a021c6328d11064248441e8810f0722210c223837b232a5a24008816b20c61f242c6968a825f07c4103904f00d6227c43383bd0b99036e38183bd01b6011a04ac205040e413c16d83bd03e20e241c78095014e034406d8afd029e2b0a06dc06b113e219c2e640d1814e01ac44b87e9002e0b6c381886b09c646d418385230519025603588a1102e225c3f482db077a025406d806b113e219c2e68086812b014488283d0810f31940a78d1081031c0cb1b86e517b6005c16d820b0722111c88285231a2246d4016403b88824baa010c02100760602010c0810022008401180871a1e34748278cef23de3342010c03b18de29cc29e809506be008412c807724c900860438d1d045a00ec637809506be343c0108c2716de0204008838d040a053408790d30fce3f84826839120ed02560108c27010e34745ea83990dd6343c5b78315007631bc04a904f002233bc0619601099a178445c87fd109e385c77f827f08ee199a010c03b18de054401d802118dd00ee5b7803b010e347404c81868077021c0978c2707962efc68e803b01a104be2c4812f02970e3c0a2412f984e021c1e58bbf01a355d45804087a09e052c68780d1010e04ba068c08100221be4677814b1a1e33445398e1d01a207b42c681ad1f9a0a3c2788022829729cc46340818b0a0254637938d16de065c66880811a3a06646138bbf02ea413c2bf8cee810333440cb860109ae02546378b6f271a16145398735057a51c42d892dd0102309c0bd857d0e360c540a5819f208a24041c8810f045e3b9c3aa877f0d11067e0ba8d2d077a043ca0e4199812a31bca828186832f47fc04a8c6f071e05543ac8d1d029200ea0bac3150e3659ec48081950e4a429c85b87f103e20dbc31f829f071e2c02097c14b184d01263b3817480433344687857d16de0e145398e45010e2f5468e8717009215740c2829507360d84a8f809d008a3ddc010839f07ae04ba024cb0123fe01220c0c15118dd052e8ff8cd10afa2dbc90689008077061c613814b0302343c539819703e22dbc1c7870100760f3c17b81990b0a135c300815521ce067411780f91c1a4c84824817b04fe08448e5419da0f60a3c0dc4199871e00441b088d9023e08b413f8e0f209900ee408880f0ffa29847f08e170b0a09fc00895d30075065e0c38c270302343cabd8811102a219c0cb90070021065e3fe838f14e6161430090e7104a2dbc18a87eb1242385a0c3c14b0302343c539818702c6343c0c08717160233448ff857d209e42eca074163864206148cc809b002205ec94f819720c9052e5ea814b0332309a0a5c6eb0302343c9c68b6f029616447ed9601251252dc45c88bf045e0ab43fe8b01071e40ea0a5cb6f03020f2c0088dd10b0a135c2c6856d02f6058c0a5889b069a47fa0cccbd5209e33bc0c08d0f06d2061c4448383117222ec0f887e9109e1fdc5b7919b2432473c0879479250200420c0d04f07220f2c39a8bbf072e2f5419092bd02f618a40088d0f030e33bc13591ff07961cd40c08bbe832f2044407884f1fc24e4444341639a1e31bc5b7938d0e2e05ec0cb80110326309caed880502c61c920cbc7170aea16447ed88a70d52213444341958db2229a0c3c5bd0b1a45cc96c41858326161414a803f2272547c2d289fe83070e34051418187220e5c3578bd482eb0e3c0aa414b85be576a043c08702962c02043ca7309da021c3cd83a5045a09140a38bd4829751c400887190df22dbc14e938d0eb24b0c37b837701a21a0c33e82cf2856052cb148bd50cbe47fc67788a70cc208b426685e1215d05ce15e8010800300041b2417180023fd200dc001003505be0008e6882cf00048a6416180021c320afc001236d0576000848682b300048ac41578002253a0aac00124f505460008db2829700044bd414980024b2a0a2c001233904f6000869882570004b0a412380023b0208dc0011d0d04560009236822300045014109800254ca083c00128950416000822681fb000411540f98002403207bc0010e6503c600086ce81cf2ddc18a8c2e81cb) (q (ReplayFast.packedGroup 6 0x426c2e686a303e200442c2810d0656070c7068d2b057645a202bc06b1142205c58c91af172243e402b957b016e0042006c00f071e005c035889710e2020414e836906420034009828b03450036190800f071e005c035889710e2020445088170fd20cb44b092b90d6e0c6418b840f0826102408784e90046210c00894130b2e1644507800d0a7a3bea023c703002e01ac44b8001045e1dc40078047025a01ac44b87e9002e0b6c5048b4319763ca45fe86af07224cfc0c280108003020c035889710760b6c0078703026a017c0118001002232140288095024e011c0508cbb235e021c5fe40a180d63c2444b4095810601ac44b883b00be008c0008011190a014416d800f071e1ff43f48899002e1b4c2c4809900de2d0c65d804b17f9000602f8023001e04d403588970fd2000405792a1007a2e22000c00f071e058402f8023024e17f42138083002e02540008fb4812b109c7e54001801e0e3c16d85850bfa109c09a88e722d605b40b581650c02135c0008191203a34ac8e5800f051e368a02fc00f02920ef400b805f1d3a40d400b82db1205017e04a800f026a020c03588970fd20b6c33580a100be42e45a180131652148c5c8858d0565017e00782db00d6225c3f48083026a0254050866b0a9e0a7402f81a2814f0fb45f0405f801e0e3c0aa813500d6225c3f48017050208e49518405065a043c188832b0efe04343d892a900be1a42050c66b169a4a840c28c06812b0b6c007813500d6225c3f488990da600440378087012a2d349508c06812b1b4c035889900de025401691191af1025604190b91686004c5948523235d021e01e800e8107066c007c5fd1d36003a034c167002100ee2b58010801f025400780a70106021c81c803b005a04b4556403b801e029c0439039007601a403588951fc2020c05080a70da62a7c43b812101de21fa04ac08702b9003e2618069002e020c0438095001e37dc050817f209e0a32050c7e92541025615e86fb02bd01a62fe8068810717f444b806b00d3056c030403b810e042c0538ac300d640e40798abc801f413c43b8087001e2ca458c8b4d072a130c01186510105003e043800f00760144747806880771c5c04386d3012a2044409881710fe2264032806b163600ec586400f964a2d6438d84110afe4e744978b750856003a04ac0a1002e025474e857f152902862fe84c300c10256043801700d63a7444b88950afe21c47f0828d12224aac87c8057236a12a417e82f9039a130c0d8802310be191c33b4087a09e021c1c4810905b617f408580a7077a005c57689171d39021e1c480950b1216140438010812b02541c48144812b0b6c38883890bfa021c00881931d4645dc07d8035003e352a043c10b064201ac27083bd05b6153c0808be7051646a2041d0df1142205ca328a92810319ac42e407b8a9e00e47c3407598c613c2031d15f1f0a0c04027c075012100ee1cb86e70636018c01d87f713220cf47c4807b0106224c3fd82dd100a1ff445f881120d243e4254804e80f71b9c01d87f713222264383857302f6020400895af00f62642040c55100f709bc944403b872e1ffc45d803b06e241a42a8801080c70e5c031801100f61ffc45d83710aa241a203dc06300220c6c373871f0da622643fb87071322187c31188830aa6020a031c31b072e1b9c2a7803b11321fdc3838991067a188c3eb808280770e5c2b987ff11760dc4b2e90691d1205ec13f858d0ce2492a000c38f0e020c8c08280fd28ee43f4000401f840a00ec03082070286413c16d83bd03e2007c1c4838f170a2e8403183d103b6204c050889900f5018e1de8b3117262f6c6238f731589007e04382050076018410381430a7a413c16d820303f207c400f86cb0d8617cca2d8063170a02542c295fd010201446328b3117262f6c76e831312e216341f140a19276148c48b4095807601841038143209e0b6c1028b850a7a080c0fc81f1002252ac04a82a90101018e102803b00c214f416d8711201628b450d829700c60dea00fc01f040a1c0c01d8061040e050c82782db040607e40f880a107822e1489d81f514360a3c506836701022a3c79f40a1803e081416d820303f21c4450d829703e9007e102803b00c2081c0a1904f05b6080c0fc81f1017e032c4fa8da30022025400f8081170a02ac23f87b10cc1007e01d806100ee007c00e81f1040e413c10280bf0406032c6d181f900c2050c0088095019602fc38182db06ce020412e8b850a92090ca548998810f0814381803b00c2081c0a1904f05b6080c0fc81f10d9a135c26c8011012a021c0508391170a1c448d680ab06f60a5c746807706ce090ca5496391331028682782db00c2050c1e88813113201ec8968a5b2d1d021e16d806102861b3404381f109ae004404a92250101025616d805101ba31944148c70810301840a182db07a2204c44c807b225a0204b474087872258445c2408194b207ba01dc205040e413c16d820303f207c4035813f1142205c04a8087025e147c09385230046014404083d107a60e4488282f7014e036406884d71f620284065803b2cd634d2068c13f0e0252ac28b84330b0a034447840d9802e0b6c54a8aed21720a32068c701051e0002050c1f9040e413c09f8087025e05d4102852300a207c416d806b1142205c101809501020f4c17b83d1220a) (ReplayFast.packedGroup 6 0x340b480c5000a193416d8063001a00042f6915f20d61c0c1b39549056e09fc11780090292184c06b85230101001600680010bda018c8af906b0e060d9c00382db2a920adc00483c1146257a47ca4001801a0e3c00480011e2a0c243b38167004a0ccc1b0839b023e027402c828f039207ec150400180d6018c00080050022007c025859100a6005c3268d7517a60b2c5b64053801a0e3c0028011003e01ac025922500020d8400482db00c60b5c99f8391170a01dc5f48b312a7a08bc27e904f28ee0144365805280ef0b6c03182d7113e219c0048001267e164400683951806171c011842103523032035c1490019012e006829d0012018c0008d0d14ae00b463280130c9a59b49b7953d1796085403e401f801a00141b080110002002416d806314f2346c6148b7114fa334c63886e5238a25940a48315112e227c5eb8d1109ea20ec4278867021e012c2c6904f19e23a5c011801f279601dc070404b802215e416d800100c6346c37285c70046012c2c588c119e1012e16d80010022012ca708cf0809700341c78523099a0392002c00100120b6c006838f00c648940028d1b18522dc48e288970fd201847944005801a0e3c2c292250012018c0008005184a2c848e288970fd201ac2c6804b045e48cc5ca406b8012018c0008c25238a225c3f48c8705b600342c28b21071e48942e9932d07222e1433892a900d60cb418890e70c0251dc4129201023d01ae0068061845e012e1c781550b0a012a002c00d071e161491281550002018c0028b311aea54f4117804ba1ce180400ac825033900162c2800100c60e540028b6d0c9a59b42e9953f162500161ca8315000a1fd4408889700d643640444005872a00341c7829d00c600043f487fd1e52012c13a80170c9a00145e9400d801a005416d8063000201845b88a7d00f10186030800d0012018c0008091012a30945b683150732349474d8c6c812b0244030800d001200048e2966d112e0f945904091801a0054004806300022c4c5c18a8d17a61934a9e4061801a005416d800900c60004581820f15fd0036092800d002b0b6c00a8f850bda040c0488d850229005616d800900022e84827806b11321b4c74d8061002a2ad481080d2802b0b6c0358897209e00240008ba11d36026c3f480950029026e00086d31f3e054a04ac06b1142205c44b87e9002e0004ae28a9b11ca0252030ccd318062b6c5a48531188d002616d8009008b4bfc7c2804e803b58e41308f0f2c15002600e800900c61c0c0228e9b04860d9c03092011e75018600e80451d361c0c00483670486018c03086cd0d8e04ac79d40618712167c1bd4045803a3a6c3888009003a421c0228297295235fc5068e270e060d9c718404580120074843951307120dec3658e46803b00241c48295003a0c0c184830b078e00fc36582e903ea146c0c5916306fd007614a838924461d840228185073500261c48109000200240358897109e0074030829707122024190809b257a0ecc278409b80120004031806b112e213c00e80610532480419091c128ed018603588a1102e225c42780011c8a0c84004838907020dec0bd818f03260e4400880a10ce2198c33289f90d9211dc2a3911315ce5194028401d871220241908e45007e0a5404d919900224e5c94f817b031e209433f92f512ae1994364854708ee427c889855b19e2164402040098712018c08180611c8a0c844048009007e0a5401e86af0e2a47f40a4876d0a921b248d54009820601841908063071200742fd846b28ee029408180610642018c1c4801d0bf611ac3648e45048620241d881370e52029c8e080090422185a053c0a5003a17e4364838902060184084832100c619948fe8381259a46aa052c01d0d861b240818061064239141c48671020e0e44050401d8712040c0308e450642018c052801d08d6029c33895bf0141029e08180610642018c1c480a5003a11ac72282430cc60a5c09b872928ee002600e91c11a9642b48448008814b040c0308321014a198c14c8158814b0e2408180611c8a2024190867101420e4408d80aa814301ac45088170002085c0638c70812b3ca4118807c8113018c00091c517a5007e09f801f21fd021e8af8fa12bda579c7c280171b9e413c0708e07187e3b2c8d58d5707f5020e0318b0d163659b45aa40638106018c000842b0149020e04183211dee021c031801e810f020c1c7832300c6021c39480a1010e1bfc0448094814338341234095871e19ec041832506460b2404e869111b1022639495d3071e262c15c8f490e2606fc0c68824810f0e3c07b858511b1020e2f981150dfe03c42f9965b2c461002040cfc108e23892031c5f32582574c06a910f00bf17cc06a8f852312596c1fb92c12ba6087c01a867b06ae484c14780ad1ff202240a04057a43a003a023c391088d00560008ac52aca2cc2007c1d102f100361ab80628003413c00780e9000205240074001802e01ac44b8871000208bc04187e905b6003c0238081001a31345948c451e52029a006c001045e005c035889710e2011c04082db0fd2003c0068a25169a3ca41968c070d56026c3578af9253d00360418001008e0ef42fe8fab002e01ac44b8871045e020444f8867109e20ec3f4800f071e0034158852300ae3ca41968961257225fc1888319062e104c204810f002a))) (q (ReplayFast.packedGroup 6 0x1b5c38c838906fa0dec0bd827f008a0004336823b025e393c453888b04d61044209840905fa21343db91131fe2128440c809681630b6c01e809500ae1c640468099009e02c41de8001069e042a058c2db00c600f404a80570e32023404c804f2cb60ef40208001217611dc2c8866d013608ec392937b00e1027638c8591269e0a1407a903080af02d402b408d91961c4202bc2db011e015c04680b1017602f405f8711020a054447840578712023c07b809d00ae03ec03680cd0d9a024c1be8381006a0bac0fe40cd8712023c03680fb0022175c0664057811e038402b409d811e0b6c071809d01fe041408184bd2491038e1c4829707020dfc3658130813b023c036838901f60274066cd4b044200d204ec08f013a04140f09164813b023c1c480ed019a19e40ef8951002101b604e80e3020500f616d81490079015e0378010807b04dc1c4813502f601b402b80ab0b2200f43e3889115021abc08584770ce200dc9b9918c80af4bfc000866b0256009c01e806d0e2e2a0435780570ce20324a5e819480db01b409bc0b5071204d601e829506fd01b603692ff00020e2438c8575052a01e4335803d2c222a041bf83110cfe1a040c5824f00b1041605a808f0209032603680d100b6020205cc0c9017202fc6e2413386ce3892001d65b2ba64024001926a825f1b54161412d800208e40218108825715d42bc80aa82331c5c453884d0fb24d3c37484772cb6042a08bc7170e3205cc006402388be008a088c5210045041e2a785ba802315b400841058ade0042081c571002103fe240801081fb063400840e389060042070c5a10021036e2d78010819f16cc00840b58326004204ec4dd0021024e26f8010811f1614008406f89ae0042030c0e10739017636a806e80af0b6c021c0570ce200c401e8a808063052400980310afa02da018c00d00624e3401380a7014a0524009805d0022000438b800f01b621fc45388b9216e06cc82780eb00c2010a02ec3950e2e003c2ba8fdb0d52024a02bc0570292004a02bc057002215d401380a700624e340068717001e0a144538391072e0e54a5e80a1061a029202bc149002602dc2be805d004e029c018938d0002003438b800f025a015a02ec00d001e1aa4374810b0856596c1c7904f004611dc0b080b7013620fc0094057811e2a82018d2ff00ae153c06d838f0b0a3e1c0138ee922be381c2f680391f420174018811106cd015e02b80b7002215e4052800d0e2e003c994809b099a009c06080a700260e547ed809381fe01ee374810a801f024c00780010cd602da007c2db001a029c06d8103001e03048af8013016e19bc003838f2a924bfc0268e0704fe4444052810b072a0274008858500f60644ada409da09a22e43fe965d1b9e0282049c027000e19bc05b408f91720e441ca9379014a1abc05040678212010a02ac013005a169c480403f862a0c4c012403da09e009c033803f070e441c0c28295007e0e1c1608303058e441c0138055007a02746c583c72a26146c8b1403f804e00fc033c3b5016900fe14a8149072200fc7c28116807f009c01f95d302160e1c00092250bc6023c33580af015601e406586e9030a004406185910622058c033403f807e03f2047d5d3021600042f1822f077a023c0838042811f574c0858001045e023c2f183bd01d6010a047d5d30216178c11783bd004e06540218fe1020a413401f801080b305f400640558652126a024c66b0001009e049802707160c240b48767040a18bc08c954101c642641b190ed1dca033a013c3c90216131402a828f026a04e40648f1506121d9c12583a70716028c02c8fa300920044013808f052a15cc0b480010c9204bc0958239099a0d0c0638411106d04be07985e3016e03ac3358f3680b30154147813506121d9c15d812f00b204cc12541359e2a13c2097c055057605a429d405587160c240b482c505820154024839a825705a478a819b034a05a40008239003e3ca43f6887502d2000401380cb0cd601fc461810a824f06440084057871e015a010c6e9209a078c45c400180020082073c00101cd048600082b482370004b29411580020d42086c0012301042e000822c8213000490f410780023cb2075c00101d50416000875a8203000437740fd8002464a079c00125c103be00091fe81d3000448740e58002558a06ec0011445036e000893881b3000451e40d78002275a06ac0011515034e0008bec81a3000463440cb800232e2063c001176903160008ade816f00045a540af8002312a055c0011995029e0008b32814b000459140a180022c5204dc00116ad02560008aea8123000457d408980022b1a043c001160d020e00088f6810300045e7407d800231da03cc00119b101de0008c2e80db000468b406b80022f72031c00119ed014e0008c048097000455b402580022e1a00fc001181d005e00089a2801b00045bb400980022aa2003c0011539001626880108003002416d800d0002001c002904f16b2021c0414005a09e007c16d8063000a0b5c44b87e9000200348af822f2a7a001c00493bb010e2df2002c001001a005c32681690009007e003800122be08bc16d8009003e3ca43f888a1000e0004006915f047a0b6c03182d7238a01b42128cf4803f05dc6084007801a0004003915f047a17b47c282db020636140b740078002) (q (ReplayFast.packedGroup 6 0xb6c077800f010e17b40048125108e185402580892ba649bc11782e10215005600880ef0bda0b6c03c80c5001e00240928615021a02bc1178046802300f40108015002200d4029401581ba3e140244011804e008400a8011006a02ba00ac38f01160064014922313f2023c09e401180420054047801102e1005601b838f0042005201ac08f02e2009c33580010bda0a9c01a80391b4a0d9c0938210802b023c0b88027002a19ac00085ed054e00e46d2812306cd0056037822f05b601e4063870101f2003c8248ba904fe0bdcaa4811e802301bc00880db019e0052008c08f0076004407f80fd002900de1c9838f05b600840078037000248943358079011e05c40378dd10b1a00ec00880ff02f603f444d8825045e067201bc335004e3e1402691b9028e042a010c02705b61c8c01e802100a6034c03b801f002e19ac000800f018217b47d0802d080a164416580251b9e3694088905280430b6c010807900c619ac000800f1f42457c1c78405045e006caa488b304fe0aec0879375224d0086010803d01960364072866b0002003c060804d22be0104085822f2aee4132010c021006e19ac00080c1008900de0a480aa8043003c18a8021000219ac0578395006e042cb2d842b08ee0214088949880430e3c0108391072a050406b801b054e381c8af89cf0f4e047415d867f0d021dda010c4cd0e42017c010810a808f41241518ba8806b1b240498da507f100ce09390d6805f00342bf800f005e02640198aa10ce216240078117028a060c05383b71fed00ce021800d0dd21bac0858ef7014100be0178151014d00be1ca80990149006e16d8033005e19ac00085ed1f0a00240478729054e02b430a8613097e29fc3d39573052647847038d510016263c236801b026500be01980af00f2003c01a802e806f1ba42f180c2806b00240298395011e162c06584cd0b1202ac3908729004202b408540338b12023c38c85730b164ca4453800905b6013c266803300fa029c06980d1062a240401b8773045e04b437480468067023c2c485730b164ca401a82db009e09ac004803300ae01dc016802f0bda046202bc719072a0dac02c822f22be04b2019c5730e321c9440b873100660f3c03b800d05f60a24043404f8b164ca401a8009011e007c0288063072a00ca023d2c1021500ce2b9873d00f61c642b988a71fc21cf43548032806b162404787190b160b6c01a859100821b5c2b980ab001200b402288a7216e03441ca873100260dd43f1828912020a7c048404581a219ac33780010122457caa483ad002500d6047800900ee01e400680350002017481b92a0806b01e406a8729006a19bc04382a71c0e457c2f6954914260aec03a4035811e002407387190ae60d5402c40338ae601c407a873e805f1624047800500020b6c017866b001e02ac02980af00f204b49509049072a1f9c13f8fe12ba64134085402f800a023c2b982db01e6000436a888b005e21d423b965b021601fc021834f000d00be2c482db000a03cc00086d50ae6229c426858b006600bc04d800d269e004a019c077005a4d3c00f402f8ae61894000401d816e014c0968900801300f416d808d009e0016004838900020264002802f05b6015c38c801d0b1600cc7568012806719b409487190b163ab436a8719001a02dc2c882cc803b00f402b871905b602640028009000219b40588033003a019c38c866d0daa1ad401b8034803b02c400e800101d6104404b80ae806f1c644548855017900d6336800d04760162017c03505b6015c046802f006e1b1c19089ef0be6574cb2d867b052e0ff49fc4037806a015c16d808d005e055a01ac10b01320014004800100ae1c641a7403381320074000800901a20114009402f805e00cc2fd8034800b0ef401e812b03ca001200ece45003a1bf42f995d32cb619ec02b96390152189c05c9370803b026482783bd040a391400480010cda1b541c4810b003a0b6c05188cb006e015c0588719099a016c0418047024201ac2c88ced0c460aaa035c29b00d5011e00080990216413c01e80b100ae133402d871905b600dc00e83bd0212090c78e80470101020e3b38389052e0b9c1d0830505e902067dd8e5f02023dd2023c0090cda0e2429e8f33008e0c444d6405b81020d0c00940478b863cd4add84f0806b00d414c89f90cce12dc3134009813200f4062803d008e00240928000801300f4048808305b6021c2c8805b012a13341de80471c8a002420890532146001c21583430215020e023806d811e060a02dc63b008d00161c480b5000a18dc2c58389016a01b407d8b9b01bd011e01e8083009e03bc01e808305b6013c00086d50122021c02b85750e2e016c19088a71fc22134023965b0dfe17cc23b80f109963bfa023c3890216011c826405b807a021c044800900b6001a04bc03d0bfa03bc02b87190aee01140628411021204ba022c0570aee025c04f83910089027e05d80c7017608ec20882db013e01aa05ec5e10d4e1f6205dc23b0cda287438c8056813b10440974097847619b41e586d705b6015c38c85772806229c50e88b9109a025c0358099013a032204bc66d0dae015c38c857711161edc453884d04760e241908045214e04bc1df81f1010a043c04b838102f609ac889858d08ee199c36493ca812f09fc1bc8e771fe1011619080570aee) (ReplayFast.packedGroup 5 0x948904f000600540048001000a0d7c01f82db01e60ef49948027001e21b481b80110659000e002800100060d7c0504003802a00240528013000a0b6c0069329001e0ea40364001800a009c0008125048500060028767004e0b6c00a83bd00160034003871722be00041a7810b00123bdc33d90f700062764034400b801600140138010801736bc00a83bd0012457c002802705b6003c480801d003e002c025401582a20012005c00102360272002c019000a002c00482db0086001c0069329001e0ef438b887f10225714052400b800a002c00a83bd001e2404008c22f22be0422005c015003200141de801126520b6c007800901e6007c016804b10fe1c9440887f100360cbc09f810f002e044487d823503e204bc87f800b0001005e16d80f3292e482200ac019000a0ef4008932905b6003c01e80150042005c00dc0f300ee1c940598024802f006c01e832f021e005c16d80f300460004096812e804704fc380838f05b657b41538d8522be14f4703823f0696136c0198189020e0182010c00f003200141de82db007a03cc18a838f0042035402c8289045e0e44074812d2bda0a9c30a92c11b0a13f45fd8e0680430e543764015807a005400c40058032008404d8005012a00f400ac015003d001616d802100c6026c0608019000a007c072957480434ca401080b705b600ba010c0c10032004416d800f00461fb43f387f110ea3f8485b802900421c5c032800500a500a606080010e3601940a48029018a08ec12a402985b601e2011c0c100024a8400c80c10002004416d800f0042006c002814b009608ec011832d10f210c2011c7e5102e030438b80010b7a08ec9dc812f022615fc17d81ca8043001403b401980a200642bf80ae8033006416d807d0e2e4ca400787250fe20304000800901a64a8405340198012034c16d807d0e2e029c994800f077a1c943f880192542000200cd3290012003c16d807d0e2e0ef439287f101a6068405340118022014400c80ae80230b6c0048011003e018c04d8315072a00546928094802b0b6c0318395001e1bb40a483bc80230b6c00480f32652003c00880a5001a00c41ca8007016e15fca07401185b600240078011071e05241de8015003310142088fa10001005607980790056014a008c009080a4ca400780111f42000404284c3001e0ef402a4011880a15ec004801500960044480401585b60024079857b10fe20443e68405022a043c0088a1d02fa2404012831105f6503c87d839103e204fca3b824d04fa09ec03990ff0045004611786190211003e00880150cde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36985 : (runProg 6 (evenMask 217) (s36985,get4 s36985 0) p36985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z4511,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z5535 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,Z6713,Z2573,Z2573⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1024,Z4706,Z1024,Z1024⟩,⟨(R u117 Z1911 117),(R Z5658 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6872 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4260 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨(R u107 Z2217 107),Z5823,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7312,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4378 u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1498 u125 125),Z5424,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z6202,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7622,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4547 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5570,Z1753,Z1753⟩,⟨Z2619,Z6758,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z3864,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),Z6894,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4286 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1274 121),(R Z5334 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z5891,Z2253,Z2253⟩,⟨(R u62 Z3188 62),Z7417,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u78 Z683 78),Z4415,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1581,Z5447,Z1581,Z1581⟩,⟨Z2429,Z6318,Z2429,Z2429⟩,⟨Z3412,Z7712,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4587,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),(R Z5598 u102 102),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2664 u116 116),Z6807,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),Z5239,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5727 u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2953 121),(R Z7032 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4315,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1366 u28 28),(R Z5362 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2279,Z5998,Z2279,Z2279⟩,⟨Z3242,(R Z7523 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z703 78),Z4443,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1601,Z5472,Z1601,Z1601⟩,⟨Z2458,(R Z6411 u28 28),Z2458,Z2458⟩,⟨Z3470,(R (R Z7764 u28 28) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨(R Z967 u84 84),Z4666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1838,Z5630,Z1838,Z1838⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6835,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4226,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5267 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z586 76),Z4346,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,(R Z5395 u90 90),Z1427,Z1427⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u126 Z3302 126),(R Z7589 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4473,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5510 u102 102),Z1649,Z1649⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3608,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u78 Z798 78),(R Z4516 u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1720,Z5543,Z1720,Z1720⟩,⟨Z2582,Z6724,Z2582,Z2582⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),Z4731,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z5665,Z1931,Z1931⟩,⟨(R u120 Z2859 120),Z6880,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4269 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),(R Z5315 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2223 107),Z5831,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7325,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4383,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5431,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6238,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3359,(R Z7646 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4559,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u102 102),Z5576,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2634,Z6770,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),Z3874,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,Z5220,Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z5697,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6899 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4290 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1280 121),(R (R Z5341 u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5947 u116 116),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3202 126),Z7455,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4420,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1585,Z5453,Z1585,Z1585⟩,⟨(R u107 Z2433 107),Z6354,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3422,(R Z7734 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),Z4628,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1808 107),(R Z5603 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u20 Z2670 20),Z6811,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4195,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),(R Z5247 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5733 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2961 121),Z7112,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4322,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,(R (R Z5367 u90 90) u102 102),Z1375,Z1375⟩,⟨(R u76 Z2286 76),(R Z6022 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3247,(R Z7550 u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z710 7),Z4447,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1605,Z5487,Z1605,Z1605⟩,⟨(R Z2477 u64 64),Z6434,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),Z4674,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1851 104),Z5636,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6842 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4231,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),Z5272,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z5772,Z2151,Z2151⟩,⟨(R u57 Z3029 57),(R Z7213 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4351,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,(R Z5401 u90 90),Z1447,Z1447⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R Z7594 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4484,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1656,Z5515,Z1656,Z1656⟩,⟨(R Z2530 u53 53),(R Z6555 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4527 u102 102),Z811,Z811⟩,⟨Z1729,Z5550,Z1729,Z1729⟩,⟨Z2596,Z6735,Z2596,Z2596⟩⟩,⟨⟨Z263,Z3841,Z263,Z263⟩,⟨Z1054,(R Z5196 u90 90),Z1054,Z1054⟩,⟨Z1943,Z5671,Z1943,Z1943⟩,⟨(R u117 Z2864 117),Z6886,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z450,(R Z4273 u90 90),Z450,Z450⟩,⟨Z1235,(R Z5320 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2233 107),Z5842,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3120,Z7347,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z632 78),Z4394,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,⟨Z3376,Z7661,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z866 20),Z4568,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1764 u102 102),(R Z5587 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2652,Z6793,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1098 u30 30),Z5227,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5709 u102 102),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2944 57),Z6926,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4295 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1312 u28 28),(R Z5346 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2271 107),Z5966,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3209 126),Z7495,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4427 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1590,(R Z5458 u102 102),Z1590,Z1590⟩,⟨(R u107 Z2439 107),Z6366,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3428,(R Z7741 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),Z4644,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨Z2680,(R Z6816 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5256,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z5741 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2965,Z7145,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z578 76),Z4330,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1384,(R Z5375 u90 90),Z1384,Z1384⟩,⟨Z2299,Z6046,Z2299,Z2299⟩,⟨(R Z3259 u125 125),(R Z7568 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4452,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2485 104),(R Z6486 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3517,(R Z7828 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z980 20),Z4687,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1859,Z5642,Z1859,Z1859⟩,⟨Z2825,Z6852,Z2825,Z2825⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z5778,Z2162,Z2162⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4364,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1470 u30 30),(R Z5407 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2346 u125 125),Z6138,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,Z7599,Z3322,Z3322⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6602,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4532 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1740,Z5564,Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u118 118),Z6745,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u117 Z1067 117),(R Z5201 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R u120 Z2913 120),Z6890,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4282 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1245 57),(R (R Z5329 u90 90) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2239 107),Z5855,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7364,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,Z4402,Z651,Z651⟩,⟨Z1566,Z5442,Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z6298,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3385,(R Z7693 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z879 20),Z4582,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1789 u43 43),Z5592,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2659,Z6797,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5715 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R Z6992 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4308 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1362 u28 28),(R Z5355 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5982,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3232 u64 64),(R Z7502 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4432,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1595,Z5466,Z1595,Z1595⟩,⟨(R u107 Z2446 107),Z6398,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3445,(R (R Z7752 u28 28) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z4650,Z958,Z958⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u117 Z2757 117),Z6825,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5261 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5752 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7156 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4339,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1391,(R Z5381 u90 90),Z1391,Z1391⟩,⟨Z2318,Z6070,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4466,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5501,Z1638,Z1638⟩,⟨(R u104 Z2491 104),Z6506,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3524⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3783,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z989 20),Z4692,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1873,(R Z5653 u102 102),Z1873,Z1873⟩,⟨(R Z2850 u56 56),Z6863,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4254 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z5292,Z1184,Z1184⟩,⟨Z2185,Z5817,Z2185,Z2185⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7262,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4372,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1487,Z5419,Z1487,Z1487⟩,⟨(R u62 Z2356 62),Z6170,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4506,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 (R u76 Z795 76) 78),Z4512,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u65 Z1704 65),(R Z5536 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6718,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z4707,Z1025,Z1025⟩,⟨(R u117 Z1914 117),(R Z5661 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2856 120),Z6873,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4262 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),Z5302,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2220 107),Z5826,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3071,Z7320,Z3071,Z3071⟩⟩,⟨⟨(R Z621 u14 14),(R Z4379 u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1499 u125 125),Z5425,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z6218,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z7628 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4548 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5571,Z1754,Z1754⟩,⟨Z2620,(R Z6762 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1080,(R Z5211 u102 102),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5692,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),Z6895,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4287 u90 90),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u121 Z1276 121),(R Z5338 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5899,Z2254,Z2254⟩,⟨(R u62 Z3191 62),Z7428,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z684 78),Z4416,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1582,Z5448,Z1582,Z1582⟩,⟨Z2430,Z6334,Z2430,Z2430⟩,⟨Z3413,Z7719,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4624,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,(R Z5600 u102 102),Z1797,Z1797⟩,⟨Z2665,(R Z6808 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3966,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z5240,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5730 u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4316,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1369,(R (R Z5363 u90 90) u102 102),Z1369,Z1369⟩,⟨(R u76 Z2281 76),Z6002,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3243,(R Z7525 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z704 78),Z4444,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1602,Z5482,Z1602,Z1602⟩,⟨Z2461,Z6414,Z2461,Z2461⟩,⟨Z3471,(R (R Z7768 u28 28) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z4667,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1845 104),Z5631,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6837 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4228,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,Z5767,Z2140,Z2140⟩,⟨(R u57 Z3019 57),Z7182,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4347,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R Z5396 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,Z6110,Z2332,Z2332⟩,⟨(R u126 Z3303 126),(R Z7590 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,Z5511,Z1650,Z1650⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z799 78),(R Z4523 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1723,Z5544,Z1723,Z1723⟩,⟨Z2584,Z6725,Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),Z4732,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1933,Z5666,Z1933,Z1933⟩,⟨(R u120 Z2860 120),(R Z6883 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4270 u90 90) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R (R Z5316 u90 90) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2224 107),Z5837,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7326,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4384,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1541 126),(R Z5432 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6242,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3372,(R Z7648 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4564,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),Z5579,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2635,Z6773,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z310 7),Z3875,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z5223,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5700,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z493,Z493⟩,⟨(R Z1282 u90 90),(R Z5342 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5954,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3203 126),(R Z7477 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4422,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1586,(R Z5454 u102 102),Z1586,Z1586⟩,⟨(R u107 Z2434 107),Z6358,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3424,(R Z7735 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4631,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,(R Z5606 u102 102),Z1814,Z1814⟩,⟨Z2674,Z6812,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),Z4196,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z5248,Z1129,Z1129⟩,⟨Z2083,(R Z5736 u102 102),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7122,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4324,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1376,(R (R Z5371 u90 90) u102 102),Z1376,Z1376⟩,⟨(R u76 Z2287 76),Z6026,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3256,Z7561,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z713 7),Z4448,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6442 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3505,(R Z7813 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3764,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z974 20),Z4675,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨(R u62 Z2789 62),(R Z6845 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5275,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z5773,Z2157,Z2157⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4352,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1459,(R Z5402 u90 90),Z1459,Z1459⟩,⟨(R Z2342 u125 125),Z6126,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,(R (R Z7595 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4486,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1658,Z5516,Z1658,Z1658⟩,⟨(R u121 Z2535 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4528 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,Z5559,Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u118 118),Z6740,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z266,Z3854,Z266,Z266⟩,⟨(R u117 Z1056 117),(R (R Z5197 u90 90) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1945 u40 40),Z5680,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2865 117),Z6887,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z460,(R Z4274 u90 90),Z460,Z460⟩,⟨(R u57 Z1239 57),(R Z5321 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2236 107),Z5845,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3121 u116 116),(R Z7356 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z635 78),Z4396,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨Z2411,Z6271,Z2411,Z2411⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z4570,Z869,Z869⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨Z2655,Z6794,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3879,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1101 u30 30),Z5228,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5710 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4296 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5970,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7497,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4428 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1591,(R Z5459 u102 102),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6370,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3430,(R Z7745 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z4647,Z935,Z935⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R u20 Z2681 20),Z6817,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4211 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5257,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5742 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7150 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4331,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,(R Z5376 u90 90),Z1385,Z1385⟩,⟨Z2302,Z6054,Z2302,Z2302⟩,⟨(R Z3260 u125 125),Z7569,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),(R Z6494 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3519,(R Z7830 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R u20 Z982 20),Z4688,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1862 104),Z5645,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2842,Z6856,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5287,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5781,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4366,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1471 u30 30),(R Z5410 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z6142,Z2348,Z2348⟩,⟨Z3323,Z7602,Z3323,Z3323⟩⟩,⟨⟨Z778,Z4494,Z778,Z778⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R Z4534 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1741,Z5565,Z1741,Z1741⟩,⟨Z2613,(R Z6746 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z287 78),Z3861,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1070,(R Z5202 u90 90),Z1070,Z1070⟩,⟨(R Z1950 u40 40),Z5686,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6891 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R Z4283 u90 90),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u57 Z1248 57),(R Z5330 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2240 107),Z5856,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7367,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z679 78),Z4403,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1574,(R Z5443 u102 102),Z1574,Z1574⟩,⟨(R Z2426 u43 43),Z6306,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3386,(R (R Z7695 u28 28) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4583,Z882,Z882⟩,⟨(R Z1790 u43 43),Z5593,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2660 u116 116),Z6799,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z5235,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5716 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6997 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4310 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5356 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2276 107),Z5986,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3233 u64 64),(R Z7512 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4439,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1597,Z5467,Z1597,Z1597⟩,⟨Z2451,Z6406,Z2451,Z2451⟩,⟨Z3446,(R Z7753 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z4654,Z961,Z961⟩,⟨Z1832,Z5625,Z1832,Z1832⟩,⟨(R u117 Z2758 117),(R Z6829 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4221,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5262 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5761,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7161 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4340,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1392,(R Z5390 u90 90),Z1392,Z1392⟩,⟨Z2319,Z6086,Z2319,Z2319⟩,⟨(R u126 Z3293 126),Z7582,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4467,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z5502,Z1640,Z1640⟩,⟨(R u104 Z2497 104),Z6518,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3525⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3789,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u20 Z991 20) u28 28),Z4702,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1876,(R Z5655 u102 102),Z1876,Z1876⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6865,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4255 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),Z5296,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2186,Z5818,Z2186,Z2186⟩,⟨(R u121 Z3057 121),(R Z7288 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨(R Z1495 u125 125),(R Z5420 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2360 62),Z6174,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,(R Z7616 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z787 78),Z4507,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1695 65),Z5531,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 (R u76 Z796 76) 78),(R Z4514 u102 102),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1712,(R Z5540 u102 102),Z1712,Z1712⟩,⟨Z2579,Z6722,Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,Z4708,Z1028,Z1028⟩,⟨(R Z1919 u102 102),(R Z5662 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2857 120),Z6878,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1217 120),Z5305,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2221 107),Z5827,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3092 u64 64),(R Z7322 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4380 u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u126 Z1530 126),Z5426,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6226 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4552 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5572,Z1758,Z1758⟩,⟨Z2623,Z6765,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),Z3868,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5212,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5693,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6897,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4288 u90 90),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u121 Z1277 121),(R Z5339 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z5903,Z2256,Z2256⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7449 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4418,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1583,Z5449,Z1583,Z1583⟩,⟨Z2431,(R Z6342 u116 116),Z2431,Z2431⟩,⟨Z3415,(R Z7721 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z4626,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1799 107),(R Z5601 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2668,Z6809,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z5241,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5731 u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4318,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1372,(R (R Z5365 u90 90) u102 102),Z1372,Z1372⟩,⟨Z2282,Z6006,Z2282,Z2282⟩,⟨Z3245,(R (R Z7529 u28 28) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z705,Z4445,Z705,Z705⟩,⟨Z1603,Z5483,Z1603,Z1603⟩,⟨Z2467,Z6418,Z2467,Z2467⟩,⟨Z3472,Z7772,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4670,Z969,Z969⟩,⟨Z1848,Z5632,Z1848,Z1848⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6840 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4229,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z5768,Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z7185,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4348,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R Z5397 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6114,Z2334,Z2334⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7591 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4476,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,Z5513,Z1654,Z1654⟩,⟨(R u57 Z2515 57),(R Z6542 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z800 78),(R Z4524 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1724,Z5545,Z1724,Z1724⟩,⟨Z2585,Z6727,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5193 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1934,Z5667,Z1934,Z1934⟩,⟨(R u117 Z2862 117),Z6884,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z436,(R (R Z4271 u90 90) u102 102),Z436,Z436⟩,⟨(R u120 Z1228 120),(R Z5317 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2226 107),Z5838,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3118 u116 116),Z7329,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z629 78),Z4391,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5433,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2401,Z6247,Z2401,Z2401⟩,⟨Z3373,(R (R Z7650 u28 28) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4566,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z5580,Z1762,Z1762⟩,⟨Z2637,(R Z6777 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1089,(R Z5224 u102 102),Z1089,Z1089⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5701,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2942 57),Z6911,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4292 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),Z5958,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3205 126),Z7490,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4424,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1588,(R Z5456 u102 102),Z1588,Z1588⟩,⟨Z2437,(R Z6362 u28 28),Z2437,Z2437⟩,⟨Z3425,(R Z7737 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z4642,Z917,Z917⟩,⟨Z1818,(R Z5607 u102 102),Z1818,Z1818⟩,⟨(R u20 Z2675 20),Z6814,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4199,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5251,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z5737 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7131 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4326 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,(R (R Z5372 u90 90) u102 102),Z1378,Z1378⟩,⟨(R u76 Z2288 76),Z6030,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3257,(R Z7562 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z714 7),Z4450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨(R (R Z2480 u40 40) u64 64),Z6450,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3509,(R Z7821 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3769,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z976 20),Z4676,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1855 104),Z5638,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2790 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4234,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1171 71),Z5276,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z5774,Z2159,Z2159⟩,⟨(R u57 Z3033 57),Z7221,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4362,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,(R Z5403 u90 90),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z6130 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),Z4488,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,Z5519,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6586,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4530 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z5560,Z1734,Z1734⟩,⟨(R (R Z2608 u116 116) u118 118),Z6741,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3858,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1058 117),(R Z5198 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1946 u40 40),Z5681,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2866 117),Z6888,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4275 u90 90),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u57 Z1242 57),(R Z5325 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2237 107),Z5846,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3123 u116 116),(R Z7358 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z641,Z4399,Z641,Z641⟩,⟨Z1557,Z5438,Z1557,Z1557⟩,⟨Z2415,Z6278,Z2415,Z2415⟩,⟨Z3382,(R Z7688 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z875 20),Z4571,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1787 u43 43),Z5590,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2657,Z6795,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1102 u30 30),Z5229,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R Z5711 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4306 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,(R (R Z5352 u90 90) u102 102),Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z5974,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,Z7498,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z695 78),Z4430,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,(R Z5462 u102 102),Z1592,Z1592⟩,⟨Z2443,Z6386,Z2443,Z2443⟩,⟨Z3441,(R (R Z7746 u28 28) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z4648,Z943,Z943⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u20 Z2682 20),Z6820,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4212 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5258 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5745 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7154,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4332,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1388,(R Z5377 u90 90),Z1388,Z1388⟩,⟨Z2310,Z6058,Z2310,Z2310⟩,⟨(R Z3261 u125 125),Z7572,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4463,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z5497,Z1635,Z1635⟩,⟨(R u104 Z2489 104),Z6498,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3521,(R Z7838 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z983 20),Z4690,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1868 u116 116),Z5646,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2843,Z6859,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨Z2180,Z5782,Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4370,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1472 u30 30),(R Z5411 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z6154,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z7610 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4495,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1689 65),Z5525,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4535 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5566,Z1746,Z1746⟩,⟨Z2616,Z6751,Z2616,Z2616⟩⟩,⟨⟨(R u78 Z290 78),Z3862,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,(R Z5206 u90 90),Z1076,Z1076⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6892,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4284 u90 90),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u57 Z1253 57),(R Z5332 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2241 107),Z5862,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3181 62),Z7398,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z680 78),Z4404,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1579,Z5444,Z1579,Z1579⟩,⟨(R Z2427 u43 43),(R Z6310 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3388,Z7699,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z4584,Z897,Z897⟩,⟨(R Z1791 u43 43),Z5596,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2661 u116 116),(R Z6804 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R Z5236 u102 102),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R Z5725 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4311 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1364 u28 28),(R Z5357 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5990 u28 28),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3234 u64 64),(R Z7520 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4440,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1598,Z5468,Z1598,Z1598⟩,⟨Z2454,(R Z6409 u28 28),Z2454,Z2454⟩,⟨Z3447,(R Z7755 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z4655,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5626,Z1833,Z1833⟩,⟨(R u117 Z2761 117),Z6832,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4223,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5263 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5762,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7168 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4342,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,(R Z5391 u90 90),Z1393,Z1393⟩,⟨Z2320,(R Z6094 u116 116),Z2320,Z2320⟩,⟨(R u126 Z3294 126),(R Z7586 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4470 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,Z5508,Z1642,Z1642⟩,⟨(R u104 Z2498 104),Z6522,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3527⟩⟩,⟨⟨⟨Z194,Z3792,Z194,Z194⟩,⟨(R (R u20 Z992 20) u28 28),Z4703,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1894 u53 53),(R Z5656 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6867 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4258 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5297,Z1196,Z1196⟩,⟨Z2187,Z5821,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7301,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z615,Z4376,Z615,Z615⟩,⟨(R Z1496 u125 125),Z5421,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2362 62),Z6182,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z788 78),Z4508,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1698 65),(R Z5532 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6695 u116 116),Z2560,Z2560⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3606,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 (R u76 Z797 76) 78),(R Z4515 u102 102),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1714,(R Z5541 u102 102),Z1714,Z1714⟩,⟨Z2581,Z6723,Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z4730,Z1044,Z1044⟩,⟨Z1930,Z5664,Z1930,Z1930⟩,⟨(R u120 Z2858 120),(R Z6879 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4266 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5312,Z1222,Z1222⟩,⟨(R u107 Z2222 107),Z5830,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7323,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z625,Z4382,Z625,Z625⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6234,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,(R Z7643 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4558,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u102 102),Z5575,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2632,Z6766,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1083,Z5216,Z1083,Z1083⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4289 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R Z5340 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z5923,Z2259,Z2259⟩,⟨(R u126 Z3200 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4419,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1584,Z5452,Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6350,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3417,(R Z7728 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4627,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z5602 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2669,Z6810,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),(R Z4192 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),Z5245,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5732 u102 102),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2957 121),Z7101,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4319,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,(R (R Z5366 u90 90) u102 102),Z1373,Z1373⟩,⟨(R u76 Z2283 76),Z6014,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3246,Z7535,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z707 7),Z4446,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1604,Z5486,Z1604,Z1604⟩,⟨(R (R Z2475 u40 40) u64 64),Z6422,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3501,(R Z7806 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),Z4671,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1849 104),Z5633,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6841 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4230,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2149,Z5769,Z2149,Z2149⟩,⟨(R u57 Z3022 57),Z7196,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4350,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5398 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6118,Z2336,Z2336⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7593 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4482,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1655,Z5514,Z1655,Z1655⟩,⟨(R u57 Z2516 57),(R Z6554 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z803 76),(R Z4525 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1726,Z5549,Z1726,Z1726⟩,⟨Z2586,(R Z6729 u116 116),Z2586,Z2586⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨(R u117 Z1053 117),(R Z5195 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z5670,Z1942,Z1942⟩,⟨(R u117 Z2863 117),Z6885,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,(R (R Z4272 u90 90) u102 102),Z440,Z440⟩,⟨(R Z1229 u84 84),(R Z5319 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2232 107),Z5841,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3119 u116 116),Z7337,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z631 78),Z4392,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5435,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2403,Z6250,Z2403,Z2403⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4567,Z864,Z864⟩,⟨(R Z1763 u102 102),Z5586,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,(R Z6791 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),Z5225,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5707,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2943 57),Z6919,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4294 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5345 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),Z5962,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3206 126),(R Z7491 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4426 u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1589,(R Z5457 u102 102),Z1589,Z1589⟩,⟨(R u107 Z2438 107),(R Z6363 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,(R (R Z7739 u28 28) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z919 20),Z4643,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨(R u20 Z2676 20),Z6815,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5738 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7139,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4328 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,(R Z5374 u90 90),Z1381,Z1381⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R Z3258 u125 125),Z7563,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4451,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),Z6478,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3512,Z7827,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z977 20),Z4686,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1857 104),Z5641,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2792 62),Z6850,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4235,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z5777,Z2161,Z2161⟩,⟨(R u121 Z3045 121),Z7232,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4363,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1469 u30 30),(R Z5406 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2345 u125 125),Z6134,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩,⟨⟨Z754,Z4490,Z754,Z754⟩,⟨(R u1 Z1663 1),(R Z5521 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6594 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4531 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1736,Z5561,Z1736,Z1736⟩,⟨(R Z2611 u118 118),Z6742,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3859,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u117 Z1064 117),(R Z5200 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u40 40),Z5682,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6889,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4276 u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u57 Z1244 57),(R Z5328 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2238 107),Z5852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z644,Z4400,Z644,Z644⟩,⟨Z1560,Z5441,Z1560,Z1560⟩,⟨Z2417,Z6294,Z2417,Z2417⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R u20 Z877 20),Z4572,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2658,(R Z6796 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5712 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4307 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R Z5353 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2274 107),Z5978,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3231,(R Z7499 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z696 78),Z4431,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1594,(R Z5463 u102 102),Z1594,Z1594⟩,⟨(R u107 Z2444 107),(R Z6394 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3443,(R Z7751 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z4649,Z954,Z954⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R u20 Z2686 20),Z6823,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4215,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5260 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5746 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7155,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4338,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1390,(R Z5380 u90 90),Z1390,Z1390⟩,⟨Z2316,(R Z6062 u28 28),Z2316,Z2316⟩,⟨(R u126 Z3291 126),Z7575,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5498,Z1637,Z1637⟩,⟨Z2490,Z6502,Z2490,Z2490⟩,Z3522⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3782,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z986 20),Z4691,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6861 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4248,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨Z2183,Z5788,Z2183,Z2183⟩,⟨(R u121 Z3055 121),Z7259,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4371,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1484,(R Z5417 u90 90),Z1484,Z1484⟩,⟨(R u62 Z2354 62),(R Z6162 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4505,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6638,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4546 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5567,Z1752,Z1752⟩,⟨Z2617,Z6757,Z2617,Z2617⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1077,(R Z5207 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5688,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6893,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4285 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),(R Z5333 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u62 Z3182 62),(R Z7413 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z681 78),Z4414,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1580,Z5446,Z1580,Z1580⟩,⟨(R u107 Z2428 107),Z6314,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,Z7706,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z4586,Z909,Z909⟩,⟨(R u107 Z1793 107),Z5597,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2663 u116 116),Z6806,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5726 u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2952 121),Z7003,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4314,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1365 u28 28),(R Z5361 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5994,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3235 u64 64),(R Z7522 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4442,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1600,Z5471,Z1600,Z1600⟩,⟨Z2455,(R Z6410 u28 28),Z2455,Z2455⟩,⟨Z3469,(R (R Z7757 u28 28) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R Z966 u84 84),Z4656,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z5627,Z1834,Z1834⟩,⟨(R u117 Z2764 117),Z6833,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4224,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5266 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5763,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7170 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4344,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),(R Z5392 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2323,Z6102,Z2323,Z2323⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7588 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4472 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨Z2503,(R Z6526 u116 116),Z2503,Z2503⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5657 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6871,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4259 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1199 20),Z5298,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2188,Z5822,Z2188,Z2188⟩,⟨(R u121 Z3059 121),(R Z7310 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,(R Z4377 u102 102),Z618,Z618⟩,⟨(R Z1497 u125 125),Z5423,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6194 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3341,(R Z7621 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z790 76),Z4510,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R Z5534 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2564,(R Z6702 u116 116),Z2564,Z2564⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36985 ok36985)
