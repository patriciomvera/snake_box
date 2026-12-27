import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10469687307) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 954863187030343734) (lf 7046766631) (lf 7046766631)) (node (lf 47834326425623) (lf 8855491097756464660534) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 7453376395475658784780) (lf 679987) (lf 679987))) (node (node (lf 10537279629) (lf 131954281152523) (lf 10537279629) (lf 10537279629)) (node (lf 1080969475564863632) (lf 1144039660147687524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701911) (lf 1035951066443415624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3318163) (lf 6051252714582900473878) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 1117021359509012586) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 1117015860944044072) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 8855446081551400173658) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 8191237162221244547104) (lf 3522871) (lf 3522871))) (node (node (lf 53328528744465) (lf 131948912115736) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613965) (lf 1026940573351444570) (lf 1613965) (lf 1613965)) (node (lf 1071986469458690218) (lf 134702523777060) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 12885229579) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 126456723374182) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332425) (lf 1026937276158738516) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 8191048004439824875540) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 136348502523976) (lf 1433745) (lf 1433745)) (node (lf 12416639143) (lf 128654404042792) (lf 12416639143) (lf 12416639143)) (node (lf 1843297) (lf 1117024657037197384) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 1677910037) (lf 123155772080152) (lf 1677910037) (lf 1677910037)) (node (lf 125908377182403) (lf 100067101442102) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 8855473106447699329120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293515) (lf 8560081973902582349860) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 1053962166686400536) (lf 2617548835) (lf 2617548835)) (node (lf 1958095) (lf 1117019162968784998) (lf 1958095) (lf 1958095)) (node (lf 69826572574827) (lf 1103509463866605616) (lf 69826572574827) (lf 69826572574827)) (node (lf 3416479) (lf 7969885260326791331908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 11543830600) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 981901277469032532) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007636) (lf 1053967670016032868) (lf 136354476007636) (lf 136354476007636)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 126452897726550) (lf 270353) (lf 270353)) (node (lf 1466539) (lf 131954281152552) (lf 1466539) (lf 1466539)) (node (lf 1013431976714764448) (lf 8634085149367948017748) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 11543314456) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 126456723505254) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 9150666053121420951658) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835))) (node (node (lf 6778298403) (lf 1117024657037197336) (lf 6778298403) (lf 6778298403)) (node (lf 5839167571) (lf 1144019870683217974) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 1103509466550960216) (lf 140203907735759) (lf 140203907735759)) (node (lf 12886007832) (lf 8560289168072744091736) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 1188989886728896516) (lf 100061329932299) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11216124826914795094032) (lf 1026940572277702746) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990912328639266970) (lf 1080980466318344264) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2089087) (lf 7453367392674450538516) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1035951066443415563) (lf 14161191059) (lf 14161191059)) (node (lf 2089135) (lf 1080980466318344232) (lf 2089135) (lf 2089135)) (node (lf 57731139018789) (lf 1080983764853276758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195179) (lf 8560027928508030550048) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 1116992771199516696) (lf 6375612447) (lf 6375612447)) (node (lf 12175328513094792527882) (lf 981901278542774356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355549880550) (lf 1103509461987557396) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359079) (lf 891813892698193962) (lf 3359079) (lf 3359079))) (node (node (lf 30239724199971) (lf 139648446742568) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311307530437) (lf 981884780365398070) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317723713640) (lf 8191020978444014092300) (lf 202317723713640) (lf 202317723713640)) (lf 139647037456408)))) (node (node (node (node (lf 155659) (lf 125354795655268) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1026920781068402742) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 12885606472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8191327223218675843084) (lf 2007251) (lf 2007251))) (node (node (lf 11610988677) (lf 139650862661643) (lf 11610988677) (lf 11610988677)) (node (lf 12282388643) (lf 1144042958682570858) (lf 12282388643) (lf 12282388643)) (node (lf 105785658223678075989245982) (lf 1035953265466703944) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 1117024657037197323) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235342531) (lf 1117018059967332392) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 9150621008329054142554) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 8191246169420499304480) (lf 3227973) (lf 3227973))) (node (node (lf 106113677910173) (lf 1008922871206674456) (lf 106113677910173) (lf 106113677910173)) (node (lf 15906414733) (lf 1144034163663290458) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 1103509463061299236) (lf 16175177963) (lf 16175177963)) (node (lf 3473779) (lf 1071964475802632260) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204363) (lf 9060401192) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 139650862907518) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972287513) (lf 1144030866470584404) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121147447) (lf 7969714097152671875092) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 116557292945492) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 100060390408232) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818464) (lf 1008922871206690900) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 131951865233432) (lf 5972893717) (lf 5972893717)) (node (lf 125908377182341) (lf 1008906383632629814) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 9371999954911015813216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 1044936279626416164) (lf 3424597) (lf 3424597))) (node (node (lf 6644097059) (lf 1035951066443415576) (lf 6644097059) (lf 6644097059)) (node (lf 14966972615) (lf 1144042959756312682) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 134705745166440) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441023) (lf 8560199085085080240196) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 119858310889483) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1053958871507091540) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275530) (lf 1080990367291932774) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 206716307046488) (lf 828759098391920660) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879456909) (lf 136348502523990) (lf 11879456909) (lf 11879456909)) (node (lf 1581239) (lf 5771952168) (lf 1581239) (lf 1581239)) (node (lf 7181492323) (lf 9150611997831264501844) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 8560172038198548529174) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 125355869110296) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 139650863038590) (lf 126457663250566) (lf 126457663250566)) (node (lf 66528037642313) (lf 1103463281961631756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 100066027552808) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698586323) (lf 1026920777310076982) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 5534689831825006821388) (lf 131407411994799) (lf 131407411994799)) (lf 9060401176))) (node (node (node (lf 106507) (lf 1080963975456096310) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1117012564825276506) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810651) (lf 123151745466440) (lf 1810651) (lf 1810651)) (node (lf 210015244632158) (lf 8781532965983954173972) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 12013756563) (lf 1144037459110920203) (lf 12013756563) (lf 12013756563)) (node (lf 1144019870683611294) (lf 125351037157416) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1603336999258325028) (lf 1035951066443415638) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211569) (lf 7969741125347505913888) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 12885606424) (lf 10805829787) (lf 10805829787)) (node (lf 15772246211) (lf 1080980470345105492) (lf 15772246211) (lf 15772246211)) (node (lf 61030076604459) (lf 1103500666028621846) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 882806693846089776) (lf 3359083) (lf 3359083))) (node (node (lf 10847144912193109418018) (lf 116559776546900) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510599237781) (lf 1116992771199778870) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074417) (lf 7231799293808627335180) (lf 132507192074417) (lf 132507192074417)) (lf 11544002571)))) (node (node (node (node (lf 548883) (lf 136349911810059) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 1116992773615976502) (lf 11745468587) (lf 11745468587)) (node (lf 66526426882133) (lf 126456722931784) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 119855827861576) (lf 385041) (lf 385041)) (node (lf 417829) (lf 100067101294632) (lf 417829) (lf 417829)) (node (lf 140202833862815) (lf 1144039658134208584) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 6125057705276382412822) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044749778962) (lf 10469310488) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 46734143692867) (lf 1117019159478976552) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288199) (lf 9371999951612480929882) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454621) (lf 1080980466318344216) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989323) (lf 1117015864433901664) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 1103490771497566246) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 1044943977549987910) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 123155772080200) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769369) (lf 1026940574693621850) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798679) (lf 828752501322055700) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1035944469373550603) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 1035927976698888232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321437) (lf 1117009263874195540) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 7969786155846221561878) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 12885229592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 47834058006599) (lf 1116992774689718326) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 8855473108646722584676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359063) (lf 8560181053094384680996) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 1053967664244621336) (lf 15235063971) (lf 15235063971)) (node (lf 1974479) (lf 105565330669622) (lf 1974479) (lf 1974479)) (node (lf 110621361578709332299202606) (lf 1103509465208782916) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 10470088715) (lf 8560289157077627813956) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 13221798021) (lf 128654404042763) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 119857237147734) (lf 11745452199) (lf 11745452199)) (node (lf 12765570287405265141786) (lf 1144042961098489962) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1121531563521933528) (lf 8560081965106489327636) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1450129) (lf 1035947767908483083) (lf 1450129) (lf 1450129)) (node (lf 12953510063) (lf 128649974579240) (lf 12953510063) (lf 12953510063)) (node (lf 15369789635) (lf 9150639019429028773972) (lf 15369789635) (lf 15369789635)) (node (lf 3195173) (lf 8560181045397803286550) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 139649520484376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973286983) (lf 123156845822024) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 134702523580428) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490145) (lf 7969876236634862157862) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 10469687336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1116992771199664182) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017742) (lf 6124985642184786214924) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 125353386082328))) (node (node (node (lf 1155211) (lf 116561118134283) (lf 1155211) (lf 1155211)) (node (lf 132504104607917) (lf 1053965468576858208) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101304989) (lf 131948912230472) (lf 15101304989) (lf 15101304989)) (node (lf 17114718431) (lf 8560181044298291658772) (lf 17114718431) (lf 17114718431))) (node (node (lf 5704425491) (lf 1117018061242564708) (lf 5704425491) (lf 5704425491)) (node (lf 106115288670369) (lf 1008926169741606952) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074085041039229124) (lf 1144039658134208598) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 882806692772347936) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 136352327729176) (lf 10671579287) (lf 10671579287)) (node (lf 1663173) (lf 123156845822038) (lf 1663173) (lf 1663173)) (node (lf 1630363545428901930) (lf 1103492969715548186) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506539) (lf 7305793455477668479024) (lf 3506539) (lf 3506539))) (node (node (lf 1035923583015338118) (lf 125355869569124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406036) (lf 8855446061760190873654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177905) (lf 7305631306099873546252) (lf 16175177905) (lf 16175177905)) (lf 12886179851)))) (node (node (node (node (lf 1138821) (lf 11543052299) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 12886179926) (lf 15772000427) (lf 15772000427)) (node (lf 53332287348761) (lf 139650862661704) (lf 53332287348761) (lf 53332287348761)) (node (lf 1108019663920054450) (lf 7969669061156398088212) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9961593105864873607178) (lf 126452897726536) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1396180759362289702) (lf 11543429160) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1144037465621479582) (lf 1144040757645852744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 10469572632) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953868501719538221060) (lf 1117024657037197352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 8486529217773582450784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 8781397866791225835556) (lf 3457353) (lf 3457353))) (node (node (lf 8265006124671624773776) (lf 125351037157400) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 1117018063457157220) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1103509463463952426) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 999917876880851032) (lf 3506553) (lf 3506553)))) (node (node (node (lf 172037) (lf 136348770959400) (lf 172037) (lf 172037)) (node (lf 1062946280693858444) (lf 131951865233480) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136354476007636) (lf 1144034165005467738) (lf 136354476007636) (lf 136354476007636)) (node (lf 16712130791) (lf 8560027921910960783380) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 119855827861590) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 116561118134312) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 9150566961834990714964) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 10537361555) (lf 131948911853592) (lf 10537361555) (lf 10537361555)) (node (lf 12027664488512367419458) (lf 12886310998) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66527500754985) (lf 9150666049822886068324) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539287) (lf 828759099599880230) (lf 3539287) (lf 3539287))) (node (node (lf 12013887651) (lf 1053968763756265496) (lf 12013887651) (lf 12013887651)) (node (lf 1974417) (lf 1026926280371372086) (lf 1974417) (lf 1974417)) (node (lf 132507192090799) (lf 1103512763877933126) (lf 132507192090799) (lf 132507192090799)) (node (lf 10469179403) (lf 8191327255104513048646) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 4899282961) (lf 105565330522123) (lf 4899282961) (lf 4899282961)) (node (lf 16040452263) (lf 131951865233494) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 1008922871206674504) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007277) (lf 999900282278887444) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 1812127763) (lf 1812127763)) (node (lf 17114341535) (lf 116554004594728) (lf 17114341535) (lf 17114341535)) (node (lf 15504007331) (lf 9372062998708729348180) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 1008906378532012056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047159881) (lf 131952938975304) (lf 7047159881) (lf 7047159881)) (node (lf 1117024664621465828) (lf 1103509461450686476) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424613) (lf 8560181054193896308774) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 126454307012648) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 8486457137089800208438) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762097385646) (lf 7231790286609372577804) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 131948911722507))) (node (node (node (lf 1206973497100812292) (lf 123158187999243) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080969475564880044) (lf 1035953269090599012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1826911) (lf 1035947767908483144) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8560262109091584475156) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 1117019160485757030) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 1117012562409111592) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 1144050653250650198) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 1044936279357980704) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 123151745351704) (lf 14966579351) (lf 14966579351)) (node (lf 14832722061) (lf 131952938975318) (lf 14832722061) (lf 14832722061)) (node (lf 131407411962027) (lf 1103509462792863776) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 7969885249331675054128) (lf 3342703) (lf 3342703))) (node (node (lf 2751782949) (lf 136350985846904) (lf 2751782949) (lf 2751782949)) (node (lf 52232775721031) (lf 9371972910223507357750) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 891813890684928012) (lf 974931) (lf 974931)) (lf 116558702633044))))) (node (node (node (node (node (lf 155653) (lf 119857237516378) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 100066027814966) (lf 3288670245) (lf 3288670245)) (node (lf 52232641372183) (lf 9371999931821271629878) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666396739890462770) (lf 7969885229540465754124) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11611021453) (lf 136352327852152) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 1117019161895043174) (lf 1466419) (lf 1466419)) (node (lf 69825498701903) (lf 1053965465221333064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3449251) (lf 6125039690877872898070) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 1117021358502264843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1035953265466703912) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 9150593986731289870426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8560172043696106668064) (lf 3350935) (lf 3350935))) (node (node (lf 1297054836638023696) (lf 136347495497752) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1810573) (lf 1053962171115716698) (lf 1810573) (lf 1810573)) (node (lf 1071986469458493610) (lf 1103489671851704356) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359091) (lf 972885284000301124) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 9060286504) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 128655746629738) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 1053958873923010644) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 828750302298767380) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 136348770959432) (lf 1695889) (lf 1695889)) (node (lf 12416639127) (lf 131952938975272) (lf 12416639127) (lf 12416639127)) (node (lf 53332690018337) (lf 1144046255204073544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 2214797335) (lf 125354795368472) (lf 2214797335) (lf 2214797335)) (node (lf 15369674949) (lf 954863188104085558) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 9150621011627589025888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 882806693040783396) (lf 3342667) (lf 3342667))) (node (node (lf 2885984291) (lf 1117012562409111576) (lf 2885984291) (lf 2885984291)) (node (lf 13893198023) (lf 1144040760733057126) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 134703329247300) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359103) (lf 8191246189211708604484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 116559776374868) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 1008922875233304660) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1080989267780304996) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484952) (lf 7969741118750436147220) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 401425) (lf 126450683002891) (lf 401425) (lf 401425)) (node (lf 1466523) (lf 136352327729192) (lf 1466523) (lf 1466523)) (node (lf 1859683) (lf 8855446078252865290324) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 7453367393773962166294) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 116559775957016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113263053914246) (lf 128655746760810) (lf 113263053914246) (lf 113263053914246)) (node (lf 66527500738633) (lf 9372026982006338224234) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987))) (node (node (lf 6778331173) (lf 1144046255204073496) (lf 6778331173) (lf 6778331173)) (node (lf 6107603027) (lf 954863182198407222) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 1103509466953613406) (lf 140203907735727) (lf 140203907735727)) (lf 9060286488))) (node (node (node (lf 1188989886728962052) (lf 1008906381149601846) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 1369155862660497424) (lf 1035947771532460122) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 999919527894007962) (lf 1117009263874179144) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1720444884563640414) (lf 7969876226739257507860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 2089119) (lf 1117009263874179112) (lf 2089119) (lf 2089119)) (node (lf 1603338648727339076) (lf 1117012562409111638) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244331) (lf 828753601639006240) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 1144014369366392856) (lf 2080595991) (lf 2080595991)) (node (lf 14698537163) (lf 1008922876307046484) (lf 14698537163) (lf 14698537163)) (node (lf 136355549880548) (lf 134702523662358) (lf 136355549880548) (lf 136355549880548)) (node (lf 3408231) (lf 1044936280029069354) (lf 3408231) (lf 3408231))) (node (node (lf 10846928735012546469922) (lf 100067102130230) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 119311307530389) (lf 1008906378532274230) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138928) (lf 8559955859918876213260) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 10470088744)))) (node (node (node (node (lf 286731) (lf 126454307012619) (lf 286731) (lf 286731)) (node (lf 1342097980609806346) (lf 1035927980323160118) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1777753) (lf 119859653066824) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 8560262104693537964044) (lf 2007219) (lf 2007219))) (node (node (lf 11611119757) (lf 116557292929096) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 1117024659453182064) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 1053967664244621384) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 1117024658312331376) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161633475) (lf 1144039658134208552) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 9371981937213971415130) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342661) (lf 8560181050895361425440) (lf 3342661) (lf 3342661))) (node (node (lf 123705863954589) (lf 1026937269984591896) (lf 123705863954589) (lf 123705863954589)) (node (lf 1062970471896088716) (lf 1026943871886327904) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726117) (lf 1103512761596231716) (lf 15906726117) (lf 15906726117)) (node (lf 3506547) (lf 909835988728627270) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335435) (lf 123154362794024) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 116558702215240) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426865689) (lf 119859653066838) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 116554004594699) (lf 1302663) (lf 1302663)) (node (lf 12282388631) (lf 954863182198259752) (lf 12282388631) (lf 12282388631)) (node (lf 1585320401457315872) (lf 1026937269984608340) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 8191102048734865047574) (lf 3260687) (lf 3260687))) (node (node (lf 5972959257) (lf 136349911810072) (lf 5972959257) (lf 5972959257)) (node (lf 1026937276495052932) (lf 1026920782142144566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 9150666047623862812768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 7969876235535350530084) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 1053965465221333016) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 1117024660526923888) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 1103490773510832196) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473791) (lf 8191327254005001420868) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 125355869397092) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1080980469271363668) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 1117019164310962278) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905775456441) (lf 7231916391796985692180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187981) (lf 139647037456470) (lf 1187981) (lf 1187981)) (node (lf 1581231) (lf 119852807815208) (lf 1581231) (lf 1581231)) (node (lf 7181459491) (lf 8855473099850629562452) (lf 7181459491) (lf 7181459491)) (node (lf 3211553) (lf 7453376400973216923670) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 128654404042776) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 116559775957064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 1103466580496564236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342687) (lf 1044936279760633894) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565637) (lf 12886179880) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 1035927976699035702) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485263) (lf 5682263784414951669772) (lf 140203773485263) (lf 140203773485263)) (lf 119855827861528))) (node (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 1144034162589548634) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 125351037157448) (lf 14832853149) (lf 14832853149)) (node (lf 140204310388959) (lf 7453376399873705295892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 1035953265466703883) (lf 14161240211) (lf 14161240211)) (node (lf 12953526449) (lf 126450683002920) (lf 12953526449) (lf 12953526449)) (node (lf 1603338648727093284) (lf 1080987063388209238) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244337) (lf 7305676353091263610912) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 125357211287576) (lf 10805829783) (lf 10805829783)) (node (lf 15772377291) (lf 1117009267364134996) (lf 15772377291) (lf 15772377291)) (node (lf 58830516477995) (lf 1103509462121775126) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 891813893100847152) (lf 3391851) (lf 3391851))) (node (node (lf 127005875298467) (lf 11544002646) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307415701) (lf 1144014369366655030) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 7305586270103599759372) (lf 16175194289) (lf 16175194289)) (lf 11544002699)))) (node (node (node (node (lf 548899) (lf 136349911965816) (lf 548899) (lf 548899)) (node (lf 129204361732267) (lf 1144014371380248630) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106603545) (lf 128655746220104) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 123154362794056) (lf 647185) (lf 647185)) (node (lf 303125) (lf 12886310952) (lf 303125) (lf 303125)) (node (lf 140202699612367) (lf 1053968763756265544) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 6493992586751244533782) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291973655) (lf 11544002584) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 55531042021443) (lf 1144040757645852712) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 9150666044325327929434) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 1117009263874179096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 1144037462198173792) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 1103500667102363686) (lf 1974509) (lf 1974509)) (node (lf 3424633) (lf 1071965575314260038) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 128652189450280) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 125354795368520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426767385) (lf 1053962172457893978) (lf 66526426767385) (lf 66526426767385)) (node (lf 7986798647) (lf 7231862348601457147924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1053958870097805396) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 1080963973643681832) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321433) (lf 8412697198885266473044) (lf 15101321433) (lf 15101321433)) (node (lf 3227925) (lf 8191147084731138834454) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 4832165912) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630151028807) (lf 1144014372453990454) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 9150621013826612281444) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408215) (lf 8191327236412815376420) (lf 3408215) (lf 3408215))) (node (node (lf 11476983971) (lf 1080989262411497496) (lf 11476983971) (lf 11476983971)) (node (lf 16175079631) (lf 954868686333313078) (lf 16175079631) (lf 16175079631)) (node (lf 132507192090855) (lf 1103500669249847366) (lf 132507192090855) (lf 132507192090855)) (node (lf 9060401163) (lf 8781695121958818873412) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1237127) (lf 131952938975243) (lf 1237127) (lf 1237127)) (node (lf 1433771) (lf 123155772080214) (lf 1433771) (lf 1433771)) (node (lf 122610379350219) (lf 1144046259633373296) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531563521933496) (lf 882806691967041556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 1053962168632688730) (lf 1204243) (lf 1204243)) (node (lf 12953510047) (lf 131948912115752) (lf 12953510047) (lf 12953510047)) (node (lf 15369789603) (lf 9371999948313946046548) (lf 15369789603) (lf 15369789603)) (node (lf 3162407) (lf 8191327228716233981974) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 105565330522136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047028807) (lf 125355869110344) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 1103490769752735756) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8191237165519779430438) (lf 3514795) (lf 3514795))) (node (node (lf 125355399856260) (lf 119857237147688) (lf 125355399856260) (lf 125355399856260)) (node (lf 981901281160872082) (lf 1144014369366540342) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9372026984762366017710) (lf 6272559594774731063308) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 126452897726488))) (node (node (node (lf 1269899) (lf 12886007894) (lf 1269899) (lf 1269899)) (node (lf 132503030833297) (lf 1080987066341130336) (lf 132503030833297) (lf 132503030833297)) (node (lf 1810645) (lf 136347495612488) (lf 1810645) (lf 1810645)) (node (lf 140204243271902) (lf 8781541973183208931348) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5704458261) (lf 1144039658134208523) (lf 5704458261) (lf 5704458261)) (node (lf 106115221553312) (lf 1026940568519524392) (lf 106115221553312) (lf 106115221553312)) (node (lf 9003074085041039229092) (lf 1080990361923141718) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 116553870278680) (lf 1302683) (lf 1302683)) (node (lf 1810635) (lf 125355869110358) (lf 1810635) (lf 1810635)) (node (lf 1630361895557480490) (lf 1103472079396962336) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3162479) (lf 7969876242132420296752) (lf 3162479) (lf 3162479))) (node (node (lf 1035927981061849222) (lf 126455381196902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9002984002601856041108) (lf 9371954895824997842998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145137) (lf 828753600296828940) (lf 16175145137) (lf 16175145137)) (lf 12886179979)))) (node (node (node (node (lf 1204357) (lf 100064618266664) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 119859653607514) (lf 11745452195) (lf 11745452195)) (node (lf 66526426882121) (lf 116561118150740) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040053) (lf 8191029990041315360788) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 126450682888203) (lf 1187979) (lf 1187979)) (node (lf 1396180759362289686) (lf 119858310889512) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9371954918371161129118) (lf 1080992560946430024) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 116558702215192) (lf 100066162565254) (lf 100066162565254)) (node (lf 11953940559313576148996) (lf 1144046255204073512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 8855464099248444571744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 828759099465662500) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453079184) (lf 136347495612440) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1695947) (lf 1144039661221429348) (lf 1695947) (lf 1695947)) (node (lf 1941677) (lf 1103489672657010736) (lf 1941677) (lf 1941677)) (node (lf 3539321) (lf 1044953873154637912) (lf 3539321) (lf 3539321)))) (node (node (node (lf 303109) (lf 139646432772107) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 136349911810120) (lf 1433647) (lf 1433647)) (node (lf 15034163412) (lf 1053965470992777312) (lf 15034163412) (lf 15034163412)) (node (lf 16712130743) (lf 6494001592850987663380) (lf 16712130743) (lf 16712130743))) (node (node (lf 139277) (lf 123154362794070) (lf 139277) (lf 139277)) (node (lf 16644513974) (lf 119859653066792) (lf 16644513974) (lf 16644513974)) (node (lf 123709890961569) (lf 9371927890719907987540) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 136347495235608) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106405347394) (lf 119859653738586) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 57731273269289) (lf 9150639029324633423974) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178841) (lf 7305703377987562766374) (lf 3178841) (lf 3178841))) (node (node (lf 15235113123) (lf 1080990361923141656) (lf 15235113123) (lf 15235113123)) (node (lf 16175079569) (lf 1035933479626129462) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735783) (lf 1103500669518282826) (lf 140203907735783) (lf 140203907735783)) (node (lf 10470121496) (lf 8560262136579375169606) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 4899282969) (lf 100064618414134) (lf 4899282969) (lf 4899282969)) (node (lf 1958063) (lf 136349911810134) (lf 1958063) (lf 1958063)) (node (lf 999920078253867210) (lf 1026937269984591944) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2007261) (lf 1044936278552674324) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 1144034161180262490) (lf 10134659219) (lf 10134659219)) (node (lf 1499311) (lf 981901273039798312) (lf 1499311) (lf 1499311)) (node (lf 15772442819) (lf 1026940568519524438) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 7305793443383040573466) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1026920777309929496) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123534404) (lf 136350985551944) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1117024664621465828) (lf 134702523645972) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457381) (lf 8191327237512327004198) (lf 3457381) (lf 3457381))) (node (node (lf 30239321546787) (lf 128653330300968) (lf 30239321546787) (lf 30239321546787)) (node (lf 1531272257522516036) (lf 8634031089679745056822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372022478413690945710) (lf 7305577262904345001996) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136348502523928))) (node (node (node (lf 1206973497100812292) (lf 125357211287563) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080961229026328720) (lf 1053967667600113764) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332690034775) (lf 1117012562409111624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 8560289130689348747284) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 1117019159478976523) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033746499) (lf 1144034160575987752) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8412724223781565628506) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1071957877122252832) (lf 3359031) (lf 3359031))) (node (node (lf 1826975) (lf 125351037042712) (lf 1826975) (lf 1826975)) (node (lf 15906463885) (lf 136350985551958) (lf 15906463885) (lf 15906463885)) (node (lf 131407411765419) (lf 1103473179177041956) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 8560181059691454447664) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241189) (lf 139649520730238) (lf 57727112241189) (lf 57727112241189)) (node (lf 52232775720983) (lf 8855473083357955145782) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1044936278015803404) (lf 974899) (lf 974899)) (lf 116558702215179))))) (node (node (node (node (node (lf 286725) (lf 119857237147659) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 981884784794615862) (lf 7046766629) (lf 7046766629)) (node (lf 65426780905495) (lf 9372026953419035902006) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 8191246158425383026700) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 136352327729163) (lf 95118293049477) (lf 95118293049477)) (node (lf 450611) (lf 1080992563899269226) (lf 450611) (lf 450611)) (node (lf 69825498701855) (lf 1117015860944044104) (lf 69825498701855) (lf 69825498701855)) (node (lf 3482023) (lf 828750302432985110) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747780) (lf 1144042957273284714) (lf 116558702747780) (lf 116558702747780)) (node (lf 13624729795) (lf 1053967664244621352) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 9371954915616207143002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7453376406470775062560) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884619280) (lf 139646433034264) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1941645) (lf 1080983768879988826) (lf 1941645) (lf 1941645)) (node (lf 1062978719843958954) (lf 1103490771363348516) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391859) (lf 999906881764573252) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 9328721960) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 131954281513072) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 1080980471687282772) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 7231844334202947633172) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 139647037456456) (lf 1302667) (lf 1302667)) (node (lf 16577405111) (lf 139649520484392) (lf 16577405111) (lf 16577405111)) (node (lf 193520556818520) (lf 1144050653250650184) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162383) (lf 7231871356900223533078) (lf 3162383) (lf 3162383))) (node (node (lf 5972893719) (lf 126454307012632) (lf 5972893719) (lf 5972893719)) (node (lf 14295801989) (lf 100067101556790) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 9371981940512506298464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 891813892295540772) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 1144034160575987736) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 1080992564973011050) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 134703463465030) (lf 62129856897071) (lf 62129856897071)) (node (lf 3383707) (lf 8560181070686570725444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 116559775957003) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 1026937273742819412) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905995) (lf 1117018064799334500) (lf 52232909905995) (lf 52232909905995)) (node (lf 206716307161192) (lf 8191102047635353419796) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 128651921014870) (lf 3288604689) (lf 3288604689)) (node (lf 1400987) (lf 139650862661672) (lf 1400987) (lf 1400987)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 7969876227838769135638) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 11543429144) (lf 88521223397525) (lf 88521223397525)) (node (lf 1035941177349128326) (lf 131954281644144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738601) (lf 9372063010803357253738) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 909828290939273254) (lf 3473755) (lf 3473755))) (node (node (lf 6778298373) (lf 1144050653250650136) (lf 6778298373) (lf 6778298373)) (node (lf 5704933395) (lf 100061330079798) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 1103512765488545886) (lf 140203773485287) (lf 140203773485287)) (lf 116557292929048))) (node (node (node (lf 1188989886728962064) (lf 1008906378532012043) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11216124826914795094032) (lf 1053962170041974874) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101305051) (lf 1144030862041055304) (lf 15101305051) (lf 15101305051)) (node (lf 210015244697710) (lf 8191237155624174780436) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 17114259631) (lf 1144030862041055272) (lf 17114259631) (lf 17114259631)) (node (lf 1603338648727339044) (lf 1144034160575987798) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309867) (lf 7231871362397781671968) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 12885491736) (lf 6375596059) (lf 6375596059)) (node (lf 15772278987) (lf 1026937274816561236) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 1103489670912180246) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 8560172049193664806954) (lf 3424615) (lf 3424615))) (node (node (lf 10847144907794660253730) (lf 12886311068) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 117112149942421) (lf 1026920777310191670) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723664432) (lf 8781316788803793485836) (lf 202317723664432) (lf 202317723664432)) (lf 10470121512)))) (node (node (node (node (lf 548875) (lf 128653330300939) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 1053942378832674870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348821) (lf 123158187999304) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 9060401224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1144046257217454192) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 1080989262411497544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 8191075027137100775446) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1144050653854679160) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 1053968763756265512) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 8855491117547673960538) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 8191327234213792120864) (lf 3162439) (lf 3162439))) (node (node (lf 106113677893777) (lf 1035944469373550616) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695823) (lf 1053965469650600032) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 1103478676869480486) (lf 1941739) (lf 1941739)) (node (lf 3252619) (lf 972886383511928902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 123151745089547) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 10469687368) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769417) (lf 128655746220118) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 6125057704176870785044) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 1026937269984591883) (lf 1433735) (lf 1433735)) (node (lf 12282290327) (lf 100061329932328) (lf 12282290327) (lf 12282290327)) (node (lf 193520556769312) (lf 1053958868151484500) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293455) (lf 7231916392896497319958) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 139648446742552) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1053942379906416694) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 9372026976508780085344) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 8560172045895129923620) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 1117015860944044056) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 1144046258291196016) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 1103500669115629636) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506559) (lf 8560262135479863541828) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074183301) (lf 125355869110283) (lf 11074183301) (lf 11074183301)) (node (lf 1450159) (lf 1117009266290393172) (lf 1450159) (lf 1450159)) (node (lf 1558297154224209946) (lf 1080992566315188330) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905775325369) (lf 7305703368091958116372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 1008926169741606923) (lf 11879587985) (lf 11879587985)) (node (lf 1581215) (lf 125351037042728) (lf 1581215) (lf 1581215)) (node (lf 15504023779) (lf 9150621005030519259220) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 7969885235038023893014) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682645) (lf 131952938975256) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964805) (lf 11543429192) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 1103469879031496716) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 1071957877524906022) (lf 3408225) (lf 3408225))) (node (node (lf 94569074278532) (lf 10469572648) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 1053942375476953142) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 5903624713299868942348) (lf 140203773485231) (lf 140203773485231)) (lf 123154362794008))) (node (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 1026943870812586080) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 126450683002952) (lf 15101305045) (lf 15101305045)) (node (lf 17114783983) (lf 7969885233938512265236) (lf 17114783983) (lf 17114783983))) (node (node (lf 7748434236364146507923) (lf 1053967664244621323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526433) (lf 128649974693928) (lf 12953526433) (lf 12953526433)) (node (lf 128108474179749) (lf 1117015860944044118) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 7231916398394055458848) (lf 3309873) (lf 3309873))) (node (node (lf 1319071) (lf 128655746220056) (lf 1319071) (lf 1319071)) (node (lf 129207314768067) (lf 1144030865128407124) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 1103475377529241626) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 972878686393663536) (lf 3441003) (lf 3441003))) (node (node (lf 127005875364007) (lf 119858311430234) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330671253) (lf 8412724203990356328502) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 7969669056758351577100) (lf 16175177961) (lf 16175177961)) (lf 100066027552779)))) (node (node (node (node (lf 9518817198302440800260) (lf 139648446816382) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11611234467) (lf 12886179912) (lf 11611234467) (lf 11611234467)) (node (lf 53332287348809) (lf 131954281152584) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 7231799298206673846292) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 125353386082376) (lf 647199) (lf 647199)) (node (lf 169328146415636) (lf 11543314472) (lf 169328146415636) (lf 169328146415636)) (node (lf 1144037465621479630) (lf 1080990361923141704) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965458) (lf 100066027552792) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55531042054213) (lf 1080992560946429992) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 9372026973210245202010) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7969741127546529169444) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821505680) (lf 119852807929880) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989319) (lf 1053967668673855588) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1103509463195516966) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 972888582535184458) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 131950724382760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 126454307012680) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103971162662587912732344344) (lf 1080983770222166106) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986667575) (lf 7969732111551181389844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1053958868151468043) (lf 1695919) (lf 1695919)) (node (lf 12886417590) (lf 1144014369366392872) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179297) (lf 8634058127770183745620) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 882806692101259286) (lf 3162391) (lf 3162391))) (node (node (lf 10671595675) (lf 116553870016536) (lf 10671595675) (lf 10671595675)) (node (lf 56630687899719) (lf 12886310984) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 8855491123045232099428) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424599) (lf 8781695104366632828964) (lf 3424599) (lf 3424599))) (node (node (lf 12013854883) (lf 1117018059967332376) (lf 12013854883) (lf 12013854883)) (node (lf 1974497) (lf 105565330784310) (lf 1974497) (lf 1974497)) (node (lf 140203907735787) (lf 1103503967784779846) (lf 140203907735787) (lf 140203907735787)) (node (lf 126452897726475) (lf 7969903275824812474438) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1368199) (lf 136350985551883) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 125354795368534) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 1144050657679884408) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521802424) (lf 891813891221798932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 1053962166686400523) (lf 1543675923) (lf 1543675923)) (node (lf 17114341559) (lf 136347495497768) (lf 17114341559) (lf 17114341559)) (node (lf 15772475619) (lf 9150666041026793046100) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 8560262110191096102934) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 100060390408216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286981) (lf 126455380754504) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 1103500665357533196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375461) (lf 8560172046994641551398) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 123155772080168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 954863182332723254) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 6493920523659648335884) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 126450682494987))) (node (node (node (lf 1400971) (lf 12885606411) (lf 1400971) (lf 1400971)) (node (lf 132504104607889) (lf 1117015863360159840) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803997) (lf 139646433149000) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 8191264177221939052564) (lf 3162371) (lf 3162371))) (node (node (lf 5704425477) (lf 1053968763756265483) (lf 5704425477) (lf 5704425477)) (node (lf 1597507) (lf 1053962166686400552) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 1144040757645852758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 972878685319921696) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 5771952152) (lf 14966579355) (lf 14966579355)) (node (lf 1941707) (lf 126455380754518) (lf 1941707) (lf 1941707)) (node (lf 131407546245323) (lf 134702523744288) (lf 131407546245323) (lf 131407546245323)) (node (lf 3285391) (lf 8191237171017337569328) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652230) (lf 128654404452458) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9003002017000365523092) (lf 8634103147273783115830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587504) (lf 7305658327697637818380) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 10470088776)))) (node (node (node (node (lf 1335429) (lf 100059182333963) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 123158188490848) (lf 15772016811) (lf 15772016811)) (node (lf 48934106505241) (lf 981901279884951636) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007269) (lf 8559964871516177481748) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 131950455947336) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 123156845821992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621381278) (lf 1117021358502264904) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244301) (lf 8191093041535610290198) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 10469687320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14295802051) (lf 1144050653250650152) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 9150612004428334268512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 7305703376888051138596) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453062800) (lf 139646433148952) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1695943) (lf 1053968768185483366) (lf 1695943) (lf 1695943)) (node (lf 1957999) (lf 1103490772168654896) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 1071975470918910040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 565253) (lf 12886311047) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 139648446742600) (lf 3288719403) (lf 3288719403)) (node (lf 16644776148) (lf 1117015865776078944) (lf 16644776148) (lf 16644776148)) (node (lf 17114783975) (lf 828753600833699860) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 123151745466379) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 123158187999272) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304993) (lf 8412724220483030745172) (lf 15101304993) (lf 15101304993)) (node (lf 3293463) (lf 1044936278686892054) (lf 3293463) (lf 3293463))) (node (node (lf 14698127515) (lf 100067101294616) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504451858498) (lf 123158188621920) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66528037642341) (lf 9150666050922397696102) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277145) (lf 7969786164642314584102) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 1144040757645852696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131956429406352) (lf 1053947878135644214) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192058063) (lf 1103509465611436106) (lf 132507192058063) (lf 132507192058063)) (node (lf 9060024344) (lf 8781695123058330501190) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1188972293469110276) (lf 954863185621057590) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1450033) (lf 139648446742614) (lf 1450033) (lf 1450033)) (node (lf 999920078253867162) (lf 1035944469373550664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1941725) (lf 1071957876316946452) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 10403094675) (lf 10403094675)) (node (lf 1499295) (lf 1008922871206674472) (lf 1499295) (lf 1499295)) (node (lf 15772442787) (lf 1035947767908483158) (lf 15772442787) (lf 15772442787)) (node (lf 3326247) (lf 7305649331493499338784) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1035927976698888216) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 139649520484424) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 1103489670777962516) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506533) (lf 8560262118987189125158) (lf 3506533) (lf 3506533))) (node (node (lf 30239724216359) (lf 131951865233448) (lf 30239724216359) (lf 30239724216359)) (node (lf 1531272257522515988) (lf 8855392018564662329398) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385)) (lf 136347495104523))) (node (node (node (lf 1206973497100812292) (lf 126456722931723) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8855301943827497320592) (lf 1080989265364385892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034767) (lf 1144034160575987784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3252619) (lf 7231817313704694988822) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 1117019160754192486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277955) (lf 1026943867054456872) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 8486511200076538052698) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 7305793446681575456800) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 126450682888216) (lf 1318945) (lf 1318945)) (node (lf 1810629) (lf 139649520484438) (lf 1810629) (lf 1810629)) (node (lf 129207851638955) (lf 1103475378200330276) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408241) (lf 8191327243009885143088) (lf 3408241) (lf 3408241))) (node (node (lf 3288670247) (lf 105565331357750) (lf 3288670247) (lf 3288670247)) (node (lf 48934106488855) (lf 9150620988537844842550) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091)) (lf 116558702665812))))) (node (node (node (node (node (lf 548869) (lf 119857237549146) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 1008906382558887990) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151174) (lf 116561118134344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 8560181039900245147660) (lf 2007267) (lf 2007267))) (node (node (lf 10537246853) (lf 136352327884920) (lf 10537246853) (lf 10537246853)) (node (lf 1499315) (lf 1117021360918298730) (lf 1499315) (lf 1499315)) (node (lf 69825364451415) (lf 1144037459110920264) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 7231844335302459260950) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1144042956669141003) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1080989262411497512) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9371972930014716657754) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7969885240535582031904) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884619280) (lf 116554004594712) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14832672909) (lf 1117012565899018330) (lf 14832672909) (lf 14832672909)) (node (lf 1071985919098699946) (lf 1103492970386636836) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424627) (lf 1044942878038360132) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 116557292929064) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 136352328024184) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426865737) (lf 1117009268706312276) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 7305631310497920057364) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 139646433034251) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 105565330522152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457315872) (lf 981901273039814740) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 2214797333) (lf 128653330300952) (lf 2214797333) (lf 2214797333)) (node (lf 15369543813) (lf 981884785868357686) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 9150639026026098540640) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 972878685588357156) (lf 3391829) (lf 3391829))) (node (node (lf 3422871587) (lf 1026943867054456856) (lf 3422871587) (lf 3422871587)) (node (lf 16040714443) (lf 1117021361992040554) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 134704671424600) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408255) (lf 7969903274725300846660) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 11543863382) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1035944472997576788) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1144039662563606628) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161176) (lf 8560036929110215540756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 131948912230411) (lf 10805715085) (lf 10805715085)) (node (lf 11946770586) (lf 116553870278696) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 9371954912317672259668) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 8191237156723686408214) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 123156845821976) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457193447558) (lf 136352328155256) (lf 126457193447558) (lf 126457193447558)) (node (lf 57731139051561) (lf 9372063014101892137072) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 972878685722574886) (lf 3490139) (lf 3490139))) (node (node (lf 10773348921001831055364) (lf 11544002600) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107619411) (lf 1008906378532159542) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994831) (lf 1103512766159634536) (lf 131407411994831) (lf 131407411994831)) (lf 116553869885451))) (node (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 1369155862660448272) (lf 1080983767806247002) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832853205) (lf 119852807929928) (lf 14832853205) (lf 14832853205)) (node (lf 210015244697694) (lf 8560172037099036901396) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14161207443) (lf 1144037459715145824) (lf 14161207443) (lf 14161207443)) (node (lf 17114259615) (lf 119852807929896) (lf 17114259615) (lf 17114259615)) (node (lf 13134550210374361710628) (lf 1026943867054456918) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178801) (lf 7305658338692754096160) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 116561118134296) (lf 6375596055) (lf 6375596055)) (node (lf 14698504387) (lf 1053958872580833364) (lf 14698504387) (lf 14698504387)) (node (lf 61030076801099) (lf 1103490770423824406) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457383) (lf 8560181056392919564330) (lf 3457383) (lf 3457383))) (node (node (lf 10847144912193109426215) (lf 11544002632) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 121510599237829) (lf 1080963973643943990) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194345) (lf 828744804203675660) (lf 16175194345) (lf 16175194345)) (lf 11544002695)))) (node (node (node (node (lf 286739) (lf 131951865233419) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 1080963976596946998) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106603593) (lf 125357211287624) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 6051207677487115059220) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 9328836680) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 1144050655263965304) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 1117018059967332424) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211529) (lf 8560009908611962896406) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923090) (lf 1144050653250650123) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1613893) (lf 1080990361923141672) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 9150639022727563657306) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 6494001601647080685604) (lf 3211591) (lf 3211591))) (node (node (lf 123705863938193) (lf 1053958868151468056) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 1080987067414872160) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 134702523793446) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 999907981276201030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 125351036780555) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 119857237147720) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287234073) (lf 1008926176184107098) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523800631) (lf 6493992585651732906004) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 1035944471588290644) (lf 1695879) (lf 1695879)) (node (lf 16577388695) (lf 1008906378532012072) (lf 16577388695) (lf 16577388695)) (node (lf 123710025212121) (lf 1080980466318360660) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223))) (node (node (lf 1270031589404983306) (lf 11543052312) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 47833655337027) (lf 1080963977670688822) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498665) (lf 9372063005305799114848) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539285) (lf 7969885242734605287460) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 1144037459110920216) (lf 12013838499) (lf 12013838499)) (node (lf 1843407) (lf 1144050656337707128) (lf 1843407) (lf 1843407)) (node (lf 110620845065368920025317422) (lf 1103503967650562116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 9059893259) (lf 8781623064364780814404) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 13221666949) (lf 126455380754443) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1144030864054665300) (lf 16040468655) (lf 16040468655)) (node (lf 1558295504352788506) (lf 1117021363334217834) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136904835801273) (lf 7969786154746709934100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319057) (lf 1026940568519524363) (lf 1319057) (lf 1319057)) (node (lf 2089153) (lf 126450682888232) (lf 2089153) (lf 2089153)) (node (lf 15772459235) (lf 8855491114249139077204) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 136350985551896) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528773) (lf 119858310889544) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 1103472078054785036) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 7305793449980110340134) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642914) (lf 116558702215208) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 1080963973643829302) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 6051198665889813790732) (lf 140203773452463) (lf 140203773452463)) (lf 123151744958475))) (node (node (node (lf 614411) (lf 12886007880) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 1035951070067343456) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843421) (lf 128649974693960) (lf 1843421) (lf 1843421)) (node (lf 17114783967) (lf 8191246162823429537812) (lf 17114783967) (lf 17114783967))) (node (node (lf 1220629) (lf 1080989262411497483) (lf 1220629) (lf 1220629)) (node (lf 12953460897) (lf 131948912230440) (lf 12953460897) (lf 12953460897)) (node (lf 130307497435301) (lf 1144037459110920278) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 7305703374689027883040) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 131954281152536) (lf 14966595743) (lf 14966595743)) (node (lf 8634058124478159274122) (lf 119858310889558) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098538) (lf 1103489671180615706) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 1044936280431722544) (lf 3457387) (lf 3457387))) (node (node (lf 819750800901554310) (lf 123156846313568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834406084) (lf 8634085132875273601078) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856689) (lf 6272586616372495335436) (lf 132507057856689) (lf 132507057856689)) (lf 12886179975)))) (node (node (node (node (lf 1106053) (lf 139648446742539) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 116561118724180) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526963769431) (lf 136352327729224) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 7305586274501646270484) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 125353654517832) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 116559775957032) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 1117019159478976584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326217) (lf 7231862349700968775702) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 12886179864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734143692805) (lf 1144042956669141032) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726941383) (lf 9372063002007264231514) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 8560036937906308562980) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079196) (lf 123151745466392) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 1080989266438127716) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 1103512761730449446) (lf 1941733) (lf 1941733)) (node (lf 3473785) (lf 1044946176573243466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106501) (lf 136348502523944) (lf 106501) (lf 106501)) (node (lf 1062944631225090188) (lf 128653330301000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930389) (lf 1117012567241195610) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114800375) (lf 8191093040436098662420) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 1117009263874179083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 12885491752) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321377) (lf 8855419056655101018196) (lf 15101321377) (lf 15101321377)) (node (lf 3211543) (lf 891813891356016662) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 125351036780568) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687883331) (lf 116561118855252) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 9371999957110039068772) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 828755801064947750) (lf 3490135) (lf 3490135))) (node (node (lf 15235080355) (lf 1144039658134208536) (lf 15235080355) (lf 15235080355)) (node (lf 1843345) (lf 981890284097585206) (lf 1843345) (lf 1843345)) (node (lf 132507192090831) (lf 1103509465343000646) (lf 132507192090831) (lf 132507192090831)) (node (lf 10470088728) (lf 8560199086184591867974) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 1630343) (lf 105565331185718) (lf 1630343) (lf 1630343)) (node (lf 1433767) (lf 128653330301014) (lf 1433767) (lf 1433767)) (node (lf 122610245066907) (lf 116554004594760) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121530463204868280) (lf 972878684514615316) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812111379) (lf 1117012563415990362) (lf 1812111379) (lf 1812111379)) (node (lf 17114341551) (lf 139646433034280) (lf 17114341551) (lf 17114341551)) (node (lf 15504007363) (lf 9372026969911710318676) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 8560289131788860375062) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 100061329932312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028805) (lf 128654404042824) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 1103503963892465676) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391845) (lf 7969885243834116915238) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642884) (lf 125354795368488) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734814781461) (lf 8412670160794827784246) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762365821102) (lf 828743704692031500) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 131950455947288))) (node (node (node (lf 1663115) (lf 119859653066763) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 1144037461124431968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810589) (lf 1008926169741606984) (lf 1810589) (lf 1810589)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 1080990361923141643) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4765294659) (lf 1080983764853276712) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1144046255204073558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 999900283084193824) (lf 3506485) (lf 3506485))) (node (node (lf 1302679) (lf 119852807815192) (lf 1302679) (lf 1302679)) (node (lf 1663117) (lf 128654404042838) (lf 1663117) (lf 1663117)) (node (lf 131407411962059) (lf 1103490771094913056) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 8560172052492199690288) (lf 3309935) (lf 3309935))) (node (node (lf 8486322024707295297670) (lf 131952939335792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834291348) (lf 8855464076158700388406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974947) (lf 7305703363693911605260) (lf 974947) (lf 974947)) (lf 10470121544)))) (node (node (node (node (lf 1597573) (lf 12886007848) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 125357211746404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882073) (lf 1008922877649223764) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007253) (lf 7231817312605183361044) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 131950724382792) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 125355869110312) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144036915530023070) (lf 1144042956669141064) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260685) (lf 8560027923010472411158) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768341) (lf 119857237147672) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543875) (lf 105565331488822) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 9371972933313251541088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 7969786163542802956324) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 1008926169741606936) (lf 1335331) (lf 1335331)) (node (lf 1827023) (lf 1080990365949755494) (lf 1827023) (lf 1827023)) (node (lf 62129856929895) (lf 1103500667773452336) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 1071984267011932264) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 12886310923) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 116558702231636) (lf 3288719399) (lf 3288719399)) (node (lf 16644833497) (lf 1144037463540351072) (lf 16644833497) (lf 16644833497)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 125351037157387) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 125357211287592) (lf 16644571321) (lf 16644571321)) (node (lf 15101272225) (lf 8486511196778003169364) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 1071957876451164182) (lf 3326231) (lf 3326231))) (node (node (lf 14698143899) (lf 12886310936) (lf 14698143899) (lf 14698143899)) (node (lf 12027736550504854519879) (lf 125357211877476) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454227529) (lf 9372063008604333998182) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359067) (lf 8560081975002093977638) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 1117021358502264856) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1080969475899916342) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 1103503968992739416) (lf 132507192058031) (lf 132507192058031)) (node (lf 100064618266648) (lf 8560262138778398425162) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1188989885655154692) (lf 100064618528822) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1369121227842846736) (lf 1008926173768187994) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 999920078253801626) (lf 1053958868151468104) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16376496348) (lf 7305793440084505690132) (lf 16376496348) (lf 16376496348))) (node (node (lf 12013707411) (lf 1035951068658057312) (lf 12013707411) (lf 12013707411)) (node (lf 2089143) (lf 1026937269984591912) (lf 2089143) (lf 2089143)) (node (lf 1876069) (lf 1053962166686400598) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 7969732118148251156512) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 1080963973643681816) (lf 2214846487) (lf 2214846487)) (node (lf 12175256455500754599946) (lf 116559775973460) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080093924) (lf 1103490770289606676) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 8781695105466144456742) (lf 3539301) (lf 3539301))) (node (node (lf 56628540153895) (lf 136349911810088) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531272257522401300) (lf 9371900852629469298742) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856913457) (lf 7969660049559096819724) (lf 62129856913457) (lf 62129856913457)) (lf 136348770959384))) (node (node (node (lf 95118293082253) (lf 128655746220043) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 1117018062383415396) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 69825498701915) (lf 1026943867054456904) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 7305604289999667413014) (lf 3260675) (lf 3260675))) (node (node (lf 116558702747794) (lf 1144040757645852683) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624713411) (lf 1035951066443415592) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8634085152666482901082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 7969876233336327274528) (lf 3424567) (lf 3424567))) (node (node (lf 53328528793625) (lf 128649974579224) (lf 53328528793625) (lf 53328528793625)) (node (lf 1941701) (lf 1008926174841929818) (lf 1941701) (lf 1941701)) (node (lf 1071986469458690250) (lf 1103478676735262756) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457393) (lf 8560262124484747264048) (lf 3457393) (lf 3457393))) (node (node (lf 57727649128487) (lf 100066027700278) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232641470487) (lf 9371981917422762115126) (lf 52232641470487) (lf 52232641470487)) (node (lf 811059) (lf 7969876222341210996748) (lf 811059) (lf 811059)) (lf 10470088790))))))
set_option maxRecDepth 524288 in
private def p29072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x402a7e2c0551f89449e12d90bca24b04ac0c2508382d6014c841512389b600d2858c0c3216144861c28ff0a23f165c32f5001896e400288ec4bf0779446e0b784b503290d2e02b834aa233163c11a472389022dba360c7030e4501e63ce86c0808301a405f804100f1445e06a811f021d4456039817521e1444e0e18fe4822f01540b582a7022d44460b580b6a21f09542ed46ab8752149204cc6ab01314436068839d016d43c606886b9873e02da354c0990d521e3435c90f1021d442e386868c8e1f1b0c387510980aa144c1a451078f0a1d8a867d0cf030d425684a8098a0e7090c839510581a24402881c70f0e3b1e7c38e510180ea092405b509780b62692388c273016d1a9604c90970221001e04c86a50d521e743c6868d0e22017c003833886df01dc1b74b15961e2c542d58b1aa1ff015412580b6a1fb028c13f407d806e01f2877c0c3071e43ba87dc0c3072a140487750f7a1ee026287cc3b9016d43de354869100c11abe3578098a1eb0fac22050f382460442878c29703dd43be10383530cf943b63528098a1d7075c0f247a18c9e0ae23c2c7a10f0a180a874c5f304fd427e0fc803b00b9420634886ea8db7048c06081fd047e003a35ec03d06ae017a007c6bd0e921b6c0f1800f000a420235ec6950d7a427a84ad09503cd439e2f9827a8d8b426436246e58e921b92872c05302f20462384c78d0e11438e0d68234a0eb036c83a47178e061c5a80bc14b202d4386024822521bf06b40e646a78d4e0262845c1ab211542ee02690baa1bb190415d50db80a605dc08b50d9817601e402f90d78d221a7286ac3c708f6112a869c47b1a3d419e02a9066a1a30f0c1ed420b80da082a867d0990d994336064822904ed42b603880c9045242b2493c92701e62922865c24b03dd43261e1842b20c11a1e343872ca0cf092c83350c78c461912862c7a70e831e843a047938f2a1e4a356c6ad0131430e39b87530f591c9e3d08726a18318b42408666a17f14ac7f2506b818e41aa3d1c7a50f46416a85ec3a1016d42ee0d581cca0eb014c0bb90748dbf1e7436f50b9834a140c0f446d78f1a1b5a85bc6cd0d231e3434850b183fa42c285ac099212e0452859c0cf097e066a858c03900b91a6e3cf869aa0df41bc13050af9fa61d5283dc60320f61d52856c0490119083603681a52146083436a86e18f3e1b8284ad0950dad42ae0c882f2a1230574369c09900f61a943ce86988d0316845cf46778da61b6c33b86810d1a1c5484850a98d52026233ec0990d4a1aa433b867d0d1a1c44848d09100c1429e3c68710a14b1b6c3a48714a14706940f250a185f6100c1a0509f80ba000c087509d80ee426e1cd80b6a127424c04c50998f1a1ae284bc6b9212b1e3435450938d56142c08746ed8d021bb2848c007067541ae038814b20d51ad63ce86b4a11f00ec0608123211b0174836c09920da1a32845c25700aa0a840f746c78eea1b1a83ed07d0da542260b1810ea10f1e7436946c38f3e1b0a386c79d0e1942163648184a107036c08b46bb8d761dd436c5081821e017483fc6b520fb1e7434646b18f3e1ac283dc7a50f0541e634086daa0ef1e9c3b5c7a10ed541d6151811683af1b6c04c86810d59073e0e7801d03ad41ce0d281e2a0e3097c837c0990dce41b63ce86a4a0d7011c046506980aa095c833c1ab03dd41961f581008eff1eac2f186858d0a1dfa831c6230cca3f567ea8642a05b007c01981cc9fb30ea424f47018c463f62344c42d0a9240b20dbc6890e0106d60da81b70c3140ee23b903aa0c30f7482fc72d0c8e1a1e34387988d171a2c3d1505d8c4a14dc321505b8c46199a82cc7910de31e84378468b8d161e3c32350578c76186c1598654a07f186c81f50558c46191a829d00d0069414639483dca09f18bc33346fb8f4a1bea826c4a50e4e1e843a6504b87860f72824c4690cbd411e086829aa08b0a140ef82988f0f1e1c30147298f2a1ca2821c7250e7f1e9439f50418e7e1e943c7503f8aaa1942341c6830dfe0a6a398c7250de71e9439842758f2a1bca136c27504da02da81ec4770102063c0aa503b831a02040aa50398c6a106481bc10d081140d63038fe6a067094410f50318cc61784817c7a30f4a1dea816c643205712943c987950e9d40a62a58a94a04f103c812c3c107b5408e0d781ad058d40861638075035a094c10f501d88da407280fc46f203b05b40ca501b81be03ea80cc07707460c141b7501781b603ea80ac0fb005e074a809c0a3016606521a1c05706854046389850b8eea1aea1a2c3450a16144430c500f815202bc01a500d835e06c430c500b80ae0e8c1a150098c6e1252803c64f088140161d680b6a00703841e95001873e12a27ffce771c360ff473744a982de125a0cec47f0951065e0ce809f032d3ff62cd865e8caf186c32b4ffb8c3618dc32a4ff9896e3fde1cf83bc9feb158c2ae86390ca93fce06682f104fd3fc625e865e9fdf12c432f4fed873a126602b82fd0689125624c80b309293fae1ce83429fd318247f3c4770cbd3f9632284e51fc71e443abc7a10ead3f863048fdf8b363f76237865e9fb714647e24fd98c8a3f5e3328fd58f1e3f4e3d287a29fa3189c20f86469f9f03ac0a14fcd882233aa7e5c54f085a19227e4c6290c8d3f1e1e583cd00693f160d9825103ed3f0e23d83c70891) (ReplayFast.packedGroup 6 0x470c22688d108ce0c8c1fa5203885a191a6a5d1cb11fe188c44d86470836230a43ec32309ed1d3e4058d4b10fa23443a788e101de11c432f861f11624144213889aa3b316842b8853d23ab1dac830c77d0bc121f643e8d4ba3aa476243ed0610e9e2384232865f0f6b11943da806700d601a443e880b109e04f422e8d4b059a0b2c245807f016d480610c82c6a3ab472c47f806f00da475447a85a10ae21dac3be85e10a7a23ac2cc884ea0c303bc8e588ff0c460efc1e488b11186104483051fd91ea15c62d08570a3f7133c2bf47d58c16197a3a7c7d51162108c077874f01de1f54458842323f64144468806f00da129423c91fd0f221c9c3b583dd0bfa15cc47a91ff88d20dac22d51fda39623fc3ea88b1084641528fdd1cb11fe0efc1ee88c30e4e12048f847d5a39623fc3ea83c923862344461874108fe105c8f8c74d09491f5640591cb11fe188c23a87d50862191c3cc8751094a11e423f91f111a147e6468844d88fe11328e1c06b00de0efc1e491c2a3ef1e64323505180d601bc8de83c320a21d0a8fac7910c8d447e234861d223d47ce23591f1827a11723a7c74d0e9e1c9c3c983dd0bf2191a8f7c0f907e947b621183dd01de47ae0ac817d095947a6470847110151c461358710a3cf181432f51c3889e23422e0c5c30b82470a8f2c45b23c70dd432f45758baa15d432f51e180d601bc232846d23bf23448de88b0a3bb08642c051db916211d440551d991ee165442751d78b1a165c47a91d311d547562c7884ea3a701bc03691bea3a3166c42751cf8c8647363c9876ca3970b3c43e51c98e86471e3c98646a38b0e7c8e1c3bb016d4706037806d0b22162447588f5237f131c2b951bd8786113a8ddc715214e41e48dcd0a9001607928dbc06f07261d4a8dac071018e02da8d9c01b039946c62348460a35f0bf41a15107a20e141a8d6c04d03a546ae17d835323530cec8858060a34f05bc06786b8a34b100c3ca90110229468e30e81d2a34300f4061820706ae01828c7c4d50afd02fe05f918ea33f02fc02186d2a33b11c40ac519b807a0d3c19d9199a216017a7b8cf731ef20d547b84f73869e0d447b95197849a0bac8745195849e17ac1d085d4a327166c1c551918146028489f84d50bad452e17e914aa31f010c03d51518b164542891c4b90cbd145e26e91228a2b145428b8618a0d741ac0a58047045a04148c6c4732317187c32f518988ea197a184c309060e186283ec5c10ce5078e0d0909f20fa078a874c0d121d1461e17e8feaa30b014c0bb80b6a30712dc0cd5181a1ae01ea8bfc58d0b0945f626784f0a2f716248bcc5b50b0545de12785e904f544460299110a2eb17c432f51738b26197a8b8c4bf200d45be174916d850e0b1a8b5c6c30d96060a8b4c2cd016d459e126817b21e145962c98fe6a00b05ec80251638bb2175c8b0c4d50b09457e17b83388b6f16dc05b512782ee014c893515d80620d0a8adc18522b301ec34d86caa2930eb48a45157852e079a8aac2af055618622efc23f09fe177c2d7500584b640128a9c3a90691454626785848d671acc34e514f8b1216128a6d0b70309452e1d48342a29319c489f50fb8d221acc84c90fb00bd451e23983f0802b04442858014a03f4514063901ea28b17b432f51438712197a8a0c61b0cbd42163a99084a27f096c2ec513d834a1b7c107513b845e197a89cc4730cbd44de1d58498a26b0bb415a513384b644c61d580b6a25f163432f512d8ce2096c174512b89da0caa894c3830cbd448635a9088a22f03640ae869900f204ba886c2fd065543ee07b840f022143ce0678194a1df053c32f50ed88de0662181c3030602186286cc05d20fe4222850c75109494246080847502a9423e3278560a03f44841de501da14a0cea354c0550d511b4e03486d2a02b02f4848434580ae0d123d2c06f21dd1e7e11f90fa8f3b057c8474795872242823c6c06921b11e2e23b901e8f1311d480e4787809a40523c0c15f222d1de602b910c8eef057c87946db82be1b6a03ec06900f90836121820c8eeb01340e6412f80d604ba098c06b02610d86037836086bf01bc1af407b80d201ea107c06d041d1dce3ca87868ecb1e543b247358f2a1cd237fc7950dfd1d663ca87588cf71e3433d46b38f1a1aca3a9c79d21d919d63ce86748e371e743b947058f3a1c6a37cc7050df11d463a987508e8f1d4c3a347378ea61cda396c7530e591dbe3c0876e8ecf1e043b347198f021c623adc7810eb519fe3d2867e8ed31e943b447618f4a1d82381c7030ef11d2e381874a8e171c0c38547498e921dda39ec7750e791b3e3ba86ce8cf31e7c33c47078f3e1c1a368c79f0da1180e3c586028f071e24301467f8f06180a00ac67f002919ee33d80148cf319e400a46758cea0052844c0d9211144261ce9108a1970154865503380ea40ca7f5c0571fd53fe60678ff889e718742794fdb80aa3f6a0f7c05503dd07de02a81f683e701540f941f180aa07c20fac05503e9087e03a821e8ca3186c32843f18c3e0fc208dc05302350476029811c811b01c4046411980a60462278c61d09e113e630e84f889eb187427a44f78c3a13da1fbc61f07ed0fce30f83f287df187c1f743f58c3e0fd2329c61b0ca5195630d86549f9f01cc7e7414380e6050a1a3c057068d0d2602b8348a07f18e481f500b860a)) (q (ReplayFast.packedGroup 6 0x1aee71181211d0904560f486bb02294c16011801702014c0e97c9048a6034be432f52ffa5f24bf61f4865ea5f710ec30d913925f302bc04e859307791e2e04e80af077a1e2c8a252f78242048c71552f59d76048472c52f38cce428685087aca5e3005c01285970b360752977c05700aa16ec29152dda5ba0caa976c47703294bae0ef87d290df0df432f481f90de207a974d2dd0fa121be437805b0f814ac695887b6a5cf11ac32f4e519ca2080471d52e580ae014c75b81231de54b8e3e987c3066a1f22970c0af013a0ef240dc7bd1052043440d4f1b83fa07e478d52df9046216c0ef8898a5bb015c02a92db899a148296cc05703fa3daa96bc78523e14b5600b92d3804a074a93fc0af013a49fa968c59b20914b3e07991c2a59b08fc87546778cee0792965c17102314b2617b834d06714b1e12381e4a58b11d41f7500fa01e0d2a961c3ab06954b062e384d50a354afe05180a10ce2176a364c6c903054af60da81ee8b5f0d842d787490e414aee7f3808ca573111c09852b7861a186295ac24303d14ace49180f314894ac607987f8a55f01540f8802b016d4ab62dd92ab8c7a19ca954c6250c854a9e31d855d0ca14a9618a83df0e561cbc3ad86f909d24a8e2ff8294a5430c5482cc4c709c517ee29e85fb0eb613942fb85ff0c8a416414a45fb8dea1e5c14a85fb0c891d1623f87450bfa17e42b690770cc51d1623f874525294a7e0e182950dea1bdc3ad872d09ca17f41ee529d8c46190a94dc4210a7e4a6618a88c287af17f41eb84e8a52f0dac1c5529588fe11223b4c4c70eaa1da42b652938b3e13242b652918b36022c11a516180ee01d48b0528f84ba178a7c4cf89069e3e4a946c59f0992441a945cf41069e3d0a944cf371e8a15a47a6528791fa14d441c52858de20a52941c6390ca54a060868ebaa4ff179c1de527d805607ba93dcfd30cc949ce03b807522a201c401680190b1a49ca8bcc58922f149e639683daa4ef04040ab45878b0a161c2c485d8a4eb1674332526988ca49a2939c32b071549c6038801900ea00ac0e98236a4df15147f2526d80e201d411a82310b32494a92ac07100ea09c492a526580e201cc932526b898e1392934c07700e6123422f52678a961912932c47103220552931c54109c94976212904a8ffb01dc039846724b91eee3dd80f30ff9498631a9046a4bf0f0420983dca12301c4014801900e642440a8525d8792118292dc65d02a9496601b805ca4af468c11b52558b2a08d28d5c38f2355494e00c802b03a545e603b807522f11e6e314879a8d071a0c3d45251845609ea3cdc29b0c8e06dc3cd524f88fe112a841c07100e619740aa908302ad49363b987a8a49709440d981f0a493092c92241b9837206ec30c52478c3206ec1635245835607c2921c4b5093949060d08674a47f0e4c17d8503068148f606c86a4a47701bc1c88752a473081c7a552378c56199291ac0cd246705b405b52318be60bc413c522f82de02da916c3ab069148ae2a1853d19291e8e3d1878ea45314f427592279fc61912912c4c709d1488e90780b700e60b1a910c6850f2d46668cc8338a43f377c0928dc8a43b4314225521b824204a47585219856a195290bc3ab0ce54856223835ea4270134080412f82c603640975211817601f2907c07504a602da906c3711bb947f612b81eea3f3035406c8dca8d8b058c09786c5022147ae028803489af135c31f8618a3d309bc2cd80830469478611e81a3041d477e1cb84fd0675476e0b880e302391ed61d187b48e8b1d1c3d687450ede16842b682818bee198a13cc281014209e28ebc477011605628e8d16705e5472e26284e4a3870f0420683dc8ec3141c3b0875491ff0f0447f51c1881a12048608d6d894e352e3a887ac91ff103486083dd0e521ea2082c46d07dd03fe082801b01fd23ee2d0866491ef184c27848f584a60ba2475c3c907dd238621b874e9137162432f47b5860a0d2a228c89b08a21ed48ed48d18b32197a458c61b1ff9213e3ac876c9017163c32f445188a223ec30d91d10cbd1ed68f4806b00de1ed48de880a8f6b1ed4405c46911a11ed63a0874d0842472c47f847f09491d3e23383c907e1114622887911a9511468fe88eb0ed611448e988f488a31dac22891c10e8201ac037874f11c2478432f86090c3e1ed48ef474f8ed611448e0874f0e82472c47f806b00de1134468884f0cbe01ac036880b043204f46b6474f8e82472c47f806b00de1d3a228c741239623fc035806f08a24784470874f88d247e2228d1fd11d623dc29e876b0e821d5c3a791cb11fe188c22888e123d622c48e183f507e20c3c20584e30c86130c3cb91d70d0a17842ce83710afd47ae8fe88eb0a7a1d3c8e588ff0c46108c3218799109e1d448f548c38e4e1d5c27185fd07b511468fe88eb11ee14f43b587410eae1d3c8e588ff00d601bc8eb920d1162470c1fa830f09c6230c26185fd08a223441b585850afe116c12a848b0bb111462438450a41b47f4475920d062a226a906c8c30822482e1e0872707b548161e483f4a3fb352c3c8876b240a472c47f806f00da16442c591fd11ed48166a587910e82481447091e12413187432f520580de352c3c8874100d61d3c90288b1237a234421187990ea211a442791eb9016022c8f5520788d2022c09e8156a40b472c47f806b00de) (ReplayFast.packedGroup 6 0x36ac82e8f7120cb3ff413d505d80ae014c760815f024603046d580551e9e07f40c3865f0d9a0e1434892591bf93ee601b86d29cdf0f840d38e6f1ee93c4e7c280c300ae01547898df500763e8e03e90d700b93e1612e81fd26113dd602b8fb91b6a0d547d18e7b86fa391273cc7a3218d39d62ca865e866708fc0d086d300f60ccc34e86d703c939be1bf8e651fdd39a631b86509ccb009c00b861f0c3a0caa722c37f0cbd38ae056809d04fd1f2e01180170f95238e0118017231604023e5c61f0201100632781a98b2e164c2b141a787c207740d38357069e4c1430f843708da0f8c205805700a612cc25f8ecf1e12048c3ed87c90c4e190c3c786f3080e0f1c8f287ca834f07741f085230966069c0d484bf1e0106a61f59304834f015c0118017034e41947d141a78182238c205805500a60d4c982843707d61f243d787db1f623b1c7c28f53066a0cc431384010c861e3c0d381a9047e38868cb8f749c37165c2b148e38046005c8328053096612fc76381231e0123862598f8490570cd445d47c586a60d3c057809d00aa3eb47a883bd0be620ac7b943e18a460f820eec05703ba39bc0298e1711c612cc25b8e6d024a0d5472f87c90836103c3ed87c511c2386c1c081510f6d238e29181dd11c6015c02a8e41015e02741de85f310563932471c0571cde02bc055809d1ce20d6473684b30f7e238c1de8537268e237a0eec34f06a60d446ae81dd1cf2399c73d84b3268107761a781dd1cd120ae0fe882a87c31f3402d882a83bb0d3c1a881dd015e02ac02b805500a612c425984b71cc63864714812325c60f843a783f1093e183c30986710a49386e055802302860e048ce43e180aa44ac98587bc83bb357402a80531cee391470d8e65097e12e471592f701820dfc1b881dd1cea38841c782fb2632110c22d835f07c21c7c8958691213e38da0eec0d902be03041b883811cea37841c781dc8353057c04c86ad0d9e41e40af81e9021a061a0d3c1a9034e19fa291c4a10a451f4e3ed864720ba192431087d30a4e150c97452ff899a13ca87ac023002e11cc23b8102a0df0fa48a24e618ac6158426684f69c7f02b404e85ef0ac6166413d48f9815e027499c4523a63e41bc2938e6106a238fc057809d077a39841a8834f20de148c3df8055004a4c8447c90f51f5e4bfc9a5c4ed23593ebe93f8faea64301540128551235a4bfe41b9139a27207e410185f31e7944e678a81fd0be63c7a87ac351069e01542818d9326823d42730c7bf264241bc3df80af013a015c02a8f57077a17cc7308f789f8302bc04e83511f824d2c1de506f8a46015c837913906b20d5c87a8db326823e8287ac7bf00ae43d46d592ff088144e63df932100ae4be46db87bf1f764bf4220506f8f7e0d3c1a9835120de3eb46d892f922721102837c3510f7e148c87a835306fa4be46e0865e8a4741bc291834f06a635749a08e66a69702bc0559347a5de1272291d06f00ae357c73892f906ae21bc72f451f8a46183428f506f8f7e02bc04e906f077a4c849a3534986ee376a9a3c05500ae39042f98e4d1cc307f42938e60a0df0d3c734cd5d1c3d398641b8e3fa05619226aec027002e187c30e832b1ab9387e057809d077a17cc93f8055268638fc7348e4b018607f470f93451cc1387e02a8e3f048e0e5c0298e15015e02741de85dd25f202ac011806f20de197c981816308ee050c70f534586e645129a1c37d22894d0697c886ea67f4cfc1ac83511f214cfe7c683531f354cf60918ef0a6773ae40918ef4a67345141de5335a66a0d5c99bc34f1f214cd67c083531f0d4cce02b8055069e00f47a18ef31ed6091c060933180ba4cbe34a86ed04c944ae013801722554cb602b80551e86080496c85f31f214b5627692d483bb01a401b807b0d3a1a6434890990ea601740ee810ea65719243439026a653015c0298e890242389a993c46926314c963118662a6470dac2bf5321885a10bc3ed531f8f7e10fa98ec2ed03354bbe31e92eea6370bec1af523d82c648f298cc0ab00463f9c0a1531788ce197a359c07b0d6603da98ac287056146a6009800523514c4e31b8652a6231314271486384e20bca413c863104d4c3e31d82b30ca54c3646881d2a5d707e40fe92eb05e23c7a985ce4303f238d2741c05500a604940958e829d570a147554e9187fa3a428cdc2f723354c2602b805525f73c4c1018f3aa5d7014c74d81231dbd4b860fe81291c5d3ba602a80531d52048c7744eb380aa014c09281291c213aae26291cb0c6641ea460c8c11d5622ec217888c9d57106420e889291831f343e184150f9122be21087c290c722bc0ef885c8f7f1efc30d80af01564c0c24b47bf91824bec02a80530f7e3b4c7ad88630566206c10081fd1f823df42f992e090c74bec3df80531da602ac04e819b1e1a048c02a8f5b015a1ef410081fd1f8243a47be47bfa6121efc4314e8d8e0e0c62431c05300aa3aac05680ab013a066c746812b0f7a08040fe8ed721d23aca3dfc05500a64c2475592fb260e230415987bf207e4b823dfc7bf0832218c46f81df10551efe3de92eb0f7d4c2698381250f9a10543e153078f9220a402d888c9c4704943e448c1a5f6388c029805700aa3e647c78ebb1e920ff432a86390c76217e460885f03be20a2711c0af0156195431b849c8d771aec09181271c25))) (q (q (ReplayFast.packedGroup 6 0xc544044df5a5f2015c1c083830cbe187c30d8dab06aa10e46d94803815e02741de805701fa01546c888031bea0e041c18f4f228a0d5c7ac480380a6015c02a8ea701aa364497c8127018200e420086b30d3a1a7c1ea909921f61b3c3bb8f57030a10e43df847b0cbe4c0c23b880291f33e1402b930911c707e478e47cb81fa1f2c36688e30d22049c060803900ae015402988f91d4e364406a90fb1abe3d5a47cc127018203bc858909f11f2357c3db80ad013a015c8eb83b5070209ec7b84d5f897206a247cc057002e00948d18d8491c703f409380ef233a1eda3e5c4a101fa049c2f8c0c10309114e03681a50cf1100605e807a86b7114c8b9433388de45ca13ec61307e906a61c2865e834f48842f040fd84fa015c02a88f906b60d5c0d38f431c8236447ac864f01fa06a432f41a791f209f420081a70972015c4718d5f0cbd069e200835b06ae23e46f6827d00ae069c2f887cb1b6e39c41998f0a8f97015c3e58e1f1c4d1f2e04e80ab032a401c70f8fe90da711dc1fa45f191f237b402b93351b4a1e2c77941a7815e02741de85dd08020d6c01e835711f237b413e81a700ae05f42f89335265a4b9493f85f326663e4a2f8c161018202bc04e83bd00ae014c2f88e171ce2048c711927f0be639cc726839903fa0174346923b0ea639ac03493488be31f2c2f840fd8046005c1f480fd08e211022f8c023002e4bf4080440188020d6c01e88f904fa069c056805700a6009475b83751c2a059c7c58ef30b3616341c283910182087c6fc8f6104861b4a200c35b06ae23e413e805700a610047688e151e16048c056809d00ae1ef40fe81f91ef63cc42f892508803100413e4e15897e4be21adc0571bda23e47c0827d1cbe01547a780531d8236ac1ad8e1f25f23e9410087bd02460ccc77e435b80ae37b447c827d00aa3d3c0298ec1097e3bf4091835b04021ef238cc4cd09e10d6e6f688f900ae014c760827d097e3bf40918f8108163e941ad864f0e321f6c6aec7970c9123e66f6827d00a60d3c47c8d5d1c2a3a6475a4e159aba23e41a78ded04fa014c25f8e1b1c2a048c7124e1b84fa35741da846f06a60d3c6f687cb1d96197c13e834f1bda0d4c6ae84bf11f2048c781864f076a386a765c0531d92193c70d88e29d2f08fc80a4d5d91f20d4c1a78ded04fa014c74b8d5d1d96048c70f8ec89d971f2c97c8e1f1e060cce199865e9c3f02bc04e8e1f07793a5e02b80531b464cd475a878b267923e60d3827d1bda0d3c1a988f91ccf100c3e44e1f8f96193c83784409abb357470f8e6691f302bc04e805500a63ad46b28e151d4a3b2447c83bd094211bc25f8e87018205840c286cd0d22197c84f92f11d2d23e632780531aca0ed422083e911f13a6609184bf1de139b62378e449c570e1c8a14e2380aa015c720823f048e393473982eb0bd238aa6f6c37d1c4520a61a883551f0109f613e846f105123063138646905309f41be88291182015c736834f1cc520a687a827c866702ac04e814d032909f613e81a700a600947bf8e99069e0d4c1a88e6f1d9620a470c8eb11d8a3b5406181fd06fe4d2c7f88e9b1d1600ec1c08161066637b2414c1a71d3209f41a783511d96100c71188291ee53b2e02a8e231ea13a6602b80551d323d5c1aa8e231e9d3a660d3827d1efe015c02980251e0e359c7668e171d5e0d541ac80c303fa08fc7608ed106fe4d2c7f88e991d120dc401d812b02c23b2c02e923b0d193c1e13e80571e0e3dc46ce8e449e0f069c0b3827d1efe02bc02b823f214604940918db31e0e3fc41bf8fb91f42407c1ba8e031f6a0e448cf50a3834e09f48518f7f08f2130417687c09eff02bc04e8057077a23047bf91e51b6645128f2cf7f118202bc04e83bd069e39bc8a247b3872a059c20187b321af030c0fe823f0ea61a94346800300b93dfe460805500a647941a98f7f1eba435c76a51e59182015c02a80531ef23b347ab8fb90186059c11f837107023ed4701923b006e453634c807aa147015c13e81a700aa014c8518f8d1d723d1c7b690d7880620a60fe8828a147015c0d3805500a60d4475b8f4325b20fec4144e239cca391213ec27d1c460d3c1a88d5d1c8a398a711c1a700ae014c70b8e231cd941761fd87c884fb069c13e80af013a015c029933f0be60ef482e8f8d1d6e388e1fd8e22a0bb014c1a783511cde3ae47c1840306fe3fc499d87c884fb09f40d34fb99f723e841ac8fa49f730d541ab8fba84fb1f2c13e4fad9b660d546d54dff869e0d4c1a88fac84fb11e432f827d09824be245dc5931c550f8620188ba84fb197c056809d05e245d40eec59b04f9069e1f081a703ba11bc6ff834f06a211bc73783531c8a3e9e73780ad013a3eb42f990649bff07741f081a71bfd3dd60d290ea9bff0d3c1a88dff1cdf39946d64dff86a20d3c02a80530cbe0dfc7d58ec51ea23dcc25b8375018608fc77f8fa702be0e141c78fb91bfd148e12190a283bb069c02980571cde3b341f081dd1eea12dc7838123018236cc02a8f570962148c012905d213e3cbc3ba88d12359417602980571d9a12dc783815f024603048a64e6f86b20d541f081a71eea12c402b8e6f1f4a36dc72241e383f2078a737c35507c2069c7ba84b11cde015c82e8dab2289417673291449cdf0d541f081a71eea12dc2588523015a027402b8e6f1dfa) (ReplayFast.packedGroup 6 0x3d4c19883e08f6703f40908e6701ed1ec602a8f011dca3c0c0b38395080612ac86b8eec8f1711cc1fa471b8e3610fa3bbc5970d6718747ee4405821e0784202864f087e043c0f084050d6611bc3278e65064645cc2b146b3821e0784202864f0879101607e8121021e03dc20286b3086e1c6a359c1e1021e101432680f7004e005c359471b9cce1efa359d2dd25c5101608787db087a043c20580f700ae01543e4832325c6100c20287d10a3e150c2ce86430f2e1e3c3428fd30cc61f8497785e10fad19e634586628bdf11640a144bd82be031435244b188d2050a255c0af013a193c2f98e3f077a158c229c4b924110f860af80d5219e1ac47108fb08663057c06080d5216207f411f868d0d221ad48438777066a0cc48dc410f81fa04843e4810f01fa048407b83e11cce114c25887af06a60d3c1a88055066212ac7a88fa71dfe3dcc060815f0f6112ae07b810f01fa0484733845306a20d3c737837f1fdd114e07b8351069e39bc7368faa87c30f8408784b7097a03f409080f706a60d3c1a880551ea23eac7d387b31ee50f8608784bd01ee0d441a78e6f1c89043e07e812101ee399c08780fd02420cbe3df87da84c307f441b410f81ee0d441a78e6f015e02741de810f0f8a0df48a280f7021e0f841a98fc11056237a087c0f706a203f4090835300aa19243cc875104c237fc7ae837107023efc705838f05f6043c2564261815e02741de85dd01fa048407b8353069e0d4406a80550be609847b98f511f5e42c411f83970a061a3435a871b0d6239e42d8426181ee0d441a986490f321d44057809d077a03f409080ef015601541c084530e9e125c130832f08060cc47ad8e09021e12aa229c055225644e43de426181fa04843e441e181ee014c0f08d63069e39ec75a41e181fa0484130410f807e01a406a815f080202f434e8699213219ec3a981e1021d098613080590f79098607e826101ee0d3c1a880af015a027402b80551bda4cd47c18da31e82427c8588f231ed2439c2f9822b22460ef2130c0f706a603f401c80570d1e1a6c1309335070201ec6fd426184c2114c347869b01fa00e402986b30bde01ec6f345ef9cca03dc1a880af013a17bc25f9343077917be07b878b096e399c7cc44538d1a1ad434780fd007203dc1a8805500a61ebc2f78ef51d723d1c1b8878102be03547ca838f05f6114c33c45ef81fa014c732868f0d3603dc01c835106fe448c3e683810fc617bc23c87bf20561f4a3f1ce850802379a2f7c0fd0f5e1a3435a80f701aa17bc77b86b182ce1a5620181108bdf03f406a868d0d6a1a3c01c80f700aa1ddc3c0815f065e100c19886791e92114e0f0875284c31a3435a80f7069e0d4407e80531f063ad406a8261097e238477884030eed098607b834f00aa3d0434a86ed015e027402b83bd24fe17742f98f891ed209040fe826081ef03f4057809d00ae015402980f708a63d0c75b81210bde1ac499a84bf077a49fc2ee932d0be63e4c7b5824101864cbc85846b180ae114c6d28e7a8bdf03f4029805708a63adc0908da501ee4cfc7c6878b096e41747c7445381ee03f402b80530bde114c35887e324363de41ac8f7b00ae1acc6fb80bb00aa3cec3fc868f213e4b5478e47f9817600e434d807a8fc71ac42298e6501ee03f471587e30242015c02a87f91006212c1ac88431eb1212e090805700aa3d5c421d0b10d1e202634d92109007381c1ac8e028ff31f8c2f787f925aa23e23fcc37d06e204840618e6500720174346868f0d364b54789823f00f61fe48a28ff88ff3015c7028e0102ce48ea3f1c0c30072015c02a80531d4e3b340fe812906b20174768868f0d361acc03d8dea8d6739940578383203d1ac62298e650f6e03da229c0f700ae1ac422987b71f711ac607b80fd00ae03bc35987b70d6212f41fb87e30b2e166c3fc88731096210c18a840f1f411fe60c892b08fc71ac425e80570d66197a358c0570d664be435847b78156027470a84bf1fce0652359c61f22e23eb2358c0ab013a197c7f892ec8bdf02b417886b10bde43a422946b185e222ea0eec59303b917be178865f0156027423b90ec88a7015c7328db7045b0d5c6d540f781fa015c3598ef301ee3bbc3588453045a015c6bb912888a7015c6bb80ad013a005c046847708a63c2c32f85ef04f51ac602b80391be202ec358869d00f51ac602b8df10176015477380ef265200e4348805d0402465c78540f781fa1acc07b445386ae0e0477e40f780ae014c74480d501de4ca402a8ee721621a3434786b10d36030c01c80f70f6e3bf4188807b08a637c477590e11dba490403783771e091ede02b838100f637c23d8d0b1047e41b239bc627080e1cdc8fb46b38d66057c029805702c23b3c0ae8e7f1ace03f409380ef0f623fbc258838502b21eda3d8c05300ae01547538d67024e030401c80af013a4be41de87b11da20d5c1008ec100ba0e043478deb0f971a6c20047b1a64e4512359c0fd024e030401c80af0156027402b80230f964be41de88031bea1acc32f847308ee11a41be81430f621fe440483570622354c34e84011c0e17cc6fb81fd0fc5354e09380c10072015c029869100ba42c46a98ed10be63aba6a9d09901aa1e040ed867a9013015c0298dfd1d823b6c88b84008d6703bc02b80530c3a196c7328d671b56354c0ac80d50d66)) (q (ReplayFast.packedGroup 6 0xf74392873f1f8633da7b5c3c31e061d0c39483dd084232823cdc17101c6050a362c61d06ba0b3c7ee8a1d142e289c50d83c308460b7c4fe82850c521e6c32387910e4e1d041ee91bd1f861b127b4c60107b93c1606783bc8d8b03cc3624a0f9dd63b6c1088ec306ba39bc7828a0e9b8b288c5128a271452476450f4a578a7a178a507c2091de211bc32f8a57141e37145268a4f23b229126e2cdc51ed23dac1e18f730ae2188c6a94f739502131c2b9876d0e523bdc1ee4f698822109c5164dc594d22a3c2d08dc5090e296a507ca8b149608245468a2514fa299c31184c7078615cc3b68773050a0b245074f05874e175a52bca49150a2a1c5328a8914f60f0c29e8a57253a1e44393892707b9295e2088a569de33bc47828f079e0e290a782cf0514ee29d453691d914e53c167828f6308463dac3a28f6915013dae5358a610ae2188c29e91ce9ec729a43a28a8e9e0b3c145464ef1949229c45428a6515122a1c7788a7a9be337c43b64ef18c46108c29e8ef09cdf39bc237865f0c0a0b8c33983a7076e3d8a7b4c4c70a7a15cc3b687930c9139be1678a171ed20b7c167835d1cde19cc31089fd1432286c50f82850782131c30187471f862872737cf6905c60b3c104835d074e3d8c04180d1047206fc7378a1e9ed30b3c5114f6386de009c9074f618aa6133478e47198aa61c627aec62b0b46198a782cf0514f93d4e2638de69e0b131c2b987711e0a299a798c0d104fd3c8e1b9865e9e3b18e428d4f138876195a785c5a10b563252783ca41149e1d145254d218b4216ac6904ccb8b4216ac6654ef781e624b2739c4251ce50c3630d86370ce60e9c1b7830b061a3bda76dc3b11db53bc632183c31de13c163a38f0387864a52780d04307b53bfe8f3907c99d3121c6744efd81e6245a773c05103a53b6e7618edb1dce0ed41b782ff061a088427b8a2304120d7450e8a1f098e15cc3b88a1b14321d1c7e14ef78c6e3bda779c36f05fe0c3411084f7076a009c03b87111db645041718ef29def0b0430c4ef3943a286c5138a29143e285423f85431cf13bc682092949ddf131c776c54522253bae1b991409dcf3b0c1b782ff061a08541bb82391dca18749a284f09dcb0dbc76ec01f03a53b6e1088ed580ee0ec41b780271da30ee48b44ecda0be0f7a765c26f04713b263d186468a0b0cd428247d78b4214f43eb4ec7862a409a761c2c51d853b164258c9a9d8711a4760c45d1d6f182432f4eb58b42418a345c68b21813abe2b885a10ede1eac3324327864e3ab60e584f69d4f1e4c8634ea58ee61db274cc5a3246d248607989209cdf131c2b9876d0eb2489473784e49d2f0c549144e8f8c463f92744c31524493a1e393876b07b639fe2fe85729cfb03dc4454e7b8842108c2068c729ce7108420689749ce305a40cc4e6f862a273451c854b147539b612a85d69cd703dc3fa4e67856e369a732c7510ee116be1c985ae866314a41984e5f8cb2495a726c0c1224939060b391a48973163c25c4dff9bfe3ee23a2c5a10e8938fe0b292b89c5711a494b4e278a5648aa712c24d2469388e0b792428d8b03643624e2181a2439a70fc2452171386e01b878c9bfb11ac6fe47e388ce1f8a3e2c1750f8917be0ba85ee880300fc2004e1788de49ca70ac16b0231382e07192ca9c0f14a48e54e0582f644b2701c58b23f5380628186769bfb04f422f4df9827a37de22e8617058d37d61d68255016d1a1e6f486871fa137c63c986448fc704f43f14ded8aa6194c28e851b04ae0a841d491af09ea37ae0d581ee9033165c40c859b1099206640c859b0b26214a40cc59b0b1a21448e984c70eda1d646f388189bd303cc92f4de78386498a6bbc24b03e9359e017801b03a5001e0038001001a46626b2c1ab03e5354e8e68646992718542904b1d899e162c27948f98bca488432448e3818619da2e9c2f10ba50cf617b833c91c30e9c12a857b0ba919de8d4867691bf069495a48bb809a040a457cf971f3e15a47b1487388da0fc2401c53f100521be4258c990b3e327a425c5a30b42324a421c63f099a146a41bc8370a62152c567483795aa14d464b482b9006323c2a58acc900715342a48b088fa300dc3e847f9938a016c58e47e3879211723ebc6231faa198a3e9c50d2585089e0d9903283a313b402881d1044e21ba3e8c0bb1f451f3697d81fd11c51f161d2845909351ece2c684db06d215fa3d8c9c70ec3070c4f845d3819a064c0cd827704fe11c473a45d18ba202d42e944b9843208ca255c5a30cca1ea437f8765053217fc2834331898a472c2d1876083c3104c20c841f1989043e45787cc81fb140c96340f780a603dc08780fd06a20d3c6f68ec481fb043c07b84b901fa0d3c198835300a602bc04e81e10662014c3db837d1d0d07861de87b7228a3a3a07ec4b9021e078407b80fd00720d3c1a983310f624c04198805300aa1974234931906fa0dcc7528ec91bd239f476184ab00d20e3c74b8eac8f630e0c1a7833106a6014c057809d077a0e048a28ec88f5f11dc0ac44b9821e03dc07e834f066200e425c84b3097e1284029865f1abe0dfc7438ec71bd20304093816122b50cc60298e651ac9043e08783310f6e1c6e25f84058c3e0f8630d8440866303f409080f7021e1c6c07e81210f5e03dc1a9834f080a043c0f08055094212cc3d880c10f66) (ReplayFast.packedGroup 6 0x8d422e8089027e0b2c96980b681e330ec74380f11d8630ec104835d11f20c3422686c50e7e1d12078cec31876022c23b80f104120d741088f951daa22d436488d31aa63ed460d88ac916b235464188b49877082403b835d042230ec23791411d86009c62f839b076a0edc05b8e6f059a371262fc6b3187730ec628c61d1e45313e8de880498773b0c1b98c4f07360ddc1b98ef31875313e8a08ec304120d747378ef098770854772823895eb027c57a4c2f8c7214925fbc54f0a6e2c0a5fac39b06dd25ee216843112f52be605982e895eb050c051803106dd2bc62408cda959711cc19291ee9387188c8e3490581ee2292450c0f7114123164628481120926ae73084f891af1d048f848b388463b4432447f998a229cc61d40f181e23b0c104835d116623e4186844d0d8a1cfc6128c290ae21db43c990c70a92301a3a2cc2518424764614473f8d8a113418688f904120d7416f8e87184a30846f88bb28d8b113418688f904121b14743835d0e7e3e248df87450ae2311a3a2c35d237e314c3118fad13651cfe61a8c3923b230c2362c44d061a23e410a8211011611dc80c820906ba3e2c16f86c51d0e1cfc1e18f89237e1d149498573098617dc7b184231a3207bc18b47459a363b6c5fb473f986a1cfc3b68793186230bc29e84230c911cfe8df8c30889b0c3447c82110116009c104835d059e3e5c39f88d7089a26ac31187450ae21fe456e49ab998e2b944d5876d0f263f2c63249ab88ee15cc2fb85fd24ce31943c88799085a1d043a884ad1f72113a226c8d708ee335c6618ae108fe3184216844d1f95235e65b8cbb15b6188c2b887f98eda1e4c933473f8116009c7cb835d0ff23e2439f85710ae617dc46b8423084e321a46bc08b08ee3d8a39fc08b08ee1cfc3118f731ec51cfe696873f01e6270a3fcc08b06ba1fe446b86230ae21db43c989ab0846499c57849aba53a152c2a48aca91af341457d84230a9639fc32447f981160d7468a8d010c46108c73f8646861b23e4108808b08ee009c18687f92282309a3fcc47706ba0b3c8a08f9719b2335465c874519890c3674387f911f208241ae830d13563e2446b8571237e310a4d5cc35186230e426385710eda1d646f38aba861b08241ae830d186e3e242b984c718891fe647c8211011611dc013820906ba0b3c8a08f9713563e243fc85711a563dac07989c08ff31fe465249ab9a26345c57c85710b421dac3be8c7b134315342f04901850a0a5247cc90111f2308c743890111f226844d58c510c463eb44b649ab93420f0c48088f901163e2c16f86c51876108c76889ab0c9214f47e48bf493573f2460049a1920230cc47cc2110116009c1678f9711f2333c65a8cd318be330247cc08b004e3e5c1ae88f913560f0c2118a731da2350c58b854b0c9123e60458d0d1a2233fc57a86230846152c93387911da21bc430089a101e60a540df823904ba23e24d5cc4f1356188c7d64027804e3c1a627c9051f2e34a2480c4771f7e343c480914119a1240610884771202450462749018786022c23b835d228224046a28f971f4e349a687c4772282343a7dfc30d059e313a459cec301e20844045847704120d747438f9511663b5436488d31aa63ed460d8c20889b1e443cc87410ea211342538fb9825a05f40aa4c1b8412131c2b987710e8e306c1da8c1e98373f0c60d4fb58c46022c1ae8f8914e646fc7d8cfad076a269a7b1c3c31ec53eb607990c89aa730a41ae8f8911af15cc2638c4691a73b5423b914118aa309c1ae8f89237e11dc8a0835d11a60ed468e48d3878611fc78187430e821ca43a68fad084a26d2364c2111daa3a1c46986c9183a188c1da820906ba30bc6188423098e354c2b946c991b61b2461c48d388ee450446b86c9186d22ce76180f1042211dc0458f9511a6320c45986c91845320e74383b5078611dc045835d1f5e34dc3118a7319063d8a69bc08b1a6e34a42118ed10c92151458b4faf878611dc8a0835d1a4e35147d3c47f252a1d0c3a087290e9a3e9c7d6c4a707ba05f407791d69f4f10944df48d38422234c3648c329f4b0afc6c04e7f8f223b443b58e7e9f4711dc8a04f89811611dc1ae87710e8e46f4096839b1f113e862d085e09f2f11dc03b8191076e055409a909a9be3131c29e86291be215ca7c5c08b08ee0e9c7c54f959dfe3e2e1628f8986de055c7bfc031003e04027b1c6470f221c9c3a083dd237a03bc09681569e0f02bc1b74edb88463f24768c4770f221e64393875123d93a1e23b920894e70f0c23b8f030e861d04394874d23d92946781847f141f1d1c3d686628d9301dc1d88ed08d8b3f7430286728ceb11bc8a044cb8e5a1d7218bc63d0a4903c6761820906ba3b6c7758a0f0c3a1b140788fdd1e0e2922078c61d14e63d8c7c48fdd01e215c42d086230eda1dbc3d58663062e1d148e3842714610c5e52f831189022942078ca6b1efe29dc1e18a3d0a9219243c887970f321c9c3a0876b1d0e1a143a883dd237a11242b983170622179425680f101e605942658675018a1b227c4ca8914ca3e147ee8a709f0b188c21191c91e053d8e5438f631fba29d2539c61d15162a3453386231472109c8e387431e063f745394c5f8c4611fc3448c5e9f0314c47ae8ea79d4e1ea27bfc42314ed320e2138c829ef314c49544f7388463f3239fc3c30846)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c263842f050a2ce431a847b078e4b5a89dc53f0a822a5289cd29b20c144c618a853f07862b12896c6370c3604f489683c90fc61ff48d88acb08f20d9c3df828d010144b616f863708764862283c4c90c66167c0dcc1df0a0d020623b84931f0a3414163801d004a00bc12981b905c602dc1e480808927124c1b1845e9a6b34d4204512b80ae44c2892c03307a5445e69b8b3ea22710944a050fb8c6e4862876cd05058e00bc87650f586120d2a876c03307a606e2867c15302aa42fe0238100a17313c402881cca0db41b462b841912e541be8378c69082625e2858c0a3093923fe5d788ff16f53f5e7eb86469bdb13346f650a381ce436a83ecd351f85227607b889c91af235c224506f881e10a44cb506d882a10bc4c3505f89023d7282ec3c708f640e2462c8c50f7d23d647a82c6a0874a143d350418b3e3492819c5a10c5e198a818c46b1be140ae23c84a4a04f04b46a1501981e6497280ac1a30cf61b8c10550079f5a24fa7f4c4cd09e93f76142829a91f3164447c4fd58b2213e27e6d02b0c8d3f061e1924e9f733ee47d74f8988463e227dfc5a113413ee62128429190912ae31784aa9f633ec460f4fb582023b927d8c42d180d3ebe4d689830842264a7d3d0c1209e2fa27cbc3a509393e5607b87c29f17152449c4e7b804a06f410d80b699db33b473d8f2303c3264c0f08cb099db3e2c7c48cec9f1732a4662841b18b13e26208842718d13e16039802b1a0933b6642840f19d93dce31186290c4a2ffa7b5c4c90b3e15ba7b1c5a10c5e40c2772cee502da054a064c0c904f53c8e2188417085a25d2783c28d006a3bfe09c8d049de73bcc20f843318d13bce4bc841b132d3bc60518496851b0a341478034976b191c314862717693bae05a80a304f53b960a98157018e066a5facbf507153b6e1c580cb07793b56124821e9d87189c3148be29d8316849924e878b5648da73fc431085a25fa615c481185539be2c891409bf3168c29885e08757148428e83ab068537de23a8df18b2248220d3c549034d37162d081a7834e431a6a9c12d089d2a860e18aa09a8b11ac0ab815306c646d26a1c17d02a534de30e85971fcd34d639a87429a5734ac29e8549191534ae69a8543193534a631186291805349e2cb918c9a37011c0464d198b264502578c47f15e1344e0e18a9c9a1f18fc26c86189a1b121c23f8cec9a0b0b1c129821e99ff150c55b4027804e339e2c9918c99b7121c6734cd59fc6190a62fceed152131562c884cd0aa213c2628cfd3209d1b1630f8595262d009e2c98eeb004d03c630d82870c761862013c0f10d8a009c03b839b07722bd61659168861b0f1c5af40f195ea0c340788b3695eb2bd42c88c5095eb0ed418686c515ea30746148c27183e11fc6038543085a40ac94e4c3fa44e416257ac30d18411ace2c886b2958b416493c875c957b3f9c4f24a7383862a4a186c6c5061a03c41d882cf004e29cc2e189e50b263f9c30582e30772488a539c36f0066164c01380770ce60b8417186110c0a02dc10f8fe715ea0b1a078c5930d8a009c03b8abd01e20b8c77f87109167088c163430d8b2622cc186861b14e63f9c4fa4a73958a0c323fcc0f307b90c361da88b30d8a0c341ae8ba9170629cc3fc8d2694e73e145c647f99f0a2e9a186ca730d8a22cc078830d04e21fe46888c551a891fe6362835d116630fc0458c330ff23eba62ac3c31a6d30fe5388a651f0a2a1a459ceeb11652b1630d865f157b11dc18648b3876a22ca55dc051065522ce362835d1166187455d865f08ee27ec4fc89ed1f0a27ba55dc8b314e73a1c18648b38d8a0d744598a7315762af45cc8b8707863354263874705922cc4142862f0c052af61ae8623157a2b141e18f85187e31162088b70987f131c1648b29186f0a14618c78523e92b165bf84230c46191c3c8875718be2d3a55ecb811f0a2e2a55dcb89175e0d745cd8b9315761d0c3ac8c5f16b92aee7e18b7c94e722cc362835d16922cec59e8f85168d22ce459827101e30c340789290916722cc5398c3d0d8a0d7418680f1011608dc0df8c45186e3c0c3a18759244a0c5460b4a7394e6188c362830d01e2022c11b81bf1576131c9378abc9577188c7d88cfa94e7188c362835d061a03c4045823714e606fc6188abb098e49ba459cc550d8a0c340458c3f188e30e456283c30a8a22ca66bcb3316fa04344a84cd5970e3c0c5c84cd388063782362c5930d89334621492a4999f070c5524cc78902198a661c2cf13c933062628625217d32ee14286330cfd32de0e18a96996b130c0df84f2990710ec32847e781e62462362c4690d8a1b24234836300ee1f9c4f2865f0c12117409f82cb21f10206040927698bf150c9504c3b8c6e19ca185c30b256d306e208842319cd09de068827691f313342a884f291ab119432f48d38386472a45ac1c31395224e2aa8f1c8e8b0a1c26b473f88d61b2609e8ec08d8b11a40788df9061b0dcc1da80f1061a1b1450b80f10e7e0c3417191410d8a1b2239fc0f10e7e1f54163473fa28203c418686c5028600c41b78eff142e1b2650e835d1452289c7c28a1a8d8b09c4119823507620de489d836f0c1600c4163817302850c3623492090619113607b8892861b01dc078836308d237dc186813f0fde1c441bb8234861b11a41b180770cbe09c48f486090466) (ReplayFast.packedGroup 6 0x20454e82cf16e22a6c68784c716fa188c23f87d71dda337c6738b2e99bf30dc1e38a9896fb2df41e38ee495372a6c5c44b719386020430b8a9d059e1ccc26382871e0e30c43118eed15222a645b88a9698633bfc5b64b9d878630c2040c0810e66131c4e182871676343c677408193863b5c30b91990ffa1844305883d01011cce26389c3050e0a0c30b81b7173a2a745988b7b170e18d423d83c70f0a1ccc81c894e953b0b3c8cc49c393862e3466f89c31fc60b242638ec31539337e4e18cde953b3bb454e4c45988a2d8a7f1c9c316793e9e18e83f48813430c20449c39f4e270c687c431082e25124e1c9c31f4e343c7e0c47f194d343e6878b43059e2ea2687c9c31f4e131c687862308fe1f5c7768623125e2a8c7d68ce7152d3ed63238d1188fe1e8a687c4c713863e9c68782cf16fa0f1c1648ee49a1f131c67782df169133be59c83c7186e2c7a672c3f1028a4692668c2090ed646d2653c6231d91317e67784e493873e9c4e18e9d18be2a6e5c186231535317e7d389c31d3a317c6888ce5098e189c7768afa98bf3e9c4e18e9d05be33447e049c39a1e3e9c4e182c91706329c2638b61164e2dbc5b8c3c1186d270e7d38b711e0e30ac8cc83bf18be2ddc86089c30f51317e1648623098e30dc62f4d0f9f4e3ed43118d0f1d3a3f065c18a9b898e2a6a687cd0f1f69329e20b8423194d343e7d38d0f1e0f105c2118b5e9a1f188c3458b3895373bb454d44d789ae343c7834fb596e23a7459d4fa7973a0b247da81b71f8211fc7d387a9174e2cc45bd84c7078e1dca7e0cb9d036e0b3c5d74fb591fe06dc5c38e9d827a187c1e487e3233219bc8d24cd18c4e18a45f04b7191fe30ac74e8ba9084633446678b709dff2e241e18ee5986e2cca74ecc2b16d9350e1ae844899a3151455248ff9d3a06dc5c881b719a230ac5ce8ba7098e06dc5d788ff170e0f0c23f8d428ee70a1431787729a870b2459882850c5e493482748ff836e04f42358baf11fe2dec0778d4323813b5e615861723313a9623f8fc1218a413a628c47f18a21c92615c2cf1856445a74ec1b71a6e2e626b6cb4316762c7c2638d5d878630da6a2c5bb255a34d68b385f49a431c1434c4cef8eb635725b8cb710c91337e0db8b90986f18a461b4c2b859e30aa668c1b716d530ae59e8b37173a108c16f8b43098e2ce458f862707820a143c2879117692e760db8b4696eb190c5b8cfe324d51ce631a87388ef718e42aa86528e73043439c46038c6a0a1430147399a6a112a265c4cb244907ee1cf8496810311d409e83c9010211845658366836f34dc0db81fb17151c8e93d877a83f706dc0fd8b8c844f03cc66841fb844e1c8c16782c9036e11dc68c8b93098e2dfc5b88b2903f62e3a1e9c02f1dfd07ee31683c7090e07ea113c13d098e06dc39182c9059e2d048cc83bf0c26185c81d8f85058e341416682cb0412089c01280b706c637f423c83ad075230bc1e98ea5236a2fcc677829d0ed91c8e0db8b3c87a734848208d2c853b0a1431a87728523150494f41fb850a41da0dbc3d3225a34dc1488b9b16ea12545788b810592411c3918b73165625241e382850832043481c8ed31d761ce432781b7039e2a7c76b829d03f63a725bacd3707a60b24823912d2332183c30b83c907a204f46828025003a0b2c166846b219e337c080817d0caa35142058dfd08f223166b686668e47476c86d802f051e3412148cb750e4644b424a83d3052223145d4847f08ee346430d8fe7059230ac5bb8ba5165a252c20c810d1da63aec327913b1dad0a465ba8723225a12541e98d37173a11fc3df847f098e11dc68c861b1fce0b246158fb503860a445518a99152218b47725077a49a40ca7dac4771a3211fc16481cf1f6a3a745bc8b2f021a25327dac1cf1d3a41dc54c8b250c5e3ed283bc62d1f6a24bc0868a909f6b16842a0866319af42bc9354b9d96ea1c8c896849507a634dc5ce87bf0c363f9c1648cd71856073c6678e9c99bf3414176802f219d30ae8ed811b210640ec05880b322d12e7623d8b7c8e4744b45ba8b830e462e145a0c4771a311c8e5c48723098e30ac3d3875716812dd61e9912d027a46641df86130c2e3e141638d05004a0b341138209027a11ac164903b1a32483c1b18dfd08f240141d48c2f19be3ed45bb8b2d16ea2e7431682850f4e13143c24fb58d023a968da90770cd1337e5d68ba9098e2e8c59986330b3e0a1475291b485030a042b74b419bce2a6a507c1211d610f4e1e9812d08ee34647da8a0f168130ae8608cdf0b4219a2507cb4518562ce459d8b430c5a43542d08a0e99c311fc2408ce0a08f18b43178be48e4711fc3914ee5a0660f1c92643d396823ed41e9828708ee0a0c68c8b4518562d0c2d086690f521bfc58f8b39127e18bc823499588fe12044ca4c2b88fe30aa5a0d12d16910f4e88b8477225a0b1c68c83d30c36469431c820916922dd43d3876b168646d42d58b4087a73ed423b8ee51a0a00cc01783d307c640848968fb5092a46a45a451b5898e15ba8d4cb3914e62cd459d8415090e3cca340c5ab0d012dd68608b791d322dd28d2d2471a093ed609e912d2332185c682801d07a20f242358fb486cf0d9c1465199827a46c48f9836322e305ec24e515b86f60552896c2cf2259450e0e18aa2a25b0b7c69b912d167e2d0c59d8b35127e)) (q (ReplayFast.packedGroup 6 0x3e607c8b428353121c76040f9831e062c04084c7031e0a0407c84710586317c3c881c30eae416418783f5077e30dc548418b8a8614f45ac40f99686063c3208281026a0f8c07c861f03161ce416f83e301f2187c0d485d10ab20afc7cf868111e9062e29e8e27113a06a209acb43031e1904140808105723e1430f84711082062c09a865f06ea1ce42498641053a22ba0c5c61f031522be129825b0ac622ba2b3c2e30acd135e10484d6831f0a0430f9165031d1a2e09e8460831f063c5a34283953a0a0a0ddc081027a1f8c68282c7207a05ec2458025241d063e345818f0c220a1c90c418f810211c43458b6705022da40e782dd05b623fc5b8808108e2450416d82dd11fe18ec32a82a10c3e063c0dd849f075a339430992a71fb230ba0ddc08105060ebc0dd4b71953a13025b4c081050211c48a0868b0c3e2d9c0c58283027a04d454e48f5975a167c5d144d786ba15ca1b3c6170ffa0d9c23041a99f0a135a0c5c08108e223d40c581a8850711c4141814509812d9e04084710502187c32f868b1082185c54dc37f07dd210617182e101023e1441ec4930e7303dc42043bb87660eec91146c9898e15b2345c081050210dc5a3429d8a86151429e8ad285070dfc1fb4281907a0a041648283053a1a2c5d28b671a5214f4321879111860c545ab456b890e15aa141c7390c164594040847105021ce4305865f050e0a0c30b84c703220a745b782cf0d9230c4186862317391ce639c883d876a020239cc28112f6131c14e868b05921b2477f830d0c460f0c61b8a9a8d93131c5b48b7f18611a2e1678280861b2e1439c8b88851f043475c4281966e0a04143829d051e35b2140c68b05020a7459b86c916922cec311900685030a7418682df050235b2186cc2305020a742638b61061a30dc16f8b228d1720f459b868b168520f614e8281168a2d0c29e8eb516911ebe61c8c33186a1ce62d0853d20c515ae1e39036835306a40aa42c38c8e192431386290a7a2f9a14ec29d0c16459414e82c30ad506a623881a88ad70a1c30582830c2e02042388b470322197c5b582cf16de2e9c0408191098e20f439c8b870ad619fc39283dd01de0e143d74b6f827a456c230428f851e185c0408471027a47cc25b90ce93230ad432942c3851e0b0c5a1828f16de0b0e161899096df182c0409165166e2dbc34545058b3e14125b7c47122820a1c3088617027a47cc230837b02aa12d490c4b2781e64a92562c75720c1132e26590d08d172cec5a29131166906ee7c28d05058e0a840dd8e7a853b1a2c040829d076a2e9c5a3883d158a2dec3168b6f0b422eaa562c97b170d263e31684090cc520f667c8cd91a8e0f045c68ca48d93164c040813d0d92009468247398c5a18bc5f446c988e204f436482c7207a122c247920e87a718bc24383c7021a1024819429d87a60a7459382c9132204b441e8ba9131e0f0c60d8c6f179a1ce44bf498f995a2f6c612898e907b020414e8b2708e2346441e4a9d875e127a4c8c081032211c4867483d85922e3c4c883c3107a188431c8a9d16e20c5456283db0a5a1c946798bfb1fa6121c8274b7198e23c2c5b74a9d87862e345ca483d93220f0c16484430c3643b4096883d153a0c54562854715452a766388bcf13021ce62438738907b0f0c5c685a1107a2d324c8c9910c4218e46658b7093230b24221861b21da04b454e8caf17ba2644612c48717270f1c39c4b8f96da0f0c5c78b92964f2c9c5a14c1b96ee121c18a8f0108952e4e6518315158a151c58d4b27810211c468c829d168a2c9c1e18b8d172618845ae8b958b422dbc5a64b93964e0f0c5c684430c3643b40968b930b4220f46044b9387862e3e5ae8b8d862a14fc5624b27810211c468c8c25164e18845b685a116e32d7c5b7c487107a198c09687a719a20b1a593c4430c3643b40968c29153b16845af883d8c5a121c1e3921d0cc50a7604084711a3220f44bd82c9053a2e0a4e1c0a3093d0a762638b2716c22e245b78b850c5e16841e0829d0f5219924bdc2cb059a23fa41ec83d05b60b7447f8b3a907b20f459d48ff9f0a020409e8d05207a009405b8363091637f241ec3d3010211c409e88f50316433a345c68b059e18dc5a3468b859e2d1c41e861b1f0a0a0487682e10d150c361e1830c8d17020409a84928ad70f0c1e38cb08acf0b84249c3b7075e02da140c0811f0a11c409e8d0505c60b84012903d092602da0dbc47507e1020604081b71a6e2e2a0dbcd3701022e5469b88ff0d160a0c30b81b701022a74167897b17022e6c5b9862315e2191c1e387910f1e1d043b587851fa63f0c2b5856705011a2e69b868b11fe3a740db808116e22e045b98627059e11ec7648b9a8d1734dc04081b7138630ac5cd86230d162dca5b8c4311291270e60d8417195523fe0409116836f34dc04081b7173102060408b8d16e2270c47f808117262dfc6738b8e96ff14f46e24b7181020b3c59e49c3836e02045c848ff938623fc0408c44938723fc04089c3050e2dc42638b63165235745bf4b7191fe30ac04089c3050e185c8f9847916522e4c3148ec8810306dc0408b711cfe26fc2178c9c96e3270c0408b711a1e0a1c66f8d2917063ed45d44cdf8102337a687c6172332337e1678b4296e302040db8ba695372c9c5918fad12791cce13682f281031ccc4e182870c2e) (ReplayFast.packedGroup 6 0x2bc055849d102a1efc1978cef10d60b2444146838c5a1a0c860432f80a60cbc940886a865f0154029931484c31f6c226410f815e02ac24e8815089a014c130810f065e1f243f087db8fb633cc3df47e1883230a23e4c65511910cbe029832f0f9210c4614432f80a6105c6148cf31f31043e2268905021e0cbc82a878f1fa643040878905065e41543c8872704c202bc055849d194e22e43a788a90f9203cc1ee83bf0ffd0cbe695810f889a24143f0810f09021064197410f8fc2113413088c90f7e22e43a788a9084a043a3f0c90504c202bc055849d00a61f843e48b7b119702ac04e931c8fc3113402b805309021efc7698fff02421f6a130c0af01561274011801704c2232c9828d0d0fc203ec681890d0f7e1f8c45c4d03919602bc055849d089a014c46087990fc61d4445c8d031da5343622684190fc1098601180170202113469a88b90f7e09844648d0d194d098669a88b91a8e02bc055849d0f7e113404e805500a635743ed84191eb63b4c0918f0d03360bc41308f7c9abb015c0298ebb1f320ff47c74d47889a105c3168fcc9a6b02bc055849d0792008c00b91f301f5343e20c87da902b205440f48a186ba15fa40ac44d1142343c40a844d114218847e64d2b889a343e20b8d0d88621f2240ac479089a183c16788b91a1a12048f988149a1b0b3c45c84790c1e1ffe8f987fe9a07048c25348db8182060c85b805e9173113446d848108fe22e2452c0f7114933ce3f084810f91228622680f711421efc31b88a5911a12044524cef852e0aea672d2210c89338e70880530402387266fc7570ed6472c66cd1b5037e08241194cd18b6a380a665c59504e217d2457c4cd00ae01544574cb18b1e4772657c51915410cc631583309867047c6194b958b122e52420c08b10811a2e235868a864f166c193487d8b2e21f2656c58d1c552ea62cc8ba891d7119c4754cab81b63852622c243227930f60fc92e0987318e46f64c378a0648fc85281e6986b140c80e80fc9867057c5bf46d98db21a4c618c05d000a0792617c1a9010130b631b825b0ce516ee95685bb0aa234d2615c0cf21790b6616c82d7016d30a672b81211d71309603f8eca984701c403b838a983701cc03b846097f70a9430c40ed8c1e18440764be980e601d405280a722dd2f6e268832109e12f36361868e975f10ac2138974975b06448ce4bab8c7e14825d4c4d3039213ca5d3c15902aa037490949a59a1a26946814ba58b7216025d1c5910fad2e7619083cb07e92e562d98580972301cc03a82c685ff01dc17f4b8f873e12725c6d00b0a3d2e2624e845e970f092412785809677133c2798b3b170b014427841af8c2a06bc85c44eb850a13aa5c1c02f23650bfe17f803496f72dec71481231c312dfe06a811096fb09c411c4b7b8242049c7454b7982ee04625bbcf6d03fa3d1a4e1c09f13852dc612b81f096df3e5c23045db84b6176a099c13302a605ac0764b69880648f209bc13708b92d9e31f828b0c3125b64b68f1b1e212d7e7918ef2968b0ac40738618968711dc6f84b3b899e161486f84f285170a241454b2d96b62e442108b6a95cf028405185da83c30a040f0496d840625b2145c28b00692b2e07b8822954309640f84a9d953a25cc2188c58953b10ac21189789537188c7eb46798c4619e24d2c48119c507867dc81e091cf18ec15a48db91ce236c23d88ca933f3dbc0fe8f4a87c711e41f14997932e305c61384211879265e7d88427084630324cac995133e121c4cb499d9ce641b24cdc9a508f626724bdc48108fe2b9a4b6cf1b1e71252e02781008dff1bfc3d448ff88e2450206fc0df01c2186247ac553250522be2a986390a41227610382011e71210623b9192907b03740aa47d78c3a06a23d7c07f02a91a06127827e89d7410c33243e39d4e4c921e9c66d0c310d9e30e92e6861b163c0d4c4710cbd063e03f826f0469021e07c818f010211c42058191098205ec1d783b7059e127c09e897b02aa182c04383852575063e0d48081050e3e1416e82db107904d60c781350852104c63941a983520a0c07c42c3884e10cc4c3428385062d3421989448507106c20f894085030a04213841116990a065af841b169506a65a380f908160204238914103520a04238860f15350a062059218835303e459b81a9128a103c4a041a98852104c5a6418f9962264c20e8c62826b260c207899a81f303e4164808108e20a0407c81910c3e197c0c79165026a0b3c0d48b831a5234ac321878f0de62ea45968b770ad6252a0d4c4c705060c340d484c7186e0f1c5bf8b7885072df45c4418f87922dba09ac28101f20b240408135086e187c8b2847111420a0c16182cf174e063c5c34283810204d421b897b059e2e9c21b8b87086e187c8b2818f96f62ebc5d58b3107a6253a09ac08108e2187c32f819109820dfc1c2817b07de05541e482cf050503e60c78081050203e4143873908e20b0c5a1813516750b0e30b8acb027a0d9a0ddcbbd12da04346164135898e33ba07cc2810c3e45940dd818f050203e40408471026a0fdc18786490f221d5c82c8aa109d504d60dd818f026a0b7c5a182c3098e450c62f42c381de17ec75a8cce8377063c29e8b4483532c9459784870fad03e6140818f01f22d0c16f81bb0f5e0b0c324878f1fa62d245a281a916710b0e2a1853d1829))) (q (q (ReplayFast.packedGroup 6 0x369c138861b057e17cc4788da9040a24cc09081271ac635d46cbc16b2165364630d8e669993186c15f8d5a826718746b380230052196c305861b0c1209cc13582710be6332405b8133057e36a46c08d5b040a04a44884cc98c36187c1d98cec930f261c30e861b19923df42088d1d03862c02664c61d0c36187c2068417199135be6b784ff0a0236e26b7cd9709fa3642526c61b00c208147d248f191e209c430d82bf149935a630e861f046e397c55d4a4d9b4a0d4c6d448f1a0f6181c302861b04d609c42f58d69056e368c5268fed003a23c26b4c29721020d6413580210ef20e7483d827304e246140b990611ad2411c83190891add420683d826b04e236c483b8a4d00320b743bc507b8c3609c415f83571b511e761cc879ca0ef186c836c2b71b51397e019801f1cbd418e05991ae9ad3186c30f904f1ad1418630d906d057e358a823c3590c36187c8319061208e10f46d6506d8c36187c09182bf1aea369c25f8440a0c7202435b50618c36187c6aa904f876a1102823c04b1499410e0088338a083410479481f91e95410610082051e2140f60b982c6933f24940798a46913b22744cf45798c2a15e41634ee5837e12e2728c49b171202da71dce511c7607f47234887910e3b9281dca73157d2ebe0bd849e913f2d0448c484388d245020eac32b0066075241ac01d175d1fce2ca92708fd7175c421458780ee01d48a741518b2e40ea010c0210b0e01c403987f302a21faa3f9c5870052006444f47eb8fe649543f54021906a008281dc4730646308a44fd09101f5161e0108587106b40ec44f854f106940ee010854b0a9220922c3c0a501360ed40cd819524aa01d45c88081059e18545ca85869e1f01c403a9118971302a4052807700e62e2271dc201040e38ea73fc6390ca1008601080a9005a0d0a485c58f22c123c60f7851c9073458c2c140219072401c4788021056923c605280a70042149c98982e88043008405280a90136029c293930f1cfe006403a802b00e60b1c308865305d60bb4848926d039a1f94443c201040e081478748398152029c0528021013601d40398527107223c4409888724ca020480382c724aa39fc649903a91e301d47e188f10a5e150447e8b95121540ee943890a9927184464944e19b9e13846ec5037893a1194230500780ea01cc8b645878152029c03b80750b0d1c3e3ca870f1c7d3c0631e84d51e013ffe2cb84f09fc716548a0427d88e60c8c13e887c99ab335482c4fd98b363f9a7ebc3630916116a7e1c07500ee4542756c59906523ab27dcc4d3039221f27dac61d11a13ec61d3913e9f5f0d942bf4f978c3a186c2b14f918c36187c21e4cc99992070c5714d139502070c4f04b8b9a262e2a7c7c70d0e753e162f98562930f04a44c34f7d8c3a187c65e81c315b9261e4c3861b0c3e24ac0778faf0c3625c44a7819123ad3db602881d3175f00cc19549878c3e2ebc4c34f3fa2161f8a790c1910981138e83d84e29e37068411f81e4997f1a3402e4ba58c0e19645d24b2d8c36187c5964a4d8c3a187c886498d997e10c44c649a9884610ac4d449af81e629324cdc5bf0be926564ca899b135d335e66b88fa9e2f163c786c4d50b0106e631981b89d97155c2c88ecb0be91dbe12e876e9e0f187c8c44b45856205dc5a281189e03171428d4eff8b3213ca61ccc3918753bce239832307dd16ee2c885ba8a0b14cc2824ee59dca07f40fc8f209dcb3c5c1018f3e9daf38741018e269da7187c98b4ecba2ce30ea764c47f2649102631684090ccd2e5626a8b9489f3165c27c4ec38b66463a615c07504aa30aa760c65b02a538061cb8e009d7702ec0304ea7873a0d22745c4370ca134c61688dec986b0d3417b81a5072e30d2672cce50bc914c66988e8b160e14c45814e9d83862caa745c52b0a7a2c3a698c5390a8a152c6984d398a8e34e273fd27d016d387601d8e1c9cf7081c0324e7383fa3aa2736c12b02463ae2087c12b021d1b660fe86d89c9b00bc07d40d981b20442715c46d2315236e0af812311b538a627681d49c4f420412f4e1d840601726fcc3fd086937be01b805e9bdb05e408d4d6d80da01ac6f74d5d8b3213c26a3c58f11fd29be50389d503be29ba69ac4cd0aa613ca128c1b304a207ba695c00d002643aa3e0c58b0f81343e2ca82329a1b0dac8d845a788ca123422e44838b4e120c3314d0381b6436a679c25903e933be0bb811a99b31c9c6f44ca784ba17920eac05103a92f369268666921b11ac8a049058b1a4502471c7670f55232674c90af1c0d22e686388a58f2e1a146fc476f898e1d6c3b78cd909c915b68ea856c85ff014417f4891888e3b62441c50309fe3e42435c23f11c5215e0b48073019e426a40ac5130931035e01c80d7018204c45e6805e8fff0e5496447ef80ea094405b47e3871e0bec19c47e181ae057409847db8946058472647c98af639b23e0c4cf0b011efe2da85f4865f16d42c040ab81564c1a087c1231d3502ae0558815065e043c3df8e6908f249fc339410f889a1f6c3e487e1021e04343e047e1859e02aa3edc4171a1d1f26197810f052e014c15d8eb8865f043c055843f1f2a04343df8479089a11ec31a80f7050a0a6c37e8727259e222c44882cf0fc61fba087c0ab059e02ac16f88568157043c0558641087d098626a8cb081574c1c22688a504c2) (ReplayFast.packedGroup 6 0x38c6e5806b186a0e3404c86c701a6377471f839f1bc13a161b7846908b939860118029001a02e485e4d97872e3fac6ed4caf9b2e32ba710c00d023532be01781ee986b30d411d802f195e07ba6d1ce3f1bb932be6b48c3580461b446e84b699bc21f4e3388e8507a2127a368c2471bca00341d08e608d7b30ec15e4695801a0462121c1191b9108361058dd283ff368c6e641b3849e42f20d1c0c10256017a08bc32d0b3a03440068d491ba2147c08b81f91bae373c91882f104563fc40cd41178b3a0cb428f85f31ba213ec6eb8ff30492374c1068c350ad2361a08ac1171bad044e13d81119fbe0ef202cc3950226376a006c00d1ba2056c02c8de302da05cc0bd90371b9a372c6f080c100d604446ed81131bae465c8c38dd51bb208fc0fe803d2119044e1cc83911bca044c6ee411182e6372c035816d1b9a03040bd8de102ee37248fc903700b2378c0068dd102b602c41ca84030d62435c5b4850b1baa090c3498dd3213e04446e74113860a1f4a088c2211c41016602c80c11f1101660068dd1040204446ed8353206e016483f8064822340dc8058ddd02f6378405981110d7a46bc6ec411182b61a3403c817702e637246e591f9257101660ad817702e605ec6e491f90d2a3782008c0c31c39003600680b1022a375a006cf891b92003406081230022379465781ab1b9e00ec02e868d0d6a056c0b981a323f20442008c123018200340ad8d7d0366004400080030076424c6e7824103fe3752008d037001a03040d990d902e6372a006d0370162411c6f1800d248a373c1018dd5002243a2006d01d208e378c2878de50a26376c1cb8059001a05ec6f04059a08e378c04f80b103de06ac6e782031baa375c008827f0aaa0ada008cdd704060bac6ea400d9bb6100c6f284fb02b60a5c08986bf0e2e3b5c1a08059001a004484982450da1411e05882051b9e375c1508dea995f02c40f8850f1bc632bc6ed81ef052e13ec0ad835302f637841ca8d971b92100c76b901102250cf619e8dd8a06f3e24091901d82ee37227d2cddb09f60d2208ac2a7022935f61cb83931afa376a7c4c16d1b993b5e201833e83670a5c05881ef04a206ac6e98dcf00da09140d94cd39bd63b5c6e7479d844209ea2efc29703dd07fe16e90668017015c01080b7241e08ec12b824d1ba637446ea81a50016079436e87030bbe15a40ff8ddc836705b40bd8dcd0f3a37820d1c1b31ba606ac6e7802b004a3e2428c81a319a6376a7c4c0332586376c20183fd1bc2377c7bec17b1cbd3dd611e8d8b81a23752270c02109c21b466c58dd289c308f41228dd51bca03441d090fe838f09446e9411583de00bc86d400b8042140427f8ddb22663792004c009001604520c3cf75030d068e0d181bf0a32376c2878de309f602e401d8353040a01848d5868f1bba1b440e3837109c138161758e049eeb048c6d24ec188063692742c17b0ce215ec81b849e9aa348fc6a88d879b0e3772733c3510966377a730c23f048637548828dd29cbf0e8433884b30939387e1848fea9c1b0c0c8f54db99bae369e1538dc89adf059c0b28d6f1b91369608e8dc899a740146694da39fe6375a6ccc2f11bad365e1538dd69b1709446b4c2a11bad19be0368f7488af01446a4815b02c2057c0ae8de11b92372c1cf84b300a601cc071849d092e476c3378457055640346b44d8786e237626c2c06d00d6374c1628dca83ff0e8c02b84ff03fe483c6c1cdd30a46421c3468371234237626c0d00b1bb516fe02b850d1bc600848d385bf1ff135f68058ddc9aeb352432f4d73872e37948028671077246426b7d1db1b9535a618180349ac7056c08d4d518a060bdc1cb83409a9f16647304a9d953a35367c48433085a2622664c42b086232f24c3cef5024a3a12478cfc917f10ece092812902563832114c91301e627a209bc46b026d04ce30d8271057e0ecc11481330c36187c13889871a9a33241da88f09a9b052c5264987930e0ecc11481330cb6187c1358271217e35d466481271b023e442608f952229261e1d982290266186c30f8271217e3324478c9870b5f11046d343b3876608a401d861b04e20afc6a680bb0be636a410291811d7508a611483b38be623c2114c2290b5e0ecc6a885eb0c0e17cc6ac861d24a61814135816d0ef2146c9248d4e9aa309c409983b30b5e386c30d861f057e484c66481290242369c6cb8d629a9b186c15f8d50949b011c08143b384d609c41d980c1017635cc8668d4c9167013c08145af84e216ba114c271045216be30d8fa487670ecc2f985eb0c0e18142ca85dd116613ec28d839d0cb618741a1900b0066007c0e98d830b5e088c1c545af9b1608dc6be824506ee361c17c85690b5d22ce2f988f10bd6187430d826b116649240f88d891b1600cc1a38d8509fa2932459c3b30be623c42f5826b04e222cc86682211cbe0d1c6a78db120ee371c6ca8d991b6e0a5c17b83971c3e140c80e4d4f8c3a186c6b78a4d992e2b3c2a28c88916736246c58d7b09fe080456743b38be623c41388595070235a41108d891a9e00dc908869d0d222932099c0230052368c388813301ba196c305861f04e609c41d980ff116605521d9c3b30335368e059813301ba008c014861f1c4a03fc32d808b02a9360630e861f1d824acc0e18910826709c430d82bf199218746b38d810266)) (q (ReplayFast.packedGroup 6 0x377c0048de10026372c011802901fa057c6e691a7096a028405a8e2309520b5c09d8e7081fb001c6e880991bb603f4126825304b637546e98de500da069428181fd259903f607e813102ca379207ec00b1b92001c6e880fd021a02646ed80131b9630d485486a70d221b840f4831703b60b141064317800e37440098dcb186a19bc1a241e983be0cd403240fd8132376c0058dc907fa377c0048de1001a03f472f8de481fb03f40038dd1001237840098dcb0132376c61a80230a06059484a81fd03af44546ea41658132376c0038dd10a0616740048de10026372c018802300520034036806f08a2374c6ee83a508b20dbc05b89c30afa0c5a07ec0071ba200246f080131b9602646ed8031001a02d407e806d00de374c6ee825508b20dbc6f2849f0afa140c18b845081fb03f46ea80071ba230d485486d702ca379412a8dd303fa41ca0b2c0991bb630d428181fd03cd03f60038dd10132376c61a824f049237946e9850300da075c46f400784ae00246f080cd0026372c04c8ddb0016372461a80d3004600a4017800d234e0e7c6e6815f0246001c1fe8ddf0966125c22c8ddd00de1aa2003c0991bb6002c6e48c3501a61a94003806f069e361a066c0230052003405c86b8801300bc0048dd104ae177c0048dd104ae002c6e481670132376c20180131b9630d406980cd216a01b41a240cd805e32bc27d81f08013059407e8dd50132376c0668de50a0609340058dc902ce100c61a80d3195e002485a416581fa3754066824d08f2003414b8dd705d61af417440cd81fa37540098dcb001a04c40b28dcd05de033409c81928263004c6e580310261059607e8dd5049e39840058dc902ce02646ed8403186a034c09186a48283140c0fe80ec81fb030c0058dc902ce02646ed84030026372c61a803103fa03b428185011bca378c07e813180da01bc6e98ddd074e15ec0a0836e81fb002c6e48c3502ce375c04c8ddb0806034c35290b50246487c14b8dcd05da1e82076d1bb1a560d02009c0991bb6002c6e48c3500d6058c36a8dd10d5a375424480c309f603b46f08403072a1abc38b8341002607f487540ed80521ab40118579091203f46f286d5001604b407680991bb600c400d867102620e3c6ee8d730a42179c3e481e8826303f46f2867100521ab46ea8165004600340618579016e002c6e4816300d630d406986a70d8604c422189c28d5b03f46f2802300520034127857901a202da2bcc0fd07423792244c0fd1bca0e8409680310036008c01481e90132376c0058dc9001a04b407e8de51baa05943568de1080600a401180b70186058c61a806b0af21abc3a586a70d86034c018870f0cc2122422184471bba15ec1b7470f95ce15ec6d146ad8052008c05b803100364afc14687d3058d15e60b280fd1bca04b404c8ddb0062006c0118029001a0e341ca838f016e37846ee92bf0af607a614682c682cb059407ec6d51ba2002c6e481630132376c61a8503072e15e404c8ddb0daa3744281800b1b92034c0118029001a03f405c80b7073e0e6c6f0870f1bb903f604c8ddb072e1b546e88503001637240b1806b186a1ab435790790e2e07a46988dd503fa03f40098005068204348464d318016372436a8dd11bae02646ed839702c630d403586ad0e9234c4281800d05d60ba433085b10bba3cc20f4c0991bb60e5c0058dc902c630d403586af0e2e1ab483c86d51ba2140c069909303d24252698c0991bb60e5c36a8dd10a06002c6e4816300d630d40698297195e1ab43579093212a41e438b81e983d2004c02d833a995f02646ed800b1b92034c0118029001a02e405b839f073637847208ddc96d30e7c25984968dab00bc12b8d6903dd15e612682531baa374c06181fd0cdd14569078dd286b7008c0149166868b0b146e942a38246373204cc39d22b9002e04c800b02cb096c6f2400b8132002c08bc24d1ba9002e0058dd11bae0a9c710400b83fa00c46cb80c30016038c6e5806b186a026405a8031001a0d0c6ed8503212a0a5c08d400b813202d405080e31b96039c0728c350062008c014800d011e02540b2815d1bc237348028e2504ae37946ea8dd103fa002c6ed8e0106a2377c69890b2801700346a4800b068a378a04cc031022e02641a18dda813302646f28f890052008c0068117016e02e46578dd101c6372c61a8503072e0a8a04cc0e301ce03946a4835b013215e430c42af8daa1b8410740998132045c28a85d90bba003407180e506b63a146ee8f890052008c05b80b91b9630d406982af058e0ba41368dd504ca1ba43618e3f16d114566a480e301ca039c1ad8e851bba13ec28a8ff31bb53a162bd82c686b7026408b80e701ca038c0188d490bb6175c27d85151bb63fcc6ee8e8506b60dba7f9cf890052008c0068117016e02e46578dd101c6372c61a838f05470a8c0ae866d819e3732151c06b212a0a5c67740998052008c0068117016e02e40718dcb00d6039c0728c3501a600c46a4866d0ce218646f08165054637741c880989f1300a4011800d022e02dc6578dd10d8f07f46c542a38aee3a1208bc1170545026604c86c71c7d045e6578dd101c6372c073800d1cc237941ce839f0736376c6f084631bba140c22380c3018237546e682ef2166377c1a8811718f1358e1008dd7232e378a151cf891bae0a8c6b14f898736) (ReplayFast.packedGroup 6 0xe7c1de8e671049024e01080591bc617b42c188328053002c003800d00520d4c02c8de50126090417d838f00de030c003800d2152429c04c879503420d0204cc241018601bc35786c1236e1b9c12082650b3e0d82014c38f00de015400580c3005201646f28241022619f487b84fb007649146e7409381fa059c6d240298016003401080b70742379427e8241022e1e92009c6ed04cd002e6ea800d0016378c009839d012600a46e840938496144c95740298016378c2f98013073a01646f2800d00ae44046e98245013206946ba837506fe37746ec83930ad20be41b087210dca083a009c0130016378c6a48ddb005201642f98de50132024c06683970492374c6ba837506fe37746ec8569069e0d84881833a81d309243ce40299bb6002c6f180b5005243a400980e91ba236646e680c1071a02d405780a9000e0034878839b0da237846ee816100de42a48538795048503a607682710cba004c1c680b5022a03a40ff411584a2419c11b40e9818203a48cd837d1bb103b600580b521ce378a030c7490b6100a605a8d7503ba0bac6eb40138026374427d800b1bc600a40308de50a06376c3da85f31fda0e7413c8099232501862f486808053002c6f185f30026374427d800b1bc600a48bb827b1bca02d42818ddb093215743da80990b2e0e2a014c00b0026374413484fb001a01646f285031bb60e743bc802d0695004e27d800b1bc6092c924924b0be609ec11b85990ab9002e003800d0042002c27d8165002637440769249022a373c01d839d1bb613f41a98de500c20e9c1d6868d1bba378438687e31bae100c6d38ec08027002c010800d09fe14046f28ddb049e44aa005c00b00aa374410088310016015c02a8dd10402014c2938c93002618fc15880531b9202b40068d4902561ef2009cdd70016015c02a85270a3e02b40068e0505d60ba4956827e80170084003800d1a92002c10082051ba2373c6eb90ff0496419c0d582a9054e0e3414f80291c1a37641ce8ddb233603a42e98dcc8017002c6f28021001a04746e88013049a02da08ec021000e003487f838d03b6376c1cd839f09c237746f081e920ce373c0d9811d005107a6037835301fa19f4156802883b7092c010800d0ef1045600380c1005204546e641d7836a07c20d9c35300760e34003800d235601846ee868d074a1c346f0833f1dae06866dc8ec08027091c010800d016a0e3400981870ef2376a0c3c3530ced004e003800d0052004c38a907922ae0472005c021001a002a0b2c201040a37449248dce8257174c151411782ce00ac6e441139ade03f60b38db881db003406890fe81d3048c6dc40d3899e13da02cc0ed01a637546f185e71bae03a407e8dd103fa08fc6e680c3000e003408984fb0a1a376c08b8ddf0c9e158c02c8677069e37642768dcf03420794843868d1c3a048c1214059800e01646f0800921ca372208bcde301da034c6ea83a101d203f46e881fd047e3734061812b022e389c032411381da034c6ea8de30742179c6eb80e901fa37440fe8dcd0226423c6ef812b1265044e08b85610c9e377a07ec0a10a1e35a40fa40ed8742378c00680fd01a6375411f8de30226375c0748dcd0186179c1d08007001a05946ef864f077a158425984fb0a1a37846ed805902c203b4201824282cb378c0698dd502260e8408b83a1001a2094565813184b602da089c3a1001a044a074c3a1001a033c074811383fa03f66e882590a1e4aba074c13b1bbe033c06185e7074203f40988dd30d1a1b7c0898dd104b203a209dc0cf0bce0e8488e41318742001c006840b022e019408c921e822f0d541a88dd91bb6143424c4113a10e148c27d825b0baa159462240fd819e179c1d0800d1a9201d412a8c2b2222015c07b8dc91bb61edc6ef921f07fa019488587e31bba238427d8371067903a600680550a1e1fbc92285d51ba6373c2b291e081a7378c2f383a11a9203441278112819b0344832409988de0ef2014c0991b9200840618dd5001a00a43bc8ddb06a603046e680b9019a460c6f0840312e903360618dd5018236646e64099818237340618dd5001a487c6cc90b281270bec17b8d868057001c34a40298186045a009c00d017200840618dd5036637943bc80b71bb60e6c00782fb1bb9003e1a991de801703440d940099b9a048c0498095012e002c02a80091ba237546eb8d631c0a0a5c007400b80260034005824f21e1004e003802b003200b403b80211bba378c1c78ddb0a1a403a004c12301260254003800d00aa374436d81fd01ee0a5c03286930d9e061c2508008801737346ea800b1ba235a412d81230126025c669400b84b6048c0498095012e001c00686db052e002425091c5030e452436784fb0db10026338838d0939001e0068d490052008c01880991bb6004c6e580e901d6001c1c68397072a0e3c6f28de11bba11641b785770c3219ac3e2825b0925001e0098dcb0016372461a80d3004600a400680091bc203f409d80071bca04c41d680b7019e44546e68dd5024612f2003c0091bc204ec0098dcb0046075c04c8ddb000e374428180091bc204ec06680fd0016372461a8023005207f4076815f234e373209dc0fd000e374404c8ddb04b63794281824d04a637546e981fd0a461b7438b8d5081fb00246f080fd01860d6c6ea40fd8132376c0058dc907fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351209ac2c30269177e2a18bf68ba70bf418383f48b7f319c63e848118ed058e0269052817b02f40c240d982c603620f2c60d0c2a07922dbc4731ff916c624092f28b0b1654783457d9fb202020f8c1f12492134c279457b88fe4bca2bcc2591bd5148e5a1855e8a0f133496d851b04b2141a0dec1eb03790fc621b83f08a430b2408d45158b363c1a283c3ad0bad1386266887c895316643eb449988e23c82247c65711ce1942244cca705e5115e1d08028851f107c14744178be60bca1f6ceb708b50dbe2a9930e86b70d6c69e85ab1a810d6e2d085a31a750d2e77d81231d7d0d162d08ac520b109562c2857f04aa176219fc7230bc10b0e19f841b05850cfe19f841f0856315a19fc973082225d219ec99d20de31644c4841d19510ce623983ee855b2e0c45d40d3952a034c30d916513cd0a8e12b81f481a72cd40698b5906721bdc39686ef0de61bd43b3875b062e2c8407782a316ae3d4c5a982ad16aa0cee29a8506855b165c69a42a3963a2d4c0e18de71c0e17f45aa89410c720b3c3288b5d08160f745a58e8b16a22d34240903881a70ce437a875b0c36149c06982ad038649ac5ab82a913cd034e2938b5906721bdc39686f50ece0c5c5908b550aba141c5ab858b01a60c3c30d80ef0cbe0fb45a589e707be23fc1518b5086730c5c590828501de0a540e18b531a6e279a18bc2c916690c2677181231d450abe0df8cc0855b154c5a942a98b1a3f9a153c58b01a50a8e151911316960a8e210842f12850a8626185f724ea160214fc03b0c263432133c4171181099629f853d1949093e334902f251d09260af818481af049c06b4225899e00ec2cb80d3195a0124112802a848f143c6794243809e3dfc195420f86120d0a106c5a1236907fe1ca84a307f20ce47c7843483d30e4490a41e7809a01240ab414381ba050a0b4c0dd02d2050a0f2c309068d078e56b8545192107764d28d2e83b7076c29485331599076e567853f160504de2478136838f163499141b38c0a3ff20d2c53d0e0106862c78219046d061e3ab86f1254613920b2c4731a3105060a08f5f03f23cd20a0c201040a3c62098c5b304c104ae2dc85b6823b0c943c541178bf20f7208ac59b0471044e018801f01f5042e0798a4a821326a44c640fd80ee0e9491740ed88f633da066ccdd090233f204ccd0119c2345204acc29024a04a4709400d80aa0032049ce6d130d02361288b8c80cb0c3c1ae884080b3163c10c858480770dac8bf402b81960232014c25b2465002e07f86ba801317442ec83a70b09001e6768e56800b0d94001c58d231d000600182970012374400080071eea071a001c02b1b9200146e681230002001c05c80951baa090411e80031bca374c6ed805906a639ec162868d2242372a004c001000e02743684005819e001a001c001047a374c1208de5047e37446b48fda8003001c0678001000637740028d80800700ac6e483930722000a002c02b1b92001c1cb8395019e000e6f280091bc100060008dd1000635a400390691b9e080c6c54003800237440158dc90006048c6eb8dcd054244d2001c065000237446c2802b1b92001c05c908d000600ec8498dcf052e00a2000c02b1b92001c0058093000e02e404a8dd51c4e024c00380b900ba0194000800480cb001c0158dc902be19b2002c0951baa024c0158dc9000e02e405187532152423486b868d0dae001403281e5066a3e9204ac0d1000d024e3638006805306ac00380a103dd00360d58e0c8017048c33640078016001c6ed8057073a003402c80210261002e0038ddb073a015c00580291ba207f4061800d0132483c6e980cd09f63fb46ec803d01261c7c34886d700ba03f48394093800e376c1ce80cd09f60d2c17a80951bba37940068057241e374c2b4809306c1033604a8ddd1bca001c6ed839d001a015c9078dd30ad200a46e881a5001608fc0fe82af0a4502660038ddb073a024c02b800b0052374411f81fd0186003404c866f0a2902660038ddb09f63a9a04ac0071b01024e0038ddb00ae00346be8de5012637841c88ddd04b64272049cd7d1bca00ac6e480071bb600242df922c800f001c0068099012a024a04cc007001a03b414b8da5019a002c0148dd103fa08fc04c80c30cee00340b3815f1bc237346eb8e67263903f614b8007001a04246d240ed819a002c06180291ba208fc0fe8099030e01646f28677069e376407680fd186e483207ec007001a042c12140ed8052374404c800b03fa08fc0f386dd0e060334061818700b2379433b834f1bb20d446ef8007001a078c6e784571b9a04646e481671bc20e7c7fc8e230bba19842d840cd800e0034049c11901250266281850100b23792049c00b0052374411f81fd018637246eb809309f602646f280590042061c1ca8de1001212dc46590048133024c27d800b005237446e4823f03fa030c0068e01072e050407b866f0806374c6f0839f241d024e6e4800b0052374411f81fd0186024c6f28503072e050422890eb212a1d4c002810d197d024e6e4800b0052374411f81fd001a0164280835308a221ac3d2879f1bba37840048d83113230aa014c25700aa002c006909d1bba024c6ed80290406373c8458dd681270154006839d016e00b40108de30a260d1a014c055001a0d740148de1073e1fbc05b8dd3004201646f285690126) (ReplayFast.packedGroup 6 0x1ece2c6918c8b8b17143d983431e012b3e0b5811a9597028c0598192958b159c23a861f1fb2217c5a9410f821e3b7c0928e808fa71f4c61d499782e605b41c2925a8acf0b3c2b3485b887a37022b3cc0710b6159c4458a1490b728542b38c17132e303460483c105be2cd442d8bb48fff02044f24017802e1ffa3d0c0170f410f4600b83d08fa7005c3e94163802e058a38ac0170e29115e00b8456941f005c8e840fd802e03f2095c01702550bfe00b82fe8053005c01449a9802e2d9a4cec0171ca116ee00b85ba92eb005c76542d9802e0b6242bc01710ad22ce00b8af48927005c24943bb802e0eea145c01705151cce00b8732851b005c14648af802e483a454c0172445225600b8e248e23005c38845c1802e1702136c01704d902de00b80b6806b005c01a488d802e3f1a3b1c763037121ce3b587628acf0ed46038a1510e6159c445c61b0af921ce6078567142a186c238885e8acf285423b8a151812159c6078ced182e0f043138c150a7a190c606885b1669159e50a8017181e217c3058b910acd217e7fe82a9010d1496805852490bb16341b584691db5055e00b808b23ae210442b815690b7022c7684827838614bc755432f802e45e42da86050c0e19cc19783b102f6094c87c4823811621040ab835d1aa5207e23b89049037166c04582368edf1a143b785e28feb305429e8c1680ab157c02a47c38a8a14ac567402f805e44923dfc0171a1a47fc1b58589058a160c1dc90048aef15dc1628d0c8aef16341b5803b0b0613548a44517a3fe184c226c46906d600ec162845e863b119424686130c1a116c2bb809c822311942da858923ce0272080c61901ef005c28b40af864a0fba056c017091a49a43e9809c81571714130409d891a19ca02bc469225d01562c487be80a712342604025863a0ce2011c0db0231005e7ca881f0156008c00b810101f6064440d8e83004a1fd402b40258156207c00b8023089a015c08080fb11fe01543e185ed01ee0acc012861b015e02b404e8053115e208c983885b112a04440e1899d021a09ec0fe8e929037207c05580170046015c08080fb03221f0c07b80251dd24bac411410181ee22343e1805701ee207c22682b3020222cc41188a910b51fd607b881f089a0acc96f41019d6603dc012805312ea208a02ac7c3103e113402b82b30156008c00b86510c721fd4080882700aa217c07989a88feb11343e186510c1e02ac0118017020a21cc07d837f11fd01563e1881f089a015c15980ab004a01540298023002e0f54209810116f622cc0c888872562206c70c47c380ae03dc40f844d056602ac02a80530046005c21b864f0f86222c565930710b60404079810d19c5015e02b8f9510ba02aa02bc0f70156113421b8056804b03dc01284770fe9015e02b87c28a0b132428249c385ee0c62459c81f00a602541788b7a8e73140c7ce444d941e113439c89c3103e008c00b82bb020222cc0c88e6a941f3e5439c89c300a6008c00b84a108820aec08080948e731ce42cd8f071cd5270e164881e935f11e424c498d9e6607e47ad48e79be2073a255c1df0a6a12aa454c10d11cd009600b802511520732460c89b010122a600b802523464c3242ec81f002e014c04a8023131a024a02bce7d01ee223440f809d00ae014c0118017020202ac459809501e6064488d88c0904f209c454899d10b926a602a8eb31c85267640f805500a6008c00b810d1d523acc741898d832203ea4c4c4672409261e5078e4e92eb04a409281f91c1d239e02a80531ce63ac2470c1f91d41237e2cc8f069197022c08a408f811e017a460ce131caa100c72c48bb87d6252a459c0530d763e5244cc6390ca91ebe0c687ae8fab163c3ea92008a13142444c8d330a8e325a44cc53b0a5e323a284cad5161214b458844d3898a151c28441ab89a606ac279486b83861514794484794be294c2438a769057187c6768dc09007200c14e882b191a153c58348039006328469c8b189007200c415854115a920ce2cb92fe90631adc383831a904b11b41fb47ff9f8e0fd23f7c59f162d0f4630c83d1079e00d23e9c45709811f2645d88b309ed14263ad876709ce07e428441178e4e045a3e2c059074e32c23dec04903a51ede12e8ee48f4b086488c423180e208c442347a180ea37d23cfc5f301a245dc1d081108f3b027c05983bc8f2b336c68f477988fe11ec63a4753a05647fa3a5cf79239a3daa3a4cfb31eca15a47d44723891a4aaa085c10b12511c561458bfa8e1f404406c405d80720304093805c8e0703441de46f78d2a440c3f146f584321f02377c36b00051b9e779861310f91b9631586e188fe199a36fc53f22711b765c38f308db7108c82546d98c4a14e432246d5946a14e44e640319dee293a00fc031003e040a368c6d10a8a153c60746d199fe2afa363c05109da4432361c0bb24b11af64d7892a8d733f4c91b40e581ca436a357c9a51a2d02f60ae80bc88af033c22b457d855215f206bc15d01ad1ab63168cc6810f137c04340f989be03e2354c1fd24711a561c7931a87e311b41f841e58c0e07920d9c46f03651a062398fa68cfb11947eb4677817637ba338c2711a1d19be01b8eba8cdb0fe43ff432f8b120cba335c59516f905a60a281688cd3162c8be45f98b123b0a2fbc0691ad907460d681d08ad718b42b545e9a5de)) (q (ReplayFast.packedGroup 6 0x78e05981e3001a06bc277864102ae0c7c50a44ef835e0034059864109de055c0f1c52703c513be0d784ef0bd32d0c4f344ef835e2d2c5a944b18102279a208c59b231906be0d785490a86153c0598527160e078e26680c8839b06ac0e641af99ce02ce0f184cd035e104427784b103c613340d784110a4e13bc77f81bf001a17a42a58aa90c5202cc49945e9899a3bfc0df8bcf0c5202cc4c044ef8a9e152457085271dfe06fc0068ab30c5202cc49c44b198c2152c5634411835e10448148b58882306bc2a7854915450c861498ecc835f06bc4cd81e2835f0c840d7431f85762a6a169d1870a3d06be0f188f91686149c2c8861d0cbe2e0c0d79021059a12c20f1c64110060c7c320880308220b4c0f186d086432a6c00690dc85a72d2c1698b52863f008429385930bd10b9e219842713150b4e2a78543153d0b4606d90e485170c7c7ff400d85be00320acc049009a0562136c4cd25b60bf41d541eb85ce269a064c3231ffd02ce079842b04f5025604089f2801b0b4c08c826d05a6003404a81eb0b32133431f80b3051640b42778b8308161fd41df83c90192152c2a78b58819303242a48a9481932b4c58d8aef15ee0d4c06441eb84da133431f80210a4e2f6c27883ab03d61faa145c599099a11b429380b3109613bc85d83f68193121c39b400d85a60464006826d019216642a7854b05a62d62064c26d0a4e1334169800d0a9e152c6308981194610ac079862301910036169800d023109ee32387910e4e1bc47b482948193191c3c8872709e20c3c1ef400d8c822d7c169883304da133404a8527001a13c42cc8321170609ec909819101922eb2006c2d305a220cc13684cd0c3a190400683010e8900360108051051618fc29389a906521e5400680e711ed1e5631f83aa865303844a54321954615244e642d19f1624ca13dcacd0a922b0204ac2d3012a04620f6c0b1013e09ea064c2d101920bca08cc1190c8220dc5698539192904662a785490a6e2c3a04ac26d099a008429380950b322ea4278811917b61faa08cc26d0a4e133404a859909e20c7c320843919da149c1368095099a3bfc0e58ba90c7e18740108035051626a406f83d101ce2d7c3ca40958c8210fc13684cd0c7e00842938095016640b41d581eb21761fac278865d07ed02ce266863f0042149c7f4832906421f0a04ac2d30c8209b4266863f0a4e20cc5c1902d24260eac0f581cd00a219a40f680b3023202545afc2c9057d0256320843f012a0b2449f47f58c3a008429384f10cba1fd2419c26d0a4e20ca566cab70a9630520f6d02d03d91fae2668329158907b6266863f07560d0c0f687ea91ef10f404a42d384da1acc1694795892a02544ca8f9885a72d7c56687950c8209b45a1859105a60afc293826d11ee2d9a5bece57024e3bd247bc32311ee3bca5b3c0ff1cae267c29c89ca85a7008416882d3134d2b36320826d088216448c64a9b90c60084293845788ae332a4d3c3b9076202da3cac79504d9266e5a189cb0a9e28523e1c3ab03d62b123cacc5506fa37c23a9c9a70846262a136c26d0b6d177e3ca8cfa8b6f177c3e185df0b6e2b32136c7530da2164c1d883b905a60084293826d133602da0f1c1e30a4e332c2ce8a9a9697150c2a28a9495eb027c8584adf8c3e0f2430c4ac58c3e22344d44a9d8b66135465889e494af482c3d348a585b60b7405b449d893a05d4230484b8c7e0eac5d583cb05fa04123dec2330f7a08d2208c84b114a1514635841118b522965648411158d078e0f1854f0a862c2a425c54f0a86109c56f47f582c60fd23a9c641100502b623280ac84cb07ac5d541579006099445281570fea1d4c4f3808101f2102c4d747538ace055c5628265114a1fd43a989e708ea187c897475393ce1e643a8879114ae2d4454e8b4b10961d4c4614a57887a26ba425c62312822d2c7d68b4e8ea70c3c3a94265909628e40ab88a50ace2b143cb884b04ca166c3b78a3684cb2294425856702ae2b143fa8a57146a08648f482611216099252bc7970d0a1e443ab85a31c0e1edc52b484b82ae22943118af5109611d430f865f0b1e2d5e64d84c710d73bb4569484b90962d7c57a84750c3e197c2c7886a90971fd44258b5710d6158c15d8ad1887e3e6a435caf508ea187c3fa8157114a197c6e2856315a20aec435822b2155212e57a84750c3e055c2b385591016212c2e882bb1f3d2bd63fa8af519da1fd457a856308822d7615d8f9a96af242c56b4af5a4ca0b341658492914b200c4524ad78b1e0864130818f04c922960ab87f50ace2b14646878f1fa6188c5198b53114a23ec64548a5912e163c10c818f114a32242fdc26104cb171c45941578ace32441328ca317a62b143c887570c5228f456b8c9915ea2d742fd8fe5245249ac07784c3061e327c65885c908ee055a56bc4c51bce2b5a5aac7970d0a3e823facc0f16422ec43fa8629182a2cd4863878f1fa61c0474c88fb0b3a30441308c129643159c60c4b179bda3ae257ac1c315ad2b9e2df847f090e31a242ec08b08ee0552341c10d0d051dbe2d0876e8ea71d4c42e86130742071a507c19124ca283c24c49af935e39e2411c477104509962b38c9104ca328a562c645218e18a45e943a38b8e4b041d1918e8a4b14948c748c18b0a187c23a88c08b6f14e464445678ace2b1430f85b713cd) (ReplayFast.packedGroup 6 0x26a21e5c589172a094429241bd89b206f21b4c4db06d100961e580248aef02044fb45178f7e15dc28b482b8c3620aa2d8c62d0b612afe21589f095570d3c6d6473385761cca33ec58f03423094038808511661f1430a80f70272480209bd2650cfa04da554c62313ba3bbc5424aa785760bca54dc18b153e152c5cb442ba18e1e4421589e92532279a0f0c64103c1291e15d8822943301cc03b845e934b109c995485f989a217c62948a18b3a22823e4c78f1fa6288c5148e8714410a2606f87c8837b0a240de47d78b161f5a4cdc3a1221d21ce2da87c08857244c21589e884ab0dac0e383a104a91c4621390d084ff149c58e80b2836b00bc0da409b8136029c13f8f0e80ab1c4402a47639f86172a31ec09f1de114962da863d09aa149210fcd05043e3f3a2e5c5cd0b9602da244c17d0911091e9498873067506ee29784c719be1d8a00bc1bb002d06ae2c581f3048e06aa1c5cee102463a7a185c30b0715262e61685d4805b00b41958c22889b161c3098c1a863b123418e844c828734140a1821f8162087c81e4137826e02da4c4d03d05d115fe3da91370afd07de05a81f686eb448c259837508b511864df89c10b4227121e7c41d1f190db609e846b079e0db423046af816a2be2066c0cd0d5d261e8698d0686d30da48bf4099892a026222ecb6f08b9026604c8f9893033be40918ebc819b0334685847b19e91abe0668d2483bb26940ee86af08f633e24b7cf730c8913de2c884f69047158c401882292d70da48a8496995ba11fc56d49539dd61c0a411c441104524e60ef892485030a045b58429129d24ce219842f160102362d985f9011a2e5222bc45710c5237e805922d1c05091e12882470f8116de4588562805716dc0154829892a237a280cf47024a3a8a20dc829083513f627e84ff0a023e4a27ecf4309fa3d322c0cb950f82157a004c0090b0123de805850d1c05237e2df8f9891a323440fc81fd1e3d234679e82031e2922d645a81fd130d22d672181211d5122a67f890f290df08fc4374457a4aa115a19fc357067d075627681d490df030c0fe93308f8716844db47799ee207f47a8834f1ead1bae05080b103291b5e061823f04be1bac34886d718611d263a4833f869e0cfa3b4c39d0e0516fe57385bf0ef2321a3a5c76924d516de43785b6867f3ef47db85691ecd03b62d0833e813303b404c46c9a2a648b461d441b88363e0a343caab021a2b622dbcf0b194502666758d2d090e0262076cce101da026220fcf931e9a14047cf441b869e3e32158cb71056109f68098f0480573b1464f401784fa054419184730b2e2e745fa8049002e3ee4015405388ca014a190d04b21a203bc3e1423780ea01c411b41b9899216ac0dc428fa3a61b248df82452029092e51f8a47066a28aa0ddc3231311045e08b81bb127d045e08b8433083e2d340ddc24b0376245a125c117086628540ddc1171066045c30f84751cea237c20d8156822f045c5de8117016618a4321878f0df60a140dd829a822f0a3c4a98117051e2c7a08bc117051e27f208bc28f016616dc1908bb90b3219243c887270c82237c5d980f3022e09ec1ef81bf061e1d2c12592fe8b6f0a3c0598321177237dc5d9864901e61e4408b90c920622eda190caa7098e070c62f428f86420a3c48b4321851e272c02d8a14851f0c84147893e86430c841478b370d0e2ce2147c28f0c3a16640d4828f09de1ffa190c3210eee0a3a190c28f11be1ffa147c0b3051e0c8431486430f221d5c2db432186420a3c45489ca8b6f16dc4984321851e02cc31486430f221d5c19085b71153016c0ab45b792d63d4c4b743218c52190c3c8875711521dac2db8abe851f22d419080b313ca0a3c31486430f221c9c2c8861d1c56285c77e8e752096119450d428f8c820af414748b99dfa285a147c9170c8210fc1478a18916b0c845d18321107b18742be4321816618a432187910eae0c8450f88b524d50c8605986290c861e443ab88a9107a0c842c28c20907b18a432187910eae22a43b584c7107922a659f8a7324d51d2e5dd8bbf1ef2167c3a5879704121a149478232864302cc31486430f221dac39386f112d6287c14280f3052a0c840df87f9061e17f426b485f9d0e31222dbcb75098e16dc66a428f851e046c681816b16f9212e2648cba907b49ac82c85b7837e0c3c26b41578c82055a284c47710bd08c603a823087cb16dc284432987ca0ca2155c56719210a2e268828a81cb0aac072468187961a020a6c14d07d203fa125cc551a9d07c612581f0906f14e445c46318b162cea282c6310a09135e40d84d7108120ce419842b084e2592419c9670866301a1eec3dd1401106e219841a904733b47cd441b883625a23fac2e305c222a23f5c19108e220f45d647c3861e208a37fc6ff11f51e562d086ac8ea733dc1e38d14815b18f405647378a7a28922efcaf10bbd1b5609f817b08bd1b4609f8460863f1c44110903c83c7009c22f41af81e6258a066c0cd08fe33a208cccc90ea502ce0598119035e2d0c18f41af835e02cc36a41af835e078c18f84ef8c3a3f6218fc0b30b6d078e059854f0a6e27620d7c0b3023202cc0d7831f010106be4f385370a9202cc5cf80b3035e078c18fc4711be216da0f1c537016627ca0d7c537012a02ce05981e309de06bc23a861f001a190473a88d102ad))) (q (q (ReplayFast.packedGroup 6 0x13542fc900b112507662ff8de6839b2b2463781d905a631ac2b384c7038631d428d8c730aaa0b4c6358c6f098e070c2b38c750a360734639451b81663a3a0e6c1cd261e3022169c1cd0c7e07642668c550aa2461c28d41cd83b2147462a85910aa223e40288c0919960734169451d83b231ac2068c730aaa30246658b4c83b330246388c6f03b22d3437f8bc5050a14746358567098e070c7a98c750eaa1d6c2d0862f145a3f4c3c186630e960efc222847923e6319a28ec51d18e637141678c748a3b166426686391ec2154c2ef87190a3a37ac05a91ae8dff0b2460441d9981231c46378527016615046398c6b25060acc31c84cd18722f1428e8c75050a076431786ff053115162b38c7518e62b2463585450bba055c2b190c70f2e1a1439b859d0b4616846368c6f09aa18fc28d900b231e163c5a647378a9617820e5c1cb039200d239ac735040e07f47ac47359ef6080479d46dd94e62cfa2efc5531dfd10360108116880f1b742ef8cf087a70d1c6ff436988ee239a12ac58d04a90cde30582c684170f043158481081a1ab4105898f0f4e1ea43d687270e6a1d448e18407094e01143c083371061070630e8517099e1bd410c832706d20a3412d9201207a07047e783d28e6702cc32247318f221e3c3a08fd311411b8e286922c8dc31ad43868403072a410c358402f805e403236ec5df130d0dce1b991e28d731ae43e6820303fa3a42092c129187a049470843b387662dea35cc7cd07fa238474946ab816a43f233dc939122918c671d81291169172e0b680b68b5f18ec32a45879caa0d3c729456f8742176227cc32309f115b6235845c8a871e2417942138c1e084a1d6c3ad0d5508560068700837b08540de452b931630ea188c47f062114963098ead1119134e23f904d2095122623488b08847105446243e58c363f621e2c36b0c610ede267800886cb1cc4825434589020d120f2c1e51fda13c21a2c4a51a963d72032c34500ca15b2189c77d091212b215ecec709a61caa15cc96915c90abe0e1892e853b044c2e9428f8b56149213cc5290efe48da109c6130c2e2d12105ca570d59071e8ff81c70076343457a81750f41078600c802c82b316d4339817b134d026e010811700aa11dc04d815901161e940c5c1331ce9056604d8021022e190426f81590a4e02341f2415980aa00840ac90770a11056602a86410042026c1da847711820af40f083b5228a339c2d740f99d3a2a4204dc021022e163402a84770c82137c109818b0116026c1058563053a41dc7f891d702aa056406e80f70dba03e2095c08b08ee475c09581548317008426f818b0c82073c15e82790ac63ca47b782032075084e01081170b1a015432084df05723c1c411420b9036232c1098f30831309ec079893e812f163423b8eb703110086010809683cf0dfc0d44101911a040204bc0970c3e142402a412b81ba252a04bc05508ee04ac04b82ef2522232c7ec82c5035a079c8d14163834a058a0c6cf7f12962fd207cd291119606b48d6409780aa04ac32080f9012e022c23b815504e20b14948412b825603e404080548257190407c812b012d06261b5868a8257163402a8641206a161c1058189031a04aa105c58d206a161c166820b01461cca105c2cd0b0e1634095c8b302563eba0e2caab1b6503e607c805524ca0edc1d782d881f30ed402a864109be03e42b181c51fb103e61da805509be03e42058157084e26bc5b640f980aa03e41da80550c82137c23b912f0ac6071615d8da8834b00cc76e409789be291a038c18f1165015e10c818e80ab015403880570e6d01c602b8117153a015429580571441015602b811700aa27940558071055e2882038c58d04320684044808306d201c4146903d0fea172c1b2858280ab015c08b8055145228940d289e50b3a168c1308a2080ab015c08b864109be025c0e29179043204c48bd82e306ca01520e2c20b00ae071451480571436287423f8e788417015c0e281171492025a0e2c057022e025c23782191cea2e943058988838308644c4409793ca015e02b80218a86008426f815707620ee4459405780ae11cc30f8ffd0dc1015e3b78057012e131c50086291dda273a04bc4c7084618a414286451fca30fc3c881c503820c4c3b5878523a60f0c1e2867b051e1b8c38f835f012e0e4c105856e8847131c5038423125a317a02bc2cf00ae11bc32089fb0b36197c07f80310d7124b60e189c88edf1b842cd918d0dc21dbc02b82cf15111dbe16780570ede292450986290c8a1e443938a4f14d629dc80c892c949311a45c485168edf166c2378e170cbe181c4d446e180ae0b3c4fd46b98576356a02bc6e1218e1e443ab926b037e1ae43cb859b0ede015c5548a31a4aa19ac04183b111651b8602b86b90dc22a1431184df0822055c5248e970386276a370c057218e1e441da8a7119ce29242119299146d1ae655f90c70f2e1a1435c8fa113ed1ae602b89f488571674130405780ae10ac2c6918d218e1e3c7e987910e4e188c52f86e114861ae45184a5f94be28bc520842d2531228676488a125292afe26f8ce7157d145e1b580590c26145a215c58d231a385c237912f0c0e10ac4d4c2190f8a0f8e8f488b280af015c3048607038e47fc2ce83e28b93086413085c913111efe10c82a08d730c543884525a3961ae43aa44db89aa) (ReplayFast.packedGroup 6 0x1e46f984a1001e12fc2598ee31e9205842f880370f961b2a03cc0690046010c6c78d1b0b36448a021c0791e82010c6f9814b1dc6052476c815d004612840078d8f007a03040c286cd0d22017c1aa8d5f1e8d01e60218df30046363c1c481a8808701e477180431e82008c6c7807b1e8e0dfc891407b806e02ec6c7837f00f63fbc34f8f490d9e1f6a03cc1451db201e46558ea280f301e401b80bb2299035e7a682411e71010e05d8023025e3d1c06b8ea30086128400784bf03a1035e0978f470046128400780db21ca3d2425f8ee302c20614366869101ae19da097c043001e0d543c6407980f204ba0e8cee322b209220bcc0db1499018e00780630cee227482090ad1be5008e011843b1e8e008c19e417787f20ff47a482d11d4501f6746868e808f003c24a89951e9100968728f488047008c0128f4302d2363c19c860f0c2e387a012c023004a3d1c0238f4111d601f2023c0471dc6008c7a383d5001e0dc41918f4505f605dc1a8856703fe0f1c7a4414d86a205320bbc3711e8a0c8c0238ee300463d1c1ea8ea306a20ff417d800f0ace07fc3f186f71e921c4c221839f0936142c0ba80d91db1011e011804702d30dfc8c6414d9e7e19da023cf47001e3d04475900102d232ac7a48ed91d460fec387866c804711cc1ea800f07d63d0401e8023008e3d0c94589c30e161a5c33b805f1be6030c8358f38808f0e7402340239e8201a46c78ee300460d5c9458f4b073a4ce203ecfeb1e860d340b283fd07f23a8c7a4817903f5008e060803d001e017c347870713860c647a182f51fd5003e0118ee3001e05da023cce71e09003e0118ee300d212fc00781951b1e05ac75181211c7a05348b9879c801f008c77184bf008e37cc01b80bb00d201f41de838d073a0e6c1d084771e863d147a6807b05f61a7434c90a70e0a003c1b08f4b0aca020427785b680fb011c6f980370176008c77185dd00fa04ec2f98f4d1e72090403d86a10dda098a03ecf4b00fa0d5c1a98f410253461c7a1407d808e37cc01b80bb1b1e11dc03d869d0d2201f48ba8f3881f703fc07d80e107dd011e1c280231dc6011c0a780b8808f008c771806903a2065425f8f470a0204a40238e3c83a3008c0b68ee2808f011c80b41779e8e14040948cab1c79057e06d88ba804705f4184817702fa008a06bc0db11763d0401b928b2016382c7a281e91db103461608f36817f035c76c40b99b1e197a04fc393063501f6354866e80d302e46c780d10196033c79c8df31dc601a401b80bf1e9a027c356801100be1b0c788815f0d521a8c7a1928b00fa074434d8f3706e208f47a2838f0d4d1a8e05f8f4d01a23ce40658df3013e1ab436186e30d51057e0b0815f1e923d1c1aa83511e82452c7a143998bde3b621c9c4df0acd057e0b08f7d1e91027e0678ee3013e008a05fc0cb1be600dc0678ee30172057c1cc8f49017e4a2c356805f0612049c1688e3c817f1b4c7a383991e92057c7a080d11e72032c6f980a3013e0d0c5b4900b05ea110c7a2839306be1b0435180be8733033c7718161019637cc1cc80d11e7209040af919f1e81008e184812700451b4e05c80cb1be6033c771815f1e8200dc1aa918103451ab6347869b019637cc01b80b900f50e5e1628f3682bf461c7a1839701a23ce412080cb1be601a405c815f0d4e1a6c03e4023804638f20afc0cf1dc605740af8ed91c163a8a31dcd610cbd019626380648bb317447cf4523827a1f5226ec00d1cf1136e04b8080878f05e45c743b78c76155c641435b8bb21d8c2ea42ff9a6e136a02bcc4b00ae2a0a096c2cf04e2332c1d088b30bb6032c3d24057859e2e84096859511fa0bfc66583a11166015c2ed42ff8a4604b2133c211046904b669e8ba105922ff416582cf1a7e18bc0968d3302c634ec1ad88fb0f561a1458889a1192d058e2cc8219076d04b61678d3f059634f45d082c917fa23f426f82670b1e086400486130c2a181c30684dd058e04b41e3859d0b062a0c0d4867d027a04e469182ff02c634243698ea519990f1e26182cf1a7e0b245fe862f0cca1e9c3ab8de71621099e69e82cf1a7e0b245fe862f1a7623ec3d387571ea62c42001c9d715fa2ba438c8b0715fa2ba424083e504ce1e54356905f160a1674581800306ba0dac57983c711ad099e5848ae915fa1ea43c982668e33106449b47018182421237fc95b136626c47b189b68d731f9c51545ff8d7223422e4c48121421ab20f4c2f903d2348403d4545803a3932198c4430929001e220800684b3151465082590662055a26dc4cf064e187428b8219196201644b5828d1f6248044d4903d0b923f3c26d454594720964646851d8c3614221d5c6550c72157212ccd371471050626685530c720eac6f580b504b20d0c7b0402b80560502198c331191a159c6518b590b1e003431186450f1e3f4c3df886a8663159c651862316ae32320b2cb4d02ca31ac2778a2c839b0b7c0e0416582ca137c2b38c7518da07346378ac9038614bc14741cd98122b240e181cd18e2137c4478b4d0363162410c82710ce21ef40d889a8839b137c2b38c7502ca31b42ee8545066215740ef930f1789059628e8c6b02ca186c2848a2c82cb14740b2854518e1059628e856718ea07342ce85b302ca31cc059870082cb40fc1da81650875147669b8a2c839b07341308b4c85a7)) (q (ReplayFast.packedGroup 6 0xb62348df10059020e6678b9a805b020c2c9846900590246157894881070ee41d888b3012202f42c980830172279205ec59308d20dac226829f0b0604fc2dc89a6805b00643fe802c817304f419b8c2e812311a42c9809106d6020c05c865f004e05ec3058d05043601d44d340b988b2009a048c59308d2197c304846908b61b4403a83b5134e0b845c740838122164c234865f0c121a2c6f887f30a2e1b5468c80830422269a041c1330fe6164c11a808307622294459809f822e289a048c0910b2611a422c83630cbe182c0bd82c7077222ba00fc01f001d02462348a190a2e009c234859307d901962d08064811f3a64471850480fb0e140aa407b8b2e0d9a03cc3c30e6101ce164802080d3437c3e0406385ca07aa030c1df001d017e1e18320809f30145ff859f1805005600a8b14808f339c55d4045808a186c5b18fd9148501160238cbd198a01140108c1e808f2d8c2778a42808b0b2460f404388d6148a01fc6dd007e073c2b182bf1e5100fe54d8b46803f007c02b403984b6027201bce3104063922012c057133e042472b401f9106107a00ac5a30b422c32007c01500463b8c00f8069008a0d0c1838025001e3d240b784b7006e010c0ca4025802a01141a18307069200947a080231dc6007c034835706aa3d2c7a384bf077a1e2c01f400f808a007c71e803900463b8c0078d8f008e19dc6f98383070a43bc80f8062808f05940278f45072200947a082f9003e38f401c800f0d1a1a3c382870706360d7c26f84870ace2612022c39d002900968c38015804a00540118ee302d601a42908192804b008c771801502d6011470a807b01ce046c25f80231dc601a4012819a808b3d1c0118ee3002a05ac00f8d8f0236084c2d781b70269010e7a3801f036e0cf2012c2d50ada011a00acea31e86013c7a2801f1c7a003c01c8045002a00943f14015808a010c00f8e3d00723a8c06a804f1e8a3d0c17d838f00463b8c037800f06a20d4c7a38f4b02763d3402f8f4902ce1ac400a86b70d7e067c38e871706c20d042b292890b5a1a9406180bb1e7237cc1118ed480bf008c7718d8f26863fe2022c0431d46013c7a28f43071e008c771840307fa3d247a3816f096a011419a83531ff240045c78f4b0bba110c330813b00e61a547a680610e4101167a180231dc6013c7a2800f2002110c1c086951be61c7c34886768087007c71e80391d4603540278f451e860bec1c780231dc6003c7a0928b0172010c7a483fd02de3d1c25a9001171e110c34a871f0e12027a021c04522be009638987170a161a5c0478b7e8047007c71e80251be6100434d8022804b363c1c29128804700940278f4500460e440b0806f01821a9a01fc5550871009601f8f411b1e00941ab928b1e960e741a4850d0a223d34107824501a1009601f807d0122007c71e8f41008a008c007805f0d261b3c0218f431fd60094340843a8087003c00f8e3d008a024402f868d0476013c7a2839100d20cb48cd86e109f63a8c03c8f39008602f41d085eb0ade0d6c2b340bd9e9a13f42d28f4b00e60962021c04f1e8a05c4448804280fb3d04011801f1c7a003c7a384a307b20d544bc882512e501e6034823d04823cdc7a68075224d01ce2f985e701ad00fe0118161003e38f4007803f1d4601cc61990990d9a01e4048818280f3008c01f8ea300e6007c71e80d5009e3d141c8816100de003c06086a480e7100c094403f809e3d14011839102c201bc0078d8f007e3b640b8807908861e6c0398701094215f203cd1871e8600fc76c8079009e3d1406080230722058403786a70e3a1a5203cc17100e701cc034823b016e0e847a68245072d00fe060801f1c7a013c7a2802302c2003c223916b0fc1008e0118f47009e3d1400f8e3d007e3d0402283d905f20d5403e8078807f008c7a3803f06a204a201fc381007e37ca011c0231e9202f49458f49073e12cc03483bd004602f47a1837d1b1e0d4c8a28f4a80473d2400f8e3d001e036401c80c100be1a3c34d838100450366060800f003e38f47a08045009e3d1405e8f43071e0bec25980d90d1e017a06cc7070e3a007c71e8045009e3d141af831b0886137c2b38494817f127424a40bd80d2007c01bc3a909660ef41a19153006e11a42e9877b0871013e805804f1be6007c71e83711e820114007928b0f1902e635884030d7e1c5c8af407b81c63852027c37b06f202e2021c01f1c7a05ac0b880bf1dc500fe00f8e3d007e003c3c64037875205ec24b4025897e3b8c00784a1096606140b08f48804710046f9401f804a3d0c1ce801f004a0d0c7a1401f804a3d0c02780370086008c1838105003d01e601e81a2804b013c7a080371e8e010c01184a1001e0d3403c83d508da0fbc07080251d460ff46fc873b0e1a1ad437087e301b23d241cc8f44804b008c03c846d009e00dc1f780e107aa3d0417b8f47069a003c6558ee303fe009203cc04300f237cc03d81791d4501ee01b8f47009e3d041a683fd02c901e601b8f47009e04bc7a0404f806e3d1c00791871e860e046f9804f1e8a05dc0a6404fa30e3d0c01b8f4706a200dc02183811be6461c7a1804f1e8e003c33b868d0d261ad4367873d00f20f5408180db01ba3a8c76c83fd01b101e601b8f470086008c250800f1bf210d475183f901b632ac7a485ef1db202f477140378046) (ReplayFast.packedGroup 6 0x2bb2047c2ef012606b2027c04f06fe0df48a0404f812a06bc32a860f1ff6415c145808f17d6013c5fc84c5156a379c3ae872d02962fcc8e18bdf07de11d4509414b941e284a027c28b1ff6415c0478beb0bba025432a860f1132137c0a58335009e10542078bf3020a2f7a027cf8d245a237c0278f9c811f0a2c04a90570416137c0a581b3011e086c14f41b384160a2c0d786550c1e415c0d9833917a906ce26f814b164a06cc2448be3053a2f82105c5dd04150a7e4f18a0f1651023e82b828b012a086c14f82ab012a086c2ee88991ff6415c165808f02c62fbc5078a0c85572fb45078a08853f177432b861b09be3fd214ec42109a50a2e82b8899012a014c141400380062c2a0fbc347069200cc0fb428391320554133cea7083506de240886302aa05f421140cd83621f1489f8cb0812b03340db8899012a207c4f9426386fa22c2066c61b082203347ec80fe819b06dc0d788991ff61224066420b8756195a066c495019a39620dbc6551132283c0d989f2835f099c0d788990c36267c507881f1fb202520d7c89901de19543079057035e098c0db914700a62b620dbc89920ae0a8c14181b704c606bc32a80ef0c1e22647fd9057001e077c4e783f10e9e29bc24a897b1f32106448841b784c606bc32a80ef0c1e226482b8a0f036e011424082a3001e077c49a86870832082a141c263035e1954077860f1ff60a0c0db826515c90a0e0d788991ff6415c02989e084cb077c01cc89920ae00e2131c1af1132415c07980530359082e58b8f98835f415c0d7820b01e62452105c1af04ce415c50041af8506099c13281af0cae415c30d8a0f04162f545ee804504c62f5c4648fd901f1082e5078265050606bc82b80f312ae082c4ac428384ce226482b8bd901e62572133c6550c1e03bc8a3426581de1954307914720ae09945a08a0084cb195c2ab86550c42226482b8b411392282c5018a0913fe0cd418a82bc835f3fec82b8a131ff6195407790570c1e06dc0d78bde841703cc82b895f09023d742d1821b0f4e1d5c10582931c0d098e2ab8bdd04362f0a124cfab062a3f6449140358c3612244ca802f006a386c0248e08848f0a741a142458ac6157c2d98580847b0b0c2088282847711ec535422389763ed2110c96d0c9e221a10fcb2b00422cc210dc4150689084e2898d6484230a2c0d240178646005c373804d01f703ec1fb41ff83d607ee30d8509122507ae30d8fde82530bfc167812883d307ac4c181e9025a01cc4b241eb83d625fc40f891883d725044b282c912ca08440f5821b042507ae0ff825903d616742d0859f03f6261210dc965042207ac0ff8259035a14d410d4213843e259410982cf1309087e4aa8965042207fc12c81ad03d61ea43b2833b0437060c4be421392aa18bc4b28285042216640ff8259035a07ac8199141030625f4264824703be441c222897708d624620c1c12f030508460ff8259035a159c09689851ea616843aa8fd305922554317866483ff227c0f541fb987225f20f5c9830aca07a42b3812d130a131c28d81c3035907a64a084ef1231075621784290089074607989ce839b25b40d6c1a3126e24c448881ad0346147449b41ad80e624ea0d1cd371221032626780c8833f1cb4301416f958205bc1648ab282df05bc58c829700422c1c69b89dc82df05bc4ee419b800a17120c9c6291fb9061626c8264830713342ef40058b8e00120bcc617043d05de0fe86d682e701440ea417185920aea0b7c61b1fb22a8a0b5cea71f19059e28481619a6e04b20aecc51203105560a689cd0c363f6454a414d95aa2adc0a680730259053654a84ef139904be2a9812e829704b469b89fe82930034863412d96a604b46478155146504b60a48c0f112e0aac09680b3218e28cc0a6860b02ba052c63f82cb059a0eea0aec78f1fa6416c155412d826219042af812c829305740a48bc88297052c155415d94660a5c0ab8c8f02ab186c0a6cfd916a5052e240816482930b2460741458442266c2fa40bd8d5e176c5c880bc82833f0c69b81c0827f0e1c335405f8e4e1d0402f413b8aa20232097c28b028104a627781cc82374c4c2ec40ad856a23d204ec26b04cd00ee267803b035a0f1471490e11959005658a80150fdd014e0ef80398546003a014c039005202b402983c90879014e01487230b9e49a42d38173092500e693480290e46173c249848d08ca05cc22f861b06e500a618e802900a611941da83af0072183c3028374807300e42ea809c822336dc1a78db080530b7c01440a3857e0ac2014c029014605b401492690b81028e088848d08ca0274307802708b500a608d8129091a00a405080a3018e04bc18e852a825f1194097809d23ce166c167803e825f0b3c2ea87a5007d00a60b682cf24d212340978029074e37f40c9412f82da046c09482cf013a183c2d382c503264a4424682cf187600fa094c2cf24d21aac44a411b8d660b3c24684650236117c22d860f00720274162813d22a22b2c2ea411b8236027430785a705c2215a08dc6b30c3a11941d3857508ca3ed42468c2d0b9a0b3c08b8b46821341f482e4103936a070c49d40e78752485a070c5b305a5036e2a98e7e81b311cc16b84370fa6124424940d784a241a411940d19166229408b40c18d72267c19a891c817b0c7c2fa40b9970a13ca00fc2b7003d)))) (q (q (q (ReplayFast.packedGroup 6 0x266215845081230cbc7ec408f80922214048888a8093012404780910092023c04c80190816186c40c88d50f7203cc8288804813301240478019086e1fea048c81911fd023e408804900ce21540478903061a181c3e280718b1e0864038408f90aa0124238806f00da0b3c16682c90596243c436862f1d5e242473a860b07750126024808f01221f74024808f012223640538099116d029e079842520a1026604780490122104442a40918122206404c80a70f8e3c1c3dc40a78132206405388ab1e0e2002053c01900de042421d82c91e0e1fb204cc06f00d646f43a187290c3640642be87b88123186c40c8fe71009023e02488e5119a0b3c47482c910ca22f400c840b00d6121c5c987ce8093012440c884280fb07440d640498092240c408846b059e243c035806f010204f416482cb0f5e21b4317807d121239d40f18d7102f60e944ce407d921e01bc0368eae80932044033836d027a215410c867d240217dc024828c80ef143c550407590ee22240148878809f4954023c07500ee029c0548838807b006487d4037a1c608e201aca2700aa287a017c847090208ea015c415083207a200cc02f08de22c401783af005e00dc237801905da130200cc02f076a00ac82b846f015e3fe400c80ff011d006601783b5007a00ac01a9057008e11bc0578099009e23ac1fb80fb0a8a006406c849f016207b40f785fe809f00bc23780f8807b00dc015802f006a415c23780af01323a9c7f5863902261944884804f122500ae82b802f08de02bc01a803d103e064424c83b50c36079c01586390ca2149c23c9265013206a41c2807d175a05d40488493021e0b5c0fd86fe805702640239057054615748a985ff1cd237fc8ca802a815f2b3c6f684c0807b1ddc01740358eee073a017c02f111600f40578099008e415c19e80350182034c0738e35012a267c35c833503be3cbc0fb8f1481cf08a41018e4e81a7036c3d882291c6903061758036806b00dc82b861b205a073c5c180db0b2e436c01a82f10cbe0ecc0f480c106fa0f4a060c55712a500d681681cf01b60d1c82b8d651706436c04c80c102e600d2017c88b007a02bc04c90571162034c0178651042218e41a38d6501ce33bc060c7351c7618c406040e78ca218e4306803720ae0bc41be82111ffe0f4c6b381e921b60eca017c03d01a602bc01b9057005e036c2768d6505d6026482b8cef1d4e00d619e80e6805f0b3c057803d1116034c2cd8037034a2aec244861b0c9600bc0e980491fd6415c6b390db24a60cf404c8495020a0bc41d98035132a092448d4105846a0944073c779116a07a2069c59b046e1224445803d015e415c30d80d31bda1254804863d020a039c1388ff681cf026402385ff01ce0b62082c1b523f9034e82b80d301b60cf40828107022b09446bb8232820f02644c6899500b616fa082c099008e00dc82b8cef0d920a8c17585fe81a70b3c04c80d32566070c19e86b91e66016c4ca40d381a6070c203833d1ced034e0238e371c6a26542098419008900f605780ff1a6e186c08284771efe026419e824311620244795803d069e3fac797409181a60242082c0ff24263f645c140d380b6034a057c88b020a11cc08388b1015d041e1e484730c36391419c40af8a8a11cc3d9814302f202bc80d410588e60fdc07cc37f228100f6795803720ae340c74d803d11b60bb476f409981f2104404c89c681f3415c0238099139e06b46f487250df627241429260819b08bc87740998c3634dc7ec8509153d011e0238099019a34dc57440cd8a3a026602389d080970cac0258114809f0ecc178804e812b24540798a00811f0ecc4894047808e00e601c891c809f0494468404787ca059402d89448073016c0b24037811e011c0278095035e19543078ffb20ae05bc01b803903be30145f38e57013203fc5078bf109023e648cc9008813304144758098806f023c027816f008e02540d786550c1e226482b80cd141e041407f803700c22f9c4af841317b900de6b28d77006d03360b7805317ce257c20c8bf0811f011c32a860f1132195c82b8557019a023c1da833d07e64b143c382a30be625b2047c08f019a195c2ab8047035e22647fd83b50386099c4148e571e4e23ac6b39212819b011c141408f8cae155c04a8899025a023c57481ad066a10740b5408f876a195c2ab812d012a22647fd9057011e2f945fc895b17da0cd4240841d1f1a454c7cc408f84ca0252023c657011e155c023812d11323fb404a861b019a16544318fe302da11dc45440cd819a266402d8ae8819b073c19a83cf01223c92047c0cd04c6023a066c04f012a226482b805302dd023e0279057165d011e0279057011e011c597804f011e415c02388691ff6301426f80950cae149c32a860d113205bc0e180cd051e3002023c08f09be19543108ffb20ae03e41da82710b2a035c083896d034a011a083caad156a06dc55740f99132195c82b8ffb011e025426284df061e149c30d81cf01f2139c3aa8fd30546041c4b682f3155a2ad486085ed1fe22aba083c5f30cad023e32b8527035e0c3c1428095098a137c02786550c42183c7fd84e326221d543af8fd30df61be448081bf03860a6c0478107199e344c23b8fe2820f2a343a98a0f2331023e08380950caa188430688991ff6199433385ab07fe023c1188a99019a) (ReplayFast.packedGroup 6 0xefc05487910e4e2cdc3fc893e805f18fc2668327200e187414380fb07a208f43bb802e81f707240de402f8c8210e427780a905be00bc52e8a5306221e8a017c4950b3213bc07d8109005e00c473b410989de00bc31380a90f1e3f4c333410788e22852082cfb902a2133430e8ead0a4a1d145624103886207a207dc61d051100ee01d84bc81f300ec83840e98d7601aa073c1c302a9036699b8f8681a70c944464093812601ac006823d1f3503366b28114818f3c3402b40c1886e006205dc5c304d617d2057c0af001102c6079827a815f159c30e8167145d00260048c7c802b04bc69a4009a12e2bea001c1eb261e33bc00a82f30012006420592832626115c00180af018206b2057d283261e00541798d77208208ac05d40039aee003c27f820102de06b4294834b015e000a00ac0090032102c98792832626115c15180b1113a05bc00a81ad018214cc0aa40c195622c4c5758aff021a1a0c2408601081102c600c861b001202c4115865f097602ee8c68f1281634a0c98782a30ca6183422b90411dfe008e0ed816e802b006411181da801300640048023018e00540b684bf0329005601180b125064c3c15180092626186c22b814f019a202c82080150235008e9879283054600246fd82ef0176003c44e8f6f047e097c40486e880134a0c98782f31aee3be4011826904de194c677860d2626115c0588981035a41040ef80e90456258c4af80090b46046a058c0b104d209bc941930f0546194c306845719de0304177898081834c4c0d689bd13764104074822b001226e42d0811a81634a0c98782a3001e22747b78ab115d605dc0868cef1d7902be2e8825b02c5029e11e80b315a10236659808d197201cc60e408d8c362d847ec8a4080eb2a2c54385a1151d01ae03584730c3e3ff44a7406b9256253c2778075132601ac4d6808d137e26d405389c1015e15a436f8982815f022c23b807506ba464c095817d014e27044da897100d626b404689bf015e268c05882cf138902c61068e65033902be04584772326481c194868a814f25c403a835d04e2165423b808b1196464c01b8ee680eb01d4104894f132602344df81ad125613bc4da91bf03861db43ac8e89130501d603a8103014e253a03ac94f00ea029e277892a80eb253c04689bf136a25c40d6892b05920aec03a89c10a821d2c167846080eb1654338827110c61ef411a8147204501ae4b8808d00d624ac4a7819108de232c2cd8fe1011630948eb82690fd604dc28a818c80d725c403a892b08de064403591d680eb073c4a7861d0b3201d2046c92b011a34dc4da408d811a27141678970811b02342c7894e811b02344e089710fbe253c49582190cfa02660c781bf0bf6232402b408d929e06b44b881310592015c4b082bb00a501d60d4892a80df14bc469406d88ee062c948406b882203fc0458ba680cf165c22940498e723e3201dc0490076019c03780b300d6012403780b300da00ec03a80210162052416a890680df01d40248073014e019c01d804900de026447990c70a4e023422886d9105d0266167807480db029c0338075009201b4010809911e6030405783cb08a10306033804900ea01b401088670c5200ec39940af80ce012403a806d0042026447988670c5200ec32285370acd026603a80a700ce01b402480210076431c29380b3011a114429c882e80db01b4037c04900760524033809900e901b60e180490076052403a82cf1075019e05386b30076012403380af08a216ec5a1806d00de229c7e588e880df0124311814900dd01b6024883b029201b2057c6410c4a1b6432381a312660532053c0a7007601243ec8fd1118d029e024803b015e01243138629014e2182057d2670c8a15240aa40a9801a08f4324406f8092191436c852701660234228406d8092273440e882d0c52480a035c06b0c4e22fa035c645009100ee03a803b00da02a401687910e820124039806b00de233c8de8ce7115902a6024807311dd01b60368b43005a339c3c8874100d601bc62787fa80db214c277880e807701d405382cf0f2200ec036804900421e3c7e980a910ce23b447986290432199474c859d1e2e1142054c03b0f2201b4277880d0bba019c094407b82521742036c04900421dac037806d0ae215cc2fe82cf11e6166430e874100d601bc22788dd25ce205a01dc04900421e443b5806f00da00ec2b8807b059e23ca03dcd370fd100ee428806b009200843c8874100de2134267803b10fa21148de87e900f6212201dc7910e8201ac037803b109246f46938844814f0b2403a409985aa23ca03ac83f014e01d4440804900de01b405487910f1e1dac7e980af111215c443f82151d320262057c2df014d02a602480a7001a19143138874814f20fc05380a910f5029e02488590c52045c03a888100d601bc02a853d0c8a1e443a0804310ee46f4208887080eb012405386b310f6026c05387f108e2019c03a883f101604cc1d887a500fe229203ac0a70d6621ec25087f1009201ac037887f23a620fc3b687710b0a1e4c3a38871029246f403a40a7815e02a4053887a815f0124057887f016602c443d87f109de0202058d26b109e474a057c8790fe20124054887b013620fc16f8043111221dc23f84dc815334dc3f840a783862082047c2190b1e480422a92750b05012604780490fe1)) (q (ReplayFast.packedGroup 6 0x21407680910052009c037804f036101be01480910c36021432f8027025a0554297806f037e18ac8e587551fa603dc1438107011e03f207bc6fb208a2ec2037c1550052009c096808509f6024430d80f700de28543aa8d4725ce3f4c07ecc0d0dca302a07bc029003209c4338924b04410216014861b010903b61678b350ace13bc1678a1481d700a430d8167142902662a08154812300a430d859b010b059c4f340818c5603b2014c029010202142c4858f0b160c5c0ab4085805203ac04280a90f1e3f4c3c88757020603f43308099010200a45f482191a6e04b4042807f03420a840df800d09c9021604c8d37012200a203fc07f010a0a1c45292010f8a04e407b4103805203f4311809901022cd4039812d0fae2d4408d8b4f08fe3f3404c8081166a00a4039812d0fae040c5a8411b81322cd4014807306ce04b207ec09901d634dc59040eb813200a40398160813300a40408a1513ce1fdc03982c9025a01c4094408180520264040840d01af0b2450a40998052020420680a90f221dac3ab80b30132131c82c926b061e06fc26b8086813300a4040840d0592304a040c12d010212c404c84ef146d026604c8a15059e28f40968029010212c404c8a1502260964055c0b31b89026604084b109de04b2040c777025900a660b8a3b005209640558d370ace04b46528099193a02044018064813334dc2b38ca5025a00a412c88a316b6086433e858f013102ae1648bd1059e3294317802904b2228c5ad84a902aa04b440184ab0386335c02b8ad7193900a60758b5b0b2a00a46318f07147500a60558567194a00a463d83b5190a11fc0aa8b5b17a20a14317812d0786209c02b8131193a131c5e640ab8bd201c60898141003d00a65ad8c170b2a00a439f8a3a805300a430b8a3b027a11ac34582cb0f5e03f442e402982ca228c23c802d04b202ac014846509163ed4652812d0c5a199c3d3875702aa3d4c64e8071147502ae016817b147604f423582cf240211746528c9d04b2168423c81650c5a198c3d483bf0156035c02b84c90ee62f44075c2c9182d035e2cc8ca5193a09642d0847902ca18b433187ab0d0a184c30780eb07520eb428385270bc6097460b82c901ad03ae304917111aa2eba055cca5193a09642d0847902ca18b433187a7100604b40558b5b0eae185c309926b193a1f149008059175e03ac09e85ee8157070c0a64091813604b2012c0ab01220b3c320811b01220b3c0128fc30252279208dc2df006902ae16f80e281230b7c08d809101560b3c320883d007d02ae07182cf0c8234dc055855b0a6241dc154409185be038c04882cf0136038c0128b3e82370b7c08d83b5025604cc23880e310160b3c0558fb50c8204ba099c47101c602ac7da8530825f1564836412b85be026c08d82df01c61f5c1678b3e824b34dc5c0411b859e279416f811b00aa0b3c50f411b859e038c05581ab0c820adc4fe8a2100c2272a078c1a913c9038e1678116804b16d437a802481bb18a43128a0a81a333ec02f8044817b494c2cd823680972aec02540a7804227c2052c3030615028e1dc82d8813b19045ae40939d9e048c78440278aae009c00c848e804f39bc35984730875007e00f86b3017600b424a401f813e044c2cc801f09e63574013809304da184431c863f230e0adc08b8b910a3e16f418f889d1585024e0898093013e166400f80b91aba13cc05d821101460ba41c0809c8147029414680bc8127027c00f8d5d0b3202ec08986b30c3a0a1c0518bdb06020c0c0789155054a2d0c21c809281470b7414390070b32027c05c8d5d09e6044c359861d0396028c163813901d6038c06e80f10e2a0344053811a81a309cc1c082348147027c2cc814509e5024e0cb8092804f027c5d48b71013e2ea48fe809f0b3213cc08980fb09de422c3bd8a26803f2d0c01380bb0226007c35780d10c3a39d405a84cd0c1a1854309809f175216640eb8125057e028c3cd82c7028a41044e54125899a183404f86b30b3219441db83e71faa0514306809f0ca218742668613016a075c359811309a20edc1a383e7142a272c1d08a230e920cfc10083531e9d034630a84cd0c1a184c04f8ba902261acc2cc8ed308c6382c1db80a2803f1854266860d0c3a43d426680bb0c2a176c5c8860d013e044c2cc85f504e607c445280d11322007a05dc09f0b3202ec092861517220b8c4d34125813e357430e837d1ce90476054896e813f027c30e85e706e6380a04fc09f023a02a4277855102260b7c3e4411d8226155c2778a26813f13bc089809f1f86070204fc557022613bc04f411b833203a2089c11304a6495416689a6822b0aec2a141138b3209c411a861d2251043e21d80188213043c613810901363082087cb370c363f6450b41099a6e285a026cab9180e016c4b3404984ee17d2012c0250646009443984cf1f8613dc86f804d023a08743078158804b133c02484f706d20ab4012404986e23342012c049059e0092024cfc30b6a25d43598438804b1acc16f8fc30b6a25d415b88730b763f140078cd10f6a009402b8ced009100967e185b512ea1acc69b8ced10e63f0c2dd86b305be3f1466887b50b6a190415b800f1f1a3e74281802481f71874266863f050e1864084810f200e03ec292410f8c3a165c1648abc821318fc01782c9047a187426682870c32) (ReplayFast.packedGroup 6 0x37432187910e4e0c3c0168091801243444f44069808604ec0218ce7002a1acc6a680690b3a00947b98669061e1acc88f864700121e443c787271fa60242034c4cf0b2202e40348b1c8123009486880451d922db2047c015057610fc20d405f8c4618a45e040438136008201ac5b50ce500860108b3f0822008400a8641004a045c6108035167e109c02180990012017c3c84021802a023c048802105ce0b3c04c87910e4e25245b28de916e50246010808f059e190400a809100122e6c10f894908663f243c786f30ad62dca048c021011e024426d89f0813341544784091811e0044233865f0792029c3458191027a0dec92d408f81020b3c0108a81002a024401b8081011e02f43208021013200243628803002a10b453e8eb50a2e29ea04cc42d1f81024601b8081004229b2047c02114da353416780211502166c042808d9f820022042c011209102060088fd880df00448b24009802200247ec8509024901961e0819f1bd1018e2a3801480bb14cc00a403b8c46499c3c78fd309061e643a886fb0f2e1a143c886f1085a152c48089a119ca1a2425685a90902064c06a811f0075016600881a880ab188c863878f1fa6120c3cc8751085a069c3448ce5095a16a424280c501f1014e2a6801480a316742d180c6809f00441994041862a005201bc0111fbd00260208a691436247c4f680370012274c00c801514c2070c2058b2708220232004c019140a009c2cc82cf14ce00244e9804714ca16840c185d114c6033402981df0a6a193c7af4047804e0b3c2cc8046808300dc50d880713da0b3c02a8a6100e2010417f8a64808327b401b805514c201c45338a1b059e002450286290aca02cc5aa8644806f0b2450d402992420112008c029076a0042014c037009e004401483b5080a187c30e86590cb607841d486092016010405f404f80a200547c8804e80a300441da861f0c3a196432d81e107c200a4008865b0c120e7c1da8371017e0044014839f0083028c0318d908053004432d861d0c0a186c30f8609002a00a47c88041009e0c3c1b88381076a116c6768db31b7635541ca835305f620ac2f3867300b2101c0ee80a924221e4434c87570e0a41641b0404f838a0d541a88daa808300441da839d00823e4401480150022196c30e86050c3e18248c3804f0bce0d0c339830508b600dc6d69109080e364c18a81fd0571013e048808480833e4400a8011009e187430f8d9f06a2023c6ce82fd076a012c03740298022186c30f8029209e36fa014c0150022187c1aa835106b236bc6da8dc307020e743638815076a355c01481d50fa100de30d861f19d900a6014820303fa35ea014c04f1afe07e46c64011805200dc30e861b0022158c6e080510131004600a8037009e196c30e861b0c3e1964205871b0ac636846c48d790406030c03280811d4e0784020801100ba048c31d8da920ea35aa020c4fb073a013c6d0868d0d1e421c34d8f1b008236546ac82570a32032c1bb8dc7016e36f4120815b236d01960278da104060e0403287d11ab1026600a804f0c36187c32c835506a236ac1c082390501023e02783551b3501be00a861f1a9a2cb2028c39d002a46bc0484037806e00547cb80810c3a0e740d28342806f0144027861d0cb2073c8d18381006d013e037804f230e023a037c04f002a186c30f806f1b6e0d4442d406f8c3e005430d835906a601ba048c35906aa36c2047c0150c36187c09a843d010b36b41ab8dc0810304441a9822c80df10f46d940658cb619646bc8dc1024e048c31d815f1ad5016630e861b03ba026c203404f8c3a186c7c240298c3a186c4014015802a00a40488674802b00540488f070109005600a8297009e01bc606404f811e013c0408b20809f005402782c9180d013e02c8015009e0b24605404f802a035c1648099009e09640568155011e04b42a08064809f013c014903f03d2102c07984d28133013c01480e1002a035c23f80ad009e10ac027890b011e04b400a82590122026410c807f049e08d2056c3170029013e02780ad0029023e00a804f011e02b61648c10811f00a421d80da810b2854040c2c90029016600a82c9011e285200ac029002a006421d80912319005650a8015021211d40489141005100565d88c0d002a30640408085025a2cd4142862f00b209d4056405980b21d0c0478c0b07863c0c33f835d0eaa039c274830f108102b63178b3500b21d643b980e707ae240202cc4c3098e304c021826100b2302c2ce835d14a101960328c12810b13bc59a4081809e2f2c00a8081009e28d40278c5d0052326464080910c364b9c63c815d03d102060488f07010100560278015182200a42b380ad002b0054014801901220204783843a802b00a42b38091002902060278a3480df0b245e3404f815e013c51b815500de16ac05780eb00520b244ff80850032013c07684fb012203340ef800f0c9e0204096802704b214d42e88f5e810301bc2d580af01d60b244ff8085012214bc0dd808104e20962057c0911f4600a2047c091121a00a2029c4fb00a501be0768c1900de03b40278c9f09920244014861b25ce02bc1648f0711fe2f4c6328c87078632ec392901903d101be0768a3c809f013c0768029103e28f2027c04f04b23a643d387570b4602140768091008e04b470387b704f1011e0238128809f))) (q (q (ReplayFast.packedGroup 6 0x2d1a01ec005144d00d60028812805f00144ef402d800a29d2012c005151500860028a8e803f001452d401d800a2842008c00515c5003600280871a6e006a003c52d002900160128007003a004402182c9200e001410c807f05b61e940368f30800b00340088043000a00741648641007e16242af82db009100360088043059216740068215188d004669b8007803e001c00286410022027c2b04011803e1ddc01680150a9e007400f80c9004a001408e87910e4e3534003858f099e19a42bf830f0c82004421c824b1f75007e0068021001a0b2450f40118e220f6c00483bf038d001e4f28007059201a2003c9f7198627ec2ee8005003a00344f88777099e27cc4f78255010a3e02002c00d000e0084143801f003a135431f805f077e02a43c88741000e003401280050b6617e4377835d0022002200fc3b5000b00140038641059200fa002c01d003e0012008c4070891001600e890b09aa18fc02f83bf01521e443a080070c82001400883cd15be11cc0568009005e02f406980350112350c8c94035800e0074006864108f2101c01a8563033500be10b8245030900462c784d50c7e017c1df80a90f321d443c88741001a009408c802f08ee022c008803d0012101c068900300a900f62c78011000a0dac65685f90e06012a017c90b0152145c00680251502101c3d1401f89aa18fc7f0805e800f03ec003401d800e0b24017803d003a007c3ff402f804a00740168073011a13bc08b802f145220dc510408d803a01cc012811701521e3c7e9802f10bd021623f800880e700f43ff402f820a00ba01ec777003b007401e800d13e1007600e8025007a0034540401d807a00740068a7a803b00f4006801d015629f200ec01d08de027200ec03d001a29b403980b31cf211fc00e40738166431c3cb86851f4200f40068a7c807b00f41648042807b00940068c4700de045c05487970d0a00340598c411f42310a016c0731a6e00f4039911f00e60234311802d001211fc047801f010a05ba047c00908fe1bd42ce8f230cf1023601684a1011a002426d89c6811b00b47918fc1005901ce016800d011e0094585808d001a275c0128b0b00e605bc04b80b31b8a2c12047cf23005901ce006806f13ad00f601289e0805b00340168afd006e2a7a016cd370eee2752006c02d0b36024401680370b36463400680731171003604d80a90f2200340c381c313aa026c0548791001a061c0e189cf013602a43c88727005a166c36d803c810b1a2400a4077816e002201ec085001100b603989e5010e00f44f2847109be1904016403d804a2d244f2809b167a1ffc0548d11012e0022019d2652156265c1268492805b029c01f401b94fe2e6401b801b1a3900760168008803712840264017802e0022005c00b007a10dc07f84b3185a12fc17190910925002e01e84b3097e00dc61d800b0742006c05f83852339006e93282d901962eb2005c00b0c6e0b3c16f8990801700f42598c3b086e00dc32786e3001600541148586801700f425984bf0c9e10dc01b803302e6002c3bb832a801700f432784b3187612fc21b801d003601dc5bc800a806730ec31b8033011e38a407286bb00ef02c403b81cc807b0b7c01e40a583fe2522008c011014902fe00880f0817b004408040b9802222a205bc01125cd02c6008879e815f00447fe40ad8022083a053c0111135028e00880de813b004473a409980224af2047c0110605017e008861880ab112c81384a6809b00442be403b996e2d9200bc01125a1001e00b80430c820054003854f009a00ec02a809c8077190402180690076005c00380150576013427687770882106c3b4821316ed01563bb8440809b190415d8015009a005c2058433084e3534507891a800f005400384330359001e03480150146005c01d81bf00d2010c320801502de001c02a8777128619243c886f100be1e643a88045024e12b202fc9011645001e27787770576068c07f81d1000d015601280550c4618a45994055804a02c43bb895100aa251a026c0690086013408b8fc3004a0bfa026c017004a023c01d81bf009a017c0c4408f802e20ca033c01501b20e741234017813201a4021864108e6019c00b8777087d019e19186690ac20c8c33482bb002a23dc04780670835028e2a7854902dd026600880430b2e462201dc0430b2e00ec048c47700f3004432f403b808601a400a803b04fe133c43e8025054e0c3c7e182ff13d226944f5403b808600ec27084f90c8201a42b0403b81c6010c2cb827f00d2190400a89ab061e01e404884270c921e443cb87270d0a00ec8128a5913923efc509403b80860054048842700d219042cb89ab061e09fc07186490f221c9c3bb902507be296400a8a5314ba2744149803a8123005402180910eee3532048c0691496010c00a806901c601e4527827f1d6901e613f80e31a5219143c786fb150a283454489db050a1ddc538803b03f20a62038c469001101a60348043003e02cc6738b43002a1acc6a6807918aa0c3c01680710c9101e60218069003e339c5a180150d66271c6a680b3004a3dcc32187970ece27d44fd89f30372278a038c7910e4e35340484069808601c402184cf19ce00945a180150d6635342c880690a4e154406e86430132089400489e913f601e44f74099802a010c3598ce71a9a01a42a88b430a4e) (ReplayFast.packedGroup 6 0x6432780168023001400781cf0006003407f80190c9e00440098835002a005e1148e38802b00140078003001a03fc00082b3000e006c10390cb1c5d004e002800f0006003407f80010032193c71980071e5900463d8800d8002016c0068037001201bc4a6400d800a02045a08009103e15da005c005001e0acc2bc4001800a00240b78b41000a00240b7802713ae271c00189cf001205bc1388055000601f407f801106fa01040008e4b2422030c00986a080130014001810f0eee001401b805f0012073c0068053002a002c0524015800600ea006c00900062a5a004c00901e6003402f8014801b0014004800f01e606b400180190c9e0acc326859b010222c43dd809500e20f0c00692b3104e267c00b892704320e8c1f14017800a06b40e1801908160104265400d800a003c15980030102025414281ad008e01a4493867b124a14d4319928c8017001400c800f0c9e0acc0018e3901fe340c0c8838a80130024010800d00b600147da801700160204023807100d2276c80c83c313b2212c392400b800a166400c840b001600dc03b83c3209601a4392872f15fe1be4011400b800a0064007864f1f6a166415989d500d2002c0358223095e33bc4ec89e113a2079400e4017800a003c15980811391003600480810042002400280190816005c3fc87270e9a1cac3428037015e01c400280190816016c4ea89d700e612b425285e10bca06040bf847d0019005e1e180168043002404080208047001400c800f0c9e240465a8cba8043001400781ad05660064327840b000603fc48a82850522248c03482a30cf6249429a8e468013001400c800f0566102c0108009035a244c49e8285052234dc4a44009800a0064007800b05661934001805b138e2a645488aa5032211c4032803f098600240a980a3219d008600a804d00b6271a00ac04d1225003e1648015005a000c007899f00fa02540118060801f003c010802d000603fc00a8ea71caa01d44ec4023802a0a8a010c021005a00e2007c02d002a016c16482a30cf6003a010c02d002a2764016802102de271c01688630b2a05b405c4021805a000c03e80ff002a0b3c2ee805d1cb615744e387e513c201ec2d18e5c802b00143bd8015006605ba00ac0052506149c0168003002a0084011802b139d008e00a802d138e00dc4ea4021800a005447a802d13ad005600a80050592070c47a802d000629145048a55004a248a00ac0052506149c00c840b0052008400a8187004500860108015800a00a494188f5059e00b400180ff1c62073c7b680150a1a016c1308e5d0f8626c2010c00500520b2401680190816000c010875d0ebe1cb437c8901052a18041ee4021800a00a447a802d0032102c0018021008a03fc7188037039d00a6016800300be00a401a800500064a0c29388f5005a00f4021802b147d010e00192b2807b001400c840b0b6100d600292830a4e23d400182cf005a2a040158a4e806700b4017c05b125100b60268005006619d2015c0050032102c02088c300471d34189401f86fe0df403c401b840a006a003c00500a6018c08580272565000e0b480050182000c00f800720261bac13e80cf0bda11cc61185ca800f001400c80030c9e00b420b8d270ab9000e0028019261e007c060802f0c1e183431b86390c9a000c003865d00da0fa42788cef05460cc40e79041035a00ac97a808308fe2e2a003c3f500ce15143ba800703e613d48208022805f11cc002801f018200bc673827c805f001400f80c1261e45040218247006a24142cb8ce7015e0ef438181cf0f62028416785d7005e147c01e4043800a4c3c01a80b5073a0e84017851f000a030400f90130b2e339c0578eeb039e1ec401ec887035a05bc0ed838a806b340c85183f4805f00140fa80990c263c72003c0070009007e00f8004804b18d4086828519b21bf414d402183b20a4200ec075090e024a006c24101f1001602c8005001a010a002c057007a0124164800d003a021401a8025000a0084028826f005e17ec02540518092009404280050b1e0034010821900a200f4164801d0c5e12e40df84ea810b00dc0244025807a0214012403f88260d942b54025801a009201ec03f0079015e00682cf007900b62aa80190182193c23988b112a60bcc026827c80573a540908e30803f03040264015802a394a002c081010e001402b8021005a00ac00f4087810200f2042c00500910166208804980920036026800d0b1a0162006c081001900fe040803e802b005472a405f810a017c01b8228810b03bc5d6838500b1017e06080ef010a017c01b804880bf0304236819102a6382c02f4085818205c2015c02b0b91001e0428087000e23044ec4087804e23044eb4085810a018c01388c114f100561a7801480b7016c00a40858a76005203fc357002901d619a801480e714fc00a4009827a0022036c467001101ae232800880d30dbc0c140559fc60012025c4ab0095013e17182e1134e013c8bc82cf0ffe02ec3f9401b840238b2002c037000900462ca838300f1001600d8015022600142ca8055088233b403c8081008603fc02d8011044e0c540df813f1cc5006e16482710036033c553401b84e2045404e4005800a006a028c00500a1017e00280e880af001403a4055800a01aa025c00500ad012600289f88087001435e403f800a)) (q (ReplayFast.packedGroup 2 0x1140058e3b012a00c4317857b00e1001e0028011001e000c00680ff0002002400c864f002a009c66582711462007c0058e3b256603d400380f300823d544378f76802b0004004800d005d0046002800d0012004401389f68027000c00680091495004600680010ec2004403f8005001e073c001800d01fe) (q (ReplayFast.packedGroup 1 0x12000c001122d001e000893e800b00044e5400395260006002800f0006003407f80010032193c159840b0022001c009804f076a332c02a82711462) (ReplayFast.packedGroup 0 0xc040800500b60002001c00300b6001a002c0030102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29072 : (runProg 6 (evenMask 217) (s29072,get4 s29072 0) p29072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h95 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4087 u14 14) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4956 u14 14),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2204,Z5503,Z2204,Z2204⟩,⟨(R u57 Z2947 57),Z7016,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4459 u32 32),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1234 u84 84),(R Z5046 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2407,(R Z5688 u100 100),Z2407,Z2407⟩,⟨Z3326,Z7188,Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4714,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5176 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z5820,Z2623,Z2623⟩,⟨Z3579,Z7465,Z3579,Z3579⟩⟩,⟨⟨Z776,(R (R Z4846 u76 76) u100 100),Z776,Z776⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5286 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2767 u125 125),(R Z6362 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3830,(R Z7741 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4139 u32 32) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R (R Z4986 u14 14) u32 32),Z1103,Z1103⟩,⟨Z2253,(R Z5611 u32 32),Z2253,Z2253⟩,⟨Z3018,Z7065,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4506 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 Z1372 95),(R (R Z5069 u22 22) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2454,(R Z5705 u100 100),Z2454,Z2454⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4744 u14 14) u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1746,(R (R Z5210 u22 22) u100 100),Z1746,Z1746⟩,⟨Z2663,Z5844,Z2663,Z2663⟩,⟨Z3668,Z7520,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R Z4879 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5305 u22 22),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2827,Z6526,Z2827,Z2827⟩,⟨Z3875,Z7799,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4206 u22 22) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z5013 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5639 u32 32),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3071,Z7100,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4602 u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5124 u32 32) u84 84),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R Z2503 u128 128),Z5770,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1791 u3 3),(R (R Z5242 u22 22) u32 32),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2679,Z5869,Z2679,Z2679⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u26 Z873 26),(R Z4901 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2086 57),(R Z5442 u32 32),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2859,Z6694,Z2859,Z2859⟩,⟨(R (R Z3998 u32 32) u76 76),Z7849,(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4335 u107 107),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1205 u22 22),(R Z5030 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2346 u125 125),(R Z5669 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),Z4655,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5154 u84 84),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2576,(R Z5793 u107 107),Z2576,Z2576⟩,⟨Z3519,Z7409,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z4811 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1894 u38 38),(R Z5269 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6162,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3784,(R Z7645 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z928,(R (R Z4920 u14 14) u84 84),Z928,Z928⟩,⟨Z2164,(R Z5473 u107 107),Z2164,Z2164⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6898,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4098 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z4960 u14 14),Z1023,Z1023⟩,⟨Z2212,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2212,Z2212⟩,⟨(R u121 Z2952 121),Z7031,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4467 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1276 121),(R Z5053 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2427,(R Z5693 u100 100),Z2427,Z2427⟩,⟨Z3339,Z7195,Z3339,Z3339⟩⟩,⟨⟨Z499,Z4723,Z499,Z499⟩,⟨(R u65 Z1701 65),(R Z5181 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z5830,Z2637,Z2637⟩,⟨Z3635,Z7471,Z3635,Z3635⟩⟩,⟨⟨Z787,(R Z4861 u76 76),Z787,Z787⟩,⟨(R u102 Z1969 102),(R Z5291 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2800 126),Z6394,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3839,(R Z7747 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4154 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z4990 u14 14) u32 32),Z1114,Z1114⟩,⟨Z2257,(R Z5616 u32 32),Z2257,Z2257⟩,⟨(R u57 Z3022 57),Z7078,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4554 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R (R Z5090 u84 84) u100 100),Z1376,Z1376⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5754 u107 107),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4748 u14 14) u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1758,(R Z5215 u22 22),Z1758,Z1758⟩,⟨Z2667,Z5849,Z2667,Z2667⟩,⟨Z3710,(R Z7529 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z827 1),(R Z4884 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2021 71),(R Z5309 u22 22),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2834,(R Z6562 u28 28),Z2834,Z2834⟩,⟨Z3883,Z7806,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4223 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5017 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5644 u32 32),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7118 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4614 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u57 Z2518 57),Z5777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7270,Z3469,Z3469⟩⟩,⟨⟨Z683,(R (R Z4778 u22 22) u76 76),Z683,Z683⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5246 u22 22) u32 32),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2683,Z6030,Z2683,Z2683⟩,⟨Z3756,(R Z7594 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z4906 u14 14) u84 84),Z897,Z897⟩,⟨(R u121 Z2115 121),(R Z5448 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,Z6884,Z2864,Z2864⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5034 u14 14),Z1210,Z1210⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z5673 u100 100) u107 107),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7151,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4671,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1604 95),(R (R Z5159 u84 84) u107 107),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5797 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3546,Z7419,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1903 102),(R Z5274 u22 22),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2735,Z6218,Z2735,Z2735⟩,⟨Z3801,(R Z7689 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z4927 u14 14) u22 22),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2175,(R Z5479 u107 107),Z2175,Z2175⟩,⟨Z2911,Z6909,Z2911,Z2911⟩,(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4115 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1051 93),(R Z4964 u14 14),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2245,(R (R Z5593 u32 32) u100 100),Z2245,Z2245⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4482 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5058 u22 22) u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2437,(R Z5697 u100 100),Z2437,Z2437⟩,⟨Z3353,Z7202,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1714,(R Z5185 u84 84),Z1714,Z1714⟩,⟨Z2647,Z5834,Z2647,Z2647⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z800,(R Z4865 u76 76),Z800,Z800⟩,⟨(R u7 Z1992 7),(R Z5296 u22 22),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6422,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,(R Z7752 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z4995 u14 14) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2261,(R Z5626 u32 32),Z2261,Z2261⟩,⟨(R u57 Z3032 57),(R Z7085 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4571,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z5097 u84 84),Z1391,Z1391⟩,⟨(R u104 Z2482 104),(R Z5759 u107 107),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3413,Z7244,Z3413,Z3413⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4755 u32 32) u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1770,(R Z5220 u22 22),Z1770,Z1770⟩,⟨Z2671,Z5854,Z2671,Z2671⟩,⟨Z3716,Z7550,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R Z4890 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5431 u32 32) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2850,Z6622,Z2850,Z2850⟩,⟨(R Z3899 u14 14),Z7815,(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4239 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R Z5021 u14 14) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2321 u61 61),(R Z5649 u32 32),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3118 u128 128),Z7126,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4631,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 Z1584 95),(R (R Z5134 u84 84) u100 100),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u121 Z2541 121),Z5784,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3489,Z7276,Z3489,Z3489⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4783 u22 22) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u4 Z1827 4),(R (R Z5251 u22 22) u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z6062 u28 28),Z2693,Z2693⟩,⟨Z3762,Z7608,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4912 u14 14) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),(R Z5452 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2872,Z6888,Z2872,Z2872⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4431 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1223,(R Z5038 u14 14),Z1223,Z1223⟩,⟨(R u126 Z2390 126),(R (R Z5677 u100 100) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u95 Z3257 95),Z7156,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u26 Z450 26),Z4688,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1649,(R Z5165 u84 84),Z1649,Z1649⟩,⟨Z2607,(R Z5806 u107 107),Z2607,Z2607⟩,⟨Z3564,(R Z7445 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4836 u32 32) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5278 u22 22) u107 107),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6270,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3808,Z7705,Z3808,Z3808⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4931 u14 14) u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2185,Z5491,Z2185,Z2185⟩,⟨(R u104 Z2920 104),Z6939,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4123 u22 22) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1058 93),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2249,(R (R Z5597 u32 32) u100 100),Z2249,Z2249⟩,⟨(R (R u121 Z2964 121) u125 125),Z7049,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4494 u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5064 u22 22) u84 84) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2450 u107 107),(R Z5701 u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4739 u14 14) u76 76) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1734 u38 38),(R Z5190 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z5838,Z2658,Z2658⟩,⟨Z3656,Z7500,Z3656,Z3656⟩⟩,⟨⟨Z808,(R (R Z4870 u76 76) u107 107),Z808,Z808⟩,⟨(R u7 Z1997 7),(R Z5301 u22 22),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z6486,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7763 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4184 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1128 u94 94),(R (R Z4999 u14 14) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5631 u32 32),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z3046 121),Z7093,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R Z4590 u107 107),Z334,Z334⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5117 u32 32) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 Z2491 104),Z5766,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4765 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1787 u3 3),(R (R (R Z5238 u22 22) u32 32) u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2675,Z5860,Z2675,Z2675⟩,⟨Z3724,(R Z7578 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u65 Z854 65),(R Z4894 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5437 u32 32),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2855,Z6650,Z2855,Z2855⟩,⟨(R (R Z3975 u14 14) u76 76),Z7827,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4319 u32 32),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u71 Z1174 71),(R (R Z5026 u14 14) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z5665 u100 100),Z2336,Z2336⟩,⟨(R u126 Z3204 126),(R Z7134 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1589 95),(R (R Z5148 u84 84) u107 107),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2548 121),Z5788,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z704 u94 94),(R Z4806 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u4 Z1838 4),(R (R Z5255 u22 22) u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u100 100),Z6094,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3778,Z7616,Z3778,Z3778⟩⟩,⟨⟨Z917,(R (R Z4916 u14 14) u84 84),Z917,Z917⟩,⟨Z2151,Z5468,Z2151,Z2151⟩,⟨Z2876,Z6893,Z2876,Z2876⟩,(R Z4039 u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4443 u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1230 u84 84),(R Z5042 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2401,(R Z5682 u100 100),Z2401,Z2401⟩,⟨Z3319,Z7168,Z3319,Z3319⟩⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨(R u1 Z1666 1),(R Z5170 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,(R Z5816 u107 107),Z2612,Z2612⟩,⟨Z3570,(R Z7451 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4842 u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1959 102),(R (R Z5282 u22 22) u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2758,Z6342,Z2758,Z2758⟩,⟨Z3825,Z7714,Z3825,Z3825⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4935 u14 14) u22 22),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2194,Z5498,Z2194,Z2194⟩,⟨(R u57 Z2940 57),(R Z6994 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4082 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4090 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z4957 u14 14) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2207,Z5505,Z2207,Z2207⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7018,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4462 u32 32),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1235,(R Z5049 u14 14),Z1235,Z1235⟩,⟨Z2409,(R Z5689 u100 100),Z2409,Z2409⟩,⟨Z3333,Z7189,Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),Z4715,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1695 65),(R Z5178 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z5821,Z2632,Z2632⟩,⟨Z3613,Z7466,Z3613,Z3613⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4847 u76 76) u100 100),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5288 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2769 u125 125),Z6370,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3833,(R Z7744 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u84 84) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z4987 u14 14) u32 32),Z1105,Z1105⟩,⟨Z2254,(R Z5613 u32 32),Z2254,Z2254⟩,⟨(R u57 Z3019 57),(R Z7072 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4508 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 Z1373 95),(R (R Z5070 u22 22) u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2461,(R Z5706 u100 100),Z2461,Z2461⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4745 u14 14) u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u102 Z1755 102),(R Z5212 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2664,Z5845,Z2664,Z2664⟩,⟨Z3670,(R Z7523 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z817 1),(R Z4881 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2016 71),(R Z5306 u22 22),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,(R Z6538 u28 28),Z2830,Z2830⟩,⟨Z3880,Z7800,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4214 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z5014 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z5640 u32 32),Z2295,Z2295⟩,⟨(R (R Z3092 u58 58) u64 64),Z7103,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4603 u107 107),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5125 u32 32) u84 84),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2507,Z5771,Z2507,Z2507⟩,⟨Z3443,Z7266,Z3443,Z3443⟩⟩,⟨⟨Z647,(R (R Z4774 u22 22) u76 76),Z647,Z647⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5243 u22 22) u32 32),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2680,Z5870,Z2680,Z2680⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u26 Z879 26),(R Z4902 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2089 57),(R Z5444 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2860,Z6702,Z2860,Z2860⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4342,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5031 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2347 u125 125),(R Z5670 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7148,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5155 u84 84),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5794 u107 107),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3521,(R Z7413 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z4812 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1899 102),(R Z5270 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6194 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3786,(R Z7650 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4922 u14 14) u22 22),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2166,(R Z5474 u107 107),Z2166,Z2166⟩,⟨(R (R Z2900 u54 54) u64 64),Z6899,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4103 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4961 u14 14),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2242,(R (R Z5590 u32 32) u100 100),Z2242,Z2242⟩,⟨(R u121 Z2953 121),Z7032,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4474 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u121 Z1277 121),(R Z5054 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,(R Z5694 u100 100),Z2429,Z2429⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩,⟨⟨Z500,Z4724,Z500,Z500⟩,⟨(R u65 Z1703 65),(R Z5182 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z5831,Z2642,Z2642⟩,⟨Z3641,Z7472,Z3641,Z3641⟩⟩,⟨⟨Z788,(R Z4862 u76 76),Z788,Z788⟩,⟨(R u102 Z1975 102),(R Z5292 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u126 Z2803 126),Z6398,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3840,(R Z7748 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4162 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R (R Z4992 u14 14) u100 100),Z1115,Z1115⟩,⟨Z2258,(R (R Z5617 u32 32) u107 107),Z2258,Z2258⟩,⟨(R u57 Z3029 57),Z7079,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4555 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 Z1379 95),(R Z5092 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5755 u107 107),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3386,Z7224,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4749 u14 14) u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u100 100),(R Z5216 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z5850,Z2668,Z2668⟩,⟨Z3712,Z7542,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R Z4885 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R Z5310 u22 22),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,Z6602,Z2836,Z2836⟩,⟨Z3884,Z7812,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4230 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5018 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5645 u32 32),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3106,Z7120,Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4618 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z5130 u84 84) u100 100),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u57 Z2525 57),Z5780,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3470,Z7272,Z3470,Z3470⟩⟩,⟨⟨Z689,(R (R Z4780 u22 22) u76 76),Z689,Z689⟩,⟨(R Z1817 u107 107),(R (R Z5248 u22 22) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2684,Z6038,Z2684,Z2684⟩,⟨Z3757,(R Z7595 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z909,(R (R (R Z4908 u14 14) u32 32) u84 84),Z909,Z909⟩,⟨(R u121 Z2117 121),(R Z5449 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2865,Z6885,Z2865,Z2865⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,(R Z5035 u14 14),Z1212,Z1212⟩,⟨(R u126 Z2384 126),(R (R Z5674 u100 100) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3254,Z7152,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),Z4675,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1637 95),(R (R Z5160 u84 84) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5799 u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4832 u32 32) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1905 102),(R Z5275 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2738,Z6226,Z2738,Z2738⟩,⟨Z3803,(R Z7690 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z958,(R (R (R Z4928 u14 14) u22 22) u107 107),Z958,Z958⟩,⟨Z2177,(R Z5480 u107 107),Z2177,Z2177⟩,⟨(R u104 Z2914 104),Z6910,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4056 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4116 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1053,(R Z4965 u14 14),Z1053,Z1053⟩,⟨Z2246,(R (R Z5594 u32 32) u100 100),Z2246,Z2246⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2441,(R Z5698 u100 100),Z2441,Z2441⟩,⟨Z3355,Z7204,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1720,(R Z5186 u84 84),Z1720,Z1720⟩,⟨Z2649,Z5835,Z2649,Z2649⟩,⟨Z3647,Z7494,Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R Z4866 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1993 7),(R Z5297 u22 22),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6434,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3860,(R Z7753 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4176 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R Z4996 u14 14) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2262,(R Z5628 u32 32),Z2262,Z2262⟩,⟨(R u57 Z3033 57),Z7087,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4574,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R Z5099 u84 84),Z1427,Z1427⟩,⟨(R u104 Z2485 104),Z5762,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3415,Z7245,Z3415,Z3415⟩⟩,⟨⟨Z626,(R (R (R Z4756 u76 76) u84 84) u100 100),Z626,Z626⟩,⟨Z1771,(R Z5221 u22 22),Z1771,Z1771⟩,⟨Z2672,Z5855,Z2672,Z2672⟩,⟨Z3718,Z7561,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z849 65),(R Z4891 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2064 104),(R Z5433 u32 32),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2852,Z6638,Z2852,Z2852⟩,⟨(R Z3939 u107 107),Z7817,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4243 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5022 u14 14) u107 107),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2323,(R Z5651 u32 32),Z2323,Z2323⟩,⟨(R Z3119 u128 128),(R Z7129 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z387,Z4634,Z387,Z387⟩,⟨(R u95 Z1585 95),(R (R Z5135 u84 84) u100 100),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u121 Z2542 121),Z5785,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3498,Z7287,Z3498,Z3498⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4800 u32 32) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u4 Z1828 4),(R (R Z5252 u22 22) u100 100),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,Z6074,Z2694,Z2694⟩,⟨Z3763,Z7609,Z3763,Z3763⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4913 u14 14) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2131 u107 107),(R Z5453 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2873,Z6889,Z2873,Z2873⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4434 u32 32) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1224,(R Z5039 u14 14),Z1224,Z1224⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z5678 u100 100) u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7157,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),Z4691,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5166 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2608,(R Z5808 u107 107),Z2608,Z2608⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4839 u76 76) u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5279 u22 22) u107 107),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6294,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3818,Z7708,Z3818,Z3818⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4932 u14 14) u22 22),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2186,Z5493,Z2186,Z2186⟩,⟨(R u104 Z2923 104),(R Z6961 u28 28),(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4072 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1060 93),(R (R Z4983 u14 14) u32 32),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2250,(R (R Z5608 u32 32) u107 107),Z2250,Z2250⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7050,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4495 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5065 u22 22) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2451,(R Z5702 u100 100),Z2451,Z2451⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4741 u14 14) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1735 u38 38),(R Z5191 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,Z5840,Z2660,Z2660⟩,⟨Z3661,(R Z7512 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4874 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5302 u22 22),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6502,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3864,(R Z7764 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4187 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z5000 u14 14) u100 100),Z1129,Z1129⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5634 u32 32),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3048 121),Z7096,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4594 u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5119 u32 32) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2493,Z5767,Z2493,Z2493⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z632,(R (R Z4766 u76 76) u84 84),Z632,Z632⟩,⟨(R Z1788 u3 3),(R (R Z5239 u22 22) u32 32),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2676,Z5864,Z2676,Z2676⟩,⟨Z3725,Z7581,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z856 65),(R Z4895 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2076 104),(R Z5438 u32 32),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2856,Z6658,Z2856,Z2856⟩,⟨(R (R Z3976 u14 14) u76 76),Z7828,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4322 u100 100),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5027 u14 14) u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2342 u125 125),(R Z5666 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3205 126),(R Z7135 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4646,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R Z5149 u84 84),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u121 Z2550 121),(R Z5790 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,Z7370,Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z4807 u76 76),Z705,Z705⟩,⟨(R Z1839 u40 40),(R (R Z5256 u22 22) u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2714 u84 84),(R Z6130 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3780,Z7627,Z3780,Z3780⟩⟩,⟨⟨Z919,(R (R Z4917 u14 14) u84 84),Z919,Z919⟩,⟨(R (R Z2157 u46 46) u58 58),Z5469,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2877,Z6894,Z2877,Z2877⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4447 u32 32),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1231 u84 84),(R Z5043 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2402,(R Z5685 u100 100),Z2402,Z2402⟩,⟨Z3321,Z7170,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4703,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5171 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5817,Z2613,Z2613⟩,⟨Z3572,(R Z7452 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4843 u76 76) u100 100),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1960 102),(R (R Z5283 u22 22) u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2761,Z6350,Z2761,Z2761⟩,⟨Z3826,Z7716,Z3826,Z3826⟩⟩,⟨⟨Z974,(R (R Z4936 u14 14) u22 22),Z974,Z974⟩,⟨Z2196,Z5500,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z6999 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4083 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4091 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z986 4),(R Z4958 u14 14),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2209,Z5507,Z2209,Z2209⟩,⟨(R u121 Z2949 121),Z7019,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R Z4463 u32 32),Z290,Z290⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5051 u14 14),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2411,(R Z5691 u100 100),Z2411,Z2411⟩,⟨Z3335,(R Z7192 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4718,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5179 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z5822,Z2634,Z2634⟩,⟨Z3620,Z7468,Z3620,Z3620⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4848 u76 76) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5289 u22 22),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2770 u125 125),Z6374,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3835,(R Z7745 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4144 u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z4988 u14 14) u32 32),Z1108,Z1108⟩,⟨Z2255,(R Z5614 u32 32),Z2255,Z2255⟩,⟨(R u57 Z3020 57),Z7074,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4510 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 Z1374 95),(R (R Z5072 u22 22) u84 84),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5707 u100 100),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3382,Z7219,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4746 u14 14) u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u102 Z1756 102),(R (R Z5213 u22 22) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,Z5846,Z2665,Z2665⟩,⟨Z3707,(R Z7524 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),(R Z4882 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R Z5307 u22 22),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,(R Z6542 u28 28),Z2832,Z2832⟩,⟨Z3881,Z7801,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4215 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z5015 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2306,(R Z5641 u32 32),Z2306,Z2306⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7104,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4606 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5126 u32 32) u84 84),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z7268,Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R (R Z4775 u22 22) u76 76) u107 107),Z679,Z679⟩,⟨(R Z1814 u100 100),(R (R Z5244 u22 22) u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2681,Z5871,Z2681,Z2681⟩,⟨Z3738,(R Z7591 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u26 Z884 26),(R Z4903 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u57 Z2093 57),(R (R Z5445 u100 100) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2862,Z6706,Z2862,Z2862⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4343,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1207 u32 32),(R Z5032 u14 14),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u126 Z2377 126),(R Z5671 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7149,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1597 95),(R Z5156 u84 84),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5795 u107 107),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3524,Z7415,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1900 102),(R Z5271 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2719,Z6202,Z2719,Z2719⟩,⟨Z3787,Z7665,Z3787,Z3787⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2171,(R Z5475 u107 107),Z2171,Z2171⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6900,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u22 22),(R Z4962 u14 14),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2243,(R (R Z5591 u32 32) u100 100),Z2243,Z2243⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R (R Z4478 u100 100) u107 107),Z294,Z294⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5055 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2430,(R Z5695 u100 100),Z2430,Z2430⟩,⟨Z3351,Z7199,Z3351,Z3351⟩⟩,⟨⟨Z503,Z4730,Z503,Z503⟩,⟨(R u65 Z1704 65),(R Z5183 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z5832,Z2645,Z2645⟩,⟨Z3642,Z7483,Z3642,Z3642⟩⟩,⟨⟨Z798,(R Z4863 u76 76),Z798,Z798⟩,⟨Z1977,(R Z5294 u22 22),Z1977,Z1977⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6406,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3854,(R Z7750 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4163 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R (R Z4993 u14 14) u100 100) u107 107),Z1118,Z1118⟩,⟨Z2259,(R (R Z5621 u32 32) u107 107),Z2259,Z2259⟩,⟨(R u57 Z3030 57),Z7082,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4567,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 Z1384 95),(R (R Z5093 u84 84) u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5757 u107 107),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3388,Z7240,Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z4750 u14 14) u76 76),Z599,Z599⟩,⟨Z1765,(R Z5218 u22 22),Z1765,Z1765⟩,⟨Z2669,Z5851,Z2669,Z2669⟩,⟨Z3713,Z7544,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R Z4887 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R Z5311 u22 22),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2838,Z6614,Z2838,Z2838⟩,⟨Z3885,Z7813,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4231 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5019 u14 14),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5647 u32 32),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3107,Z7121,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),Z4623,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z5132 u84 84) u100 100),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u121 Z2535 121),Z5781,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z7274,Z3471,Z3471⟩⟩,⟨⟨Z691,(R (R Z4781 u22 22) u76 76),Z691,Z691⟩,⟨Z1820,(R (R (R Z5249 u22 22) u100 100) u107 107),Z1820,Z1820⟩,⟨Z2685,Z6042,Z2685,Z2685⟩,⟨Z3759,(R Z7596 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4909 u14 14) u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z5450 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2866,Z6886,Z2866,Z2866⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1217,(R Z5036 u14 14),Z1217,Z1217⟩,⟨(R u126 Z2386 126),(R (R Z5675 u100 100) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u95 Z3255 95),Z7154,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z436,Z4679,Z436,Z436⟩,⟨(R u95 Z1638 95),(R (R Z5161 u84 84) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2602,(R Z5800 u107 107),Z2602,Z2602⟩,⟨Z3550,Z7436,Z3550,Z3550⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4834 u32 32) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1914,(R Z5276 u22 22),Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),Z6246,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R Z7693 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z961,(R (R Z4929 u14 14) u22 22),Z961,Z961⟩,⟨Z2180,Z5488,Z2180,Z2180⟩,⟨(R u104 Z2916 104),Z6913,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4063 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4118 u14 14),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u93 Z1054 93),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2247,(R (R Z5595 u32 32) u100 100),Z2247,Z2247⟩,⟨(R u121 Z2962 121),Z7045,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4490 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2448 u107 107),(R Z5699 u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4736 u14 14) u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1726,(R Z5187 u84 84),Z1726,Z1726⟩,⟨Z2651,Z5836,Z2651,Z2651⟩,⟨Z3649,Z7497,Z3649,Z3649⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4868 u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1995 7),(R Z5299 u22 22),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z6442,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,(R Z7755 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4180 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R (R Z4997 u14 14) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2264,(R Z5629 u32 32),Z2264,Z2264⟩,⟨(R u57 Z3034 57),Z7091,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4575,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5101 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2487,Z5764,Z2487,Z2487⟩,⟨Z3422,(R Z7249 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4758 u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1773,(R (R (R Z5235 u22 22) u32 32) u100 100),Z1773,Z1773⟩,⟨Z2673,Z5857,Z2673,Z2673⟩,⟨Z3719,Z7566,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z851 65),(R Z4892 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5434 u32 32) u107 107),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2853,Z6642,Z2853,Z2853⟩,⟨Z3955,Z7819,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4247 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5023 u14 14) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2330,(R Z5652 u32 32),Z2330,Z2330⟩,⟨(R Z3120 u128 128),(R Z7130 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4635,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1586 95),(R (R Z5136 u84 84) u100 100),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u121 Z2544 121),Z5786,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z7288,Z3500,Z3500⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4801 u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u4 Z1833 4),(R (R Z5253 u22 22) u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,Z6086,Z2697,Z2697⟩,⟨Z3775,Z7610,Z3775,Z3775⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4914 u14 14) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2136,(R Z5464 u107 107),Z2136,Z2136⟩,⟨Z2874,Z6890,Z2874,Z2874⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4435 u32 32) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1228,(R Z5040 u14 14),Z1228,Z1228⟩,⟨(R u126 Z2393 126),(R (R Z5679 u100 100) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z460 26),Z4695,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1659,(R Z5168 u84 84),Z1659,Z1659⟩,⟨Z2610,(R Z5810 u107 107),Z2610,Z2610⟩,⟨Z3568,(R Z7449 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5280 u22 22) u107 107),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2748,(R Z6310 u28 28),Z2748,Z2748⟩,⟨Z3823,Z7709,Z3823,Z3823⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4933 u14 14) u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2187,Z5495,Z2187,Z2187⟩,⟨(R Z2926 u128 128),Z6964,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4074 u14 14) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1064 93),(R (R Z4984 u14 14) u32 32),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2251,(R Z5609 u32 32),Z2251,Z2251⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7051,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R (R Z5066 u22 22) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u107 107),(R Z5703 u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3375,Z7212,Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 Z1743 102),(R Z5192 u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,Z5841,Z2661,Z2661⟩,⟨Z3663,Z7515,Z3663,Z3663⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4875 u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5303 u22 22),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2825,Z6506,Z2825,Z2825⟩,⟨Z3866,(R Z7765 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4202 u22 22) u32 32),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u7 Z1132 7),(R (R Z5001 u14 14) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5636 u32 32),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3055 121),(R Z7097 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4595 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5120 u32 32) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u104 Z2495 104),Z5768,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3428,(R Z7255 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4769 u22 22) u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1789 u3 3),(R (R Z5240 u22 22) u32 32),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2677,Z5866,Z2677,Z2677⟩,⟨Z3729,Z7584,Z3729,Z3729⟩⟩,⟨⟨Z859,(R Z4897 u76 76),Z859,Z859⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5439 u32 32),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2857,Z6666,Z2857,Z2857⟩,⟨(R (R Z3978 u76 76) u84 84),Z7832,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4330,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1182,(R (R Z5028 u14 14) u107 107),Z1182,Z1182⟩,⟨(R Z2344 u125 125),(R Z5667 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3207 126),(R Z7136 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5150 u84 84),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u121 Z2551 121),(R Z5791 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3506,Z7404,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z4808 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R (R Z5257 u22 22) u100 100),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u100 100),Z6138,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3782,Z7628,Z3782,Z3782⟩⟩,⟨⟨Z922,(R (R Z4918 u14 14) u84 84),Z922,Z922⟩,⟨(R (R Z2159 u46 46) u58 58),Z5470,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2878,Z6895,Z2878,Z2878⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4451 u32 32),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1232,(R Z5044 u14 14),Z1232,Z1232⟩,⟨Z2403,(R Z5686 u100 100),Z2403,Z2403⟩,⟨Z3322,Z7180,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),Z4704,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5172 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z5818,Z2619,Z2619⟩,⟨Z3574,Z7461,Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z4844 u76 76) u100 100),Z758,Z758⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5284 u22 22) u107 107),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2764,Z6354,Z2764,Z2764⟩,⟨Z3827,Z7727,Z3827,Z3827⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4953 u14 14) u32 32),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7009,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4084 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R Z4959 u14 14),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2210,(R (R Z5588 u32 32) u100 100),Z2210,Z2210⟩,⟨(R u121 Z2951 121),Z7020,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4464 u32 32),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5052 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2413,(R Z5692 u100 100),Z2413,Z2413⟩,⟨Z3337,Z7194,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4719,Z493,Z493⟩,⟨(R u65 Z1700 65),(R Z5180 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5827,Z2635,Z2635⟩,⟨Z3633,Z7470,Z3633,Z3633⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4859 u76 76) u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u102 Z1968 102),(R Z5290 u22 22),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2771 u125 125),Z6378,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3837,(R Z7746 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R (R Z4989 u14 14) u32 32),Z1109,Z1109⟩,⟨Z2256,(R Z5615 u32 32),Z2256,Z2256⟩,⟨(R u57 Z3021 57),Z7075,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4511 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5089 u32 32) u84 84),Z1375,Z1375⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5753 u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4747 u14 14) u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u102 Z1757 102),(R Z5214 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2666,Z5848,Z2666,Z2666⟩,⟨Z3708,(R Z7527 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z825 1),(R Z4883 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2019 71),(R Z5308 u22 22),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,(R Z6554 u28 28),Z2833,Z2833⟩,⟨Z3882,Z7804,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4220 u22 22) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5016 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,(R Z5642 u32 32),Z2310,Z2310⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7105,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4611 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5128 u84 84) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z5773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,Z7269,Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z4777 u22 22) u76 76),Z680,Z680⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5245 u22 22) u32 32),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2682,Z5872,Z2682,Z2682⟩,⟨Z3739,(R Z7593 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u57 Z2095 57),(R Z5447 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2863,Z6710,Z2863,Z2863⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5033 u14 14),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u126 Z2380 126),(R (R Z5672 u100 100) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7150,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4670,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1598 95),(R (R Z5157 u84 84) u107 107),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2584 u58 58),(R Z5796 u107 107),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3545,Z7416,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4828 u32 32) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1902 102),(R Z5273 u22 22),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2731,Z6206,Z2731,Z2731⟩,⟨Z3789,Z7671,Z3789,Z3789⟩⟩,⟨⟨(R Z942 u3 3),(R (R (R Z4925 u14 14) u22 22) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2173,(R Z5478 u107 107),Z2173,Z2173⟩,⟨(R u104 Z2910 104),(R Z6907 u28 28),(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R Z4054 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4111 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R Z4963 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2244,(R (R Z5592 u32 32) u100 100),Z2244,Z2244⟩,⟨(R u121 Z2956 121),Z7039,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4480 u100 100) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5056 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2431,(R Z5696 u100 100),Z2431,Z2431⟩,⟨Z3352,Z7200,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u3 3),Z4731,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1712,(R Z5184 u84 84),Z1712,Z1712⟩,⟨Z2646,Z5833,Z2646,Z2646⟩,⟨Z3644,Z7490,Z3644,Z3644⟩⟩,⟨⟨Z799,(R Z4864 u76 76),Z799,Z799⟩,⟨(R u7 Z1990 7),(R Z5295 u22 22),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),(R Z6410 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3858,(R Z7751 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z4994 u14 14) u100 100),Z1121,Z1121⟩,⟨Z2260,(R Z5625 u32 32),Z2260,Z2260⟩,⟨(R u57 Z3031 57),Z7084,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4570,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 Z1386 95),(R Z5095 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2481,(R Z5758 u107 107),Z2481,Z2481⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4751 u22 22) u76 76) u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1767,(R Z5219 u22 22),Z1767,Z1767⟩,⟨Z2670,Z5852,Z2670,Z2670⟩,⟨Z3715,Z7548,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),(R Z4888 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5312 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2848,Z6618,Z2848,Z2848⟩,⟨(R Z3895 u76 76),Z7814,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4235 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R Z5020 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5648 u32 32),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3117,Z7124,Z3117,Z3117⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4627,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5133 u84 84) u100 100),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u121 Z2538 121),Z5783,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨Z693,(R (R Z4782 u22 22) u76 76),Z693,Z693⟩,⟨(R u4 Z1822 4),(R (R Z5250 u22 22) u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2686,Z6046,Z2686,Z2686⟩,⟨Z3760,Z7605,Z3760,Z3760⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4911 u14 14) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z5451 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,Z6887,Z2869,Z2869⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4422 u32 32) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z5037 u14 14),Z1222,Z1222⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z5676 u100 100) u107 107),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u95 Z3256 95),Z7155,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨(R u95 Z1640 95),(R (R Z5162 u84 84) u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2605,(R Z5801 u107 107),Z2605,Z2605⟩,⟨Z3563,Z7437,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4835 u32 32) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1923,(R (R Z5277 u22 22) u107 107),Z1923,Z1923⟩,⟨(R (R Z2741 u54 54) u61 61),Z6262,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R Z7695 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4930 u14 14) u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2183,Z5490,Z2183,Z2183⟩,⟨Z2917,Z6920,Z2917,Z2917⟩,(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4119 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,(R (R Z4981 u14 14) u32 32),Z1056,Z1056⟩,⟨Z2248,(R (R Z5596 u32 32) u100 100),Z2248,Z2248⟩,⟨(R u121 Z2963 121),Z7046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4492 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R (R Z5063 u22 22) u84 84),Z1341,Z1341⟩,⟨(R Z2449 u107 107),(R Z5700 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3359,Z7207,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1727,(R Z5189 u84 84),Z1727,Z1727⟩,⟨Z2656,Z5837,Z2656,Z2656⟩,⟨Z3651,Z7499,Z3651,Z3651⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4869 u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1996 7),(R Z5300 u22 22),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6446,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3862,(R Z7757 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4182 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z4998 u14 14) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2280,(R Z5630 u32 32),Z2280,Z2280⟩,⟨(R u121 Z3045 121),Z7092,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4583,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5115 u32 32) u84 84) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2489 104),Z5765,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3424,(R Z7250 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z629,(R (R Z4762 u76 76) u84 84),Z629,Z629⟩,⟨Z1779,(R (R Z5237 u22 22) u32 32),Z1779,Z1779⟩,⟨Z2674,Z5859,Z2674,Z2674⟩,⟨Z3722,(R Z7568 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z853 65),(R Z4893 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5435 u32 32),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2854,Z6646,Z2854,Z2854⟩,⟨(R (R Z3974 u14 14) u76 76),Z7821,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4318 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5025 u14 14) u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2334,(R (R Z5663 u100 100) u107 107),Z2334,Z2334⟩,⟨(R Z3123 u128 128),(R Z7133 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4642,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1588 95),(R (R Z5137 u84 84) u100 100),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2547 121),Z5787,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z7290,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4804 u76 76) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u4 Z1834 4),(R (R Z5254 u22 22) u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,Z6090,Z2703,Z2703⟩,⟨Z3776,Z7614,Z3776,Z3776⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4915 u14 14) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2145,Z5467,Z2145,Z2145⟩,⟨Z2875,(R Z6891 u28 28),Z2875,Z2875⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4439 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5041 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5680 u100 100),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u14 14),Z4699,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5169 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z5815 u107 107),Z2611,Z2611⟩,⟨Z3569,(R Z7450 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4841 u76 76) u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5281 u22 22) u107 107),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2757,Z6322,Z2757,Z2757⟩,⟨Z3824,Z7710,Z3824,Z3824⟩⟩,⟨⟨Z969,(R (R Z4934 u14 14) u22 22),Z969,Z969⟩,⟨Z2188,Z5496,Z2188,Z2188⟩,⟨(R u57 Z2939 57),Z6985,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4076 u14 14) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u32 32) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R (R Z4985 u14 14) u32 32),Z1072,Z1072⟩,⟨Z2252,(R Z5610 u32 32),Z2252,Z2252⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7060,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4504 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R (R Z5067 u22 22) u84 84),Z1369,Z1369⟩,⟨(R Z2453 u107 107),(R Z5704 u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3376,Z7213,Z3376,Z3376⟩⟩,⟨⟨Z547,(R (R Z4743 u14 14) u76 76),Z547,Z547⟩,⟨(R u102 Z1744 102),(R (R Z5209 u22 22) u32 32),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2662,Z5842,Z2662,Z2662⟩,⟨Z3665,Z7518,Z3665,Z3665⟩⟩,⟨⟨Z811,(R Z4876 u76 76),Z811,Z811⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5304 u22 22),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2826,Z6518,Z2826,Z2826⟩,⟨Z3868,(R Z7768 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4203 u22 22) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5012 u14 14) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5637 u32 32),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3059 121),Z7099,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4599 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5121 u32 32) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2498 104),Z5769,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3430,(R Z7256 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1790 u3 3),(R (R Z5241 u22 22) u32 32),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2678,Z5868,Z2678,Z2678⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩,⟨⟨Z864,(R Z4899 u76 76),Z864,Z864⟩,⟨Z2083,(R Z5440 u32 32),Z2083,Z2083⟩,⟨Z2858,Z6690,Z2858,Z2858⟩,⟨(R Z3990 u76 76),Z7838,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4334 u107 107),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5029 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2345 u125 125),(R Z5668 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7145,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4654,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5151 u84 84),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2560,(R Z5792 u107 107),Z2560,Z2560⟩,⟨Z3517,Z7407,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R Z4810 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1893 u38 38),(R (R Z5268 u22 22) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6142,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3783,Z7632,Z3783,Z3783⟩⟩,⟨⟨Z926,(R (R Z4919 u14 14) u84 84),Z926,Z926⟩,⟨(R (R Z2162 u46 46) u58 58),Z5472,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2885,Z6897,Z2885,Z2885⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4455 u32 32),Z287,Z287⟩,⟨(R Z1233 u84 84),(R Z5045 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2404,(R Z5687 u100 100),Z2404,Z2404⟩,⟨Z3323,Z7181,Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4707,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5173 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z5819,Z2620,Z2620⟩,⟨Z3575,Z7464,Z3575,Z3575⟩⟩,⟨⟨Z765,(R (R Z4845 u76 76) u100 100),Z765,Z765⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5285 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2766 u125 125),Z6358,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3829,Z7728,Z3829,Z3829⟩⟩,⟨⟨Z977,(R (R Z4954 u14 14) u100 100),Z977,Z977⟩,⟨Z2202,Z5502,Z2202,Z2202⟩,⟨(R u57 Z2946 57),Z7012,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29072 ok29072)
