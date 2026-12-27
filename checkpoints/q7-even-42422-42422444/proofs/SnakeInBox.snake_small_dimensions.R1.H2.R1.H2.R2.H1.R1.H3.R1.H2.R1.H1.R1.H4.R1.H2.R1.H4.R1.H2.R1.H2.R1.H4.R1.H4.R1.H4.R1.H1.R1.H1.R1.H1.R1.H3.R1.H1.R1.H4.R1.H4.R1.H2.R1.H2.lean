import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s36215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 1053965465221333016) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 1026943867054456904) (lf 16040845519) (lf 16040845519)) (node (lf 15906726117) (lf 7674737328758622568468) (lf 15906726117) (lf 15906726117))) (node (node (lf 1663115) (lf 116558702215179) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 139648446742600) (lf 16040452267) (lf 16040452267)) (node (lf 16577716423) (lf 9150666050922397696102) (lf 16577716423) (lf 16577716423)) (node (lf 679987) (lf 7969885237237047148570) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 139650862661643) (lf 10403094675) (lf 10403094675)) (node (lf 1581215) (lf 1053965465221333032) (lf 1581215) (lf 1581215)) (node (lf 15101321435) (lf 16443572408) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 12886179864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 1035933479626129462) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307766132933) (lf 8191246158425383026700) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473719) (lf 127558248497246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 119857237147688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948497) (lf 1144042956669141064) (lf 16174948497) (lf 16174948497)) (node (lf 61030076833839) (lf 828750302432985110) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385041) (lf 12885229579) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 1026943870812586080) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 1103500665894404116) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 139647037456456) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526433) (lf 119859653738586) (lf 12953526433) (lf 12953526433)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 7969930279830390702118) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 125351036780568) (lf 1302679) (lf 1302679)) (node (lf 15772278987) (lf 119859653066824) (lf 15772278987) (lf 15772278987)) (node (lf 135805726957799) (lf 7674539170375017906196) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 8191291226307494019142) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 126452897726475) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 128654404452458) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 7969741119849947774998) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 119858310889483) (lf 1302663) (lf 1302663)) (node (lf 303125) (lf 1144042958682570858) (lf 303125) (lf 303125)) (node (lf 1558297154224275482) (lf 134702523744288) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2039929) (lf 1044953871543894048) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1008922876307046484) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 7453151215494289850380) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 1008906378532012056) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906513093) (lf 1008926176184107098) (lf 15906513093) (lf 15906513093)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145))) (node (node (node (lf 4899151889) (lf 126452897726488) (lf 4899151889) (lf 4899151889)) (node (lf 1062946280693907596) (lf 119859653607514) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 9150666044325327929434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 7969876227838769135638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 12282290327) (lf 105565330522152) (lf 12282290327) (lf 12282290327)) (node (lf 14832853205) (lf 1103490771497566246) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884563640414) (lf 7305793448880598712356) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698127515) (lf 1117019160485757030) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 1117015864433901664) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 8781343810401557757964) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 127556503666756) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 139646433034264) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1080992566315188330) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 7969786154746709934100) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 1117018059967332376) (lf 56628003282983) (lf 56628003282983)) (node (lf 62128917192777) (lf 1117015860944044104) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974509) (lf 8781541973183208931348) (lf 1974509) (lf 1974509))) (node (node (lf 147335631970314) (lf 125354795655268) (lf 147335631970314) (lf 147335631970314)) (node (lf 1450033) (lf 1035944472997576788) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 1103463281961631756) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007251) (lf 7305649331493499338784) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 119852807815179) (lf 12013723795) (lf 12013723795)) (node (lf 17114341559) (lf 1144050653250650152) (lf 17114341559) (lf 17114341559)) (node (lf 15101321423) (lf 1103500669115629636) (lf 15101321423) (lf 15101321423)) (node (lf 3211529) (lf 127555698212902) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 123155772080152) (lf 2214846487) (lf 2214846487)) (node (lf 5973286983) (lf 1008906378532159542) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 5903633724897170210836) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 8191246189211708604484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 128653330300968) (lf 2751782949) (lf 2751782949)) (node (lf 6107603027) (lf 8412697198885266473044) (lf 6107603027) (lf 6107603027)) (node (lf 110621361574202983892762670) (lf 7969714098252183502870) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385055) (lf 123154362794024) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1117015863360159840) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426767385) (lf 1103478675795738646) (lf 66526426767385) (lf 66526426767385)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 1035944469373550603) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 131954281644144) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 134705745477726) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 1071984265803972646) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793625) (lf 11543314456) (lf 53328528793625) (lf 53328528793625)) (node (lf 129207314768067) (lf 128655746220104) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805324288167) (lf 6493974571253223391252) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 1044957172628963398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 9060024344) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 105565331357750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522516036) (lf 9150666041026793046100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762365821102) (lf 7231916392896497319958) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695903) (lf 126455380754443) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289702) (lf 100067101294632) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610379350171) (lf 1103473179177041956) (lf 122610379350171) (lf 122610379350171)) (node (lf 25233924184) (lf 7969741127546529169444) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214797335) (lf 1035951066443415563) (lf 2214797335) (lf 2214797335)) (node (lf 46734143692867) (lf 1080980470345105492) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976714764448) (lf 1044916486805815308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244321) (lf 7674728336952530599984) (lf 3244321) (lf 3244321))) (node (node (lf 8265006124671624773776) (lf 123158187999256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832672909) (lf 1117012567241195610) (lf 14832672909) (lf 14832672909)) (node (lf 136905372803301) (lf 828753600833699860) (lf 136905372803301) (lf 136905372803301)) (lf 3473755))) (node (node (node (lf 1188989885655154692) (lf 136348502523928) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 3288719403) (lf 128655746629738) (lf 3288719403) (lf 3288719403)) (node (lf 14967054547) (lf 8855464099248444571744) (lf 14967054547) (lf 14967054547)) (node (lf 132507057660081) (lf 7969885235038023893014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1144014369366392843) (lf 14026940557) (lf 14026940557)) (node (lf 12886417590) (lf 119859653066792) (lf 12886417590) (lf 12886417590)) (node (lf 1843421) (lf 1103496269324222506) (lf 1843421) (lf 1843421)) (node (lf 140204310388959) (lf 7969885242734605287460) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397525) (lf 1080992562489983082) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 1117018063457157220) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 7305658327697637818380) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 972886383511928902) (lf 3178801) (lf 3178801))) (node (node (lf 15235113123) (lf 1053958868151468056) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1144050657679884408) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245347) (lf 936849887495585812) (lf 131407546245347) (lf 131407546245347)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 1117024657037197336) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716473473078771728) (lf 1080989262411497544) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941677) (lf 8191291198819703324692) (lf 1941677) (lf 1941677))) (node (node (lf 11611021453) (lf 131951865233419) (lf 11611021453) (lf 11611021453)) (node (lf 1369155862660497424) (lf 1144030864054665300) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568620961942) (lf 1103500665357533196) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2023603) (lf 7305658338692754096160) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 125353654517832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499295) (lf 981884785868357686) (lf 1499295) (lf 1499295)) (node (lf 14967070927) (lf 1103496271203270726) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 7969876236634862157862) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 131951865233432) (lf 6375596055) (lf 6375596055)) (node (lf 5973352521) (lf 1144014369366540342) (lf 5973352521) (lf 5973352521)) (node (lf 56631493189671) (lf 7231799298206673846292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 8191291225207982391364) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 100067102130230) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 7305649325995941199894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187979) (lf 128652189450280) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1117018062383415396) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1103496267982045206) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 7969876233336327274528) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 1117009263874179083) (lf 30238247673875) (lf 30238247673875)) (node (lf 5570650179) (lf 119858310889544) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401054597152) (lf 5903624713299868942348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 7305793452179133595690) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884619280) (lf 125355869110296) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15906513099) (lf 981901279884951636) (lf 15906513099) (lf 15906513099)) (node (lf 135805726941383) (lf 7674566191972782178324) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227987) (lf 1044957173836922968) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221798021) (lf 9060286488) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1026920781068402742) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522401300) (lf 8634085152666482901082) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856716849) (lf 1044931880639922198) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139277) (lf 136350985551883) (lf 139277) (lf 139277)) (node (lf 101717107957911) (lf 119858310889512) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1103496268921569316) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 7674638258362913259556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5972893717) (lf 1035953265466703883) (lf 5972893717) (lf 5972893717)) (node (lf 11953868501719538221060) (lf 1026940573351444570) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859683) (lf 7305586270103599759372) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 7674737344151785357360) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 139650862661656) (lf 2617548835) (lf 2617548835)) (node (lf 1062963874826322060) (lf 1117015865776078944) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136355080093924) (lf 7674593213570546450452) (lf 136355080093924) (lf 136355080093924)) (lf 3342687))) (node (node (node (lf 1138699) (lf 10470088744) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 116558702215240) (lf 7449468971) (lf 7449468971)) (node (lf 16577716441) (lf 9371981940512506298464) (lf 16577716441) (lf 16577716441)) (node (lf 1085498367919390896) (lf 7969930271034297679894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 936845490254913676) (lf 119859653066763) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 136352328261814) (lf 123151745351720) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 1103496269726875696) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 828755801064947750) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 1144042957273284714) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106405347394) (lf 1117021361992040554) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 195719848542276) (lf 936849886958714892) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 936859785516154954) (lf 3391797) (lf 3391797))) (node (node (lf 10773348921001831055364) (lf 1008926169741606936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448519) (lf 1080980466318344264) (lf 14027448519) (lf 14027448519)) (node (lf 131407411765419) (lf 7305793440084505690132) (lf 131407411765419) (lf 131407411765419)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109418018) (lf 100066027552808) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16174948559) (lf 1117019159478976584) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574823) (lf 1044957169273520148) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11611119757) (lf 139648446742539) (lf 11611119757) (lf 11611119757)) (node (lf 132503030849709) (lf 1053962170041974874) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 134702523645972) (lf 66526963769429) (lf 66526963769429)) (node (lf 1108019663920054450) (lf 7305676353091263610912) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5704458261) (lf 128652189450312) (lf 5704458261) (lf 5704458261)) (node (lf 17114259631) (lf 1116992774689718326) (lf 17114259631) (lf 17114259631)) (node (lf 17114587343) (lf 1103512763877933126) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 12885229592) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 9150620988537844842550) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13208400238163494748198) (lf 8191029990041315360788) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 8781623064364780814404) (lf 3293511) (lf 3293511)))) (node (node (node (lf 172037) (lf 9059893259) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 119858311430234) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 140203773485287) (lf 828753600967917590) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695889) (lf 12886310923) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1117019161895043174) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1103475377529241626) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 7674737335355692335136) (lf 2089207) (lf 2089207))) (node (node (lf 1252030384833749010) (lf 1035947767908483083) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 15235326147) (lf 131952938975304) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 6493920523659648335884) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 891813893100847152) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454623) (lf 136350985551896) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713357) (lf 1053958873923010644) (lf 13624713357) (lf 13624713357)) (node (lf 9076870068535266394278) (lf 6125057704176870785044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749))) (node (node (node (lf 1630343) (lf 119856096296984) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1116992773615976502) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 9150621008329054142554) (lf 121510599237829) (lf 121510599237829)) (node (lf 202317723467824) (lf 972878684648833046) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 270353) (lf 105565330522123) (lf 270353) (lf 270353)) (node (lf 135802102669463) (lf 128654404042792) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253801626) (lf 1103475378334548006) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2007261) (lf 891813892295540772) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033136959498) (lf 1144039658134208523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14295802051) (lf 1144034163663290458) (lf 14295802051) (lf 14295802051)) (node (lf 7181459491) (lf 7231817308207136849932) (lf 7181459491) (lf 7181459491)) (node (lf 3309863) (lf 7969930285327948841008) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 125351037042712) (lf 6644097059) (lf 6644097059)) (node (lf 1695823) (lf 1117018064799334500) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 7231916391796985692180) (lf 61030076801099) (lf 61030076801099)) (lf 3473761))) (node (node (node (lf 614411) (lf 12886179851) (lf 614411) (lf 614411)) (node (lf 1450159) (lf 126454307012680) (lf 1450159) (lf 1450159)) (node (lf 16577667223) (lf 9372026976508780085344) (lf 16577667223) (lf 16577667223)) (node (lf 974931) (lf 1044925283838492698) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 126456722931723) (lf 1812127763) (lf 1812127763)) (node (lf 1400987) (lf 139646433034280) (lf 1400987) (lf 1400987)) (node (lf 69825498701903) (lf 134703463465030) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 7969786164642314584102) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 1144050653250650123) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503777987) (lf 105565330669622) (lf 15503777987) (lf 15503777987)) (node (lf 195719848296484) (lf 7969876222341210996748) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522869) (lf 999913478834339920) (lf 3522869) (lf 3522869))) (node (node (lf 125355869642914) (lf 1117012562409111576) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 1035947767908483144) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458493610) (lf 8191237155624174780436) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1117015860944044056) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1035951066443415624) (lf 1712209) (lf 1712209)) (node (lf 1941739) (lf 7969885233938512265236) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 116558702665812) (lf 1155085) (lf 1155085)) (node (lf 1433767) (lf 981901277469032532) (lf 1433767) (lf 1433767)) (node (lf 14966907031) (lf 9372063008604333998182) (lf 14966907031) (lf 14966907031)) (node (lf 1666396739890462770) (lf 6125057710773940551712) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 116557292929096) (lf 12013707411) (lf 12013707411)) (node (lf 2089153) (lf 1080989262411497512) (lf 2089153) (lf 2089153)) (node (lf 123710025195727) (lf 134706147819630) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 10469572632) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899528773) (lf 1053947878135644214) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 1044943974596919308) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 130857454469230) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 123155772080168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 1117024657037197384) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324303) (lf 7231844335302459260950) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 9060286504) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 1035951070067343456) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 134705744871444) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 891813892027105312) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 139646433034251) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953460897) (lf 123158188621920) (lf 12953460897) (lf 12953460897)) (node (lf 53332690018337) (lf 134705745363024) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244303) (lf 1044949473899970598) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 136347495235608) (lf 14966579351) (lf 14966579351)) (node (lf 14698504387) (lf 123158187999304) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 8191048004439824875540) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244363) (lf 1044949476047454278) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 10470088728) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 131952939335792) (lf 11745452195) (lf 11745452195)) (node (lf 48933972369429) (lf 8855491114249139077204) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372026984762366017742) (lf 8191102048734865047574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433735) (lf 125355869397092) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 1117024659453182064) (lf 169328146415636) (lf 169328146415636)) (node (lf 1558297154224209946) (lf 1103490771094913056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 206716307161176) (lf 828753601907441700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003734659206) (lf 1144034161180262490) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235375299) (lf 1026937274816561236) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 7674512144379207122956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326235) (lf 127555698294832) (lf 3326235) (lf 3326235))) (node (node (lf 864779649745649808) (lf 1116992771199516696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027366541) (lf 1026940574693621850) (lf 14027366541) (lf 14027366541)) (node (lf 132506789404901) (lf 8191093040436098662420) (lf 132506789404901) (lf 132506789404901)) (lf 3359067))) (node (node (node (lf 4899282961) (lf 126450682494987) (lf 4899282961) (lf 4899282961)) (node (lf 1062944631225090188) (lf 123158188490848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 9372026973210245202010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 8191237156723686408214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 16577388695) (lf 1080963973643681832) (lf 16577388695) (lf 16577388695)) (node (lf 1810651) (lf 1103500667102363686) (lf 1810651) (lf 1810651)) (node (lf 210015244697710) (lf 7674728330355460833316) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14698143899) (lf 1117019159478976523) (lf 14698143899) (lf 14698143899)) (node (lf 15369543813) (lf 1144037462198173792) (lf 15369543813) (lf 15369543813)) (node (lf 15772475619) (lf 7305631306099873546252) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 1071964475802632260) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 1008922871206674456) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1117021363334217834) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 1044931880505704468) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1144039658134208536) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750363153) (lf 1144037459110920264) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 7674755343157132083220) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940485) (lf 125354795688036) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688745) (lf 1053958871507091540) (lf 62125695688745) (lf 62125695688745)) (node (lf 999917878626533526) (lf 1103466580496564236) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007219) (lf 7969732118148251156512) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 123154362794056) (lf 14161207443) (lf 14161207443)) (node (lf 17114341551) (lf 105565331488822) (lf 17114341551) (lf 17114341551)) (node (lf 17114603743) (lf 134705745264708) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 125354795368472) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 1026920777310076982) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074083391570215076) (lf 6124994653782087483412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 1044943978355015748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 131951865233448) (lf 3288670247) (lf 3288670247)) (node (lf 5704933395) (lf 8634058127770183745620) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090855) (lf 1044923084546768918) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647199) (lf 126452897726504) (lf 647199) (lf 647199)) (node (lf 8855301943827497320592) (lf 1144037461124431968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210304249880) (lf 134702523662358) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800631) (lf 127555698163744) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 1053958870097805396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 136352328155256) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 134706148212846) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195157) (lf 828759099868315690) (lf 3195157) (lf 3195157))) (node (node (lf 53328528744465) (lf 116559775957016) (lf 53328528744465) (lf 53328528744465)) (node (lf 8634058124478159274122) (lf 131954281152584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608413863) (lf 828750302298767380) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 1044953874362466378) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 11543830552) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 100066027700278) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 9372026969911710318676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372026984762097385646) (lf 7305703369191469744150) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695919) (lf 128654404042763) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289686) (lf 12886310952) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 121510733373595) (lf 1103478676735262756) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 1044926384021225508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48930482233367) (lf 1117015861950873696) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021443) (lf 1117009267364134996) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714698912) (lf 8781316788803793485836) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277089) (lf 7969876242132420296752) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 125357211287576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906414733) (lf 1144034165005467738) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621465828) (lf 7231871355800711905300) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139))) (node (node (node (lf 1188989886728896516) (lf 136347495104523) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3288719399) (lf 131954281513072) (lf 3288719399) (lf 3288719399)) (node (lf 14564352199) (lf 9150612004428334268512) (lf 14564352199) (lf 14564352199)) (node (lf 132506789224625) (lf 8191246163922941165590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 12886007880) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 125357211287592) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1103500667370799146) (lf 15101304989) (lf 15101304989)) (node (lf 17114783983) (lf 1044943976207532068) (lf 17114783983) (lf 17114783983))) (node (node (lf 88521223397517) (lf 1117021359509012586) (lf 88521223397517) (lf 88521223397517)) (node (lf 56629748359235) (lf 1144039661221429348) (lf 56629748359235) (lf 56629748359235)) (node (lf 15772442787) (lf 7674593209172499939340) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 999907981276201030) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 1080980466318344216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1008922871206674504) (lf 7449731143) (lf 7449731143)) (node (lf 130307900334251) (lf 972878684514615316) (lf 130307900334251) (lf 130307900334251)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 10846928735012546469922) (lf 1144046255204073496) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 101553901350691461298454544) (lf 1117018059967332424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 1044949472692011028) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 136349911933048) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795094032) (lf 1008926173768187994) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568218308758) (lf 134705744805900) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1859795) (lf 7674593220167616217120) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 126452897726536) (lf 1220629) (lf 1220629)) (node (lf 2089143) (lf 1008906383632629814) (lf 2089143) (lf 2089143)) (node (lf 17114587355) (lf 1103500669249847366) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 8191237165519779430438) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 136349911810072) (lf 10805829787) (lf 10805829787)) (node (lf 12101460473106039095364) (lf 9150566945342316298294) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61029808136231) (lf 7305586274501646270484) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 1044949475913236548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 12886311068) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735783) (lf 7674584207470803320854) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187975) (lf 131950455947304) (lf 1187975) (lf 1187975)) (node (lf 450611) (lf 1144039660147687524) (lf 450611) (lf 450611)) (node (lf 16711950553) (lf 1103500666028621846) (lf 16711950553) (lf 16711950553)) (node (lf 2040055) (lf 8191237162221244547104) (lf 2040055) (lf 2040055))) (node (node (lf 30238650343447) (lf 1144030862645379156) (lf 30238650343447) (lf 30238650343447)) (node (lf 13356277955) (lf 123156845822024) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 6051198665889813790732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 7969885246033140170794) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455625232) (lf 126455380754456) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027415693) (lf 1008922877649223764) (lf 14027415693) (lf 14027415693)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (lf 3375445))) (node (node (node (lf 882795696851353733) (lf 9328721944) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739125901) (lf 1035927980323160118) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 8855446081551400173658) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317723713616) (lf 882806692101259286) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214731789) (lf 136350985707640) (lf 2214731789) (lf 2214731789)) (node (lf 12416639143) (lf 123156845821992) (lf 12416639143) (lf 12416639143)) (node (lf 120410684874907) (lf 1103500666968145956) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933496) (lf 7969786163542802956324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972959257) (lf 1053967664244621323) (lf 5972959257) (lf 5972959257)) (node (lf 11953940559313576148996) (lf 1053962171115716698) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 7674521151578461880332) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7969885249331675054128) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 116553870278680) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472298791052) (lf 1144037463540351072) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136355549880550) (lf 7969741118750436147220) (lf 136355549880550) (lf 136355549880550)) (lf 3375457))) (node (node (node (lf 106507) (lf 10470121512) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 119857237147720) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 9150639026026098540640) (lf 14967054487) (lf 14967054487)) (node (lf 1085498367650955440) (lf 1044949472826228758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1204243) (lf 123158188318816) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 128649974579240) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1103500667773452336) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1117024658043895920) (lf 88521223348365) (lf 88521223348365)) (node (lf 1468229558448218178) (lf 1144042959756312682) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 195719848542244) (lf 127555697999884) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424565) (lf 972888582535184458) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565667) (lf 1026940568519524376) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 1117009263874179144) (lf 14966989007) (lf 14966989007)) (node (lf 129207851638955) (lf 7453367392674450538516) (lf 129207851638955) (lf 129207851638955)) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 12886179880) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353743) (lf 1144040757645852744) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574799) (lf 7231817313704694988822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 11543052299) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 1080983767806247002) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 1103489670777962516) (lf 53332287332377) (lf 53332287332377)) (node (lf 2040053) (lf 7231916398394055458848) (lf 2040053) (lf 2040053))) (node (node (lf 5704425477) (lf 131950455947336) (lf 5704425477) (lf 5704425477)) (node (lf 17114259615) (lf 1144014372453990454) (lf 17114259615) (lf 17114259615)) (node (lf 17114587295) (lf 1103496271471706186) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 7969885243834116915238) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 4832165912) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 9371981917422762115126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777123) (lf 1044917586854330388) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342663) (lf 1044957172494745668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 10470088715) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 123156846313568) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728659) (lf 9371954912317672259668) (lf 1728659) (lf 1728659)) (node (lf 131407411994831) (lf 7231871356900223533078) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302667) (lf 11543830600) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 1144040759659315302) (lf 1466531) (lf 1466531)) (node (lf 52232909905995) (lf 134702523695130) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023655) (lf 7969885240535582031904) (lf 2023655) (lf 2023655))) (node (node (lf 1252030385236410391) (lf 1053962168632688730) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 13624729795) (lf 136350985551944) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 828743704692031500) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893777) (lf 139649520484376) (lf 106113677893777) (lf 106113677893777)) (node (lf 14832722061) (lf 1080980471687282772) (lf 14832722061) (lf 14832722061)) (node (lf 8781695141208057757862) (lf 6493992585651732906004) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133))) (node (node (node (lf 2751602693) (lf 123154362794008) (lf 2751602693) (lf 2751602693)) (node (lf 130303739076749) (lf 1144014371380248630) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 8855491117547673960538) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 7305793441184017317910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 401425) (lf 100064618414134) (lf 401425) (lf 401425)) (node (lf 12282388647) (lf 131952938975272) (lf 12282388647) (lf 12282388647)) (node (lf 990912328639266970) (lf 1103478676869480486) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1941725) (lf 936849888569327652) (lf 1941725) (lf 1941725))) (node (node (lf 10671595675) (lf 1053968763756265483) (lf 10671595675) (lf 10671595675)) (node (lf 15369543875) (lf 1026943871886327904) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 891820490707484740) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 126450682888216) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1144039662563606628) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 7305703368091958116372) (lf 61030076604459) (lf 61030076604459)) (lf 3490145))) (node (node (node (lf 1155211) (lf 10470088776) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 128653330301000) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 9372063005305799114848) (lf 14967005383) (lf 14967005383)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 128655746220043) (lf 3422740499) (lf 3422740499)) (node (lf 11946770586) (lf 1053958868151468072) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701855) (lf 134704134553680) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 10469310488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843527) (lf 954868686333313078) (lf 15503843527) (lf 15503843527)) (node (lf 128108474425541) (lf 7453376395475658784780) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359031) (lf 127557308973136) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 1144034160575987736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1053962166686400584) (lf 16040714443) (lf 16040714443)) (node (lf 1062978719843958954) (lf 1044942875622146068) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 1053967664244621336) (lf 30239321546787) (lf 30239321546787)) (node (lf 53331750412361) (lf 1053965465221333064) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 8191246162823429537812) (lf 15906726061) (lf 15906726061))) (node (node (lf 1206973497100812292) (lf 119857237147659) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452263) (lf 1008922875233304660) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 9150666053121420951658) (lf 16577716375) (lf 16577716375)) (node (lf 2023669) (lf 828752502127362080) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 116557561364552) (lf 14161191059) (lf 14161191059)) (node (lf 12953510063) (lf 1117019159478976552) (lf 12953510063) (lf 12953510063)) (node (lf 140202833862875) (lf 1103490773510832196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 116558702215192) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1080969475899916342) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474179749) (lf 1044949472155140108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 125354795368488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670224) (lf 1144046255204073544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110620845065368920025317422) (lf 7305631311597431685142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 9328721960) (lf 385035) (lf 385035)) (node (lf 864788446912544912) (lf 1053965468576858208) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287234073) (lf 1103512760522489876) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121147495) (lf 936849888300892192) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1008922873824018516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288670369) (lf 125357211877476) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 134705745428568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 1044953871946547238) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 100067101294616) (lf 1826975) (lf 1826975)) (node (lf 15772246211) (lf 125357211287624) (lf 15772246211) (lf 15772246211)) (node (lf 131407277777063) (lf 6051252713483388846100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293515) (lf 8191327255104513048646) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 10469179403) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 136350985846904) (lf 15772016811) (lf 15772016811)) (node (lf 46734814781461) (lf 9150639019429028773972) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372026984762366017710) (lf 1044926383081701398) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695879) (lf 125355869110283) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1144046257217454192) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1103496268653133856) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 25233924214) (lf 7305658340891777351716) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 1144034160575987723) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 1035944474071318612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 7969660049559096819724) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 1071957878195994672) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 12885491736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14832771213) (lf 1053962172457893978) (lf 14832771213) (lf 14832771213)) (node (lf 136904835916005) (lf 1044925283435839508) (lf 136904835916005) (lf 136904835916005)) (lf 3391835))) (node (node (node (lf 4899282969) (lf 128651921014808) (lf 4899282969) (lf 4899282969)) (node (lf 1062946280693858444) (lf 125357211746404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 9372063002007264231514) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 1044942875756363798) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 1116992771199516683) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 12885491752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 134705745018918) (lf 14832853149) (lf 14832853149)) (node (lf 210015244697694) (lf 8191237164420267802660) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14698111123) (lf 1117019160754192486) (lf 14698111123) (lf 14698111123)) (node (lf 125908377182341) (lf 1053967668673855588) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 7674584201973245181964) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 909835988728627270) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 1026937269984591896) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1144042961098489962) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 882806691967041556) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 1117019159478976536) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502259728) (lf 1035953265466703944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941733) (lf 8191264177221939052564) (lf 1941733) (lf 1941733))) (node (node (lf 95118293082253) (lf 126454307012619) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842846736) (lf 1080980469271363668) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108007568621060246) (lf 134702523580428) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 123151745351691) (lf 12013756563) (lf 12013756563)) (node (lf 17114341535) (lf 100067101442102) (lf 17114341535) (lf 17114341535)) (node (lf 140202833862863) (lf 1103512763743715396) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 126454307012632) (lf 2080595991) (lf 2080595991)) (node (lf 5436416069) (lf 1035927976699035702) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041038983332) (lf 6493929535256949604372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227973) (lf 7969903274725300846660) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 136349911810088) (lf 3288670245) (lf 3288670245)) (node (lf 12470404363979179180050) (lf 8855419056655101018196) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 140203907735787) (lf 828752501456273430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647215) (lf 126453166161960) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 1053967667600113764) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900403601361141784) (lf 1103489670912180246) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747780) (lf 1053958868151468043) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 139650863038590) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 5534689831825006821388) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227925) (lf 891813892698193962) (lf 3227925) (lf 3227925))) (node (node (lf 1297054836638023696) (lf 119858310889496) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14027415749) (lf 136352327729224) (lf 14027415749) (lf 14027415749)) (node (lf 131407143526599) (lf 7231844334202947633172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 1044953874765119568) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 100064618266648) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 954863187030343734) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 9372062998708729348180) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9372022478413690945710) (lf 7674638250666331865110) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574581133446) (lf 131952938975243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759362191382) (lf 11543314472) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610245066955) (lf 134702523777060) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905775325369) (lf 828759099465662500) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893719) (lf 1117015860944044043) (lf 5972893719) (lf 5972893719)) (node (lf 55531042054213) (lf 1144030865128407124) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 828744804203675660) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326241) (lf 8191237171017337569328) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453062800) (lf 128655746220056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1062970472298791108) (lf 1026943873228505184) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1117024664621465828) (lf 7305658332095684329492) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277151))) (node (node (node (lf 1188989886728962052) (lf 136348770959384) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 7449485359) (lf 136352328024184) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 8855473106447699329120) (lf 14564352151) (lf 14564352151)) (node (lf 1085498367919587536) (lf 1044943975268007958) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027071633) (lf 116561118134283) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 128655746220072) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 1103512761998884906) (lf 1810645) (lf 1810645)) (node (lf 17114718431) (lf 7969930278730879074340) (lf 17114718431) (lf 17114718431))) (node (node (lf 121506840682651) (lf 1117021358502264843) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630151028807) (lf 1117019162968784998) (lf 56630151028807) (lf 56630151028807)) (node (lf 8634112179769926238370) (lf 7305703363693911605260) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244337) (lf 127556637884486) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 1117009263874179096) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1035944469373550664) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 127555698065428) (lf 131407411962059) (lf 131407411962059)) (lf 3408231)))) (node (node (node (node (lf 9518817198302440800260) (lf 3506547) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 10847144907794660253730) (lf 1144050653250650136) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12396716473473078722576) (lf 1144039658134208584) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929895) (lf 8191327227616722354196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537246853) (lf 136349911810059) (lf 10537246853) (lf 10537246853)) (node (lf 1369155862660448272) (lf 1026940572277702746) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1777753) (lf 1103473178103300116) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 7969741125347505913888) (lf 1859763) (lf 1859763))) (node (node (lf 1677893651) (lf 126450682888203) (lf 1677893651) (lf 1677893651)) (node (lf 2089135) (lf 1026920782142144566) (lf 2089135) (lf 2089135)) (node (lf 14967070879) (lf 1103503967784779846) (lf 14967070879) (lf 14967070879)) (node (lf 3195149) (lf 1044942876830105638) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 139648446742552) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 8855464076158700388406) (lf 1663051) (lf 1663051)) (node (lf 65427854647335) (lf 7674521155976508391444) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227975) (lf 8191327254005001420868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 11544002632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735759) (lf 7969732112650693017622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302673) (lf 136348502523944) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 1053968767111741542) (lf 1499315) (lf 1499315)) (node (lf 136904298930389) (lf 134705744887830) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 1044942876427452448) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856673923090) (lf 1008926169741606923) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 13624713411) (lf 125355869110344) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 6124985642184786214924) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 1044953872214982698) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 128654404042776) (lf 106113677910173) (lf 106113677910173)) (node (lf 14832722117) (lf 1026937276158738516) (lf 14832722117) (lf 14832722117)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295)) (lf 3391829))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1053942378832674870) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 9150593986731289870426) (lf 119311307530389) (lf 119311307530389)) (node (lf 202317723713584) (lf 891813891356016662) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473613) (lf 139649520558206) (lf 3288473613) (lf 3288473613)) (node (lf 12416639127) (lf 125355869110312) (lf 12416639127) (lf 12416639127)) (node (lf 999920078253867210) (lf 134705745002532) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1121531563521802424) (lf 1044931881579446308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 1080989263955099748) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1080983768879988826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 5903651734897633214476) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 8191246178216592326704) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 119852807815192) (lf 2886000675) (lf 2886000675)) (node (lf 1062970471896088716) (lf 1053967670016032868) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136355549880548) (lf 8191102047635353419796) (lf 136355549880548) (lf 136355549880548)) (lf 3408225))) (node (node (node (lf 221195) (lf 11544002571) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 123155772080200) (lf 11879702699) (lf 11879702699)) (node (lf 16577667271) (lf 9371999954911015813216) (lf 16577667271) (lf 16577667271)) (node (lf 1085497268139327664) (lf 1044953870872805398) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675923) (lf 123158187999243) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 131948912115752) (lf 1466539) (lf 1466539)) (node (lf 53332690034767) (lf 134705745100848) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 7305703377987562766374) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 1117024657037197323) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229558850879559) (lf 1117024660526923888) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1603336999258325028) (lf 7305793435686459179020) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 127556906319946) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565637) (lf 1053962166686400536) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 1144030862041055304) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690250) (lf 7674728321559367811092) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 10469572648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079633) (lf 1080992560946430024) (lf 16175079633) (lf 16175079633)) (node (lf 69826572574767) (lf 7305604289999667413014) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139275) (lf 100064618266664) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 1117012564825276506) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 1103490770289606676) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007269) (lf 7305703374689027883040) (lf 2007269) (lf 2007269))) (node (node (lf 10182981044251920580612) (lf 136348502523976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019870683611294) (lf 12886310984) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 9371954918371161129118) (lf 1103500669518282826) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326221) (lf 8191246172719034187814) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 116553870016536) (lf 1302683) (lf 1302683)) (node (lf 13893198019) (lf 9371999931821271629878) (lf 13893198019) (lf 13893198019)) (node (lf 128108608643271) (lf 6125012668180596998164) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 1071984267817238596) (lf 3457353) (lf 3457353)))) (node (node (node (lf 565253) (lf 9060024331) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 125355869569124) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 8634112170965712289876) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 7305658333195195957270) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 116559776374868) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 1080992563899269226) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1103490770692259866) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781943) (lf 1044943975939096608) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252030385236402194) (lf 1053962166686400523) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 14161600707) (lf 139649520484424) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 7231790286609372577804) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 105565330522136) (lf 123705863938193) (lf 123705863938193)) (node (lf 15906463885) (lf 1117009268706312276) (lf 15906463885) (lf 15906463885)) (node (lf 9076843046387410583718) (lf 828752501322055700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285))) (node (node (node (lf 2751668229) (lf 123151744958475) (lf 2751668229) (lf 2751668229)) (node (lf 792728653582860428) (lf 12886179912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 9150639022727563657306) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 7453367393773962166294) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 663569) (lf 1008906381149601846) (lf 663569) (lf 663569)) (node (lf 12282388631) (lf 136350985551912) (lf 12282388631) (lf 12282388631)) (node (lf 999919527894007962) (lf 134702523793446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16376496348) (lf 999900283352629284) (lf 16376496348) (lf 16376496348))) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 1053965469650600032) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 7674539165976971395084) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 936856486981271620) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 128649974579224) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1080990367291932774) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 7453277320681902964756) (lf 58830516477995) (lf 58830516477995)) (lf 3514795))) (node (node (node (lf 1269899) (lf 10470121544) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 131951865233480) (lf 11745452199) (lf 11745452199)) (node (lf 14967005335) (lf 9150621013826612281444) (lf 14967005335) (lf 14967005335)) (node (lf 811091) (lf 7305793443383040573466) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 131954281152523) (lf 5570224147) (lf 5570224147)) (node (lf 1581239) (lf 1117009263874179112) (lf 1581239) (lf 1581239)) (node (lf 69825364451359) (lf 134704671424600) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 11544002584) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177349128326) (lf 981890284097585206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474425509) (lf 7674737324360576057356) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 127557845844056) (lf 3408183) (lf 3408183))) (node (node (lf 125355399856260) (lf 1026943867054456856) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 1117012562409111624) (lf 14966972615) (lf 14966972615)) (node (lf 1071985919098699946) (lf 8781532965983954173972) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506539))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 1080989262411497496) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 1080987063388209224) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 1044943975133790228) (lf 16175177957) (lf 16175177957))) (node (node (lf 1206973497100812292) (lf 119857237549146) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1958063) (lf 1026937273742819412) (lf 1958063) (lf 1958063)) (node (lf 16577519767) (lf 9372063010803357253738) (lf 16577519767) (lf 16577519767)) (node (lf 2007267) (lf 7231862355198526914592) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 119855827861576) (lf 10403111059) (lf 10403111059)) (node (lf 12953510047) (lf 1117024657037197352) (lf 12953510047) (lf 12953510047)) (node (lf 123710025195679) (lf 1103496271069052996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 119857237147672) (lf 2214846491) (lf 2214846491)) (node (lf 5436416071) (lf 1144019870683217974) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 1044953870201716748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 7969885260326791331908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 126454307012648) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1144050653250650184) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332299202606) (lf 7674566193072293806102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647179) (lf 116557292929064) (lf 647179) (lf 647179)) (node (lf 1080969475564880044) (lf 1080987066341130336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769369) (lf 1103473178237517846) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 972878685319921696) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 1026937269984591883) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115221553312) (lf 128655746760810) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332287299617) (lf 1103512765085892696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 8781623047872106397734) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 12886310936) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 126456722931784) (lf 15772377291) (lf 15772377291)) (node (lf 135805324288199) (lf 6125039689778361270292) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 1044953874094030918) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 10470121496) (lf 10000375941) (lf 10000375941)) (node (lf 15771984035) (lf 139649520730238) (lf 15771984035) (lf 15771984035)) (node (lf 48933972254741) (lf 9371999948313946046548) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855513644349823500462) (lf 828759098526138390) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433759) (lf 125355869429860) (lf 1433759) (lf 1433759)) (node (lf 1396146124410372118) (lf 1144050655263965304) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610379350219) (lf 134705744969760) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716307161176) (lf 7674593222366639472676) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1677910037) (lf 1035951068658057312) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 1053958872580833364) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 8191020978444014092300) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211553) (lf 7305793455477668479024) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453079196) (lf 116561118134296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15906513037) (lf 1080983770222166106) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803303) (lf 6494001592850987663380) (lf 136905372803303) (lf 136905372803303)) (lf 3440987))) (node (node (node (lf 1188972293469110276) (lf 131950455947288) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1433647) (lf 126456723374182) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 8486529217773582450784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057856689) (lf 7674737329858134196246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 116561118134312) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1103512761730449446) (lf 15101305045) (lf 15101305045)) (node (lf 210015244632158) (lf 7674737337554715590692) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 8043492070650799079562) (lf 1144040757645852683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276495052932) (lf 1080989266438127716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 936857586492899398) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 1035944469373550616) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1144046259633373296) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 891813891221798932) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 1117021358502264856) (lf 56628540137507) (lf 56628540137507)) (node (lf 12396716465226540187664) (lf 1053967664244621384) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537279629) (lf 128653330300939) (lf 10537279629) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 1117009266290393172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004269683425430) (lf 1103490769752735756) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023635) (lf 7231871362397781671968) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 125353386082376) (lf 14161240211) (lf 14161240211)) (node (lf 1499311) (lf 954863188104085558) (lf 1499311) (lf 1499311)) (node (lf 140202833862815) (lf 1103492972668338246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293449) (lf 7674728331454972461094) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 128653330300952) (lf 6375596059) (lf 6375596059)) (node (lf 5973286981) (lf 1116992771199664182) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 7969930296323065118788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 139648446742568) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1745107) (lf 9150566961834990714964) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 7231862349700968775702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593105864873607178) (lf 128651921014824) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1080969475564863632) (lf 1080989265364385892) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 1103490770423824406) (lf 15101272277) (lf 15101272277)) (node (lf 17114800375) (lf 7674728328156437577760) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 116559775957064) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 5682263784414951669772) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162391) (lf 127555698245674) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 123156845821976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14832771275) (lf 139650862661704) (lf 14832771275) (lf 14832771275)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 8781650092559614853200) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 12886007832) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 981884784794615862) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 8412724223781565628506) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1974385) (lf 7969786155846221561878) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 136350985674872) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 116559775957032) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 7305703376888051138596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214797333) (lf 1144037459715145824) (lf 2214797333) (lf 2214797333)) (node (lf 46734143692805) (lf 1008926174841929818) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013430876934635680) (lf 7231799293808627335180) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 1044942877501194288) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 136352327729176) (lf 1335331) (lf 1335331)) (node (lf 990906280788394124) (lf 1053965470992777312) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131957033582820) (lf 7453232284685629177876) (lf 131957033582820) (lf 131957033582820)) (lf 3318163))) (node (node (node (lf 1188989886728962064) (lf 139647037456408) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3154468903) (lf 139650862907518) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 9150621011627589025888) (lf 14967054535) (lf 14967054535)) (node (lf 1085498367919587504) (lf 7674755344256643710998) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027202705) (lf 116561118584916) (lf 14027202705) (lf 14027202705)) (node (lf 16644513974) (lf 131954281152552) (lf 16644513974) (lf 16644513974)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 140204243271902) (lf 1044949473765752868) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86322065875085) (lf 1117021359777448042) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468216364308684866) (lf 1144040760733057126) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1876069) (lf 891813890684928012) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1071965575314260038) (lf 3309873) (lf 3309873))) (node (node (lf 6778331173) (lf 1144030862041055256) (lf 6778331173) (lf 6778331173)) (node (lf 14027448523) (lf 1053958868151468104) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962027) (lf 1071957876316946452) (lf 131407411962027) (lf 131407411962027)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109426215) (lf 11544002600) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15101206735) (lf 1053968763756265544) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574827) (lf 1044953870738587668) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11610988677) (lf 136349911965816) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 1035947771532460122) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 1103478675661520916) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 1044926383752790048) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 128651921014856) (lf 5704425491) (lf 5704425491)) (node (lf 2089119) (lf 1053942379906416694) (lf 2089119) (lf 2089119)) (node (lf 140202699612367) (lf 134705745281094) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 8781532975879558823974) (lf 3244301) (lf 3244301))) (node (node (lf 1319071) (lf 11543052312) (lf 1319071) (lf 1319071)) (node (lf 12175256455500754599946) (lf 9371972910223507357750) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13208400242012121219110) (lf 7969669061156398088212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 1044953873959813188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 10994736874783047434250) (lf 116559776546900) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794259) (lf 8855446078252865290324) (lf 1794259) (lf 1794259)) (node (lf 140203907735727) (lf 1044925283570057238) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1080990364876013670) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 1103512760656707606) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783975) (lf 7453376406470775062560) (lf 17114783975) (lf 17114783975))) (node (node (lf 1252017190694215698) (lf 1026940568519524363) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 14161584323) (lf 128654404042824) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 6272559594774731063308) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293463) (lf 882806693846089776) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954589) (lf 131952938975256) (lf 123705863954589) (lf 123705863954589)) (node (lf 15906463941) (lf 1035944475413495892) (lf 15906463941) (lf 15906463941)) (node (lf 9076870068535266394310) (lf 1044923084412551188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597))) (node (node (node (lf 1368199) (lf 119855827861528) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1080963976596946998) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 9371954915616207143002) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792661942320) (lf 936849887629803542) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 139649520590974) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 126455380754472) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 1103512761596231716) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2007277) (lf 882806693040783396) (lf 2007277) (lf 2007277))) (node (node (lf 1270031589404983306) (lf 1080989262411497483) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11953940565910847266820) (lf 1117012565899018330) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7181492323) (lf 6272586616372495335436) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 1044943977012838448) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 123151745351704) (lf 3422871587) (lf 3422871587)) (node (lf 1062970472298741900) (lf 1080989267780304996) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1925227) (lf 1044926382947483668) (lf 1925227) (lf 1925227)) (lf 3440993))) (node (node (node (lf 352267) (lf 12886179975) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 125354795368520) (lf 11879702695) (lf 11879702695)) (node (lf 14564253847) (lf 9150666047623862812768) (lf 14564253847) (lf 14564253847)) (node (lf 974947) (lf 1044957169407737878) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 125357211287563) (lf 1812111379) (lf 1812111379)) (node (lf 1466523) (lf 136347495497768) (lf 1466523) (lf 1466523)) (node (lf 69825498701915) (lf 134703329247300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 7674638259462424887334) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1144050653854679160) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468229558850871362) (lf 1144050656337707128) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1603336999258325028) (lf 7674728317161321299980) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 972891881070067792) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 1080983764853276696) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 1026940568519524424) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690218) (lf 7969876226739257507860) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 116558702215208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 1117021358502264904) (lf 15101206673) (lf 15101206673)) (node (lf 69826438324327) (lf 7674539171474529533974) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 12886007848) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 1144034162589548634) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 1103496267847827476) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007253) (lf 1044931881311010848) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 136348770959432) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526449) (lf 116561118855252) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 134705745313866) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1044943976341749798) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 123151745089560) (lf 14966579355) (lf 14966579355)) (node (lf 14698537163) (lf 116561118134344) (lf 14698537163) (lf 14698537163)) (node (lf 128108608643239) (lf 7231817312605183361044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 7969930297422576746566) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 9060286475) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 126455381196902) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485263) (lf 7674593214670058078230) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 116559775957003) (lf 1695883) (lf 1695883)) (node (lf 417829) (lf 1117021360918298730) (lf 417829) (lf 417829)) (node (lf 1558297154224275530) (lf 1103492969715548186) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2023607) (lf 7969930276531855818784) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 1117012563415990362) (lf 10671546515) (lf 10671546515)) (node (lf 15235342531) (lf 981901278542774356) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 7305577262904345001996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 972878686393663536) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 100060390408216) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832771269) (lf 1144030866470584404) (lf 14832771269) (lf 14832771269)) (node (lf 9076870068535266164902) (lf 7305649324896429572116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178841))) (node (node (node (lf 4899151877) (lf 125353386082328) (lf 4899151877) (lf 4899151877)) (node (lf 1062946280693907620) (lf 116561118724180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 9371999951612480929882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 7674728322658879438870) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288604689) (lf 1026920777309929483) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 139649520484392) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 1103489671985922086) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 127555698196516) (lf 2089087) (lf 2089087))) (node (node (lf 10537361555) (lf 1080990361923141643) (lf 10537361555) (lf 10537361555)) (node (lf 15369674949) (lf 1080987067414872160) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 8191048000041778364428) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 972885284000301124) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 136347495497752) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1117019164310962278) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 7674638249566820237332) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375461))) (node (node (node (lf 1400971) (lf 116558702633044) (lf 1400971) (lf 1400971)) (node (lf 1433771) (lf 136349911810120) (lf 1433771) (lf 1433771)) (node (lf 14161600663) (lf 9150639029324633423974) (lf 14161600663) (lf 14161600663)) (node (lf 811059) (lf 7674728324857902694426) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 136352327729163) (lf 10134659219) (lf 10134659219)) (node (lf 1581231) (lf 1144034160575987752) (lf 1581231) (lf 1581231)) (node (lf 12913153249393756454942) (lf 134705074077790) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 100066027552792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453701) (lf 1026926280371372086) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 7969885229540465754124) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 1071975470918910040) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 1144034160575987784) (lf 16040714439) (lf 16040714439)) (node (lf 16175177963) (lf 7453376399873705295892) (lf 16175177963) (lf 16175177963)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p36215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421289fc07501ee055a89ec569006542d606d90b4a2770f1c7ee51398c1a1b7284ec055032a050a3b0d09d0ec144de30883cca26b15142125133833214ec0e2513188b604b2897c51d225b10dc26d512b8c0a09823d3c7850f4d1cee413873a810b01cc06a8041010944a607a81450269449e03e819f223944960f78fc8a2470654066512183b607f2392c2810c9902be39280aea23f03bc1f880cca23b03bc88dc3f301994466328840ea22f1e44383511580f21bf488051138e7a1e4a888c8110fd941ce1379072a21f03bc885510d8f261e8641487a0a21701fc13a80cc93f701944fd471f815e1c7c413870700d600141005097854203323cac0af212e04da391c0af0e3e1c8c41388170e0e1e54884c069220f001c1b743ab81020eaa882c05704ee0332881c38d081943ee87d83aaa2030f6c19790ff870e0dc287bd0f7015d43f63d4840ea1f7009406650f98842033287bc72321eb1c2c03547298e5202ba879c45d096d43c60a481368923149424850ef8e161eb2867c71f015d0806100821490571b3c1764811905620443414759a19e1d62876c66b055943ae114803b00cd4286385876ca107052406c822b04d642843e787590426003c0029082a1431c3c39b90a0a1d319ac15450e78e661cfa844c015015e422437a47658f9e1d92872c27b0c991e3640b878ca1c7077413050e181fe41d23cdc7850f35437e0b99008a1bb012412790db83ba07da390c721015d1246057841309221c7a86cc27b0cd9423e0ed908ea183013486050d781a2021403490d58e161c5a833c05720cd1d762148448846701dc119422fa19608bc3ae8820a1a71ccc3a450d18f5e1e1438e50cf8f9e1c6a858c07b01ce095485846fb8df61eba4c7c98f02322a2a866c27704391d76406875ca0af10a425090568e031c043dd506784ee419a865c6a30d89432641887c590561f1240ec81f10391c9e39380ae8f6b20ac3da50c7883a19c2835c0e520d51cae39588290e1143161fa80cca187100428e50c183b607da83ac055034241d23afc8270ebd42fe0ea859304311d5640b8754a17b1d24385c8170e1542d611590b4a17702bc84b813ca17303b42a281caa16f0cd41eb50b58072019a38ac8290e2941be837828ea1673ee43ef507b8d0641ec3ef50b18092026a11ac07703aa429411a8753215f20a43b050ad837e0c9a849c1870ea302bc043871f104e1c4a37ec79b0df702bc37e87288de71d443ac86f30df61c1c3cc9092a1571c8c0575093a12601aa854c8170f29429e3ac87cf0f3142960ea8214a1470cbc1bb50a180ce000c09a509f810a0a3438a909d90521daa84dc08121330fbc0665095a12a02ba399c8170e65425e39988170e4542563928fff02691dbe37d876ea127001c1b8506b80f605cc835472f904e1cba848c03b01b20524836c067015e41b4383508f8506015c169821c8e8320043a0507fa0fe1d42846c18d0269422e41387508e7b20a439e4791904e1e42844c8290e41421e3a281aea10b03fc0a147358e6a20043ab5083826a019c840c72f20ff209c383507d90521caa83dc82f101d3fd60408ff4a0f31bec3ac507790621fde41587f6a0eb0b540a142018eb202bc37d872683f307e400e8200a0e707541095071851a41be057876920db209c38f506b808e026a834c0570506419e0ed821ca0cb1174094480b906a195437fc6ff1015418e35187050dc5418600f803103ed417e246848f07fa3f5282ec4a913753ef63518fbc8f07128c204901c8e071c0c3c1505b8d3e12c436a505983ca079c34c502b89e240aa82bc44b105b1eec36387018e02208a382c7051059415604783d6a0a71a9436150518d461b92827c81b0ee320ac3b847058e0a2064363504d8d6a1a6c17386d4a06b1a6c81a504b8d461b1a824cff70065411e3db844aa08b1aac372477b905e1dea821c5290f6a20ac3ea50418852112a81fc4e30db940f6159820b0591204e4098682a077108433847b7903e1eda81cc7b30f8720bc3e150378f8620bc40c50358b8e1b42819c0eb054940c60df854e8ee7207c3b9429b85460a6c066502f8cb61b72816c4f1011e06f40bf502b8376023c0bf50298d0e3f2a813c27d04914096276860d06be0f32811c60309c60e9c1e650218dc2194c80fc82d105e201a80ec6c3203714a480cc81d103e1f5a80bc1df03ba0bea80ac2fb00fe077413f8248a027120c23d8110a01f139c807501189d2403e0cb81c4a01b040c091500b81020fdc19d83aaa01303fc09150078b3a1a62802c0b901920712801c0590d760df2800c7971fff200439a4ffd86fa3fee2ce85a70d313fe605f80c500653fde0ef81e10d313fd61fc83aa9fe71acc3684ff18d9e12da7f7c40101993fb627483d29fd71a34349848c9fd30f6c208452d89ee14b20e6c4e907ad071e0e680b5038d3f9e30886dc9fcb14f47f1c3f308493f8606381c89fbf03ac19282ac8923209c3d4448b89221a3c2454fdd8a861b727edc5350db93f660cc81c50a6e1b727ebc3f11fab0164199837c9fa70fc42124fd187e614727e7c6111f9b1a247e5c4f10db93f2636285731f8f206c3f0c82b0fc13f163448fc38c223f0627486dc9f7f1a8c2e086131f7b1b143718fbb90323ee6417882c9f6f043c0b34fb589461b227d9c6a70d8d10d62198435006508960f1827d0449) (ReplayFast.packedGroup 6 0x1b1c41187db0a5213cc27b924b127148d691a84a710c548d690f89670d461b0c40d88191f721b9492789290f8a48f490f896709e613dc49c84e1246a135a931c5610065497649c925b89ee130a91ec07500f2109c218923ca49f100c089807900ee12649308939249e1f543da87f70896114433e834724b9493e92d924ea4c301d403c920b24bf10a4823d0470f8d49768119256a4b7149424c921f12ce1a8c363921f12ce496635188191f721b9292bc5e512b5493e24c852b243e259c27b924f1271495640d86c6a4a7138c928c69d2271493e21b84f3111a4936272924b82c2135a3ebc7d50fae1ed440e844b0cf21b1a924c12108c9491e2b0855f0065491624c844b0892044c1a3924383060f5c0d384030a6149064a484eb1119425e14c9096a47f1a1436e523d898a24e291dc6370c6a033491b84230a9548e631b80cca46f06f40db80cca46b05844465233903a3eca918c07500f2137c273922f9272482c494522d848217da915c55d0b1148a614f8670a44f257c912c60b1191488e0ee8248a443180c306895b2436254290fc30311f1487630288c8a43701e403b920ca433184446452178d86485640e87f8a4272074363521187e6108c066520f80f201dc30385ff12a2256c906c5550bc9482e21484c4a4131e6485490792156002c10a520780f20f9c3ee520580f603940665203803607da900c4e309b544468888596839b0eac19a81cca3ff01340fe51fd8e2a1e4a8fdc371222e01aa88dc19901da446a8fcc827200204f28fbc72f0e2547d634e81fca3e7158c2fa51f181aa010c3a851ef89d6060a8f6c03d07060dc48f5d11700d147a67a58f53071e3d1a7a5c38307123d2a8f3c279063e43b28f2c1072139478e288843709a9478630883d4899f133c7db51df8336050a8eec43709be140426a51db81ae010c04351818c0246028ecc1950646072a8ebc5410db9475629f86dca27b15ac89e45b18b5a16c434c51d3a0d605cc0238259025a474627691cf8d3e1b728e6c07b0301472e27786dca393142c2a3433d867e0cf434c51c78f360dba8e2c4e90799470e1f8837ca38318d437751bf84f203ac19182a4a0ff0744875907f042543b607790eca37b1c1c8ddc3df0fb946e602a81a1019946de29e81caa36b00dc1c691b380d246c686a8086a35f1c443d78412a35b068c0a151ab8c0617ea843c72f210d46a62ae8586a34f17fc8d2c62d0bf1448e02a9122a34719a436e51a184e242aa8cfc6090db946762a28ff0a3370c748ccc2b505f5465e18080cca32b09e40d2911ca32718247e54fef834a3fba8c8c64b0c92463e2b185faa31b0cac1b7518b8c5e03328a2c1a100aa45128c4c58f06f9461e0d78747810e1c543a35185866e0d9a8bcc40122f1460e17182dd0d313fbe1438feea30315742fd517f8e5a1c5a8bec5ff0bf545ee877840ca2f31bb48b151778e6604da8bac64f0b9d45ce29381ae802b04dc7ff8014a12345c40729090a2e3199436e516f8b061b728b5c7dd0e521c1c3cd916aa2db0e44037516ba20e01aa8b4c3cb0db9459e34d86dca1a706bc8698136a2cb1f7484350fd8fba43f28b1c2870c954586223811ca2bf04dc8aed0e702b1456e01181f6a2b307543af823684b7096c36e515789da1b728aacff703fd454e1ff8fd4a2a30b14174514f86420ba28a6c6b90ddd452e3d4840ca293180c36e51478dda0a1c18e513b8b0a0d9a894c3c50db9447e07c81870e261cec0ab511586660d9a881c0ed038943fe0bb86dc867313a40e4433786720cdc34c50f1831e1f72846c0672102423286bc6b90a161bba867c7db0a51428e13582270081404609484ef02fd010606a80412021427e0a4908ca1271b3c2e95091a2761092841d0a706e14046039909e8ea301cc3a8500f81a6424a7fec0591ff93fce1f19114905f0624848482981ba440a413c3e52145207e03990d6902f1a6c7f9481589e24042409c4ef201d203e0c49128901b016488f4805831243c2401c189210520061ee90fe846b09bc11a47ff809a07da0abc07502ad056603a8158873301e41cc439780f20e5a043c073010d02260398088846f01dc11b439b80f20e6a3fdc81f10251fbe40f87ee8eff207c3bf47e3903e1f8a216c81708591bde40b86f68e5b205c39647dd904e433a378c8270de11e7e41387fe8f0f209c3cf47798f0e1de23edc7dd0fb51f2e3ee87ca8f771f743dd47f5901a1fea3f8c80d0fe11e76406879c8fcb20343f246f9905e1be23f5c82f0fe91f4641787ea8f0b1e1440247cf8f0a1f423d7c7850f5d1e3e3c2878e8f9b1f3c40147c190021f323d8c8010f811d2e400874a8deb20a437a478b90521e2a3a7c8290e9d1a0e40a86828df3203c341442d8f6210b200ac6f900291bde37b80148deb1bd400a46f18de20052846c0f9211944fe0c3913ea19b015c866505b8d66416a813c07f204d4036026900c9fcb03b47f245898d3a162210ec0570439088602b8220843f015c10f422380ae088a124c07f04911b4634d86d088c31a7c230437d80b20df20a1c0550285026e03d809a8b0f1a742c3458d8d3a16322c5c69d0b15119e34f846688c71a7c231445f8d3e117a232c69f08c91b4e34d86d28dab1a6c36a4fb780fa3eda0b3c07d02cd40d63589034844b015c1125145850e43128a1c153035d45060ca908580aa)) (q (ReplayFast.packedGroup 6 0xf4a98dc6130dc54c2626f9308a61b1824986531986ce0f5298bc07b003201fc01481fd04c54c5603d807f04c2097430792f0a6271f943ba531180f601fc14f92f4a60f01ec03e9306a61f139c25788f8a61b020403d841d07a54c2e2aa8572a613020403e850509b14c1e27581bf02fd4c1624d9040a603020403e84e12601220e423811911054c0e3bc87bca02301ec013801900fa40440bd53018862136a97fc6db02fd4bf600c802903ed4bee01b8066a5f3172436852f78b361a6297ac60b04c14bce13192f1803200a40fe51a5810201fc8d247038d4e1c0a412c25705511c0e16586c70e062092977c50b0a914bb627b84c0a25b020403e912ca5d700dc8d952e980f601f436d817f22820602973c6b30da94b963fd8832a5c718b433846fd8dfa0dba970c27d03c6087a96fc27725ad4b7634c81e905f54b6e3ea852aa5b301dc1348726a5af076c10f52d583a21bc2969c3e7065e164c1bb52d18b260dd2967c0f90f294b361d584e302594b2e03c83e50fb94b2696485210a4e3aca964cf950a4a3ac2963c6a90dc54b1607592c3832e0332960c66b064a0a9a95fc0eb257b066406652bb9ebe0e347bb52b98e26476a95bc579256b3f1c36252a180aa4a82925c43724954ace2aa8576a5634a2c066807d05f54a9695282f0a55f1954956c6ff10414a963598197254947ae8f5836ea55735140a68d2ca54b4a940e552a9828e054472752a78d664a9625992a385d21b52950c05909150b3607680e51a850b1e163867b05994a7e1909150a53b0e1c1ba4785897a0e5a3b3c7850ecd4a6e07b814721cd4a660268128a52f02dc0e55295831a03e40ab529384f20a92948d0ef081d4a3e0688088a51b03741ed8794a2c301148b0528b80fe09fc06652898c0617da943c3ad1a811cae1c784470e5601a2942c0f501f234ba395c72b0239439e0c6815721ce04da941c051250316140fe527f80a200ca93ec56524f71af434c5279817202dc3768648a4e70a74308925d812209823b0c269051a1d8411952438c1a162a920c26903a608da91ec651052525261fb8948a463365c6cc846f1b25258e3e588370f921fd430b85df055f19dc37042a7855e02dc153495189e202640c1492992520c9a49ccfb90dc124a68ca854e922b154c2b9488d89ce117a096c43709ad049e096801b024d130e261888c90c7185c37144c3922a254449c84c312c6218c258892890c71254930811910c52546261896309ca2542917c27f063948ae218845e92b717fc36e494986760df248ac91512b625242768928a44b182c2e752218c1e1b7290fc69b1fcd48662b8920f8fc61fe265cc6070ce9322e30286dc92cf0ef436e495f8b9248aa4adc4c312c6254634d92190db92526920807500f225249058950929325244a8c4e3127125263e287d50f8e1edc24b921f12ce1b6c2618963085213dc2248529068e0d34204895112be17242c3868d0da12326270843108c121061d391dc8987130c40d8c8a898748944a887f70986486c4ad44c38fee130c90787c500ea01e4464894924621b74344869f108248ba464c7f70986483c91087c5243e259c03a807924b624e446486dd00ea01dc446824102c232e2910c7c5243e259c03a80792441130e3e2921f12ce01d403c84c324622524910c4e324b9130e912895112be1fdc3e287e10986487c4b386a30d8201cc9398949248624a491e846508c20d1c24a85710d86154441092210dfe24542e584090ca6184c2fa83b9075a3612921d22512a21fdc261921f12ce1a8c24c86c31046232491087db24ee0d1c92152778f6a1f842b8867d089149ce3e284c324e624a491e84af08c149ce3e2807500f2482c49c83a700f21f1403a920b23ba24e2933c43108c94896645881b0fee489490f896700f201dc303860124ce257a912cc8b10361f1491289492462495e34e86dca44b48941a380791916206c3e28075098649cc494920b1272183424c88230fb6138c4649243911a0264921522580f2322c40d87c500ea130c9398929241624e4306849910323ee43fb87b5243e259c03b8449084e19f49129256a4eb138c04c81610301489627186a30aba0e9c26a92250be949ce90f896700ea01e491e925b12721384938c35f08c9322e48a921f12ce1a8c645894909461b1a935c6bf0925489e2178462a44b184c27986e09917487c4b386a3122a322c363521d8fea1792645c4c3092a127449484e711f310bc23047d786be162a261c88d098623e449c87d71292044c27586dd0d3e24a4930849d1229130e47c89390fae2524912895f11921b6c90f89670d4601d403c80770c0a256c30b85e30ff21ff43fb881d0f96202493584c291f323e490e922691f310dc3eb894909be1b74420c4df108201c403a807311f22234464816109ae322c18082ff0a060234066526f84820bea90ec7d71292137c90f89670d4601e403b921d12b6185c2f187f90fea1fdc40e883510121b84935c4f30ca61b0c20184950a8d499e4ad85e38c2e178a927c55d0be948d634586dc8faf493c494849902261f5c0899235249e24a424c926724c224e403c80770a5213cc935881b0f6a1fdc225867d0bca256c936c4e3074e1352935d21f12ce493c49492698932412a933d261086e24e2927c42f249d49963ea8528a49f223491a921f12ce1a8c2778863094e) (q (ReplayFast.packedGroup 6 0x242a492c925094a240a46ec8dd0416251a453c5c90849219643282e706d6016402a8021002e229c73886b3091e1b4421781291c1e051c42685c52755390e0a4884c914f21941b58e4305ce0314059805900aa008400b86b3091e10bc0948d97114e213481a8424914f01540a78e29064a4aa41158119114d390e17380c5018202cc02c80550042005c7228425206a21340a381490d66123c2178fcd025207146d9489d8f160d42426c849277e2132432d2e706d70dac432889d1c8536ae6d58149029e363a6d5cdab028e38827a0c2190e6a04f274bc021002e04a244ec0c50182147425884710d363d047bc86cf219e227427186dd0186182405986110556015401080170252227c4578e96a19f391481f4f798d36031405986d3275a109427191709e830314060851d096211c434d80b30042005c0e581c509ca1b74722889d1e8204a46f44f4180aa3cf60a38e56913b1b3c17393c11139390e2588e429ddf116c36e4e45818a02cc30484249c871a6c3598e450da6390c7bc881581660314212881522e1390e43286b31c8a1b4c72180c501664eb4212866b064e227c1158f409c8b21943678e449cef051c0a48db49c8b008400b81291c8a051c70c4e4580aa39da721c05700aa008400b8e43028e04a46ea486590ca0dac24a885b1c8a21ba432c8650d9e125443085c520b64eaa432c8651ca31acc369486590b60dac4378495002e008c366886503fa4ea44308e458d52230e46186e492bf245c36e486586d621bc42d86cd109212547778e45109e0b9c42686ab10ca1b84461d0cf106d219602c80570c2616fc43086190416187c43388650cd20a7c4af88c31d95391642d805900ae213c173884d0d5614a442587d31f721b8430985bf10c21864433860b0cdd245e00b80230c1a18440ff48af8292053c6ca48ab80b2015c31985be86d73cf4367891706d612c444ec8490042005c45381290232384a1b5c917018a02cc2128f3d0d9e18249dc939b0cde18cc455862d115e155c309864f11460dac454452f8f6a11421b5c84900be0184173889d0d5a20f4367849500b2015401080170a5e084410787f31ca239b4149836b0eda1bdc25881150252366a3f9c8490d9e008400b8149028e12c409483211b6d14be02b80551c8a165c0a4852f0fe5245e79e86cf27720b9c35780c50166015c02a93bd278210949cd86090cde184c316863300ca236c48989170566082c35685571c8a3bec2cb8147045a4ccc3f653c389e207129e0c01700463bbc0fe93a900ae019446d891304163c8a9dec6af00ae005c011884d277a3bbc0fe93a91e464efe1058860a77b214434d80c50166016402b842527361824337863310c2082c78f83831e2a4eee1df86dca773227c4758065109d3a5e02b8e96a76f092c152452f8fb614ba461c1ef11854ed627286dc9ddf015c79182291ddd3cf682d8f3ca767016402a8e5502923a8a79ecf3d0d5e1b4c02c8057004a005c01185c906ce07f49d98f671e063d7476d83830452228a9d9c6af0da6172434d83030cd602cc00b802303fa03040e5889f276613c48b853b380ae01547668e391d1a05244214ecd845608a476653b191b6082c4894f3d818a02cc212830300ae3c0c06180c10166072c15693ad1e7a4ebe1158848a75b015472b81491d494eae428885b10be499442a53a980b2015c9d3c55b0b794e9602c822b1e714e8e00b93a1804607f2932d34924c94e7e2e481fca65f0314059932ea73b184481f539b8cd61abc18f86d2a2131c343cb838722114e661359208a72f09ac10046f38de608529cac10d020605f29c9c32b07020dba9c8c1d1271f09cc10a538d8252048c277845ea717103487ad0f50f594e263c687a2a70f3fe41be538587fe0df274fc5ab25ad3a5e74f822b1d2d4e0e06480b903954e0631d85630b6d4dfe05c80b70dda19329bec74503594dee13680d521554de682c821ca6ef0e6431287cd0f494dd67e5809aa6e712f40ac5371831a03e409e536f83221c9a9b6c0e502d6026a9b5c43906861a62994c0b301620cd40278032a3c7138c1cf91e2a2bf063407c814522bd07060e0841f0a9516b628590d7095e4c3c97793290a8e450416e842f0d3e122422f8fd70b5a1a629b4c41f26cf48dc9a753658fea1f22543c98b02322a1a9b1c057043e00a4066536190361f842b8535f8c664d7635b86eea6b710bc9acc6bf0d314d5e35a85cf0da11ef61a684510f721ef43f287790aee4d5633f82c2a6a70d349a8c5550ae14d3e275854aa09f10dc26a8949092519ee33d87e50ae619dc33f86c5209e0b0a33dc77510420b0c33d86c4a69b065c945496389ee258c33e86790bbe4d2e83b86e092c713dc4b193428eef07bc16187750eee1f943dd85730cfa112a9a4c497268f0d3493b44458cfa11142bb5345874e0f5290cc6170aaa48642ef534389ee12fa9a0c5550fbe1fac2ef533f8c2a155c2ef533d8c220264130518f810201fc8c7533b851219527b1cf6307063dba99cc6150aae444299bcefd07063bfa99acef11e02176c78553338ee20b0a998c6b10da54cbe32f8424a65b00a410e532b89664b9a986c4e926194ca6217850b0d721232993cfb90dc54c66040807f230201ec01580190c064c628d2c5ff23494c963dd8448a64701ec013801900fa4c860948180a63f1eec341531d89e2) (ReplayFast.packedGroup 6 0x372c6fe8dd901b608ac6cf93cd1be5367e02b8dcb04e60fac02a8d91018a02cc212864f1c8a0304010807920de1b74867818d09e2059c6cf53cd875e45c27bfc405018a02cc02c8f7f1bd2379c64c8425070637946f69399877e45c27bfc4051efe4e642028059279a33f47b48f77070639149dd8f5ea79b01642028389071e3d9c67c8f5b279739149dd53c99efa0e247b6539980ba016425b845d0d3e44ec40a8f609eff017402a8f7f094a4ecc1c19399096e117472993c782923a829ccce5902923a9a7bfc40500ba0314059805900ae01549e3886909463da472c8f051eee3a9c1c18189084a03647af8f7d0cbe19ac1d68f7f1e7e3dcc1f5859304560cbc9cc8376a78f101402e80c50166016425b869f08ba116c89d8f61277f45c42124f619ec20e0c7b653bd80b2015c1c1803d1dfe3a8c79c827301b24e96033939b8e1e48c63b78292a2773d9c77bc3831eb925a60128017227525569cc800d06ed217e02c80571dfe4e943358f6c8fe716149d144078dba494442f4405871a0e441c3840900ba016402a8405080e1fcc77b90f31cb6052475647f380ba030405981c502ea49443f9869f12a9101e202838d07220e1c204805d018202cc02c80551d0225cc0e28407028e32bc7348e6d12d2396a203c387080a01541c88e8112e6030405981c5071a102402e8059080e381c64e8e0312d312dc4b484ef0b021b72740c14f029248c24b9c05900aa38940a38dae92d31a7c02e80c10166071427789558dba217e304896912e625542aa93610d911fce02c8025002e12dc1b38f86880b1fcc202457589c6391a205c83d0fb910161c68391070e1014205840900ba016443486c91036208440c88230fc21fc47dc87db0a5615d442f939b24e212dc7408f86a4e310bc2769270a7373e9c7c5835f096d15d6433857510c24e6c309863310de4ec635186e08aeb1a942a985990aea4eb61148848a737016402b86bb0b8215442b84f33874e17d23f9c38d0722017443487f30d92206c3da811308a2474442a4e8180aa016473480571e361614774822921d61c1c3978805001203e44178e8104de0be479952db8946129443452cf8c2202641eb52b98b1e174a8fdc321039522ae35b88aaa3db44341cb517f865e0e5a844c18d259d391e06080211f96059a716c6b9275523ae27086dc9167208c0d387db0a552136043917f023901761b5884d00ba38b436788eb1c8e12c406180b300b2015c0128017070e3bfc8fe83670b9222cc15693a49c8f1b3c06080b30396216c1c393b291d701744754e2d80ba0dac71680c10166072c72388ea9d8f004c00291fa9c8f016402a83871cda052475e49698c12180c4b44e2d80ba213a41fc6af0da5017602e8851107e017442686cf06d6100c76387f30cea0a7c425483f909a12c441f8e509237181c2c348db853e0c9a432c38d1cb520fe02e836b00b2009400b8851070e0e3476385c906ce3d6a3f9c6091d8d017617e805c880f01641c3838d1be10d2e02a8daa80bb2134258836b0fe647b4432884d0d9e1254012801706ce4e6c4858903121e236c41f80dd018602cc02c80551146082c103820500ba08ac11489130b8e246c20392db069604c472a8e471c5a0dd4154879104aa4ae46a64131826604c484452db9ca649dc0a492daa73701648fec387071a3d6a432c865116622a28f6c84d0fe61b3c02b80550042005c71c81470252372283dc7070f220dba71ad1fd010d371601280170b020d9a3f9c7f311bb1ad417386d28fe721341b588dd1ca20e1c02c805500ca1fcc73648dd909a237446d48e1a44207f246ec0570042005c35984b1120604a408c8dd71146005c011820b12264ea448781fd03de3712426c81720f62384826884d11ba0dac42892e71c6a219419093bc9c6b41ec47088dd00ae005c01192e703fa38d49de8ec9064a08b477c4e35845208ac71a83251da541ee42688a29ef3046422848e191d6213646e836b25ce1acc36888e1209a0c8442648e1818202cc02c8057002e008c0e583871dee3c6c4248ec704521724470484d80b2015c1c38ef71e363b1c81a884c9def016402a83871cd2052475d4ec790b6102443348b38b92228c20488b292bb43ac38382110fb923860fe8ee891bb1acc9cd48658b8a172443288dd08122384105895c9d7f0acc83d4e8b865647b2492c05900ae3b141168ef4913f015c763822d1ded21962e293b086d721941b5889f124a4f047bc49258d66212406180b3002e008c492822904561b447458eed1eb207f42e482ac9d17030c00b802321da229c0fe8ed2924b015c7908925277d227e06088650166072c1b5889f1d1601540a681531c4e229c7154e8b9d163afc4538ec09d1701540a48e71114e39d2492c8a70da1227e43280c10166072c359836b002e008c0fe93ad124a38d4114889e9c6b015471a81491d154f1611581511b75249649293c18d664eaa9d6c01700424ef49e093aca77b015c02a8e4102923a52432c6b306d6015c02a8021002e1b4443293bd1e42390445393bf028e374c9e0d3ab0251229e06280b3114d4efe4248057002e008c0fe885f03de3b229dec021002e4eac0948f79275b015c02a814d02a2362a83dc553122a1ab483d486586d61acc432939ba7364eae02c8055085e123a9cdc9251ef3216c42a849710a12496492849f0936)))) (q (q (ReplayFast.packedGroup 6 0x342245ac3890706015c02a86dd07823e547308f111e9614f41d880db04d63ac47c68189078e0f8c7d28d788a5f0e241c183871f5a34847c786dd0c1216047d88e0e82f705ec0ec8e1500b2015401188b50a5e366475d838f07223e1473393d9029a4eb47734ebb80b214bc7cf8d13071a4f9c7c34d1584de429245ace1500aa01647d08e6903b205ec68a853d1d76052406c8d1300ae3c6c29a88b500464f848758ee90ffe48848ff53e180aa0164734853d1d7606240a480d90e1a1d2c0d74fa1871e076470a8d150a6a01647d08f8b1a2e4f6a83fc22920fd3e861c781d91c2a345429a8fa100b24f846829170a7c34f748b84fa1871e076470a8d150a7a14d445a80c3016601647d08ead1a0a4f848f493ed9fce0aa29f0c05900aa396c0c4814901b2341402b8f0d045606c436e8749078e1c2c97d8d749f4b00dc3a84fa183b238549f08d149d8b3e2406d805900ae3b146b4803b011243540334f89851208ac4924d1580b23e9468a838f07223e247d093eb877e4f6a9f3c4e927cd4fa692c90caa7cf3a5c36e86090b023ec29f2c59310c14f8e30586dc86db09ac0e88751010e0db438b875504294f861e093dd1fb54f7e35786d09f633ec49e085caa7bb009400b869f0d3a0d9a9edc3c10db94f2e06180b30559494670786dc9ddb008400b8eec9e9b008400b91cf02513bb634f81289cef1b3c30686090ba938661d886dc9c2b05ec6e281d89c1f009400b860d06cd383675683871d5d380e7c885451d6537e622e8e969b8b12bc74b4dc3a3ce3d324a7c60d0ba9252e0128017127349441b3459580ba252c2ca85930d8638b440c8939129d36866d08eec9b830e0c1c380c50166015c7cb8f8f1e22109433588a91e95368e2768dfc9b33016402b8f1b0b7f0e4478c452f9f460e447d3417b82f6076645a8dc082f7076402c817b1c020e441c6805900aa364c7028e030a7636bc0a48e071bce1b3c434930f10aa142c43790cb0a5e206a0bdc05903b238142df85391c060e3c6f8805900aa364c29c8e03029a14f42808d99078605ea2dfc8b503b216fc02c80571b9a031405984250cd622a46ed41d9870e0e0c1c48c9b03b2385c7098dfb1c3214e49e541d9870622d40ec8da31936367a454c22b1151368e1c183871b4637d26e0c85b00ca22a26d1cda30fe637026d1c0571ba2368611488a883b30e0c1c4838703b13666060802102ce0f0c8f741d99936015c02a930f03b238547088dd51b3237e42a289691b8a36d473b83ad1b860364875883923ba383401d81d10e12391c1978da301f21bd20ecd30f1936015c02a850103b236546e88df51c1e25a46e2853b1b82391c6d88da101b222bc07c90eb27af420440241d99936015429c853d1bee365c6d98dc502920f0c723817b82f6210a0ebc1d903ae1be296dc6c30df2206245ac51f116945be3cb90a91ffe42ac0048136a2af1b2443450f38ab61622867c6930d1a123a7bfc45b22e137f6217845e9aef03f436e41318baa174c2ad858a81fb030c05986670baa183c15440fb84d61c8439393970dea41e42ca859101f603f410986f9026220643618868916b101402e805700aa3dfc8679157116a43cc25b845b1bfa4b6c1c18d7727ae3c3c8b78e5ea7af1a7c9eac0c501664efa6bbc05d096e116c34f90f31aee45c4020c0c10166015c7578f0f279a071419280409aef031406180c10166015c2128eaf1e1e3f7c0e2804182e608a47a480411aed4b6e02e84b708b6031406180c10166016402b92db27aa109478c8eb904523f7c0e281731ea235f4020c26b00814f5602e84b708b61a7c8cf52db8d3e4f548b8805900ae015496d53d5818a02cc02c805700aa109496dcf191cce45be1148149109137f686788b500ba12dc22d869f22ae10140118dfd07064b6c8b791fea5b7017425b845b0d3e03140598059277e3b9a6fed0cf116a017425b845b21e6455c2028dfd219e22d402e8f7f096e1a7c8ab802323fe15f417782b526b537f634f80c501664efc77148b5880a37f41c48df31bfa0e241c19157219e101402e80c50166015c01192db084a3c847c793d91dda08a445a52db9bfa0e241c19157219e101402e805700464f5c4b092db1f324f549ecc58523fd3e667c7932f1f314f5e02b80230b8647fc9eac8b527a74f4c114822d1e4219ac77c53d39d923bb4115866b1da54b6e1c4838300ae164c6718f2127963c426fec05d25b6455c202805d018a02cc02c80571f3e3c6c212866b1bfa3d4a7d8c6bb275522ae06280b307060e247cb8fad1f6210941d688ab1f554e8e72286dca2af433c202915700ba4b6c02c8fa31c8a345c02e8fa723db3bbc25b5157880a01741c1838923da3e5c6858f931c8a455c25b51ed8712017486790f3080a3eb41df8e451a4a1b72867c405219e4e8c1c18c9b1c264f2c6fd48ab865e0f8c06280c10b1e22ac28e84b923da0dda9d1d0cf0b7f016470345bb8b7e1a342dd50cf880a017406280b300b2433c7008425274612542518497125e4f4627688f8a79f0ecc69f53a380ae01646e68e010cd6376c6fec22b1bf9433e20283830712326c6cf8df5219e4f3c9d18dc0a79f015c6e8822900ba37f29e6c0c10166072a867c0571ba201742c28dc1045237f645a8df3a0361b2264dc025002e1a7c34e83671935367e06280b3084a19ac99780572732) (ReplayFast.packedGroup 6 0x131c8cf494b89d2071248bc4e9233d209e01f80d31099209634984648f3b12dc3a8c4ed0cd310bc232442b878a45c21b6c6671fbd05ee1e386dc824b016402b86bb0b79017e956865280833eb402c805700820db41c6805f1dfe373478c8ce11e3e1b3c092842b0db9017e0208fad0cd21e7402f853f00b23d3464e86dc80bf1e74334804100be3eb402c817b0ea2209468b8e0712963af2412c059104a245c6d74825816603040e28ff1122e3f343ffc4f108c91d46020805f00b23d8467c88151d4505ee062879d01661094327866906da00f4020805f1f5a05ec02c81a70ea23d8442f93b3265e19ac9de8f6e8ea3062c06c80c50166109402c80550ea2364c703814927de4cbc3358e091bb60fb411580670e0e4b2c3ee8dff00e64f3a3a8ceed0ea11e76334836d071a010402f8fad00b238047588750824b008400b845b024a13ac25b47518042005c77781288cd319a41b6803d071a010402f8fad02f6030c02c8055004644ec72a83b1080e06447b28ea30c22180c1e383e501b209246b78f2d04de1d42334c36d071a01047d6805900aa1e747368fa3080e3af40a480c301660164424822b04523d5c775866910491e7673b8fac885719944a744078a8a39121b6c04100be3eb40bd805900aa3d6c6f88d051cb606441b68f8501ba0f7c7c586cf080e10ac75685410dba1ffc02c80571e1a03f47a3822b04d61e7430492b904291ffe02c80571e1a008c0ea81d11e623b8412887fe8f3b016402b8f0d04d61d5483c90ab25b201cc7988d7504a641aa215c0591f0a0f7c02a8e5b029210aa203c0591f0a015472d84071c1a14940a4885a880f030405991fa86db016402f80411eb63eb46f8836d122e3e2a1c9c55b0b0d0db602f804100b2015472d8fad0a8a3ab40a484031eb612547c583930d9e1e74434820f90421b22020c05f1f5a016402a8383070e101c020820f22760db4729420f80820e1c1c1805f041e0104203838300be3eb402a8545104e36440a48dac904f3eb4020841d09d20e0c02f8eed104e1b747d6838300be01042a2840702923ad4367841d129d209e02a8e650d9e253c7a6444d84d6403a020c407070e0e0c02f8fad00aa113441380410292397c48b8e6480833bb44aa80411d5e3b8c7d8895e92ab3bb472289171d6a252e7d886dc922f031405989170849113602c8055227633dc7b08e53102a4f1a203c387070605ec1f4805f1f5a0314059805900ae101c0c8844d22763d8477e894b084a4cbc3358f631e6e164c06d822b12aa3e824a5c3e9085511360bd8fad00be0e0c1c3840703220fa4226894b083a083e1078df4929718244138eed12963e4c36791ec929720e402c8057122e3c547d08f4f0cc616ec9f28f9c922f3bb43678f7f096d209e64d8df51b3e37ea226c17b1f5a017c1c18387080e0fa406280b3085610946fa805f07060e1c06280b302f63eb41f48407085610947c984f3104e424a215c191092a147c25984af10d22154364881b0f6a11342158429026e13fc3e78738904f016402a86bb0926115474b4407818a02cc02b80551ca632b472f8d911c76399420384250a3e13a42a28e2301b2062c0d787490e161b7487589171c5d101e3678055195a107425b845b27a90db60a485451d41083e6e28fac80bf3eb4010801720ca4f746fc820f09d2017c9ed8e1280bf3eb44a586cf02f6101c6fc820f1b2a064427483e927ba125402b8d7706da209c1e183b91ba2377c7058079065e017a413c0571a8634d469c83ad0a8a3504698807902923e821b6d3dd07d213a46ca81910d9e35dc9f383ad083a1514068803700e606441f480570baa174c2c2858f104e36a403281491b4e0db46d24da980ae3e846dc822d1091209e02b8dc71b5237746dd8149104e445c87553e7a7e6377a6cac4e927ba01549ed8d94841f37e40bd840707d2252c9ee83471f5a01549f38d9f1b2a06449fa8d4301f70f248b4405f84d608ac06d8fa12156017c85480fb06ee003c10790baa7eb4f741a38d9f0d9e4fcc6ef80fd0dba11647f853f381a200dc02b8dd104d61d429f3d3dd27d6384a6fcc387080d36fe37d8410880f252c9ee83471f5a12540bd80591f1a37e47008e070d9e36fc28f84091fe211642034dbf80b2381c9f786cf00aa364c0c883df01ba015c6e693e721561ca43aa87af1b7e104432785d49b7f16146df822903a220bc1098daf058a4fc619082eca7df015c02c8dcd04d609cc6ed8e09063e19849e553e780b201cc03c8d3f077237fa6fccdf91f594f8602c80550d261a3424953d98c324b1a7c6c3bf1f19252e4a593d91f19252e7d68059129611746f383871bd1252e4a593d99f5a016422c93d91d2e379a9ecc0171f5a116427883bf00420e1c0958de8a75b1a4424950a587120e3c7ad47018e0211227d8c0c1016605d40e24fad82f63e9627992a09f43036c115826b1f2f1f743ca87070006019a7c6d3dd27b53dde7c68389070e3dda7c6cf6907223d9a774cf8b071e3e9a773cd13071e341275dc38307123e5a758cd111c2b0e34682452f8c124f2a155c389070e3eb20ecc611055505ee06181d91c2a05ec1c38383071235e4274852f1d623ddc2a7919f1fbd3ac61c1838909d235e49ed8d79018602cc7cb866b27d914be0bd81d91c2a14ba45ac1d5040114be1c183891af222d42974d79a7ba)) (q (ReplayFast.packedGroup 6 0x19ac7b18f3704da08ac147406180820314059805900ae01540d980611dfe39540a38339023a47f47b08f670a8a1094997864f10be19ac7b78f3904da036c9cd90b4823b01640308f6d0672010402a805900c239540a380571dfe06cc01c8017004608147b380dd023a1c1c87592811db10476030804100aa016472a8147007206cc19c82051ece037408e853b1ed606441ef854119f2101479c83230a5e1b72202c05900ae3bfc115826b08150476030804100aa016472a814701ea10147b58191026e018402c8041007206cc02a8e55028e0ce41028f6701ba03d402b8eff0e623ffc83e870d023a43ac22089691db110160308059008200e40d980551caa051c19c82051ece13cc202874f00b23ce419188f28e9f010402a805900c239540a3803903660ce41028f6709e6101402b88a91dfd081602c80c5016615141028425265e35bc327885f0cd63dbc06880671e7209b49cd433980b2018467c81b31eee4f240f8c973102901860d9804100b2015419c81f100c21d3c9548f5307223d447ab8059040a35b406880571dea21c438490eb0fe63b3a438c0d10072213e38a80868e9f01840f893dd0366010407d874f028e016402b884f1b063c7c85a88658e121c54947484f8e9e051c06d8339007201644278d99216a1c2438a80871afa0e446bf484f909e1fcc492484f877e0eb40a380db27ba00e403387070e121c543f98ec504d6021c42791711fc9213e02c8d811af60644965474f81b600e402c805700aa38f4734822b0722054473380671cda1c2438a8205010e3542102d3dd018a0f14848406183e24f7402081b3067200e402c8055080e1d3c3f98925109e051c0308e4b00aa016402b8e3d0fe638c40e8826b0d9e4f7419093f1058a084c3a98715010e35441e58204909f01040d9833900b207c49ee84070e9e1fcc49286cf0072015442780dd00ce1c1c3978865275e392c07a8321279a4fc429d82c51eaa064409a486580b24f74203874f0fe61b3c19c803900ae015471e80f501ba249403387070e5e015402c80571c7a0c849f893cd058a14ec09a81911e39213e0d9805903e24f74203833900ae3c649d78f508e9f0ce43a7814710720c849e6853b028e016402b8f1f1f463d5c7d4826b01ba42d40c891bc8e9f016402a8e6c83e306cc02c884f03e23ba4203874e8cd313bc334484f83660c840d9804110e221940a3884e90cb016402a88651ccd21c602c895f080e21c44b9c53d254121c602c895f1c8a21c2203c0c10166101c2a28fcb0389257e34f919d1dcd21c606080b30dba3f749e1433981860164192887106724f740f890ed1d6121c6192852e8e9f3e2c1c68fa283b318240ec45358a6a0e441c78f848a6b3e1c1c68f9e86730c9436e80c1016613c419c4205a3ae4f320f8c0591a2d06ce020805903663a8c0f88e9d0a6a1d3c12c805919861b741e283c904091d3e02c8cc3018602cc00b809b09e23af436e8667055114d602c80391ac6034429a8717010d14d602c8d6301a2015471280f500ae3a44089897300721c2c39690eb023a3a242208ebd12d2479c102cead071a3ae20f8c0410366016402a8e2501ea044c4b980571d2242d438387090e9e41f438a80db0072047422081f11d7208147568349010e25546b18e9921ba3a2496a807907663ada102c0590786021c6b141f180ae0164748822b004a005c201838d1c1a3af44b483671d1215bc0e881f08367010402c805700aa03640a782050a6a21c40c48e3d1cce392c4af90b50e1a1d2c0d948718082053c02c805700aa21c478c8e671ea220ee07a883a90e301040a780d90072016402b8055071a257c0d787490e161cb4033892519c242d471e8f0d10e23c7a670c05900aa3d1c7ab8e4b10e325a407a884d8882047229ac04100b2044c426887119c233e429a91fd09d645a48f74ce190e2257c1c8884d0082053c06c8ce103120c7c0d787490e664544407495f8a3e257a670c05900aa32bc7348e6d0d9e13c46bb4871909a081402080591ece0c7c08980c301662544152484d8082053c421483ba7ae42d22bac4e307a514d61028041029e01647b3895f10b50816102818900aa01640c58e6b030e38746578041029e044c2ba8fdb0a6a0f1c0c188428aeb015402c8caf018a02cc72284251cda15d48b842058082053c06c8039018a0304059805900423644722842519c235a442686dd09da13c427183bf02ce20ec43f8d750692081438b894f1b0619ac6b6822b10e108160a780d90072016402a870b00ce42d41028e6d0cd6392a102c73301ea203c10286f69aeb016402a8d751cb639f488f894e991f435485a484d8226016402a869d0db24f746578d05191e060c07a884d069a22226b4c0c501661094722814f00b201541d983c50dba32bc68780791a2e19ac32f8cef1a320f9c7d04ce1818a02cc21280590082015c6708d951ad20f148b88f1e9b2b015402c80571c7a03d401c894f0e2e1ccc40249259f12016449282291d9d36460208d910e923654385814f00b2015c02a8d9f1c7a369607a91769b3f053c06c8113216a43ac6cf817b1086030c059805912a210741e182a923d105ee29f817a9b3f016400b802323ea333a6cac041029e044c8f788429b27005c8ad4d918a3e01040a78c9b81b206ba4afc5250809255603b81d50de9253e0698086898f) (q (ReplayFast.packedGroup 6 0x16042e583cb0b1e354c10a8759010d06ce02a8383070e397a07ec06100b206cc0f88383070e198c29780fd1c1a14ec70181910b2903f629781b3023a01841c1838703e2198c7c986cf0556015c7878041028e062441d85951e923e4407e85330db914be0d9811d00c20e0c1c381f10cc63e4c3678041028e125408984b722ae10bc41184650fb61bd429746638366198c20387518a8a1a7c380c69b096d198e0208147107201841c181f1036603d408e8113018a02cc02b8701084a1d4425b86cf00ba3ad478a819107d2036441d87951e9e09cc3318f9c8e0301040a3883900c20e0c0f881b3023a015c28f853910c2062406c85951e2620ec38045958a3e01040a38061070606cc24a80f502260fa419c930f0e7212cc42a87cf10d2165427f486180ae3acc7478eb503220fa44078fa11d35216e06280c30cb61922424c4ed08c9195e306840b8d3a3f020f8c1b3023a102c367804103e20514455849500b2015432b885b096e455c22988230fb614a417784f324d5195e28f81f101b201040a28189076f03d486941f18366047420586cf11561254020805900ae009400b886103e2051c43483b706ce25a42ad85c30d76170442488670d92184c41086ff0cae08ac1168e82876f0104089930f008204740d988ab0816051c3678495076d07c6430811d0366102c36788ab27ba125402084070fe6051c0f888c9076f14bc80c915683e30d1c0618025002e0d9c2e188491fbe07c41db889e90c321840a3804090c304740d993dd08161b3c45584950082044c43488610d4a1b0c41187db0a5e13a498792508a5f1254298885a881701040a381b3081612c408e81b308161b3429788ab068e125402c805510aa12cc42d805d09e6124c21384490f6a1f54298440b881606cc9ee84b71c1e3f02205c52f115606cc24a88f310b6455c20588228a5f06cc02081450a5e147c49284b708b2212c30891ce924b01040a293dd036612c470786dd077e1bd2297c041028a06cc42d84b30082051442d8189068e06cc24a80f500c2009400b886911e60d9c42a81370e721f3c4a389250d8e0fa429784fe928f1a8435293a910c124960d98041028a21a44798855068e1254363881b10321ed47dc89250dca21ba49cc0d90f29249602c80550d72142c2498427089123ce02088c982264c3a382c7050dc122ae1c3806091531b3c2ea487f8e260cbc96a487189a2059a42fc68910af1a14249420d83120832426c1f70b152056119876525b1203e06280b30d9e19ac07e84250baa1d3e29f92568e03062407a90870672370c7cd46f580c20e1c0d9804101ea1bd422c83c9100a036401c80570e623ffc38a870d129e019c6b58d85045225a46b246f580c20e1c1c181b3092a047402080c100423e4c36784f109c613b40b38e7f22be224c43f85958d9214be2148700876f08a476842aba7ba341a0f8c28900ae08ac791889f12d23c3a0ebc0c303e106ce0d98061070e0e241c181d709d20aac6bc8041023a030c2a783b703e23d621dbc0571e42051c9d741d7836601040a38061070600e41c480f50226015c1db88391f4a14bc987850b0a0221544378857085211243d987c3097e13041f1832f031a04dc39887390e7a1bd43cd83770d52075c89f8e948a5f01841c483831af23e541e08fc0876f25cc0d9cfa5036601040a3805d10d106ce0308389070635e406280b3076e10940d98dc1077e45c403081b31f4a0edc1c48dc1077e0e1c02b8025002e3c9445589470b2a24e20d9c3b700c20e240208147070e015c36488230fb614bc75d8f25075a0f0c7d58d8707c60cbc0d985308a5f031405983b7084a193c020814700c20e1c1c1838901ea015c335852f1e963c447cc90b504d60fac2c987070e5e1e7c19c93e90c4d14be0308389018a02cc1db84250082051c1c38113077e23e402b896927a621221dbc04100c20e1c1c183890226016402a82ab1f1e122c27983b71be614ba1dbc05500b2122c06280c1076d14be02b8f2112d23682205c7db0a610ede4648e2d0a390db6274854e841b037c3ca41f186da1b7208ec041023a018402a81f119560e0c1c38e5327d63cf20f8c041028e04720d9c03f00e603d40c4894f01a61c5c38987330dee1f741068134823b04740318848823b01841c3805900ae04740d9913b1e063dec87587f31db506ce020811d00c20e0c1c480c5018602cc02c80571f1a3d847af8cf71dfa43ac85a8ed71e6e43a4335825723aa109208ec061070e010401c80590e121c5408e8f611ef60f0c0438d72823b04740d981f127ba0edc102c3b50db907c60208061070e015472b80f500ae3c0c384907d0e0e00e47b88079065e4b5476d884d12d106ce08e81b327ba031405981f10a8a4e6421241b38e0e1cbc3848041007201841c4805700aa20e420582051d4e396478283ad101e062407a8f7307c60cbc0d9440b80820154383872f00c20e1c7528e57080b06241b5c0f5026d06ce0d986f4840b010402a93dd0e121c54030838700720e241e091d510b60f0c202820509e60dac80d9156880b38844a78d4c840b0104383872f01ea08147548339832204da102c04101ea4f5a0d9c20d0fb90476383872f00c20e1c1c18389008201547af8f5d1ca603d408e8545100a3a8208ec0610706015c77e83871eba1c3c3b780c501660164212932f0c9e) (ReplayFast.packedGroup 6 0xb8274ec4b709113a6e12683d724ae006c1b342e1849a0f5c392823d2016020401983630472459c36e866d0d121a1434385d10b820c74170926a9d3348fc8e04e95887605049354e9182322602743c05103f936c672d87251b6209347388857075e0eac19a83430496162c15083ab066a009452f934d14c6299450d8a5d069a07bc7728e870a4a3b8a70ec6af1d01215e1d58335049a020415083410472402c1eb91a32372215a6d8ce5b07560cd41a183411b621a742c3858b049e3a441d786711c3a1bac7404e91a2e20f5a6d8c23d1cb60eac00f81fd1b613a0617a86989b630e5472d87250756009419a802f003e04ac11e8e8104ca0ecc1dd8081047202440668db11d1f4d342a54db184ca02449a68231062236c2744c0e321f93a0e27b93e89b63297c5348a631b6229942aa85e50ff229b49198a489d03459c1dd83af04ca4e7c33a4e7f8aaa449273ec7e326a539de1d58e73803e07f2738c41d03991f265348a6314c229bc53287c924b539b681b86c48f93155490e87c88e4b08e4040829f1cd60eac012834106860cd47368e6f0db20ebc338867505ea0c0c34c85a10e4939be1eb8421232d39b614f8e6b010202448cb4e6b88320fec3384e6984fe4da4945482d905a1142733c49908a1399614e82649cc7483c2f24e6189c605847e784d69cbf496436345e78aae187c2f34e5d8c2e1c1272dc2f91caf138c72ac4d71ca71a2436e4e4d8c2e418a725c05107ad39262f186171c8f1fd441a86e29c8b3eec7d94e3f86c607d42c54e11903a432a707c1930199134e26984e3073e0e8c0408165047a1b747088e0f0066107c048854b07ae03ac02882649c7b04644c44e3b8aaa17943fc87e30ae538ce5358a6f14ca0d3490c4e31869a4ada717c6a31f9138b61a692b29c4f09d41564e25a4aa388e3da87f70892388633e85e49c3f07f4132422f841608ba70ec6710cea0a042e1864c9c37064c0e44e1383ba07f2708c68500aa01642494e0f8472058c0664e0d850219226dac04110f536c624a8db10a42149c96484471b6936c66d88f910a463aba705c2eb19f938263ed87fc9b63111c70885231b61381e0c981c49c07054c7404e0181ba4e2a6ffc3e726ed1dfe1fd877e9bf703748844df980e64dea6fac0e3247937ce06c91429be306448fc4ddf81ba3fca1c5c6050715377607591d892c7185c4b14ddb831e4dca6e2c4e32689370e34f935a9b830fac9684daf84f24b126d6c0f921cd36a607790e89b43035c8da4d9f84e242fa6ccc037103d35ee2728d7a90c31384430487f80a221fa407c3db101d1bd60cf86f490e3067c438494f807e253a6cac4f1259d364627493188b5b1ae42d64d87834a451a6c2c4e52495360e08391de9b03180492741d78b3e075a6bfc4b12781133e0cf84ce9afb164c3794d7b82c213626bcc1611aef135c34b82fa9aeb100414080cc9ae720743624d6f837e4d3a430c16110c135b62e286d108de16da6b5c1db0439226e306889b0c22231244dc6110c06232c90d85550ff21f8c44d8d6983de15ca6b2c2770445358e016801b03f91c8e3918001001a47aa6a9c0ff003600bc6a8d3d106cd353e0ed82209a9b00341b74ce18aba18042c44c8f8cb24ab43644c1781b61bca584c321254925ce195837292d30fec14085f10c8d1bce76386f292bf10040d286ed0a39251e026812a924b3dd47c185db1e5d153607780eb0a9923ce4578c1b0c2a3082457c6190c2e305a455c6bd0ab616da44fc2fb0496405243fc24b0b0a07ee0ee81fa90cf28540328b0890c310c426b483b8d320cdc41cc56700651c163518704901f0cb41cb47f38b464e123bfc5f125991d660f1902684a3161402881fb04a24eea37ac3f909a21472331c10720e9191650b81ef1479190e07581c303960a94156859589d64f8a29fc01f066a4e32297c1a10639113632180cb0c890e2e120825e83e3186437188330efe1fbc164867f0b2d075e34686870d26416413b821e8367012c04d411d8716010c06b83dd06564e4c3c990a90f161eb41a8849b081903f6352855326c21b12030c593271d010602a806101fa01041c48383070e39847c68e70808303f408e806103ae01041c181f1070e015406280b30a7e11341c183870a7e14bc0d9453f818202cc02a84f10a7e0714713453f83e2015420383bf1c4506ce1c181f100aa031405981b3089b109420391711c5506ce1c181f1070e015402b81b31c7e39cc6a987f30d9e35dc71990a31c9901060eb805501fa0474030804100ae00e41c18387029e07c429f844d274638fc7398d530d9e35dc4a78c8f1c9911360f8805500ae1b6c2718e470b2a0efc1d78e3b1cca353c70d8e5d101e01cc1f1844d1c911656276805700aa06cc71f8e731aa6387c1da896900e6253c07b8e6f10fe38ca29fc53f07920f140d9453f870607c402a80c5016614fc21283c322e2399229fc3830a5f07c48b481b2855713c40c141d781fa018402081d7070607c401c853f0a72151428f80550dba05ec1e08e231cc6353c06c814f0316461a0f8c05527ba32b20ebc06101fa06cc2748055023a01040898039070e39cc36781d71c4e22bc07e806100aa0e1c73981b327ba07c46bb8e4c83e303f402a8061070e015c9d78e3e83af1b3c02a80571c7e13a49ee87f31c6608a40e881d71c9a036c13586dd0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x10a47918e71083a0e746ca8547068e125422483670f66013c3e1818102aa482a791c42909e202641ca8f5d1eca1a8c5538f231dc13d9604c8c751ec7126473786c89ebb10a42789167072a31cc6438f5989ee4d0c3e387c50f6e1f547ac8f5b8a56112c0d3811312a13d6624d8a0e927708e47a3893b0de22f127abc2f31999388640d8e6f0fee38827a9c5e31ea61fac4034f5589e2459a797c429013213c41ca87f90ffa1edc3e5920b02aa0604089844f068e36541f78f2e9ea7185c90c8653068e100c6ca4f518d561b8a7a6c4f1010206fc0e0817f269e056c84c4d738aaa1a9c6b985e49e73026427883fb1e713d2e27b90509e93485c2f24f47813213c404083fb0756009419a8d95084203340ad819702fd3cf674c8f3985f23cbe1d581811dc700bc00f81289dc31b1c40d87b50f8a112c905811302aa0602062c0c507553ac624c8fb31cdf13c440d88230f6a1f6c9224e2389e2495a553c42909e23ab43e387c50f6e1f5492248379d5a13dc3e588370dc11bc604c84f101020a7c9148e6b075a39ba365cfc10d0a1bba2acc4e922cd12fe3598488869f1eec3f343498d6e170208bc3ab06860cd42c340539cb608c41ca80530d963b8c34e8eeb022e3f047588a8a822f1a745538ee11e723f0408b85e30d461fe440e834912c6484c24e8a74869349a45494117953e3cbc555842915021024364881b1042208c3da87c50fee388c37f87db0896482c25f85e5069e0d2432c8531022e04640c785590de2037c9be4f3995822a647368fc115493b8655f8ee11f822aa2553c69d15862b1454d86a314fa127490987c71d5a3f045534f378d4613dc3c18bee9e633acc708ce1110653cbe24c8aaa9e5b1264791c49d1809301e24c849d180d3c7e214849908961eec41186c89e3b1a4c34684888bcf1aa430f8e470bcd3c662148ead0f8e1edc225849718453c4e0cd810702cd3bae34e839506063f045318a5f14da298421484990626292415986a70e061b1c40d87b50f8a112c775920a9deb1a042254eef81da1092775c1191b593b8e36580531cb6402c1ca8e0d1dc53b965348a6b14da3adc5374ee384623abc2748fc50dba1a147678ee91c762a3c75b8a909c771a1471d8ebb1dca10a47718ab30aaa17943fc87b71d6a112a71dc685153a2ac456384290bc61fe43db8489092a112c1608e3a9dd32b0c5468231158a29ac5578a9b0d46155421485e50ff21fec15982fd14ad3b9e1fd86489d9f2a2c7e28abf15322b042148ebb2096206c3da898f08953aee24a84889d5f3b3c7578eb19d762a12757ceaf15562aa475b8aa69d5f3abc77084991dca258c7588ab29dcb2a7c771c5e30d46485a770ca9d12c62b1a757ceaf15893b3e5458ecf15493b6640d86c49d9f2a645608ebd9cda2afa75bc5e30d4635ce6b987f89d6315542f287f9103a1b22740d36b075538368a68eb1062e0c0c118839507f61bac1d58e0d06820d0c19a80911d021b641eb80ef04ca07b471d8a649d630c0c5344e0d875600949454c3f8b8a156c70f4abba072113a365ce5b1b621a6c0298231072a1b7427483b50d962aec5348a5f07263af45374b01a4be3ab21c9c5c507252aee7068a688d971a6c36e84e90d960fec1f78e5b1b62014c11e8239201608c41ca8e631d622c0455d8ecf150a30fc4b18a82987f3adc61f8c2d0d52179c27b934a9d9f08e411e8eb104623af675e8c6d154e178c3fa8835258e2a8a75ecebd0bc6258c30b87f7101230f45394ebd956e3b3c54d4abb95562b1455d8a810c2a4cfc2048eb98fee38764048652987b10243294b0195822c046218c3518562fbc70e8c3c96033ae45808c0500ca280275cca9909ee3ab43e58837157a3acc55a4eb18b8a3ac2759c6a90c321b82731c69b0dba13a46d88231072a398c7594eb191ba3ac2731ced91d723af4757896314e6398c54a4eaf9d5e2aba76cca911566398c5404eb9950a3ae45414ed78aaa35a2768c1ef12293b3e75693650bcd3abe2aa85e50ffa3abc54d4ec5922a195411385969d6736c434d86dd09d20ed45528ac115162af454c8aad14f613dc204834d1f213ac610e85ba9c6703bc15646cb9cb6014c34d86dd09d20eec3654e1f8d6216da706ca5f1c662972365ceb10756007c19a8343047a08e480586cb0b0e07f41328eb305591b2e1d583430682007c6d88e0d047a402c36585c51d8a387a365ceb10d953b1e5318a6f14d6258c53046cb94d2298c1d58335068236c4706900b072a29bc3658ec712c6185c7b18a729d8f29f455b861f1ec51b2e36586cf09113b1634d86b10b821a6415a90cc9d7b2a847318a749d772a0c5488eb992c62a32636c6170c3e31b275bc6170c3e30fa75ac11913293ace05a8341005e1a6c359849326d60ad40a14eb1875600bc1a1834120160c04359869b0d320ad4754c1430925387630c84f708123eba6d8c69b0d5e1bbc1fd83ab06820d0c70e40539cb6402c11883950e4a36c420c839d07f60b8436c84e907760ed4338866d0496014c7548e9d14d229bc53285550bca1fe47088a6c9d3b162c349868d1d393abe3e58ead88524d0a736c42926861a8c7364ea98d724702029c24b018a08f404085c70b9215b4359812700a63a9601982bd1d3710ec34c42e187f60e7420c80c9018a3a641704e258d463892731c5551cc64d4a170c6711d36) (ReplayFast.packedGroup 6 0x3240ce83ab202e39ca484c167233521de18b80c502ce470434882fa8ae3029c2b880c907560d04029900b0f9306740d093ad05f515c602985710d9748d417d457180a6029c269900b02ce00bc1d580cb1d323a5418e44d3853e097c1308e6b0776096c1d5868b005e0bec1a4c19d02cd029e2719257014d0b86020890a818b425c062809c814f0204029839f09c635dc053816310ee425c04e8261076603161438670814f138c1cf80810dba0a7c939868904be098426b809702c60bfc9d080cc813b425c92e80cc80a702747118053014e02741188395018a258c1a486cb12e1014e053809d013213c40298231072a08e479e86f105c224ec4a18f471ede15c449342e1927a3c8c49640a79cc202761188081072a08e404e84e922ce029c01284d305c20fbc20e841f019a38341808ee489a7102c04e42e1813a029c8058053072a0b847068fc10d12134a170c09d014e009427482e11d1e02440e644d389d2459c1188fc10d0a3b3c7748e3b1101029e2698e56813b029c34e809d0bcf0ebc36e409d814e1a7472d900b0472014c03a807305f2179c3e48909178e3b9c6b0888f0dba027430b8898978f029c34e892387761b72484c0a71cb636c477547c98bce0be472d900b00a6193c04e87c88bcf0be40538e5b2016014c03a80730606179c6ae8d5b1abe495c1da8d5906fe248c48484f71219179e1ca80530606029c4478231178e156c26185e7113130de2ad86bb0d312f1e12783b92485215e90588848f93029c72d82e107560d0c19a8bc6814f396c05383af0f920fbc1d983af10ae310a3e4d167188d029e72d8395186e029c6238db11d8e29a2053c2f9186e396c80580530c9e027417087c90756024485b409d813a003400080a700ea01cc1dd83b51ab635746af8d5906fe103c3d6878d06a2049c0e38d2f1aaa149471e47c9986e396c012823900a601d41188081072a0b8406683170f91311e72d8231072a38347574c43847a39dc1324bc1816a2f0261bce5b072a08c439283031cc63aba618c6b90d3130b6040843508be118419a811f00651c0e159870298570eac1f783d6980f2fc460084a913f92fc625184a713b12f3e064831c978f162c12783d69783059c05c802f07552e56276836124912476020891c942704c42c6492b81323d8a433cbe5154e2f3a029c0531cb608c41ca892b018a219c4b183490d962eec75b8bbe92e32eec5da8f53177d1b2e1a4896310ce031411883950626388c5da8d7316f50d264b18867018a08c41a48e23072a1b2c797920d12e2178c5ed4971872a48345f386a31e92281a365cbc717963d4c5e1434992c6219c062823d04720264278900b04620e5479c83130d96388c4b884291e5e4834509933f0bca154433b8ee10932319c10e8348942731a47588b9492e325c43fc881d178212643644971a41a2f0a4b1c867018a08e404c802504620e541818f4d12c625c45098eb718762fc43fc881d1f6a2fd25f8c4f10bca19dc33e86c517ea206c41184a308121f143ed85311e961312509c97109e2312c61b84f717e2128c7b88fb492e330b475b8c3092c702640128f4d072a258c79789710bc6179433b8a1315d3126424e8c0a942702642788ee092e3026427889710d46301c770497198f23c7c08c8a1292c702641ca89631d6e315c24c8e210d91258e04c839518c6314c35184991c421b1a433c0c504720264278802510ce258c8b38bbc92c713c41ca830322ce3d346268c49185e258c61c48679c46219c0628231072a25c45748f2f1c4a178c9068bd695d32f1c5e18bcb0aaa178c3fc87e31ad22ba24b8c231072a36c45e48f2f0bca15545ec4867818a08e404c84f1004a08c41ca830322ce3d344b88f2f10ce178c63b8f1902322842433c867184d25c66308c6518aa178c30b87f7101230f45fe496b85660b0a062c96b018a2ee44b580c512e230ac5f286a31e922732615c971085225ac06280991e721b2c7b18bce92e325ac5e280c58472026401283031e9a03146218c2b188e3cdc61a40c5813200947a68971018a27d62148f6292e3026462d8c5f18a21a8c24c86c5103639bc3b887b50d0227d408c82c31cce07b41a382651b2a0a242018c8e818b25c450086a31e91009601280c492e325c47a68c7492d713c47b98c5d12d6459c622496b847213c44b5916717c525ae214809909e20e548b3896b190e3d347ac8c7298bb13c48b38c5c9ee736c41818be29257396c0298239013213c411883951c463cf449586f11276250c7a38f6f0ae22ed27b8c81b10461f143ed925b0a563d2e0aa81a702fd15c611885550bca1fe43fa87e3106a3d2c5d9841d1b2a0d1c2b84f6f8d4602641ca8f2f154e48347b5cf4909e23b8424a89fd1eb710742a34ee188523b827a4c11920ad3d1e5df83951e5e38962f2855517b5250e37884f122ce2fa45de86f1072a3cbc90684f122ce02641ca894318d639c420e839d1b2a1b74504811906ce0bcc0278c98928710a427b8ead0f8e1f143db87d51eb6126c504493b84721bc47a38e231276250c5d886a309e208c41ca8f49083a36542a38347092a38927a4c231072a2f045e184990aaa3d22378cf47053e1bc473580250755250e4a186f1179524ee2789167127e1bc45e4492b9cb6014c11c8f4709e2026479e893b1e4624ac3788bb89e47388c04c84f1072a)) (q (ReplayFast.packedGroup 6 0x20ea25fc42f097d2e7635186a717392f9630691d097b3011c04d4bc98c12459a5a2c1ef15a512fe25884be95bb1af42b3869892c707bc56e494385f609fc1244025804a23ae30491d091570ad46e1484d9f8e1b0a3e4d12515911c9658d86a7224a2b7a378c6070ab6170c2c344d39f724112053c69f0c1623aa04ec4f710664142012c09d004a2d1c04e8025014e134c5dc40538c0e2132012c0a700a6182439287c90e4a1824029809d014e009404088ab0606459c1d786f10b8e19b463383fb17c91bc61ca86f091571824029869b1f96027452f47258c122f2402946f1969a2d144a187f90fc61bc22f3c60712c508be34d82b50d6a1a62029c09d014e402c1ca805306061c9434e86070dba179c26983b509d222ac42683ab1cd60a2417e8be9045e2f625f4c1ed1d3908be5a68acf161e08bc5a2472580a6027405384d30e4a2d2a5f2c6750546465a4fac2ff232d1c9605384d3013a0bf458786a70d8a206c3f086f196863b5c56744d38c121bc439284d28de30a7c30486f08d07182c914405380a602743418b1e80a70274053839500a6102c5d88bbf176613dc2f388ab13ea2eda2f3c6070d3a179a455c6072016156c2e188ab0b0e0fec1ad83aa97b330bc6268c39188213dc4fa405397b2107404e860900a62c7a5ecc09d014e2f645d88bbf177a2ecc35184f717ca100c5cf84a32036412a5f2c09d14be2c7c6ca834717c74ad49a84bd9813a2ed2205c607081527d64a1907713e92f061818b26927724ec9a84aa7869a4d4c49dd3250fcd219e0f78aca813b029c04e86830606219c181802507560cd449d8637146618247e5868b062e4ac42108aa692770eac018893a954f13c482a493b8c12009404086ef062a0c5c3488685019a09247e58bc105f5219e304893a8d071824053802501021a0c55383171d32425a1a1c24d05f50276304809c838308742e0409d8382027434d83431f9629021a1cbc9013b07041a180a7013a219a551c1190895219e20e88671ade2902433c41d09d2152c49d8bd8813b029c0e08343083a219c551841d013a2afc6b78be2813b10741ca86a309d202742a3849501323b82551ca991ade2f12433cac11ade2f921a1c1c1014e0d0c1ca8b7316a62a8c4338c72954739b45ae48679cda2dc21a1c0a703822a9c04e829f0686317c5518c868687029c1ca81c1068602645e288671eb92a8e2148f6486872a9475e8a98838307040538be90f9215641a147c9909a0eac20c83fb12c50d0e34d8fcb06860ebc8b34343872a28f434d900b148e2a8c3368c6707f619341d586b100620d041a187c9043a16f2551c5550c8a2a8c2b987df1ac228e25f4c1c117931a6c36e868389e202720e0c6830816029c341841d179213a42a58bd9019602e47358be9038228ca5f4c1bf05492f6601280810756073400f80e526ea4db404d868b05f606dc7344bd1866a1c0a5e4c683083a014e029809d1b2a026419a82630e0701441b34683814e0e54341869d0e061b742788a47148a28e47368a3a978708c417d49f58c3e1aa437047038d06388c04e4683814e0e544fa8bc30e062f245b48b570852357c2aa87cb05fa2c6415986ab0d052f2680583950d462f245e884291cda28ec7e684f10dba1a1475d855505fa2c4c5e9c2b325b52f465a784990d462f2e363881b0fc24d4c5984bc996a239b45ad470396ee402c5b18a471f9a13c436e868509320bf42498b1b025e1c0a5e1c9f5014e0e545968b21164639b459549f593ea0a7c55346f1a67a08e43784aa7813a014c99e49f593ea2a9c5e880a7072a0274029809904c607b45ec8bc91d5a1f1c3f192b3069a2eb2553caa70d46029c1ca809d00a6026413181ed17961a8c7b58c4e954f1a8c0538395013a014c04c8263154e07b45e18bcb8aaa3f224facbe9014e027404c8bd313ea2f2a6b0c7c31d590706274841d0382152c1918e6a9abf2d5c7568b609abb039404d41c18756007c2748e710382026a6adc4e91eb5029e30480a69ab3127c3de4d5583de2b7a3e8c7d11031323e1818a3298ef154c63ac6a51f91222615986ad0df1029e44484e3014e031451b4c698b1a16241b1926298cf436433a4c63a1ca19d262ec6bd05c9316e35992f89113138c92b8889014e138c06284e322ce2912551c5550b8e15cc55187df0fd6250a62ac11913052226053888909c60314520488989c60e7c053808118ba10742a380c5092a316c20e854b14ca222462a4c5d89c6029c06284e318ba28ec24c8c5a98bb031451e4c5b8aaa1b2440d87e10c8a15ca62bc08f264131560e081b918a1314e20e854a98a30bfc0664c4b883a19b2624c6af0ddd311e37786130bbd310e35286c4978f100c309867092e313946bc49638b9219b2455c5c3125a16ec33988ab20cd2136018801f109924ee06580b91275250e2ab861f0bbd24f607782a492770a94735484d86860cd4426492d8ab6170c2c4490b89be1b72484c1ef143521de2e38e1e8f930ad493e457189ca03160b08e54814f138c0298d79013b014c053900b013a03241d583410f91027602980a709a621dc2b883af0776098c0fa81f30d3a009404080c5013a0e7433680330afa0af417d8fb71862242204ec08107f60a1c04e4909a01600bc74a83ab01960c7243bc053014e134c01280810ae20eec1d7826104c60a646b188771212) (q (ReplayFast.packedGroup 6 0xc0c5b94ad390c217842aa8ad30d4613dc72e91250d46265c56d8f4911d62b3a56fc09d0d8d2b4e2f08adf06062b4a56fcb2d15be21842f0831316161a7c2aa86a717a61b1c40d87f7188e464c7744c478d72155427984bb188d027640e809c9ccf13dc4d6c6a31cbd21862f088610eb2399c25389ac9ccf21843ac8b5310c21d642f085550662083e107857290c3218435f8e670d3e10bc7ba81611641399e4308b2118af2c5c0b08d8509ca250c28a8511061e00740118c5725612b7693e8add1ccd218643086df1642398e0b08e631b09218656f88611641178608a88d31ee23dac17e869f085e0c0c5bb84f71efe055427b869f16e22c642aa86ab0bc21b9441888350f8a1bfc92d85db23262dd461e8b3a8bc313dc2f088eb16e93dfe17d8f7504621a8435d86e510621fdc5b88b6d0c3e3e127b8c1151ed62d5c3acce990eb1218643081610a26398e28a8f2e9c8b39148224adf91a631c456f8b7309322b4e6aa8ad298a32d642148bd316352b7e6388b4c91a7398c08a8b61022a2b7c6388f6b16ee2dc42aa8f710d2e1a2c15a8b1911a62d5c21487fb10663dfc62848d3822a058492681a50a22234a628d19316e9234e46988cf18a13dc608a8b771ee22d5c21484f71f191fee15986ab0ff53e3617e8b1905661aac97290449ee30454469875982c20bec80a89430eb2058417d81e906023614288902b1d393dae08a8b2a9eb718241eb4ebd89ee3af4864904489a713dc26987b28bc3185c78c90770bc131c61818c711eb9398e08a8c4f16d131c61818b231d7631c4731849906060c4c79ecb2716422c2c2aa8f1f88522f4a731c11506062caa6acc63326be19bc8ca866c98f31e1c389420f8fca083a638c303163d2b4e56986c8902b09a440a4c6d81c61944136906e97a71a9c5e94adf822a2d2a56cc6c315a73f1c985442d8d62171c369434f869e4aca08acc4f022a10b45ad4807a64e201a216c115085a2d723e0c0af0f8213fa216cadf0aaa045456c82fd18da10b45b18b4f16262d0435582b308521be43ef8ad298db0c0c56c4b9582323562569cd6915a52c5e0168e62962b02541554b0d810243ea56fc16109ca44b46c284f30a22145402e8c511b0a1a6c21b81610d663dd415e82b51d76139428a912d063a02dc71d8f6b03963d6256cc11516452b46174883e959331b46388c78885b0bf46278d7f08590cc60f78ad0857f05540be41159e3e0bf479e8c4f1f2604545b58b5116ca0afc7c48b66857f26c458a84f700ba3c6441887b51dc210b45a1411589e22f2456f8f93189e3c7c17e8f3d022a017421682bf168e2b6458b89b5056604647c842bf857e0cc2216c4f117921a6c7e586b3085e12c46bb8b950da223e41ac85cf023e2fa405d92e91eb50afe15f89b71352125c7b842bf8aaa046424d82bf085a1ef459c442d9ee23e3458642bf823207bc15f8ad1159210a498286ab263d0cc65678b49161e07bc7c6411589ee13e45a98b55162226b456885550c2e1aac15981ef1ad21f7c3f487eb0df21de42ef833105860e5c08c8115085a1e8a56fcf3d1e3e2dcc2aa82fd163626ec15984f11f32355456f82c3262635a27ccc11302322d347cac4b111f13e4e78f816109ca44b46c284f30a22145402e8c51a05631427c8c49b0eed3e3635586170dc23e2e859930a9f1313c45e442af855e17827c3c4ef1aed3c7e2788bc91e3e2ca27bfc4f70c2e1b9a78fcf871efe2c8459384f70c2e2c7478f8c3c9ed71acc278869b085e35dc6bf81211ed63dd2727c1471c9d3e1e79e8b2c9c8f391c7c2c5550bc13dfe27281611e7a1a6c359912d1b0a10dc28a84f3240201741d18f75056a398404a831d252e05fa7bad2dd12853dce1de817e9e7b0c0c79e4f6b86b2398279ec69b1f96182459484f1189e3aec5928b27163a269c79e8b271ed62c7a79ec409094a3cf49a883471aed3cf63f387e10fb6202479e4f71881249927b5cb21163a3dac5924f6fa69238727b5c4971ecb0d34214893a9ec7155c35686150b2f082c2cb45178a2e0e7c26c4f5d989e2c9279ec6531e7a14a27adc48d091e0ff428e4f5982fa05fc7a9c04702513d3614293789e97161c02881f69e8f12945f94d6d8ab635b279ec61309e6312279cc4390d313cde1a383cc8f871f0c2604e77969a39dc5874f2fa45e0bea791d333106131c630a8c709e3f201c7dc86e69e33185c35586e09dd713946af4ee9963a1e0c5944ee790421fc42cb4ee5880613cc2944ee182324c12767cf49134d0b2e15982ca925b181c4964ec78d3a156c93d4ebd88524bb275dc5131b093ac67588eae9d6f126424e84a113ad3ac624d849f181130ee61d84a713dd07c635581f09d5f280c4ef849713d9214602088509d3b008c0f5824301993a6603e802912852e6e35186a70d4a2e6a747c5570c2a178273bc6170d56408271dce3b032e05f2737c42f186139a605880bb03964042733ce610066398e0af89429cc30aec15e80329cb701f48e64e5780f24a3272ac0cb01720aa271dc17d030203940e54c2b98560f52712c3d501d21092711c275049138861d180329c3f185c9d8405f80be412a706c61f258d36c625384a313b935e630391669aef10bc258845e9ae718643294d6189de357e3039256990f102402f90ca98cf185c7de4c5f82aa1312627c69d0c1a3f2a5f4c0330576) (ReplayFast.packedGroup 6 0x17547be493b855e12bc08a48bb808222ea46ac23111a91766157869f23261762408c16109b517662ec8b2a8fa712942a747c980464a2a2ecc5d90f921a4415a92a28f93176415787c9022a1a7c987842f1afe048440893568f93045427591670bb21f24157869f0fa64c3c6bb81690782153a46ac3950bc922f605b80b50639204674c8adc8fa704542758f2f034a06dc3e947c9822a13ac2d682ae8f8713ac25285470a9e143491b47598836108c95845d9822a0abc25a8b2a855f0abc17e87590bb224ec5a38b9d0d86206c93b834d166d1d663ac868b2326045427582af0eb21a2c36e82b505621a5c2aa81bf0bb21f0c1818aa7163222f43518ad28eb3155415785d90eb2269418182fd16321a8c46a8bcb0f920454275841d10223eca46ac6a30aaa23524d2c2af0eb215542ec893b05fa2a9c62888bd0d4610a45e989a4954f15545a48c67163124ee18182ae917b2d547268b58855f2c7c15782b50bb204544308f3c9023182440d92590f6a13cc3ae80251e6d0abe40882af0bb22c7c0628b2d16421a8c76742af8bb222f418982af1e7922f640883171d32045445e850b0d72145a408c811163e24ec59348118bb20abc5948b271c9a2cb23e9c7d302fd1766408868b232620442ec82b516562d2c5b8811510c20c0c55388d28fa713ac36e83c7269d1f0e0b08f7309b51c9617486d28bb304542759167057a218425987c3164e06fc2ec854f0a9205541e384f323de044c3e9872516a51f4e5f789e900ca2bea3e1c115056a1f4c25988610d16464c2759167057a2b7c0df85d90a9e15240aa8403078e13cc8f781130f86212a56fc93b163d1f4e28587d290c314046c248119022218456f8b708f7b04643de4adf96561d6440881150aaa2d2c56f841d16222a9e2148aa716752c4617e88d295bf04543ac81bf162e13ac6b784f31eb20bf40aa8b57085213043e387b70eba0d3461387fb171d234e6328c611726185c469840317fa4d4c4d9c7e11c39234e6b784f31e322ff441887e126a50d3e1a7875c90c32c5c74c811509d6459c2598861037e15242a78509083e0f1c1558129002e27d2430c9b3163e233c5938115265607e427586b30966459c34d88d3078e21842a4817f055613cc0aa81130f872b7c21487c295bf2cc419887bc92772c847b28b1c90c3045429e886091a70454275854f0a8e06f40db85091d02234c0b583cf068e4d443f387bb0eba2c82469ce9912860bec16981e91d39233e95381148f8724ec225834d0f661f0c5984861822a06dc25984eb1d32151c950830f0949212e73b8b4890230454285830306262cac3e9c4eb09664cac2a481bd16111c96214904709810316304811502c203140118942818b13ac0b080c505f640b42818507251517863d087aa8bbb105c2a745d9822a06fc2758f588a573a6408a8161128640b401180cd073e140c6bd451789d648ec37744a5883e105c06642af822a3a64275816112860c5c18a8023205a145c0664115894a04546278b5a822b313c2528b65022a12946278bf1055e313c08a84a516a22184181852a855f0abc2778c4f0fa60aec3488697022a12940b08d851d76136c279884b024230b44d68b6a855f313c3e982b1022a12946388b6b0bb217845a88b4309ee10a415745d9989e045425285e1189e129408a8c710fa61c945b542af8d461b1c736881b10321fdc4088fb90bba176415747d3989e045425287d3189e129408a852b0eb22d4418188619cce2daa3e9c4a71361178624c8b428a5712947ae4115989e129408a8b68894b12945ae87d30bc214ac2528b6318ce23ac5af47d3894a0c0c59145e1822a12945b0452b8a56234c25288608a57234c25285e1056a14ac2aa8b4116263c7c5a7452b91a631c425285e1056a1a5c92684f3162639145b144a5822a14ac3e98db1141e129460f47d38bc214ac4678adf056a2c445ce87d2962314ac5e04adf856a1a5c92684f317822e74363925916e5233e295811516e11f4e5a98adf16e51c9634b816109ca493427982bd1eb222cc825452b8bc20ad44678b750a561f4c39284a3094e26a2392c3030e4a1a8c3638e4d013a23ac5aa47258aaa1c923e9c8cf0aaa31c43e98499169a1a8c46ad125159d1f4e638852b119e15542f082b50d162c643e985550d4644945e98e4d159e10a446a49a596222c3c7a489a491ab464c5aa452b919e178415e82bb0d221a5c0b084e509b614ac425812111aa30b624a93ab185923560b084e509b636142798ebb135a139489688d51c4114ae27285e11b0a144428a84f3225a3aec5ba88cf0a56128c253849913a52dde14d83268a57058427282bd0a551f4e2aa8b1b0d461f22295cf59034e06ec29587d31f720bfc82888d501992dd646785e1056a2c2c2aa86a7224a2b2a58ccc5116992b4e21492da919f233c7b588d30bc20ad408a8b1916ae0c0c5bb84f70d5623ac5ba8b3b0c2e102481048cf91a613bc2f082bd05761a5c08a816109b6212c0909301119e3882425c4ef08ca0ee40c045e18bc22d745698555109617841818b451c5e2d8a569c5e1022a2d8241cc6bb0d3215962b288389367315c7314861968212844d7484b8bc22c8a1acc35908c917862f088610932129c24a8b171d32212c4d5869f09de10bc47c845f02420d1c07e89b310771aec41d486190c217847338ad3164e)))) (q (q (ReplayFast.packedGroup 6 0x122249fc19300fa03b484c493381c64462497c16f02cd244e2d58fd491c701fc13e80cc91670f8c197836e912703dc0c3815890df148c0c58df28e5700e43954869832204f242ac55d0bed210e316866e8e0b18b42fb46a188123dba347c0db00d516462b18f9a88e30e542fa434b8b261c1207ec0d9035a42f403440c181821acc48e40c18d76010448980c10d721a3c02082e1124203f43508021002e0d2c232845f092a11c436381231b0a0274483434b808213bc43d40fd868e01041af80fd121d030606082e10696164495084f30d721a8442a886f0932397a2c8c2e10696030495084f30d4201540108017094e04a436388b318ad0d2e06086bf0d660b840598055125e3a5c43481190936315c5848dea81831ae435d86bf0d661a8423880c112c2238c15982e112ee24bc02c80570042005c4348129069624fc6c288928697046427b8ee10852375470285910f650306350849505c21b1c35986b90d7e03041a5884310361ed404e89331dc221ba421c041120d0d2e2388d848183008400b812b018202cc0e2884305de0d2a7d4d2ad0d89366e02a8d9a9f4b1f843fb89151f473e140f6823104bd3e7e3168d809f3b182c14f866e9d8b154c4188833106a1f843f786ff1d893e6e302922c9ce318247384b498b662d226fdc3dd1bf537d61368df4880b05142024f6b8d663daa726c5ff1c9926d604c89b4902313944084e3f8c2238fa3ebc60d0fad37163018dc49ccf137c7334e9d8c1e3a727ccc4e1245516b627385ac8a7f0d0429f4f9384de45626b6c22927890f463588d6c879f0f4436d83ce842f164c96990a7042d3e462c9908300c13e361c6803d00d11d5e3ab870d00ce001410a4f7f829237ec1c38fff100a004400191ea9eeb01d48444f73837a04527b8c6af050e1bba7b5c4b30da13d963f085789ebb4d7c31985c3232a19ba7a5c50f0a953cb607690c498c718d491c430d84f64afa185c30d0616033261acc630cd92fbe2808f2d17de128c61a4e599bd6051c72c4f4789ee4112732c08d1cc93d0e03d808107a93cfe03e808109b53cf64a491c307993ce60a0848f17e2123279bc14105c93c8e1f284bd22fd2d965a98b649e3f01f403f80bb017a466a774c73d0e113b3e0df91ee9d9b10a42274eb18d7a16f274ec56103e6162274dc18302fe040494c4e9988720d12740c6bf1e7139f60cb8f2e9cef18c46d986709cdb18c42fb4e678a0204b241dc42f1075398e30388d29cbb0d7421984649c9b18ac2fb4e458d763a6a714c07d00fe0bea632c08118c938860d2851c9c3b2d4c708c43726b137f689784d89b2f032c6cb4db384ea09ec2fb4b618aba16245b08db180a2161a6cbc0b9054931ee34a81df1e951f2615987c898e300b49014c65866a00ca62bcc571b6605246cb4c61853e099262bc147029e38a2628c2fd05dd31362ed8236988f3cfc1158f0498770a0c10f4c2d850e19325f8c3fd06f92d5e0738b5697d710ec088415d82ba135a5e9c041161a228a5e5c6bd16a61a625e0c03900d12e4e07a81890f292c365868ecd1d852d5e5ab867096eb11a42388ff696e713c46af4b658d7e3a6a5b0c55d0bf6436c2c44b53856e2d4a5afc47916bb11b434c4b57816e02e43264b5595be2cda586c22d16192d4e15c8032969f01044514b49850a087a5a3cb4713a6129c5f54b47894212644eb4b379d623abc7a38c3896533d0c58cc22b1e112c5e35f843b05721a62588c4f30f852ba65888ae918752c4e04c931c9623309c626849718f52c367668ef295f7013c0944ad389d6459a55dc103020a1a62553c5c5266126d627891e0927704040bf48d38d3a06f2467c08d02fd212e13d82ac8b23164437c47c99e461b8a3e1ce11276117663758698882f1a749da439d8c0a06f627586dc82b7023414e8260818b031417e82af092a031449d815b037a2cdc24e8b46837b04542758495037e152428584f30a9e1074201893b037a127442541bd822a13ac24a81bf0a92142c0d284f30a9e4c1c0de41cd8c2e40820dec2ff27d22484252415b855e03140ad849512762cdc5698b4682b7045427582af092a03140df85490a1621842a7841d034a13cc20b841f1276056c0de868b16963f2c46983c7085205fc8f78b3b02aa044c1a68abb098106f608a88610f922d2c0aa88d308522cec2608e7d0f8d056e08a84eb092a06fc2a481a50a9e24ec9839167078e05fc8f7815f0252005c17f84a4818b0abc24a80c5037a1a7c15a8e99022a13ac987842f0d7e3dd49d5815a837b0abc58f89a7093e2c720dbc1cd1fd903161578495022a13ac2ec8609083a464c2a785470d1606dc06281bd1e5e05ac1e981cd839a0e747fa41bd822a464c34580c5036e06f420e8609062a143458687c902d63fb22ecc2af022a233c3e185d915f62a9c59b84a913692a9e351849509d62a9c5f14afba0ba2cf22ecc8cf055e1f0c59385d9094226ec63389b68bb32d342ec8fbc95bf2b7c24e84a113512b7e59784a913551f0e08a84eb0b5a125408a84eb0a164a8418b831526461f0a467c8cf16551f264a187c905f52b7635d85b895a7127c4da45d9969a185c5a442af822a0abc2ec84af12770454275869f0dba06fc2a783c11bf91f4e24791ad0911056e0ad8169061e1f4a2ecc115055e176449d84eb164e1b2440d87e126a22a9e1a38dfc934b) (q (ReplayFast.packedGroup 6 0x3402313cb490b5619b20e0c3d90d3a1a6c14486610ba227ac0e0870720ba43ac7c6838719be16ac68241c18d361a742e8858f07b21b64397879f194e32dc0e083f7079907062c786870d0a193c0e082c5026a02a40c88627135a339c1c38e1499cf1a7434d8c1303de2bda65bc58f1a1a339c74585ab1a31329e84582292722345417c8cec93d7163c65b8cad13d63e342d58707194e422c11493909c171a6c7055255853e110c928c69b05e63262927c0dd0722104c8778068a49b0674088524b85e63372924d0d1081d491634d923aa4874b8496f8262a47f1a6c14f923b85e6340291cc69b24670bac680522f883a12da916cd0b2457012c86452298db21a7434f805107a60cd41b34e5f8d6218ac72f52218f2a45bc90ec01106dd486676f82291e1146f67818e8d1e0e38e477f83df1efd2a260ce82fa920f263408c8a888d6f205c2ff869b1fb61b7427186b712be19ba35bc5ff0d6e205c34d86dd120e138c8de9194a42f1a542f782faa42707b41c551ed8a3a37f40664de39bc608ac6eb4fa38d663e8a40bd1ed102d480e7c48982a3db480c29991eca40717fc336895f0bfe47e6271916683ff0d9c01881fe920f17fc2ac8906a3db17fc8b349078d6e030402e84f305c2016402a8041124213dc2498437120d1ade2ff93df234a18b435b8c490cda13cc29c805ca3d7182c98b51e9817a02c403d807f055a09828efc08100fe45f28ecc60d09da0d7c7a1476181c61d828ebc07b00fe44aa6fec0bf0176020403e8dfca39f1ac4368518f8c0a463a2dbc6910d2a16da8e6c07b00fe4bd28c8d1910bf147268ea8674a33301fc03e9198a38b11741b351bd817e02ec7b5851ca227444c6ed4c698c1a31a28dac60d0b0d46763059166904b13b41af88250fad21364269350a32f18447e5517787ae0f4c1a38395243145ce1cf850309a9458e03f80812301457e2b081f30fad456634e92209c9b39346914f5d87f6458a72dc387071a396a796c3a10be93abe34e869b0ba9396e8ac8d169c9b0e1c68b4ca981ea0ce24f5c9eb195e32b406e8e8a968b0c846c34acf81ba036c67849eb996219ac65449e9956607bc51749e7968a2d6a4ecc69d0d3e2b3c0f78b4288870544221869b0d3e264c0898eaf0d36273c4dc81bf12a1113e02881fd00620d9a221ce5b092a1a7c4ec84431eba113c4f589ab13ce278c25189d293cf1a1c34f8f2d13de319c7de89e90c263e6a227c69f089e26761c789d2889f1a7c4ce81ef089e31dc4f3444f892a396c34f868713a6128c4f18f2d13de1a8c5f189ab1c9a27a2221c49d0886111c4ec8e5b089e457a726c2411c99276634e869f13ca12744ec515f892a3d7434f8b471e5a2782227c6a3089e3b627c5d11711653cb636c90d723924bbc1438f8b1e59456e0df8548a2b3342c02890c8a2af0e3c1c88d06a2a307448a3c26b0429450e04882648f131e443c4513b81ae44b671a88b2a23f03747c6510983ba3192736c6870dae39b287dc68b1c5143a663190d6a1cf14648e050c98d3a1a7c88a4f8b8d0a1a240cc819509192a3e08c8a8e9cb7044c36c869f1cb53d76342868900aa01642474e5b9cb6220a76ac5530d4a4492500cf8b10c527c630289c18ac617da2cbc6ad0b2d1ade2ff862d0d6e19b24cfc5c90c0e179c35bd0c90cdd0b6e87482db06060ba2266c2890fe911a634f91ca85b7439c4e08a030d361b744e08a030d6e1b5434d899f1402158c31c8ed508de170423484cd05b61a624cfcf5d13fa2704501899f03de275c35b86d5092a4c2c3f387bb09da278c1a689f0899b0a0c9bc4341868213341d549c19382280431c856321ce17dc12089aea1d30c244e449c1a1d21a9c18989c0a1d33d744fe8555224a267a873c611135d4396307826493e31d7422889f109ca38f286cc60f0b110f461e88c489ebb183434e8fcb13113bee276835f08bd2d965b280328c6718cc2e186071eba19b2186c40106193b5631c8c489af70e9c6bd4ecb9d9608ac1148ed49d973b2c1168efaa1a7036c13480aea193465462450bf89ee4ec285ec32d07324e241a950b7885e23e422f9009809e402285ad30f09ce12bc027845ea167158c72650a78cc225a23b6c7550eda0a32851c60d0b19428620e91c4a13318ac8f9509180fe0a0479650878db205f2841cdf3142935f61f58d7ca0fb03440355077896a1b421c0c381065607541f58f909f533ea432c49198bb62462832d32d0199409e01d9026a0bb00ec034505598e2048a823c22b0ead03e607c8136a08b2aec091503989ce473a81bc04f024540b62c281fea05742841465027845a019a80dc03700d1355e03b80751aad1d860e98760a0331824301927898db0f84636501580ee09a4838500f83a208527f9c78f0e393fc630785869fa3181456941a383463f427e7c0e122e53f362ad85c50b113f1e0f1827d04393eee90483711f6b003400982009f6310bc24648558c022152370c60b04bd186e1d3920089f3186c27c86e09f5f0a141114fad851219627d5c3db081d07fe02881fe9f4712c43684f6fa5ca1b927b6c4e522cd3ae630191669d2f185c4d9930a9cbf158c2dc462f9cd618bc2fa4e058876123a6f9d3d9216624523fac5550fca1fd47d185728bbf3ae42ef4c6580a2319260bc5931ed925de1358c16889f1f843da85790582113a4b0d11b07e2) (ReplayFast.packedGroup 6 0x403c15685c705d5403e69d822d063e34e2031cd3f1a96163c0c282c502761ce43cd837506ee018c0068011212a09c48075263818e498c10f52a392e634f294dcd452556054c0ca8d30a51b4a3494bc1971a614a360a49289834234b2417c2c51f8e34dc1388077018e08740ed8d33044620bc6a483eb0b5634fa941cd4901b2031c0ed8e9f25ae34fc2c785a51a960fac74592831a79427e84f8d2ea503092c1545259858a0872874c0dd21ed41fe1388d4b04d234e4931907ea01f43a469b500b9f8e34da7abc27725be088c92c8d329e8303ac8914e8987b60cb41cc4c73850e1fcc1ff802b0199002e004800b1e8131161418f911a692fbe03b81d504564e5a39ac2190e6a4dc2574c6511d11188e6a580b707c20fac1f683e71a8634fc6a38d4108de351431185632511188e237900b27a214042898fe3206a2ba43118bef183e31cc24b8c449c7734b40c88d47031a34bc2c782791a720a1c6a586bb0196030c05e8c89091e0de48078e3b1a82176c7ab8d331fee00cc086927d9ffa3522807c58f046232242eb863d13e23d5c42a91551a6509f62c78d4504ce014469992ab01ba0e4482e8707211649f469b827d1a6a08a4807527d9a66163c118927d1a6a09dc69c825d045a2b3293fd26b036149f60e9826f0452085293dc0ef1a860f741ef8d0d1a7d41fe0758d3101de350c06780b720fe34d493e927b043d49f606780ef1a8603ac698907f1a6a02dc93f8d3f24fa087a93fc0eb1a6203bc6a180cf1efd49f601880b906f949ee64483dd07be34fc4f58d46a0ff01dc0a4826f045241fc41782c507be0f8469d8d471a960c7c6c3526b829249a60a18d2c846709a411951e58322063c0c58d2d1a5e47946985265a10e0894931c5a51a9112461ef8490a4bf34ec8478d3299cf4b4c673925d9d6e3502007c00f0429496e1c383891a8614e46a2510f84d609bc69c910f1a6d496611492579a760b5c69a5255866e49fa928cd3b05ae34b2927d0a9116537d669c822d1be9492e18f8d3aa47f065c321522f81ba01aa914c2d71a7544861c383eb06e943d66b58d328ecf09c411b87670c490d0613a82ad054a090401283f9068143a67e3908785a634ea45ac07711693ece2398d2c9f57164c1f590a90eaa0dc400980609f23038c139822b1f1f0e1c6be4f57844e08d275bc3ad1a7938ee268900a9c2b01dc03a8d9f9a6e362617c8d2e9a3309ac8374d0d8906351a681cc890db933fe1168d3299ef11cc1c48d4492ab2554698909d020e34bc0c78d4706422c2445e850b038e13c471d4955830e360c697405b87d6164c0ea807704e63e441b8822b0f261e648548d3920f2367c162805b19ee42aa02dc0d900b634c44aa80f3213933de6c18d2f030e34c40758b0899cf164c19583eb06ed32ee2d092f68263183c0984cb787060e1c7c74b37966e2d1e5a389e39d6e12a425189e2994f26144c484991325323625084a718652e5e23a846b0d3127ae23d848120b1189e7d98b96882b05340a881531b1110464be8119146d0576272815c8687037487a8faa84ab1a74890419f8d360a7c179819e838314348e0419f8c4e093403d825503821a7c1508299053e067c1a19251082a32ac20881c702d64a6c65d44118c9e27ac20e851f028e00ec36c8cfb01ba104467e8547249e4afc1ee805919f127ae28f81470076193c1ec841b19f60374927841119f9105603d8055224606549c181c302d643a48cd44118a3e14ec67f83df082a1ea4208441599fe0644397836a868705cc686419f8d3e07043138f53053e3304928814f04aa329c646851f0db227ac67d854b033e10540208509068510560a780d90c9e417438887af0829323631381c10d361a7c14f8f5324a2110c3cfc4b719f9189e3cf80dd080632dc305825503da098c01d869b053e0bcc64680870e2e42a4385806b0452340466e86612486078c3138d030b1e33e41f083748f3f1a6c14f82f30f3e33ea65bc69b053e48fc3358d190d3648fc12a81c10d3e0a7c06e838d07220e1c646886519ce0bcc65b8cfd19f22bec9288477028e32aa673c69b0d3a17448758ce70b560bcc67c4ce78d36492a65bc69b19ed095665b82550c1648fc3358ce6991b1a6c1798c8c99ef0bcc67b4d1985e633ea686c047025533b67d585db0f561e841cc4ce78db248a41eb4cdf809e04aa65bc29f1691095614f825516931a6c7ab45178d361a7c91743438d3a0a843059097221601ec97941c18d360a7c1798021004e145c84b81c101ba106467d41c18042009c28b90970382040434e8d63199a00ec36c868b0d3e0a8414f8b49024e0d0c0bf4b49805e006c1ec869d0d3e193c8e981cb191a147c20d808719f61c743d78413071a0d9c67b4517819207040808021004e1a7c6d781270db202640bf41c18042009c345868905420a6428b81110382067406641c18d161a2428b811116920a7c34d82f30d3a358c666925513d633ec06e80f3005e006c016869f0532182c1b381c11a01145e5a4869b053e0bcc34e8d63199a49440838ca7032a145a653c69d0d3e421c54381ef12f5145e0108027053e1a6c179925519fa1b6434282a10532145c0e54b49853e1a6c179925124aa33f401080270db21a141508299028e053c6558cc1020e448c0ca93830a2f070c29d8517030209348cd49eb853e1a6c179879f8cd6))) (q (ReplayFast.packedGroup 6 0x34d40838d2f014a03cc1f186291a8e1bac0c38d31059a0e1c37946eb99ee3eea314c075180910fe0138021001208d406680cf020e34bc03a810b02120294079802f19121bac37686991a8e063c21f8d4107ca227a2b6c235021604240178c891a9215b47fe8d3e8adb009c0108009046a0334067839b1a6a041c6978075014a03cc017856d1a96164c11583eb1a7236bc0778d311a86061c69d80af0e4e377c16a831f0e821f346a088bd02b21b7c25c86290bae0eaa2b6c027073634d411a8d4900420024066810b0212322465d8bc31a6e15b43258661070115b6084810b197600bc01686eb12aa1a6412486470ada0a84305857d04c92f0e0838109178510fe2f68742846b041c0848235087e0bea602c18f113f02bc3a08dda89bb0fe46a04235873634d40838d2f0216002406e86f71a86352c1f883f307de34fc6a384dd1a82164c25e80db01b234e46988323217235141c4823517f11f3e69d91e71a9110fe21f86fb1a7510fe1ec80b9073634d40838d2f00ea029464480af0e4e42ac3a090790f9a42a421f8d4b0f9e0fdc1f78d3f1a86164c40080130656018469e822b1a72227c2eb86250c9e492c156489f805a092430882048f9f041c6978075014a0f641cd8d35015e1d0421f8d4b215642a40798d411bb6351c1fe83f31a7e350c2c99100887f03cc20083fb087e351a3a1c3ab09af138c26b46f78042009c00480cf01ba03341fa8d428b6b042408383ed07d6351c8098d3e873748a41cd45af8b5e16d434c44ff99121aec34c859f1a910e6e016821c814b0294133802d0736087221fcddb1a810e6e84380a58142099c079802f00360084013802d001234d4139826b04de352c69c8d37180a350c0528daf019a34c473082f91a5e0e6c124889f212e34cc93c8647007608a46a3852509fe042c21f8d2d075605246a090eb1dd2376a27fc0ad191216c469f83871c010e6e69a826f1a6e0be401780270042006c73082731a9600b464485ef0736351c21d8ea5090a04421cdcd3504de34dc1398d4b0be2350417c8d2f04d634e401380a5004236bc6988c051a8602b405480f30a4a12f46ed87430f9e13fa052cd3504e6352c1fd8d4107fe34fc19784011a8e00841378d3704d634e405680a501e600bc00d80271cc20be469784bd1bb61cfc3a187a70736175c44f8d3303a200ec37b4c0584e6352c00483f5221d255637585ef0d3123ce2798c890cc641d469780f3021210ec23b84791a7e1a641c388f31a82444c45948f3a0ea00bc16a866304ce23cc69c831f0a5e25545fdcc4905e125561fd85ed259923ce13682691a961dfc69b46fb85aa25520f2cc8913d6351c0f281e7172e35140f1803106fa352c69b827100ee03741fb8d410bfa176c27ec52107c20e4460290d723ba23cc6108bfb082613f437d4491831612427abc5db1a6d36a61f083eb07ce350c69f8d4101022032347c22b0d1d22a61ee80dd1d1605247d945bb84f643121c0c22b1a71095e06c815300d108d61b4861301de00246448d350b7608d41148d3b1a664b0419282571fba072a11ac61306d216ec3358d350b1e34ec7ef82751a6e08d41c085db24b921a6434818b1a62492c13c80091912190a434c38701ba0fac1388077015e1f743948fff0e0e1e6c4548da90b2634d496f8d651a660b1401d806b1eae34b490e88689b5301dc13883eb01ba1ca43cd929c91530374394879b070e163c1ba471f84e23132108d1791a95018e8b7836e801300246d48d4301ba4a2469f80631a6a03241c8838d1a8a34f46a48fd508de168c23b8d471a9634b495a928d04e63dd495342098fe6352209ac46f1a8900266d48d4300120f7c0d28d4680134aa46a481971a6236a46a180dd251234fc06480091a96168c7ea8d3d034a4a346a38f8d0a4a45ea004cda91a86037400492891a7e018c69a8185251a09cc855871f0e1608a47c680691a6634f401a80030b0a44549e88795256500262c792891a7e36a46a18185019204d41be894906520ccc6a08d3d00f200f400490ab21fa1e3432783531a7635242b788a8826b018c69a821104124a34840909e80134a6c6d48d4300c634d40c2803d1f1a4ab4383820b0e5e1f7403a80091a5e04d40cd8d2ca5134b3c944437f86fe4632967cda91a86065c69892c987ba03847bf4fcf8e661d247e752c585524ae67e18424a56b0fa495a8d3e9b53065c0d0819d1a6234b49428da921133ffc4024da99a9206946a3928d033a065c69880d91b5234fc95a8d2f00ea018c69a81850e1a43ac6999089015d4ad61f683e51a964ae46a0508980c634d4063826f04d64ad26d4c19d1a5e01d40cb8d3101b206946a381a11a5a4a149468d4900c634d40c280c707d20ce47d090891ffe34e4137870d1a6e43ac6d48d32a5730cec3f952b59a6e34e46d4c24b1b514206840806ea56711dc69652ada536061483692a980ea4a9a94bc9491a814a0e06d9026a4c734f47eb8d3ea13f065c0d0819d1a62427c69640638342018a417c5ab043d018e696929700c603640a4882f1a96498c0ed8d330076019c383872f030a06749428136905f0524417803b250634ca417d28d00c60364417908d254f06746974063a51a018a952c3eb1a95018e0638063201f421c1114063a51235242d28d4b0b5634fc1f580631a9202d4063821d03b634cc1168d391a76) (q (ReplayFast.packedGroup 6 0x11ec24084c90b621a6436e85e926fd04e69088ecf22f2133c2d840a58dea3b3c4384061801232240138021005e04e469f84871a5e0434087806107b20fac1f483e307ba352c6a38d411a8613441d585ed0d321ba437a8287094901862438d2f00c234b405280f30042009c004813d1a8e17cc3148d4b0ada100406682d71a860b348938d311a72052410642d785ae192469842d7870217cc3148d4b0ada04f46a382d709fe34d409c8d3f00c234b40528021004e0c341c38d3922d61bac3cc879b20f21c441cd813300dd1bae09c8d3f09fe34d41c38027004218a46a5813d1a8e0c3469c838112ee35242c791790cb622cc1b78d41065634f41da8d02870318a46a584ff1a6a04f46a38021004e1924698830d070119262f9813d1a8e0b5c09c8d3f00c23dfc6964629827a351c2f982d7090e34bc09c8d3f00c234b401086291a72449c6a186491efe34c2324c6490be604f46a38021090e34bc3148d39224e350c27f8d35014a04e469f8593004e4afc19180eb070e0fe46cb82ad1b8208a46a0864f0f3234cc3e6824b1eae1892324c5f3027a351c01084871a5e18a469c91271a8604e469f84ff1a6a0b5c0528f8e8c5304e469f84ff1a6a164c09e8d470be60b5c0308d2d014a0084013822b098e0624698911b1f22350a2f9c4ff1a6a04e469f82871a96164c13c827f1a7234dc1158c451a2a350c3ad879b19cd13fe141802d04690b5e01080270012033c06e80cd07e6350a09ec02d09fe34d4141925909fe34d414180611a5a06442438d2f014a03cc16b90bb00ee04f216bc02d05ae163c10f44ff8c5213fc69c81391a7e17cc6a5859304f201846968191014a03cc16b800b217518a627f8d390be609e42798009058a34ec18f8bfb063917ce27f8d39090e34bc004856d0be634c419180eb02be070a2b6c4871a5e00bc2b645f389fe34e413d86f700c234b40c880a501e605243ca45b58b2608ac26344ff81b601846968191027234fc2438d2f014a00bc11584c70b26352c6a484ff0adb01dc03c8d371a820fec2f88165075513fe0308d2d014a064469d80f30f2a42ec0a492ab058a34c4190882a898f48247da8376890f009c010806102aa00bc00d8e6117d50b5e09c8d3f00c234b40798021004e002406780dd019a350c1f983ef1a8e37c46a04235a10e087209ccd490272169c2ce802f00360084013802d19123a9210cd28b1a6d04e6017813906f908463278651042104f617c8d36827304e416280611a5a029407980b907b20ff41fb83f11a8e35046a1819100f2037469d879516120524698413980c234b405280f302720f641fe83f707e2351c6a08d43032201e406e90ba827308d469c82191a8600bc21d837d00c234b40798009191204e42378d47032204f47ff82d7029234c41668545084a464c0e242d781b6163c0308d2d014a32248238d350b5e16cc0868d4b1a5e0fb47ba4139846a34e406d802f06fa163c21d900300c2029424692ab02723ffc82381591a6908d610c8d43005e0df4010802700120b5c077880d0b76442c3114219805e0df42c78061014a03742638d4708de3514243813925560e4469c87371ffe08d483c870d1a6a01a40028218890f131c6a3846f1a8a018405281390e6e3ffc955907907221c34243839b1a69131e06e802f06fa163c21d80611a5a02940798c8903220f7c85d8075001634bc69a810d0b5d121e06d8f8d1a7a244c6a44235805a002416b827704690b8e171806a873708ac34782e3800a084a09cc0611a5a03cc23792ab02710b5e13c80611a5a0294079802f0042009c0048c89019a033c0758d310292062484a80751a5e0434087927c846b36a46a585b3043d05662d58d488217072c698406182b201841438d4a80c3056403082791a7101860308d351a760424085802d05ae13fc11040618456036c1718d4707da08d40838d2f00ea029485590a90e4e41e41cd8d3f0b261924030439b82b2032c0858109005e322493e42e387360fac171439b81b608d40838d2f00ea029485584831a7e33dc7d542e3890634fa11ac159019602dc0838d2f014a0084013809f031e061c6a38d311fde36bc1418d4b1a7234d411584831a7e33dc6be4159820e34bc3148d3f02b2063c6864159804e00840048235019a056469882cd05c6352c7a08d390ca20f842b680cf073634d40838d2f00ea34620acc2e31a9616d40838d2f030e08d43148d3f005e46241cd8d35020e34bc03a80a5004e00840048235019a033c05787410c5234fc2638d410ada042c08480f3005e322445a8d3702b212e41d585f3090e1a62314c2e31a9615b40138021001208d406680cf073634d40838d2f00ea02942c983eb0c5234c40c392090402192600983768c53033c7c782cc898f0b8c6a583e7004e00840048235019a033c0838d2f00ea042405280f3098e34fc8098c051a8d131e1718d4b073634d42c9862885c7041c08581091912131c17192170d3110fe3a990af046d0b8e21f82350dd6192c3278009020e042426386491a8215b40138021019a033c69780a501e60b8c18e829b1a720a4c3b5873d1bb612146a346eb9912041c084810b098e19246a0858f0b6218a469f46498be20bea263c43f046a042c0848107005e322461686490b1e16c469f86291a821d0c26383aa8c5315b40138021001208d406680cf0736) (ReplayFast.packedGroup 6 0x1cf415680811a96193c6a085db0ecd07660858d3703aa09bc69d81d71a86037469c805b07b20ff41fb83ff1a8e35046a581d904031bec0c88d2c83b301dc39387650e3d042e0858d3b045234cc69c831f05ad042e0eb8d4301ba34e402d805909fa002469d81d92216042c1ec83fd07ee0ffc6998d471a82352c0e88079272209cc83c82750401076669d81d71a86037469c805b00b213f46a480091a6e01dc1378d1520f209e40ec80cd07b20ff43938d4704eb1bec9b78d2c83b334dc04088ad1a8216742d185fd1a96176c458410b83ae350c69c805b00b23524004910b021621fc1fb864f1a7a350401e838d0685075e69c80091a92016c1f881d903ae34d20ecc2770b564d8a0ebcd490cd6016c1f882d91a96002402c910b1a6e09c41c081d51a060ec41e08d411a7a0f9c2ed832d07321e943b2823680b713f46a48c891a7e076402d82d90cd6352c1c0830d090e0fac13a8d371a060ec41e08d411a7a176c1c18399221a0dc202dc1d91a7e13f46a180dd070e0f7402d8d41220242a43d681d71a6e492c1a0864f081d075e925823100b6350469f8d43070e07646a4800909ba34d40eb8407220a17f448c8d4a89bb13f48808793215e35240ea873d0e3e352a02dc05b249609e4156434180124f2c885410b84ea4a0202dc1d9001202048828d351a8634fc6a486611a9609cc3b582291a66016c14f8d930535016e6a486611a96350c3338c890dba09cc3b582291a660b5c69b88691a8e34ec1ee838701ba13f400483b51a7a0cac745805b255614cc454810a85af09d49db41d99a7e13f46a48c8901960f640ec86db0e6e492c39e90ed055a352c6a1864f09ba34d40eb92430e8616a44068d4107f2351c4348d3706820b5c34c480d870e037488090a90f5a103a26ec3d904e61dac1148d33049634dc43481d509b91dae06e8f8e8e873f1c83382628e6f492c6cb41d98196340c92581d889bb1d9c6a385db09b9190e1c3922e89fb1cdc69a858f1a92492c39e8d4b0b2634fc4a484fd1a8619ac7eb83f1054e0e048f044fd9a92492c39e8d4b0e6e34d42c98d3f0b1e25246a083e700f2016413980610012322406e84fd04ea442c0ec82a5055a0ff4125864f1a8e34cc36e822903a200ec3a18d450ed642ac83687550426190c16287cfa4d634c23b5c18b1a6215049c14743872214848d7922e89fb03746a4924b0e7a352c39b8d350b2634fc2c789491a820f9c03c82731a6e07542ed87431a7a0ccc7ea8bf10196351c0ec85f90e3e13f43b28d4526de4aca3a1c5db07ce00f41c6832d217a33b42b791748e7b198442547378b1e18a20a5c7ad0819018e1ee818902960e14031800d2441018e0a583850312018a171cd3f1a6a09ac06e83d91f22352c1fd84011a82351c03c832f070e0b8c37e459ba1520dba171c0610012064469688b30f321e6c83c87110b360b8a37bc18b1a611bae6a584011a8e073c06e83d903c634dc40a91e50dd3064492841e583ca20ba324cc8913d630ea314d0871ac917ce8d68d468b7700ec067825700d634c411680eb1a7116c624a8061255641d469d45a1845609ac06d806100121c2c3aa806f07364aac2cdc2c50285084669e803d072208ac1088343252d15b61c4838f24c5133e2ae858a85b315b42678d391a92197c69d82d90b6234d4115826b1a62036c0308009191217cc2c785a30b36168469f85bb1a8a1b3c2ea86290de60e0c69e85851a66074410a908b0e0e409c0a4926b1a5a0b445ae4629a56a351c0518fb28b7735242b684cf1a720fd469d82d90b6234d4115826b1a62036c0a985bb205601ba2f9c56d099e34e46a483f50cbe34ec16c85b11a6a08ac69885f3212635140a9899a8be716ec2e986cf1a8916c605b85a5201d15b61fa8d49001215b42678d3904d635242d88d3b05b234c406d865f07ea17cc6a286cf084a174c29c858f0b46351c69f92b50316131a2f9cd49099e34e42d883f50b760fd400488a5169e0a1c06645b187ea00242d842d987ea002407682d90b6308ac2b6cd35080f0a142d2936285b317b46a280ed01b6197c1fa840705b234dc383875f0b6234d4142856c8bdb03b432f83f522690b66076865f07ea018464484950b7601bc03592ab006a00f401d909d1a7a34cc16c82d10b0a461498784248b770e3c1c48d3d1a7e168c7ea45b1a11634542c782870c8e175c7c9440781da197c1fa8009191201fc1409091224601640208d3f080e4aac0379117116635044b4858f075a4a8a2b6c00900ae169447192d70c8e34dc69985d7248113fe19987f2899f352432f83f5191203bc13d92c4890f03bc9f6438189d21092186c32f0656497211ac277046904f60c592ca827303bc2dd40a39a6204e405187cf1a7104e60528009027209ec88e40a580c200a400c802b010235046a483e31a7e168c9c340a38292028c05580610012015c02c8d351a7e200c11583e300820b146a0806f1b0e1bb438680a50e964a14697927f0a3e04f209cc1391a710b5e1678d3a827334c409c8d35050e322437682d7061a1bd46a083e31a7e16cc4f5821e861b4a1409e8d2e85af00242524139850e052405180ab015a01840048803058a361c09c92851a5e04f428f921124fe45e43a5858f208d04f6055895f0972457440241398dda0f6400480cd00c2322417b80a51a820f8c69f813912be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec38380eb1a6203bc6a180cf016602c40308c890722054c2dd8f8d1a6634f483381db05be4952009c7bf0f521c1c02d800d01d634c40778d43019e004c1148d491a6634ec0528d450722054c29382571f1a12ac01a8d3d088221fc2c28d37222a09bc69f83dd0df61c8a052c05b001a03ac69880ef1a86033c23b84731a7e351c1c383dd0a4a1032009c05b001a03ac69880ef1a86033c0098d4508ee11cc69f8d4707ba062c05288f31a75004e1c8815300dd00360068d3f08ee351469c810b1a6a09ac115805b019e052c1c88d43059a004c698856d0e96054c2c787568297003469f84831a8e11dc6a28d39021634d402d80cf0b421d243d680131a860f7c290840c8027003469f84831a8e11dc6a2805b019e03b469881530316148c0d8400d9a72042c69a826b0456052c3838791211600340b6827b042a004c1b9416d82961c1c3c8800d1a72042c69a826b00b608ac84580611a8603c41ee836f0026084c162909c801b052c3838d39021634d413583870712350c6a2827b08e600346a3414b80c200240a18d39021634d4115805b019e02cc058806119120b1435f814b1a8e11f42398d45071216ec0358d33007a085c7fb92551a79052e135822b00b60fa4052818b1a620b341c386430736001c8e3875a814b016c06784c704f6350c1c380a4821701840049229028502968b580010c8500361f4879100b6033c1ba8377070e003416686f70fb9016e0b68d3f03aa016c1fe81d91a8d016e0f28d4302da34fc02c805b021634d411580db00124a2c69b80a50b1e34548458707029611dc6a285b122d9052e02d810b1a6a08ac0f28d43001205b469f8059251634dc052858f1a2a422c38382011a7a0754696818d032234bc6a3807d08f611bc066827d1c7502960ea81e51a8605b469f805b021634d40528d2d0322351c2378d451faa0842052c1e51a8602940b68d3f021634d402d80db08ee120c6a28d47072214842d0814a83ab075469b816d1a7e0164004928b00b6036c0858d3504d605b469f83f71a8208ac1fe8d4725961da40f28d4307fe48f46a541d583ca350c052816d1a7e016c0858d3504d608ac06d807703aa22d496c90ab0b1e1d9438582011a7a0ccc4a493851a8231346a54201807a0e3491741e585b205b469f83f100b2016c0858d350456036c0048201251634dc10c858f1fae34f401e81e50f461c2c3aa8067026641ca0f2c16d1a7e0fc410c858f06fa0ca40f28d411a96002402c928b1a6e176c0528398843307946a08d4b02da34fc1f8800900b24a2c69b85db021634d40ea805b04d608ac21f8d14840305b469f83f1014a016402d810b1a6a09ac11580db0012080445a82188403016c0858d3504d6036c0f28d4100f2029439487a71a96481c3b4816d1a7e0fc4115858f06fa0ca4100421780c200240a182d11a7507960b68d3f07e2029402c805b021634d411580db00124a2c69b89490b1e0eb468a8bef1a7a422c01e87070d1e0e3c6a2847708de34b40c88d46814b05b469f81e51a86029410b8d4b07ce4a5a0f2c1e51a8e05b469f805907c20f6c6a58d4101023fba10bc00902da34fc02c80a51a960f9c6a0909b07b24a2c31140a583ca351c0b68d3f00b202947f741e582da34fc02c800907be0fb41f28d431a963504143909a82db09d40308009042e0b1493481e500b6042c69a822b04d605b46a1827b01b61bcc00481910312351c6988d3b24b647ea099c2c500c200240999268842f05b46a1805b01b6042c69a826b045609ec16c8d4b0de60e0c69e8217250d09ee2c9823684eb0f8c6a0816d1a8609d41c18eb684eb05b46a1805b021634d4135822b01b635f411bc2d91a950496867812483cb016c0858d3504d6036c0f28d4b07d616d20f2c16d05b2350a0b6c36900b6042c69a826b0456036c0048f9105c60e1c1ee8d4b0de6163c6a481e51a6e01fc14080cd00aa34b40b6883d22d507960858d3500b608ac13583dd01b60e1c3798d490b1e3e446a5836905c6075414381e502da34b48dc807d1a5e063c6a386ed08e630b42d085d70ec608da0b6c061001232240c68191031234bc6a38d3122f2196c36e816d0992059a0f2c10b1a6a01dc1ee838700b609ac11580db22d5042e141805700b600240858d432136350413a8d3f04f6079213ac10b1a86015c00483f1019a00ac6a485ab238507960858d4300ae00241ca81e51a8e0fcc47180cd1a6e0b646a585db04ea0fcc212925b114909d616c8d490cca17e445841e58216350c02d806100120b646a581e504da0cbc1f1807901b642ac854837704da036c03c87290f4e481c3b4820184da0a4c30a839883cb1ba40c8926883b3080469d410b9a92016c0858d3f03b2163c2d28d4b04da19440f2827504f708b492f427581b6190c003880124621e620f2c7070f2244820ecc10b1a7e016c144800925ae34cc01d822d0c861c3c3b78df5043e1bac9b141d784d20a3a085c5ab03ca16ac00483ff26c5016e69c8d4900b6042c69a85ab0c51042e0eb8d431a72016c02c800903b2042c1f083db1a96350413d80810199042e69d8d391a92042c6a5831f0e79042e69c81d900b60164004810b1a82020413c80cc8217042c69b826f03ae350c06e827500ee1c9c3b281d5189909d60ec810b1a6e075469d8d3900b6016427e8d49001202ac13c831f019a) (ReplayFast.packedGroup 6 0x184c1c0437386861bb48b3860310b5049627981251ed60172092c3431dda0dcc37684f30082016402a891d124226b424a81248703010448e8fbd12410dce376840122f2256c6164371831206ba1a1c4e509d6257a1a0c6ed034a0a1c2008fef251601f48cd817f260e1394861430d8cba1b72085c55d026618342678dc503ba0124127810a85c716947d742df809e3b8c1b342d981ae00dc71a910085af0f5c27183ab079d0b4e30b8f8485a303dc39542cd87ca1e12153c64307ba41ea149c04d00920602147c22b04d641b213ec3f1091509ee080819302cd09d62fd83b904c50576283815c84e7180c7994237874e469a11ac5c71ab108ce2b58132843f1814120826284331f843b893550ae5085e3158590842b182c14f8674842718c48c5421186c22122104c6790895081e308826483cb00bc00f812283b3046454641d581020fe495e41d39cb205340a88d8e836301cc134906e8027015c009416d885e3bea0acc60f0b15052e7e38adc82770d1c1ca89b4826b181412085fa82670e9c8d5410b813602dc0749023049102b63018611022902963088b1281470a1c9614061820224ba02dc0e12375003e226864b07f617ea006cb371bd5002e1d080098c0647ca002c00b058a003c69a800d1a5a001402d800920ce34cc83f900a80130024002806100b5002e004800500b6002c030cd3901e209b411b400b801e34d4002800d1a5a016c0058d3720fe34cc0ed82348017003c69a800b001a34b40048d310292016c06781e305f234bc8468035007634cc12581f6801f34ec0068d2d001234c40a4805b019e003c699803b000a09ac69c831f04de34dc00582e9058a42346c4400f800a09ac69c831f04de34dc1398d4b04960a9c3308d48801700140058d3504d609cc13782291a72352c69b8d491a6634ec18f866104960a9a005c005015a042a004c00500b603ac69c82691a6e09b46a5826b24ca34d2002c05b000a04d4004800f059a0f7c1f08d471a962d1469d4009801234e4115800b1a69003e002800900b603c40518d411a6204cc69f800d1a5a018469a80a50e0e1cbc84589490b1e003c40240a3801a34b41f383e50145029669880611a6a003469681490012016c0788d39026a00140998d3f019e019c05280031a7a3f5c2c79089208d018609a805b016e43d40068d2d0292002469c805b019e409c383875f0276018469b413b826a00140998d3f02b20892005c0091a7200140058cfe801300140998d3f00b602dc00480ef1b52052c6a14135800a04cc69f82c5026a34d409d83e102970f6c6a58d410676082209dc00d1a5a016c6a182cd01de34c44018d38826b0b14055800d1a5a016c067800b1a6604d46a182cd01de34c469c8149204e1c1c397813a826b04cc69f83df07c2351c6a585b30c9104ce0068d2d00b60f741f583e91a860b34051cd4b0146351a005c1db00b602dc10f8d491d3e16949528d3e800b001469a800b0217421c0068d2d00b6033c05b822320d234cc1168d391a9203bc07585ab1a8634c47bf8d3e8017001469a800d1a5a002c0a48d3b1a620b4c8a7400b80160764383875f001a34b40c68d2f000a34d470a816d1a720be469b925f00c3074c119400b800a34d470a800d1a5a016c067906d000600ec84a8d33058a042a002c0051a66074402d80cf0296002c383908b042601843af81b11a7208cc69b8215001a34b470a82f912ba06346974061800a34cc0e8814b00161c1c845821300b6033c0998e150fb9002e0028d3303a200ec0a5800d1a5a016c06780b900ce01ac0a48d3b1a620b3407582010c8634e469e8d3f026a3f542c79397253e002a002c14b001a34b402d80b300c207540a48d31059a079438382011a7a00143ad90790f36081c03b80791a6e44246a0420780b6003469681491a620b3495580cf26de351c2378d3f070e441c32140058296016c0068d2d03aa052469882cd03ca1c1c1008d3d00a2001469d83212556084c162882b1a9100161008d3d00b602cc0588061039e00140198643066634fa0f2c00d1a5a07540a5805b019e422c70a87dd026606348398d9e83ab052c02d80cf036234e4815814b00b6033c03381d90002075209ac05b001a34b40c48d31059a06446a383910269076602d800d1a5a062469882cd0322351c067806f070e0e4409a8d3e83ab06c469c800d1f4234b20d8c14b1c2a05b60068d2d00b603ac6988189019e3e5a0a5c00d1a5a016c067822b045234e46a48d331a7603bc075831f1a8634c40a481891c2a1f74383814b00061e520a5c05b019e02e405980b100c232247c680691a7a0e441c3858500a2351469f91150d9e3f5419982f116a620ea085c1db00b602dc10e40a5807a016c06780610012080403382cd0f9d004e0ed9254801b016c0308009001a03ac6988013014a49aa009c013014b0b5469d4013801a004c69a86290d760292009c05b001a03ac698810b1a7e120c6a3818b01de350c1ef84771a8a149c1c8854d0026033c5788b89121a081c3ee410b80261e4402d800d01d634c40778d43019e01841c383dd1b8222cc1ba8d4b1a82163c6a490a71a6e09bc391818b0be50296009879100b600340778d43016e3224314858f26f211fc69f927b2539004e0068c89002634d431486bb014a35142369059219a004c92b40a580b600340098d350c52)) (q (ReplayFast.packedGroup 6 0x4afa61fc017251530d600b92b0982f005c6d74bfb802e425a5e1c01724092d3e00b9236951f005c88d49eb802e3fba49fc01723290a6e00b829a819b005c0664033802e00ca495c7ed0b2d23863fb87ec815b2e7c52e88e1015a243e34d86f691c32e940568a5d0d3613ac46e461b802e142c259861a815b297427888e11d7602b45d68ba3174210a44958b1c920704b47cd48e1802e0c5c18a850b21ae2e9446e90fb094a4d9c1fd863f014a031246ecfe7086e0312453c603074e138c71290228303005c04c89511b2a26d449f81808b7707bc75f450f802e4c3420e86090a1e425c338862d0b76318a451c017234a18b430486850d0e067c37787050c5e19c40d2827f21f121ee04c89b503020e5462f485189e23ae2421c6110132098a266c6ff099a1952369c2a501ce05fa02ec5d100b918e608490748c37248486b44c7802e186c0b2926d074e17fc17c83410bf23fbc210808b0ae9064e0c982f90c350b86200912e8327180c1d381330bf2158c8bc41398d3204b600b913c81870d8422f40c18c721642059c4e3229101762ff884280b31ae40968d83209d015e31c935c80ab064c0b481c280830c8c91f4023802e18144618241026a17e434a8a89027100860758e26802f0104451885100ae01549958041002e4ee40108d7f0252008c4818119063e2f0a02bc05500ba13cc01193b900ae008400b80c100b202cc46e86d300822d3c4288d7f27c2243c4818ecb025207bc08c832511c236e2059c0c300b201540118021002e01045a7890f03de35fc094890310a204646de405980aa017427982e100464ee405988a7018627ac5a7832300b1030e02a805d09e61b3c95040b380aa01742798023018602cc02b8b4f27c23b2c26390d90551008e020802309e221ea45dd30312d5074e195835080ab015417088bb17f64ee4010801705de04a454781bf1b69015642888bb17f6015401080170a3e12dc177812903a522ee45d861108d236d2602c4f30c512fee17e93b880b3016402b805517f608a474680d923792fee7428edd0a4a3b6a5f7cd5f03f1238602c80571b6e366c2de8e4283e3082c0f84023802e008c47081f697d7256c08a4bd38c0a17da5e1c057178608a41168dc691c3005c01191f511c12f0e02b8db9045636ea5b2cdc7045236ea5aec4e124cd2d167278de0962705440a68d8c9613183c2344af18132081a574c09f00d12b7622e8afa951f01546d5885093d7015c5e949b38aa63b9a467c1bb119d25de12382fa92d3181491a926e8b6f1a5434886970b7a3d342db495d8ac2076c2c449558d720c54336866f0dde0c5c88e49478bb63cea499c07d1c1d04f6292813c88cb0f6c20690d1010d10d621a8464925f3a045b24355888e01141aa441387c2194420949298966151a490c5490bfa151a48ec94719be162a104c7b50411246609a83fb1f35244e02481fc921b0a2490948f38c0a15ac11f85f691c7053484081369187090489548b580fe35d2458c07521e104f61ed80e1027a452a456c38712ed22a605a80c9084922968118ee524d9227e82992151d1d205640a8fea911b062c0c88e2a90ff3e0c60b8f0883b307644c8487187c22ba2033c03901b2053c033486980ee09a4855485b81de1092425c785221a22ca424c24110a906ce1e981b3079920f677d86930fad07ae11f856b03d520ee35486e589ee1b920b6c4b102d920be6d98e32892f126c24b89829057126482048179d6a2a4200fc02f003e04aa40acbf1219d2036028858522291f0603a84bd07ca1f02403c0d125f5200e217888c900316747ea47cf951e264a3dfcfb9258d17f607685fc8def10dc37b406381c2018a3d3c07721a51e960cc91b68f330f84499462f8bfe18ba062c56f01890abe2b782ae8f0b0f8c8bf437f87ba0dfa3b6c5c71cbd0d6627683588ed7137c8b947698c1242823b3c0d120351b8614f86e08ecb00dc83e47058bfe1c123b1c60b18c109ee0b4827a8ebf18048d4475b8d72439a3abc5ff21311d560398d568e8710bc85a425183ba094239ec5ff1ced1cde1fb894908d616bc7fe8adc8e57013482440f9831a03e2394c4d11fe91c9e14085f1244514d629a8389196d1c8e8fe8f668243048408f85648e3f0a2420186588df7182c23446f7a32e0452379c5c911b91bae27b88c28dd3182c14f834318c11b9e3588c3f274e43cc142c2851ad51b6e5b985d08cf30d1c27e4677843607aa333c4eb1251199630884688cbb4abc36244c189d640c215fc4292082130408982be8cb7156c3eb46498c1e234a314c4eb22b5188e7d683268bfb0fd405145fb9ca613522f9c4e918a516ee04881b68b6b171446e45b1902e30d22d4c36700963fb22d0c5a11902187c64245a18c2e186463f4593844e03543b6456d8c2e26cc9a8454d8bf617d4140864a8a67201c32944fd89da117a16fc45d05bd137602791c4899f123c07f87d284470a0c11144c78b92131a264c2fd1639131e3038588890f3a340a48e38887f07b463b44378c063f2a203c601099d0ec621b926c8737154433b931b0bed0e0609986930c350d0e0fc81fd0c16438a1a0d13d22f904961a0869f0dae049414381a50dda0d0c0bf8183020201f41c086f515f60f521c0c69d0d3e1b5c25282df07ad0d0609283410686406436e43738dce407c99d41258dda0d0c0c1812506e6) (q (ReplayFast.packedGroup 6 0x5660ac869d0c1e06f4426c1591a9210d2010caf10042210a160c2c10cae0562160c159161210d212ec347100505665ee81590d4e1b0c40d87e104ba0b04032818085833b5c4e5425d8d4e1b0c40d87e1170a1fdc4268aea82b334ec16081591465079e7fa802482b3056435386c310361ed4303869d2072297c74893e32082137c5304159946605640f686a70d86206c3b8896b03ce08967488a5e83cf1a9c361881b0ee225ac089927082b3181c35386c310421fc436082f1125a23ac09384b71bd6241c50d85570416165c7828613044208946b281e704ba05641e186709a770b0473182c112131a7437b42c18d4e1b0c40d87e1058224225eec6a70d86206c3f0890994ca242498542c18d4e1b0c40d87e1170a2f7416086fb17692f7635386c310361f845c287f70aaa34ea5c2cb2510ce4c2a5c0ce0b232d1c7e38f8af0913f2e045c290530c2a227c41082310dfe4cec12f42c18d4e1b0c40d87f70f6a1dc44e58a650566046416182c103da2a8c1a3867d11a92b667068bdc909b2b642aa8d35109934ee98593511a6b07b41a388d492c3032c4b041b989be06e268cc55b1a6923763048d1883031b040c042118d720842287c4f111b9104e282850e81c7038c2094c5f8866317a60ac4571a751e9607687a488b702b460a44338abe35021acc43306b105d60ba845b024d1cde19d87368b2709ac2c9453f805e14fa0d8c0d503610a3e06d828e82631bc4098487184da21c24b0c0bf12c11b9e2e286e6854f0e1c15342d182a20b4202dc18b00b52d863008b6091ab210c46a89b49ae735cc250849d138935ce4e384a9173d112e2258a4c93df127425489ee8a0f00bc1bc850685b7128c25482da9ad70c5c18a8c348a331464185493b837e13ac49d8ece90f70d1c43d451b8a3645326acc163034a13626abcbfb04962a22646c02509b104fe15e843b027e49322dbc68b0b6d279664689e49a9700bc283c4390fa506e60dc85069a931a748cb4d4796e628d26a2c115146920b630891d085830b044164d4396e628ca6a0c35b2369060e024804d030534fe7388fec9a7b045451f493f8d8e206c3da87711dea0b0a2a4c549127e153a69dc10515f50aa606380b50551141e283854a9a7334e4091441b8846106c8dc4b178d3a157458b4d398d7e3ce263dc69518f534de6f5814f1d4d31ee63d85888bfb3e742fe82149a6b157c40a4d31884210640664c4b817203240e44c1d842a0efc6af4c0f8a3a430c4fec3f30cd927964fe849913c92f4605a80b90a392eae187831101992d1e36b867488c313bc349812108c1244e12f891304c12cf625b848a95f318246254af58d4613dc80e450b8d2611fc75842118a160842453c21b1d610c1e18380cc914b2d4c497467b814a2f446ca4667887220e20c0c67b114a06045d58667146a045415784951809199e05681811a6219ec4528667146a13bc34f91488ccf28d441187db10362bd45998b47165e229c333927695eb2184453c6a313522cbc7a48b308ccf0d1c333467b8cf629f40c088a5015a34c4410867b114e18442668a7a914f229433d80ad030234c45d58af514f209049398591231e229a57ac8210dfe206c3f08619122a243432a467b830222943518af90cf613bc34f86dd0c0a2bce60e8555115f449457a467b975606044528af9115e2cf4351842f18ce2bcc0f792b70cf60d1c08987fe915f2be4277869f030202b42e58c8b115e11341778f8295f306045d58af9166e2eac0c08af90baa12dc606c2ef1ef92cf68c7891095f34c1c18082ff27d213cc2528d6e92231814120859102b6229a452c181175602b46988c1110323ee43518a77166a22944318c0e914b2444302824102b6229460689718b22229e31d89f4914b20647dc88210dfe3acc6b984f3080625c46b788a517ed06060568c15172234c440d87e10d4e2a0457c8c1b114e2cf433d8fc9256e4c2c0898551068e30847cd863d09e2060257cc5531ad22be25d5cd3316f21a9c5d58b1d219620647dc8fbd27b2218c3098ba70b222ea2699c0ad175d200e257880286db10741b648a783de2be2452c4f71801133630b84cc8ccf408c45288a70d260fd41394629837e4c1c3338628980b30149f4487b89e221ea698c6c521961a9c5c84d2f8c7618f40664d2d8c764e041fb91f2867b0cf47fe4c498c5a143c6244d19854640ea5f5c6fb0d3e13bc5f5450f8a1a143a68ac62d0cd902b618180ac8fd71f7c3f58f849243180c8e8421192421bba056c0ad14b9044608882110065343605b8fe0815b02b4277869f232e237459a471f8e3e3652056c3030159340e1598a4a99ff1d6c1854435822a28ca00bc017086922d600b88b49267005c4994955802e2552490c017124124be00b892e8e57005c3954121802e04822fec0170bf9199e00b86668683005c1a041d5802e075267bc01726cd159600b85649073005c41c4235802e08d2109c017042531ce00b8c7299db005c84d4ce7802e4952632c01718c9028e00b80a29797005c5e54cbb802e491a65bc01723d9322600b8ea48c67005c319499f802e267a642c01720c90c2e00b830a92c3005c4b04c63802e318a634c0171c3927d600b89f4894b005c2524759802e1d625a9c01716a52dde00b8b7698c3005c7304be9802e2fa262fc01718d1314e00b934c989b005c8854c45802e) (ReplayFast.packedGroup 6 0x2d12266ca3301670c0c26680b314b61554353856f13d23f22266c4cd0c224744266876901660c0c5604769860602cc3b487c314b61a9c362881b0f6a2a4454f8aab1dc226523e1c4e31bfa064a3b4c61109d2364436e86871afd13360598303148d02ce3b490cb10361f8498581ed17c2208430884cd0166363c3089311053e1d8c3fa80910c261a0c20c89f48ed302cc5f087690d4615bc4168181151638c40f78a288ed302cc865881b0ed22a944758a8b09324d1c53d476997c202cc865881b0f6a13a420e8fc50d06184c3e184f3004a356c475876909aa125454583470eba2a625f0cdaf219620647dc86a317c2218c5214be181662902372c6130b2102ce0598be10c06474486588191f72206c3da86a31b661b945428c3514e936ce5498a731506128c9a34471a17e11c49a14daf8ade23ac6d74193874e04d4349819297c3180c8e88d9109d245243438be11aff090448c8b11a4e627d2059c0b30d121a1c139926d0c262c4231ec2410b2218f45a24d3584820e6a61ac34d1afd1efe48a87bf0fbd2f2e31690d68a07158c5e541b989be242c0dc854b0d16140c61a409b89d2026a456c22b115919de2b386768f831a7c73745698ad234d2088c3590221131e0c787c089230384248404184f201020c9c4c703260ec2456c3dd115936be5f08a3c9b530e0c6844d9f85de2dda14dc29b0ce11dae302821f1cca01ec04989f512321a54096815f24dd0576983876b02b9366e62890ac9b1f1a8c5158e7f15792f1e85f8bc715e92f9e177832697c3432c40d8d8f146e4d1c51a4b558d822d525acc2ef0b810afe3e287b527d22d3415f8b5889b301f404084d895b32f8456c8be688cb035c23244718c2611c2228c4510eba04644c343ab90323ee45348a6f1c1a299a1aec36506ba0eaa69ccabb123919de15b8676818710bc47c80c303ca34e26cbc40915e9234e30088d29b2718b442a4d8f92fa128451b4d8d874e04d213ac24104e9219643288069b131aec644454d874e09cc2a685ef07ea06ca6c3cc2d17f619ca4f7c9ef17ea12844f04d7f893a1d726bec0b1017a0ab48eb495d89c6467a02ecbfb00b91fae3f5930a8c830d6c0ac463f8c8218fc066492b8bfe4b8a470c60b053209fc13083c50ce1188e0d3862285c74cfc4708f62841f15547d2892a802f083c00b42218c020884171895c9aeb12947f64d719a6219d26b0c3630b15190e01d86429a8300ac1b38f42875335048ef434180660ea41a04d418d263cfa3b0c0c704922a2232ac7610ca934ee6c18bcf83423cba0aec15d01992d16544831c803f117400f45f59292454c2fa464b941e284430b8a14803f007c58545e98ad604b42f4807f1689136e6a08ea0887b0584272843d0752136a065c0cb179d0d1634b83448bdf02dc05c864a8bd3113409685ef0bd202f469d4a0d942228348418a089a830e0c7514d3b8ad22d147fc864a9a6b0e948d54b858c0e162a2e0c5d50b812d761d29180928f251c99a45c1896e2cdc7be45b7970a12321bcc3790b6d159635d85650b812bae5ae8aea97c716745cb4bdd8d76401c2674bcd8cea19bc2108419050e451492680cc8b7b2e5c2de4bc584162632333ce450cce00ca5a5cadf1696127c4dc4b85819242125c1c02f06cd052e315814b216517f62fe88da85c73f1c171885496ff487c2ea4b7d9e0a053471c484da14a21325bdd0e921ee03446b84b5d87220e3c78745f79dfe0e1c781400f801e17da5a2c5f70bf202040964b279d82052473a4b21964208a41158ed296433be41168ec89617013c1b34b09961208ac5a24b099ba6051c7204aed9fba440a505c26b141517f698885fc95d73c441c68f2083ff16140ff494784563cac4a38f448b7f0e242df4ae19e360e1c7904a0b81b608ac9d249cd8c2e282a4e4cf1107063c6a4dec0b7018e071242dc3f110b5227e9a0930a8a67185c29947238e4647f477b43458d2a0d12426c84d1ebd21ee04083ce909b0e0c7b4482598760b921d5ccbb16a6370a00bc0171049026e20e84130a95005e8ec835f09da183472e8c2b0092005c8af809b017203a41d5902488c311844554669904a0d7c8af81f5002d165e820875d022621ea2cac6090b2a098e03f807b04c51656304875b062e0c545fd914301990b062aa8be31a6a4c2a14ac5570c3e165a12ec60f082d083e1af8b5c84131dbc14a41598c1a284a098c159139a04c42548ba902b308240ac89bc841304c40ac84a916f105661048159134d082609884a9163a056610481591301082609884a914ba05660988d7302b21a9c09882091612272c12e8be28413272425189c482b304c46b982090262129c254869f02b2183c0de8ba282b31a7c0ac86a71cfe2f32104c13109522b920acc595030104c60988b83026227340ac813114d105660988b27026205645ea860f0d3a1a9c5848bb91e924ed45e2415982622bb435386c310361ed43b887e11ad207bc7b2867d12d60d1c55181130cd22ee2098c159137a04c40ac8b0a826304c40ac8a4882630564160820f16fe183c364881b0f6a1b045848b7b0232082449f845103da0d1c44f813121e50b060ac820f16fe35845bd86c90232206c10490571dd62df2107cae10aaa07bc1074159858205644c042c182b2286c0328a5c82b30b040ac89a68583213416081590d4e2c7c7a488611641)))) (q (q (ReplayFast.packedGroup 6 0x3c34986950d0e1a342b582fb02aa2c1430985f9157206f43b5816102be31bc632836d18b21ffc75e8c40960b15441818c8305fa2e6435586e310621f846b48b048cab32041818c8305fa2e643558c7f10c620c43f08b388683218c41a86ff1c8e280432a853282cb05941a04b399dae2c1258ac0d922c92bce244848b08764272570cc5514e10b3619682cd18f2021a229c45306cd26ce35289b318852aae03b91a08b7f16fc570412593d601ec092400d896e00324b1c96316d12a262ba8d7517a11906360864086f300ac1bc866682ff0be40bf4a7d834a30fa457ca7d18462aac457463d8aba38fc34e819304823e6c09a8b5d18c23d749378d7f151218f47db850294fb29f45558c1115bf1a6c28742758c1e157413a84069557313c53e46e788de1b9a457caab182202b46128b390c0a1a8c36288191f7234d44574aab815a30943518af318212a7e189813094d70c4c2b441e18bfe090414f86e1122607846bf467f8cfe35a2531c1f503e600ca086c6991fee04346324a5b81b201ba2d8c6070b9216c22c9c6990afa358a113c0ff066e1caa0e8c1d10b26089c8a3486790ce2c924f3c1b5026126969c291c30cd9265e2788bee8a9b138c3018d8d0a991da693786950269176634582fa8ad31a740c9855d1092090471f856918c20a1c9378a890ed23edc2ec480f88fa12147fb4481890211ec7fb45e1905217844074869903620643e28fb908e1035606a8868932b2aec94c482987b620a21f4c72f0f220fa490e833892df00f4034911f01b23a4a1d7c3af1c3124ae0a88d6d029a362a20ac41518ad24967e38eca92432f144bf48bd80362e0a452d3831ddd1d863b0816712851b5635a86d49083379c1c18de4905f0d7c851481390260c9a405ceff07d23c1a326c5f10c9920260ec88170c32241a3fac92512dd1f0e29e81c48cef08f433b47bf978609923cfc69d06b60d8c2bd88a48f133a7401981f518bd0d9630781f506ca284a0f1c1f303c51cf6307856103e6162a382c4f720864102376c4e3243d0afe35f82be8da71a6c8cb434b824e385c7d38f25102e0d2c483467b874e2d82339c115148d198e2ae800e8c7f014401946238c3240822efc5870b12014449745c188b613dc5fb456d86b60d8c5a9443f8ba2486209dc56d0276177a1d2c09101e10d6640486230a610cc6236918285e307bc4cb42ed8c3e1efa16fc80b258d0afe15c8f36836f07941ac408f8846182404781b6856f1e240e941eb863634c20f1c677056e078c0f542ad8032350211dc0c7019219320ddc62d12561bbc0d28d30804306d4098805d09e200840dd80991186067c9f141bb80ba06d40dd92390a1d06ee02e86c1036a00840dd841d09e22fac1788b550475052e2b1814a847710748b888eb0f3d06ee01081b50262180c02e81bb261a06f4343873d1796032c18e81a519ed06ee0da86c100ba04c4010856f0376174411d86030c5622f49498670837715bc0fc86c1036a0bac02e8131004208ec78f81bb1dbe279c7bd80cb117a38849498f810ce614940518eaa847713c449591930d0e46fc382831505f21b4a0c1c36716162c52010c1b50262180c02e84f10d8215bc11d82ad013235f401082df0baa48e47ee895102fe060c080812d105e0afa16fc0210c06365405283a520721c0a156c43f0559025627880951c950ab656f82ac837302642788951037205fa156c1b500ba0b7c5c0805d036a04c416f80210476180c2b782ad0a8a248433d42ad813213c474d869f23aa0ab216fc23b036a1b0417882df095e1b042b789a485bf1b040da82f1047604c42b781810baa2104364881b0f6a15bc0fc8edf066230d458f42ad89e20f5c16f91ee847f0e94019423b836a04c4301805d0d8215bc17684690b81008604c860309e200844218af112a205fc11d823f1c660404156931d26520f5a139c93f0232269a0ddc2730d2606ea2f9c60309e2394c139450d896e2cdc67e41b5836a10fe34f850f00b906e60808afa836b017427881b503720c8c99e8af1232e0be40ee829323e90db6266872a85c33b8c57d8c2a857f4cf457881dd23fd06e602e81b50d8206e421f809909e205fc14f82f9267906d60da81b9022a01720dac6c1037206d421f4273874e20420ddc4f1074e09cc6bd81611ab20b820dac60300ba1b0481491df06da06d40dd82be86db180c81491df06020db405c8d9e86db0c048ef8603057f27d41098f2c855f36a468941b9860606e402e86c10ade0abc2ea829b232d0abe0dc805d0ade0abc24a8181093a30145a642af80ba0abc0dc805d0d8215bc27891490baa0a6e1778d008373017498381bf09e2182420e836d0be6125415f829b0d9206e440d429b9e961434376829a857f0264092868283730abc0df836d092a182481485f3083a13c439e84f3037e1b046cd82a303720afa266c0311ce510fe2b78b588743056c4fa417da1c2198c0be40b38482056a02ec0b30262017451980c1074210fc53343a18c06090410f8097012215a403d8c61151235ac31f83a10bf10176059813100ba29bc5358fbd1466184c30c859114cd017605981310d8215bc26687c3234a090410b91a7062e0e8402e47c38fea1f0c059899514de4fa427b8a60932b02cc53147c381661fd409887c309991fd60598131099a13a412093e31cda1a2c5a247698482) (ReplayFast.packedGroup 6 0x11cc9648e3886eb1e4402d810d01ca2d4c09e8efd01ce3bcc06a8f031dfe193c3288f0b22f2163c880833d87723c0209eceff01de033c01e80690e0e0354781879106fd0436237805b81aa3c0c05c8cdd1e0e016c2908f05020e3bfc784847508d60cf2083cf07016a02dc05c80d51e0614947468bc31ace03ac77983df01de033c94787170e3a42a438587af076e06c4207864f06fe0dd477e858f0b0a173a02dcf0700b60f846b3405b820e3bfc78380ef01aa3c0c07380e51de63a3402d8f0100f20434785826d0ca21242086cf01065e039474680e71de603547818f0701de184c09e810d1df904f61ef803d105238043d687ab027a08b43c687a104d20d4c3f58e88821b3c0403c80e51d1a062c0738ef301aa3c0c07780b9016e043477882691bbe12442c7864f0bde191c8c080ac821b012c78080e701aa3c0c05b810d0362093c91181fb0b0a2d820d8cb0d0c863b0a086c32f01aa3c0c1ef80ef20f5016e02d87110f5e043202dc0d51e060f7c07780cf00b61032086c0ef01aa3c0c1ef81b080b7039474680d51e060f7c07787ad0f5242a40868d4d00b504360738ef304d23bc41368f0b01aa1204781410781aa3c0c78383df020e043478084651ace039c779826d04d209447858ef10f5a1c2c240c09107721c9c77e8b0d0401119678383e181aa3c0c19dc3df251e1c743d78250821b035478183df01de09443d687ab0e161e343d0810d1de6039c0758d671d1a00dc3b3825706750436136826902190ede58c8764821b3c2478580ef01aa3c0c27f8efd007a08041968e8906a608b43f5410781aa3c0c78383df020e359c07282511d1a035478180ef019e04340a9833b890e0cc623b8f0484a303bc06a8f030363033c206410d8f5a1ea4385805b000201a2083c0d51e063c1c1ef80ef019e01cc0838e3903220432083c0d51e063c1c1ef80ef019e02e405b80b103623a347a0803706623c0419d8251116239ec700803701de033c0588b0d2366041c66e8d830d7e11dc23f8f050e5605446e44331806e035478180ef08c9094607780d51e06033c8a541b19e0e062c03980d51e060f7c07780cf021b1f748a540ef81aa3c0c07783911e0903be78480ef01aa02e408685a31069043607780d51e06033c05c8cdd04a23c1c1988efd1faa0ccc400858f17c6169c23b846b1c7206440868ef301d63a342438525076e372402780b118c10436058810d1ace012c630410d81aa3c0c785865104da0a24783819107c2033c05c8cdd00e64dbc3e686250bae0bd4778933503624b340868b0c866303541c68f0284a311bc077c5f701ab033c66e80ef01d203b47798d671d1a01cc01b80d512ca4a0c03488071d860cc458c84811dfe4cdc04482510e2a3bc41d682691e020f8c390448189023c2c0778ef301d2359c06a8965100e2c6432f8037019e01a431f8c4701da3a3419892831d8602e405b8cdd12d2168c3f98f0708ee11d44a486470ba60ca419f8e391e02175c25883e5132a0e646e48da50f4525a631f846f1e0918fe1c783891dfa3c2427f8efe8663062c0c4863f1e0e38e478283890517120c77f41e9a51e359a06ac4811e1603a46b3803700e603b474680ef1de602d40588cdd02a6121c0a787ff1e0a372407f847708e611b423c8eff10163c1c0c5896905161c1c385879101aa46341b78ef11dfa0ca419881e9009e00ca4b4c0ed1d1a054c7828487029e372437ec47701fe2b7499b428b81de033c058806b16322c3432f872b115e0ca414586fc890303a46b3803701da033c24089691e0a2ae47838b39266e25940348b5388e6121a59cc9691e0a2ae4582c46f1e0d2ae60768e8d031603a46b383ed01de3bcc136848123e23bf24b4c0cf01d2359c0768e8d09023bf401b838f2362095a4b2c7090e2a03a4481cd67006e203e06780868acb0be4778448181de3bcc13680e91ace00dc03980ed1d1a033c66e84811dfe0fac2b28f050712095c38387090fba1c540c5818703123c1c73d8e391206041c05891ad0d7e0b744078ce692070214761456581da3a342b2863f8316062478384731c7115962408eff07d603bc779826d0c2603a46b3803700e603b474680cf016a37e4390870b0e2a15948368067090e1ffc6e4814115b915960748d6701da3a340778ef301622c64586858500a218fc01785650842173a31fc4dd129e3722240c0ef1de609b40748d67006e01cc0768e8d019e02e40588cdd0666400c240846f08ee11ac7838e39090e0fb40c5906d041a2c340798ff70c7d12060778ef304da03a46b3803700e603b47468cdd1e0a054c48184831c7212041f383ad1e0112060c48333019e02c4836820d161a03cc240863e920703b47468f0502a603bc779826d01d2359c03980cf1e0e148c1f6818b22c920d678185f7071a3f5477e47ff9d1a121c0a790851b911b6e65186dc8277155404c9177080604ea2bacd310ae9198e0b089688cab17cc08a463d9a76124a2d0c14710c90c36627863c82ab358c18691a3012a240a059cbdf15720c0c5b681550c1625942d082151f3a0fd44fa80b31859168636d8154839b1aac27b81cc82ab32045b682fd17320bfc1818c830d56055463e865518fe168443188350dfe2ae434e8b6d0c1e06f46378c3d1831195630782410cc505561818c8305fe2db417e8b9912ca15bc32a86050482)) (q (ReplayFast.packedGroup 6 0x3bf400f8f0502a237245be91410d7e03fc1c88d6701ae018203dc0811dfe3374395837480c3359c01b8cdd00f62c2c22b80870e2e1c2c3b28b0d25e20db200fc40300c238e400f84770bed007e6b380371de6007c7618b0d010a4354917401f803e359c01a8efd006e3bcc06b80ab23620eda055c0510b0a07e4709933c80c3007c01a8efd00063a340a38dc902d239ec0c68f0908ba359c01b840301723bfc2fb80ab07ba193c03040b99de601cc27f880d1e162c3463640ab9ace100c77f85f700f613742e783350b1e0b64780407b8b0a160458682651599007e01a8efd1de6359c201807b0ca23c2c78484ff1dfe17dc05580b91c72051c6e4801f0b0a0dd205cc0031d1a00040ca81c5016237242578ae0816303fc56e407b806a3bf403d80ab9e0a2df40a890091b9101ee7848001006a3bf40018e8d19ba01ec0328b0d115e161400f8dc9028e38e40ca81c50a824f8c0fc407b80063a3400091331e0e0f7c78480351dfa3bcc6b380d700e6100c03d85f709fe3c2c13680b10a3e02ac6df40b1838a0614636407b806e035c948922e80c3035c9248086806b0e3401a80031d1a016e66e8040806b359c02d878d1ace016c1a3840310f600d202dc717251d00d67798043068e01cc854870b0eca0edc58680351b92013402d837f1dfe018423f84772719018666e8e3916fa01844388f0b0fe60ca421c847506a615bc1b6406183222c1202dcdc9005e03fc0808e391cf606344388f0b0fe60dfc77f403582a2051c7828e3906fe11dc77f4003834e054c2438f0508ee069c24381a100b6069c0a98f0516a6202c77f8003029e372424380ff01b233743ff86bf08da2d7c01a8d6700f6011c41c8cbb1ea62b7425f8efd266e00f48c6879b0e2201ac1b6843e806b39ec4058eff1e0e062c06c803701fe01d40008add0dfa3bf48c682cd0f2642a401a8f0080b7069c0a98f0516a6202c783818b029e372424380d90002066c6c1806100b6359a030c07d00c2478c5d5405b9dfe00dc02d8f010dfa44b202dc073033603fc0008add0dfa3bf48c68793215200d638a90ab23b6099c6768f028007069c24381a1020d000605c8d6701ce3bcc0018f0701623a340c580d51e060f7c07780cf00b61d243a5870b0f4e3bc4784800112de41740348efd1d8600d42c2824f03f5000600080b1016a041e15a87fe80b702e46b3805b00063c1c0588e8d0316035478185250002033c05a81af05ba1ffa05cc0031e0e02c474680d51e06149419d40b181621c5c05a80b701722f0c48140b18162372405a80b701722f0c6b380031e0e03bc3858767028e054471c8f0508ee3bfc08383e0816302d405b80b91786359c01b80eb021a000c78380010d221a5c07780d51e0602c466e810304f639ec0c781110312077c395832903d22ca40fe856f0b0a3bf48ed8ff306a507a600080b5016e02e45e18d6700e600dc0758ef301aa3c0c0018f0707be03bc5bd826905ea3bc20c4c0b5016e02e45e18d67006e03ac07780cf161a46c43b2411181d602d405b80b91786359c07780d51e0601340278b0d1dfa1d9486a91da821b000c000869709ae0bdc00040ab832211dc71c405b81aa3c0c0018f0701ca3a3429280e71de603bc06780b91c72121c1b887490e8a1d3438583e90f5e25bc0558eff01c63bf47ea85a31e15000e06a8f0300b63bf4001911f0e0e1e44397837f1dfe120c0868e3880070004001805b1dfa035478181111dfe0dfc3c98715017202d405b8487178607a2088c46f09062df2055c0ef0ece296c6b380e71651016e00080d51e06016c782846f08e63bfc71c81111bf63ffc05541118002051c6e4810315b9016e000849500b6054c5be81511d1a0b748a08dc880b7000402d80031c71016e06a8f0300b63a340c48fcf021b02ac000405b800203bc05c80b5016e2f0c6b387670e0e1cbc02d8e39015703e417b8e7a80b70004001c2dd021246b2000c0d51e0604446b380ab1dfa00041ed833c800304446b3810d1e0a039474680d51e06149c07780cf000245ec12b400181563bf40888d6701ca3a3402d80d51e0602c466e8003007200ec6e48ec300023c2c1288eff259238e4242847d044d09460558efd0222359c0728e8d01ce0434782805b01de033c24184ff1c722ca40c488e28003000c0038001021a3c140888d6701ca3a340a980d51e06149c0738ef300b603bc13680e3041a1eb471c90a909060dbc77f40ab821a3c140888d6701ca3a340a980d51e06149c077896f0e1a1c443a587af04a202ac64d4111821a3c1402d80d51e06044477e840f16fa0474145440f81de3662088c0ef022236620ffc3db1e01044605880b900b602dc0888e8d188a043478280d51e0633745be81511b9203fc242848308fa0cdc39583751dfd04f666e86dc822300dc0868f0501de095c3848715101d043609e8d6701aa3c0c0868eff00b603bc05c80b5016e02c466e81ff1d1a14ec6228f0906ea103c77e81110b0a3c04056851d0972212a207c0d51e064a3c38b90a906fd0dd67798ec3036243540424111866a14ec02885850e06137405684530dea11cc5ba811083ff03542328f02827b043477f805b01de035478180cf01ce03945a9813d1dfa012c1ba81b100d200e47848dc908ba02440ff437581aa3c0c0868eff07ba03bc06787070e221ebc1ba840e88cb) (q (ReplayFast.packedGroup 6 0x153c9a7846f0bed02a601b80431dfa007c00181691cf603bc71c8e670152207c07dcf0307220cc42fb40a981a2147c001853d0a8a0eb47838f051e0202a426384bd1dfe099c42c83f1169d03be077803701a21c4c04340b99e1609b4779404381a2007c07d8f0501fa38e4021851f000636847818545017103f607d8f05003e147c00184731e0e368478185451d1a062c0d787490e161bf43b340fb8086000c1c7881e81df1cec94a40b99d1a1d1c1b8406d84ce0332031c00300da1d9c59492192162359a02dc0e100064baa023d1f701f1007e0018001008e3bf403180fd1d1a007c781911f0e0e1e44397837f1dfe11dc71c80f91cf605a4703401f803e03f474680471dfa000401e80fb000633740778eff00b61c1c3c888b30171016e001805a81df0fc42128e511336171c2e4866b161a13348e1401f803e03ec0238efd071a4cdc0778f091e06171c77191c281fb03f400f812681fb011c77e8003020e3c0c07e8da11acd03f61c6816f1cf6061c001803d01f9041e0d380fb000203640868e7b022205e408387070f0e2f247f1842507663c1c1f88f011e463bfa083c0471dfa00f40018cdd020e01a2088c10d008e3bf401e80fb0006359c97f80870e2e1c2c3b38f09266e03bc2e3894909e20f52086c0471dfa00f40018cdd02e205bc6b380870e2e1c2c3b381079e1245c407740fb80c6007c25b40ef808e3bf4000838d266e3f4c78140ab8baa3c22031cf05003e4b9c59b4047808e007c57d4047808e3bfc00180ff020238e473d80f91ffe018c782870d00060e246fd87671e060f0c6b34063803e22f425b8cdd0d662aec2bd8f08808f013c00f8cdd222a018c73d804719be03cc08180ff1c7202ac2ad8e4481570634199800312922fc47808f0701f212f48ae407ba66a2772031c01f009e4454306807d020232ec48e8047803e013c88a860d19ba3f2a00fc003003e3c0c0778f050722275c0238eff00f60ccc22b801f1e0603bc78280631c720e44001800119ba149c2908e8d1e0e0ff40cc8bf1200602ac73d80f91ffe1c343b38d6702e60712055c04f00fa04045f4407b803e3c0c0778f0500c638e41c8844100063bf47cc911f0e0e1cbc03d8527022101ee001911f0e1a1ec4255406381de3c1400f8f03072203bc782801f1e06011c77f84831e0e1484083404781de3c1400f8f030882000c66e8369070a10bc03180ff021a149c2908e8d1e0e011c2428d6701f600dc0548efd01563c04020807a80c7018c00f8f031c72000c6fd92c91ffe044674680f904f639ea031c0ef1e0a007c78183dd06d2000c0009301022238e424585150a22033413380631d1a03747ba8e7b02d20bfc70d411181de4c04782801f1e06000408685270a423a347838199228214440e58305019904360778f05003e3c0c1c281078006275a07dc37f00860ada077c01f1e06117477e838d0882000c4eb803d223e1c1c384872f0f16074c1a883571dfe00442b780ad08de278423b8f0709f604dc71c40d5913a1c22067c0031e1219ac586886481530e2402a409f81f239ea00fc01f1b460f048e840559f161d9a00fc4ed0882000c22e8efd007a007c02a8eff266e074c3c7871100b71d9c0348d6701b6474c779405587e2016a00fcefd00023374746801f266e3c241f893be803f036401e800300d21c1c384872f0f16074c1a88eff002211dc4028e38800700040018e8d003e3c0c04f8f0516fa05440ca8dc922821afc02a81cb209a2cdc217896100b723ac777405580063a3400f8f03013e2df478281511b92450400080ff19ba3f7405480550a7a3c1c73d805b1ace00dc0688afb1dfa0b3405cc3af1e0102a61e0880280ab0bf402a409f80063a34000801f1e06151404f81c519ba065471c81471b9205d48cf88a8813f000c746801f1e06151402d8d67006e0344000809f084a0f641f883ef09e23bfc7808087065e1c4c3c383991e12175c08a8d4916fd027e02d8d67006e034400f8f0300063a343278f090bda19ac7858ef304da021c38d876f052101860938123020a117a02dc01f1e060f1c0018e8d00b605dc09e405b803e3c0c0018e8d0002016c0e285451e0a2df40a880471b91007e00f806100063a34000894b00b7000c0cb8e8c803f018402d8eff07ba007c20180031d1a033c28f80b90bee027c06a80b9013e02a466e801f00b63bfc36e825b04b23bcc586902b036102e6067851f00c2016c77f83dd003e100c0018e8d0bee037405c80d59aba012c2068efd0f5a0cac2cd40b999ba007c06e805b1dfe0f7412d86dd04a6096405c40cf80063a340008061038a065471c801f19ba051c6e48fe720d5018602d8eff003e000c7468cdd02e605dc6e4814702a238e47828061019e3bf4195817700721b746ee847908da0a9c5948b0d0092160c12d9154819f33748b440b99de62c3480a8ef080c3007c0018e8d02ee337436e806107963bf2030c01f00063a340b58e7b02e637240a88f050a763c1c28f80611e0212f42f0406180063a3400f817719ba259a02dc01f0806000c7468cdd00b601846e4906b0c2202e4023c04721bd02e65be892320d6011c0b99131226d01860a38151066238e202dc01f006b337407d401f80063a3402d80351dfa359c01b801f1e0a0e440a88dc90156018478440ab8a7e0ccc780913b1dfd01860018e8d006a) (ReplayFast.packedGroup 6 0x3740544015802a007c74680350a7a3c1c01b80111e02000c6c191dd1cf612f44c34037803e3a3401a853d000200540ca81c30612001c2a286d50a86372478e88f90d7e220c40b87cf060a106c7de8fbf101100d600f8e8d002a065400081c4802b38e477f80111e02001c6e480030072005401a88b2802b00dc0038dc9007238e407a80111e023bfc19783e3003e3a3403c80030bee0e247828f090bda3c2c01e8f0703220ce400a87310e72073c3d0879b07320ddc2eb93350c421e5406d80d11de6359c1268e22807b007c7468cdd27323f9201bc0071b9238e40088f011dfe0f8c0018efd266e01148c680358f2e1e6c7ff871115d20daa00fc03d0112359c00f80351df9007e01e80371e0614940088f010006007a01fc66b0cbe02e201ec0370316001c6e48003007a38e420287330e9200fc05081ac807f00dc01e8e39000e372407a80111e020f940c58079000624e201ec0111e0200dc1f2818b00f2000c66e803d1cf601f40cd80471e0a010c25c8f13007e2c5428f86f6808f03640088f01006e0f940c580790006000429180ab00da2c52021c4771dfe00f473d804300223c0406c803707ca062c03c87210f421e12021c19b007f01f40008267019a0fd478582710ac900f606c80071b92004478080370316000c25e88930e764df201bc0111e02001c6e48f07006e3c1401e83e307ce3bfc785803f0072095c383872f0906101471c403f8c7e3c1201ec0371e0a004478080071b9200fc77e8045088e0cb41c780d5007900fe78381a5000200fc1f98c3f1de200dc78280111e0201e40038dc90006036402183890c7e3bfc785848304e22e4c71c4043807e0f0c0518d66807f00dc78280111e02001c6e480031e06022407085271ace00e400f839104ae3bf438887af008500de783846f006e17dc01b8f0708de4cdc78383f30a72000421283bf19ba45c478440379e0e11bc77f80111e02001c6e48473116638e48008404802300fc06880071b92004477e8045000600dc99b881e806f001c6e480111dfa01140438036802300dc1dc80111acd00de01b803f9ace0ef41dd813c806f3c140038dc90006020c0238e8d007e022478380371cf60eb477e844700de38e407a882680df134404f4037808e3a34044806f0e5a00da023c0031e0a011c77f83890ece1c343d887090f161c1c3c880071b9202241d68efd088e0cac9c98973095a0d541f589b2808f0e5406b8f0700023c140238e7b0112020429e86f50a321e92023c0d1000e372416880a3008e3bf201fc0071b9200fc782800301a6062c291918681af03447808f0501ae3c0c290839107be000c0038dc9007245ec03440d799ba0eba055c0071b9200e400183ef07e23c0477f838901533e2c03440898112000c0038dc9007e3c0c7828391103d022678180d7000e372401f80030112207c38b85f70e6611bc02d8f068147001c6e4803f0006207a043c46f1e0e016c039c84f0e61016e0038dc9000611dc6548e388023001c6e480030022011c23784771e0e38e40c8836b1ffe1c343b340118152035c0398eff07ba001c6e4803f000637ec03487410e0e1c443c887af06de00440438e3908e63c1c02d8e8d014639ec0c7815681473bfc03980d70006001c6e4803f00d21c443d783dd0e0e1e441b78011010e38e42398f0708da02040008d8301560fec05140ab9dfe0f747858f090006001c6e4803f01ae01a438887af0e16337402091831de615ec0718df9015a13ec4f04087800637ec7ff83dd0102000496483391d1a3c1c0ea89eb04f23c2c88c8ef280e7100c2fb404781563c1c02383f7075a0ee47818d6701ae0f7c03980fb1c7101ce03980071b92000c00080f503221e541b582670e6224cc38a894f1d19011e0038dc90072000c73d83ad07723c0c07d8d6701ae38e40238086815711bc782839101530eb4781409f85563c4a01bc0071b9203dc0018f0522c200da037c0071b921cfc89f4037875a3bf200fd11f21de20a2003c007006e007c4018126807b00f412b4007800e3bfc0548f05071201bc78180370786359c02780030ece1c1c386872f0f6202ac220812b01fe040404f8e38815702a4782801f0a3e000c255406f800e3bfc0548f0500060e1405587ad0e1601bc78083b90ece359a055c0071dfe02a4782838507ba007c28f80dd081901be0548f05070a493a003c0ef015200dc00f80071e064cac66f8457083a3bec0554007800e359c00180a91e0a0e446cc400781523c1401b800300022f641e183b91e063c041ed80dd072203f43d687ab0e161e8482e806900de3b0c00390b1049e0e6459484ff128d03be00180f301fe040471c8e7b031a03bc6b381370e721ebc07ec3c31e0602a4782801f0a3e03741c8804281df0ccc07f8e39020239ec0c68105020603cc0548f050006337409b8fff0e1a1d9c1c88f031e120fc47fe40a9803e12bc0938037803e147c00180371ace05cc0b78e8d1cf6061c0548efd01de3c0c07081af0e921c2c88f40ef81523bf401b8d6702e63a340b78e7b030e007c28f800319ba00f406c81af0e921c2c034838f02f63c12054c0371ace007c66e83cb0379010e1dc81ff081900de00f80a91d1a00dc78180ef00b500de0548e8d00863bf400f8cdd006e3c141e091d4806f00dc0688cdd0782021c7ed87191e0e1d2c43740ef89d6))))) (q (q (q (ReplayFast.packedGroup 6 0x25f2037c54100dd063634d8fc281ef0c3418180f6831706344ef818b025601144e2418d831a27744288982831b26a44e282fd138a066c0d68199115e063430986170c2a063c4f041ad835e27140d6830313c106be4df89c5033606644578187031a214c41987ef1ec606844ed41ad937e1aac4e282b30336183c0cc88af030e06344298f1922ce06844ed855705c6082c88884bb13aa13944c141a18b8a05920cdc199115e061c056812b13c23b5c30b87df1f720bf47a889be8333480c0c641058b9204120c7c3d113b506364ef818b015a04ac4f085551c5e07bc0c3418b935235244c141898232287a0c3c17f134226644bd818702fe2b7c4d04187808a268a0bfcc4f12f505a6577816905fa2b8a0b4c169160e0b140da8b03189e28aa0b4c169145505ee35382ca82f3015c62441778ace229a06cd1d901b105d62ff8d14801718ec00541738a920c9a0b8c28711c105be2b185e882d31a6c8cb8ada827b1ad483b84e7096a10bc6e18803216e123c09e880082cb156c34e860f1d3a02846c48667056a0de20b1c50f02a1055e214931f1d990546627812a8297134c770413b8276287434d9197159904f6259850904fa24a209dcaf715ca04ec022812a82772b346a48a1c826f04ac6278a4a825704ac609813b14ed04ae09e8ba508b6432c53b81370d16052c279812b180235bc17f83010eb1052e40c8fb920a2116a09ec13d17160bf45d2413d94ee0b140c08c1302771a6c09bd197166904ae2798d850b8102a60658c2d1c5202a2088d163189e15a2086c585020f0f243b14105853e4c443078d4908662f943c48c1d024e246c34986951799040e60e86f080231ed43e2801081fb0b3c39b40fb8b86052a07bcd4914d503ce395927081df0ba455340e78aba04cc0ee867b205a43746e240e38a8a2292070c4330f1103760f7857926260b0a06cc4ed0cd1035e08c88bb1ef10356276915880b307bc3f0891480af141402c805706062a7c75d80d5060629b206ac4df2612186a069cd170706342a02cc31300b10346179882480b3141426f8058819f28240f789a2817300940f340ab8b8a473a054cd570cdd028e0269054814336c42c4409f8b0a0d14531408b927a19b203ec07d20c2470a03ed1c31fae0cfc2c5406f8a6e356a012c06f09c62fbc01240738d3a30da012c4e31abe138c3048073011601f41d180250e521b2a044cd5516d501f603e860909c60222043c2f1136101f60438421083227d4039808b0c1201bc03e8a32810f01bc3048073011601f4647860909c60f4c1e6807300de022c03e81b301ce19c433a80870b4a163c27f86dd0c8a33446658ccf115a3322045c60909c60e9c1d48381046608dc8d585f902ca058c3498631042634c426a808b1511022600c93011a81021e30483d316ae06ca03ec1610bb23dca039c8eb09c6182403983a700de01f436e868b1286090c01281a50a560e7c5e483a3034a1a2c4a1801d048601fc69883671eb635745198c5116ed01f6268802480e7182427186dd0d120be4900406f8c12138c039806f1ab2357c36e91eb033e01f4132825f012208e445a80839a6219c203ec06f0c12138c36e86891022357c8f581931ab201cc5e4807d0472093c2ba407d833e47ac3048261012227ac3388419175627d403dc13114d901be039860909c613441cf807b0dba1a2c0cf81a505f630fc048842100dd01ee039839f09a2020430482bd034a0bec61f8bfb012209942718d5f1ac501ce27184d90326009427186090bf501be304826104ca3d6c11e8c6480db185c2788611027501a630b834080c705fc130405f9a5e164202dc4e3227101563068416808f10a4434404585fa06d2021d0db10a900fe30b805e807b0c6430481eb0ce100de17780358416088c000401f8416000200ac11512f9004621485968013002434d8b41232e2a12004c011186630e400481b5176500465a08d491509002617e8bb2800f1394331400390ce07e42ea82f31dbd000600a801f1d1a00447808079000e3724001800100123bf401a8f0707ca00dc1c7838d1e123c14781847707e2151471c842501ea064401f866b0f2a036c7794037806a3c1c0048efd000e372401c8015003e3a34001800119ba00dc02d8fff0e1a447c5e087671e06036c6b383f10a8a3bcc1e3842521fe19ac031403780123bf40038dc900063c14913844713a500d60048efd002a001c6e4800308de11ec7828463088e2672004c037006a3c0c06e80111e02005478484ff1e160f9c19980071b9200e400f8e8d0006000401e8f05072201a438887af0f32103477985211e0e06641fe8bf1189a002403d403d9e0603740088f0107ce001c6e48015003e3a34001800108de11dc7838e3900b603d40c887331cae2aac133826d1de23bcc1918c53054a02946254037806a00dc0448d66806f001c98784e9002a007c7468cdd00960f2c88a90ff003e3a348ac8d5c806b337400080150786359c1f88f09003e3a3400383c1006a38e423b93d1101a033c7ee8424806b0f0c6b38f09006a00f4783403581a2001c6e4803900060644039836a802b00d466e801527d64cda00ac035002a00447808eff003e3a340018cdd00aa359c1e390fe806b17dc78180dd00223c0477f88b30f361c440038dc900062f0200aceff00223c040038dc90006005478185f70072) (ReplayFast.packedGroup 6 0x240402b88f482834c44040413f993e325c3288ca4827b1a7c2864123860a0c1a05fc609218d020603f8081017a02fc8c8411d8d5614ca084c07f0fe9012e8718264805329b402e8a64804f00a4013804a820322dc00f88e681ff0a7c2ea401b8036048a068c081047d030e3918dab0315012e0198e69024501060a082b9005a1afc068401b8082049c00d802d06be07f2020c02f01fe2c2c26e869f02821afc70284ed0186042408082b9023a050435f82b90d3e381421d84ed018616bc7fd810900823b2c0258186823b0c84179813d038d010634f8041063e012c08e8e371b5a39e208ec18703de2992025cb27029a012a084c43b057216bc15f40ff86be049a072c69d0ada15fc49740dd99321b7205ac02305dd01667e38d6504bd012e0a98e2a8047008c0be86b30da2012c09d8c5b0b8a289c0b48a170cae0c0c3768a23145e288427b81988097061c82686b30da201649e881890096287c512813b093e0d346fb404b830e413435986d100b24f440c483470096286450f8a25144e0acc3568553142e1bb40ab8a208097413497386b30da201649e88507117a061c0ea8703064a012c50b40598d661a6c093811d085e13f41b080b503060472011c02302fa016435886d10b8a04ac03286b10da217144c54059804605f402c404b86ce012c10340b58b3a411202cd04d0d621b4434d8059016a4f440f7904d15c2340c16187750fca3b5c5388a7b0c061ddc24b855914e902d609381b1085e167455d8123009e13f202cc6b10da2413434d8059085e4f445ee8113056219e406e405980ca07bc4be8985069a15e43f387bb130a06343768989092e1142011c17d209a1a6c35986d1016a044c072805901fe0424913890711062b84041820b15d6072c1f8894923864184266802318b6263c0ec92b9060618542f78f27071e3c5a084c58500a207e437485ce81ff016408986b30da2012407f8585099a354207fc6b30da201640ce80e502264134913890715c2020c1058aeb078a459a041c97f0232293202cd2e7063e020c08980591f2a0f24913405981fe0394590904d120e2b8402c897f093e293202cc12f0d661b44973869b04161ab483a82c7087604243be87810d3201643f88551150e16642bd8369039503fe09f86b30106044c07f8907032a1fb402c8143150d0656359811301fe241c826808301ca079c4bf86ad0566082c570813f05921df402c8a8718b6183c68c81d90b163d8c1e1898f0bea16fa0a1c60f1a32050c8ac413f82264f442084083a5ce0c7c35986d1010643943b185ce81070394089808303ce25f2041d2e720ea1a6c82686b30da206546c1807f022600b400d802f021204fc4a18c89242e09142ae85eb0106173a0cad2e7209a06546c1863905f5065608986b3082203fe217905f244d03968268222816b4134111817d01ca03fc05a41438792162a05ad2e7063e4134359811d0da21a6c0d980b5033a070c0ca848b09121a5c0a141958d66413408e81d303ca31c40ca41e58d661b442be8585209a352c34d93150e7a07d464441d3a09a358c0cad1ad0329070e359904d0d363f64579419d8b0648940fc4195882a24820a1c69b0d661b4482692e7028610ec83a41438b261f4a05ac11d036602d40ca8143087604242c94195832a248207fc6b302fa413407f818383ca049c1be8bf1085e16da07fc6b3030611fc97386d1033a1a6c0e1802f0212077c34c85cf0afa03fa0e1d07525cd067683a8c7101fd060e07292e70306105419281958456070a0c1c17d01ca413449040ff863e06ca072c6b302fa1a6c07281951fae0ccc0c180ff206d060e97386b30da241346e98dd10722060a0cad2e70d661b44826811d1ba637341c481838316054c0a68da71b160c9484e81b30b0a354a072c6b302fa41340c181cb031604746e980e502a605346d38d8b032a2bcc07687c2823b06c409340e58d661b44973904d0d36372c6e98dd11b9a054c0a6811d1b4e362c002832515e6427407281b31fb2160c6b141839292060c0c5819d23860df45f880c903a6049c8428fb083a7372c6e98dd11b9e37540a685211b1617846c184bd1b39067601781e51ba6054c0a68da7213a362a0c1caeb238607946e5838f1ba505f67c481d30d364b9c35986d10b8a13c4190817d03d64044826850722ce07a40ce81fb0fa610bc0c181630dee0bfc252853483f74b9c190869b20220dec37b89f5083e13020f5c4f108764e547fd8e0483d313c47ac92ff07963e1a0f3c92b1641077e3f991c30d0503fe07f88151575075683a841483a71acc3688c4f0b9d072e4e4838f07123c32037c69b27c601bc46d41c598c6033413c867083872c4c58441b396ca08b41158db8836310bc26741af961a1b3c76541ad8b56353a0cdc4330999066635484090c4501861af8017107a0134030418f89d6084200ac18f0fee1f84351819b002a0b040cc81ad002b175c00a419b8bae147c0cd811512fa066e0cc819b1a9206b686588191f72182c360851f1302009414f88eb130e329c5e3419b8c16147c8658025103227cc7dc898b13962fac14f89e5178d066635190cb10323ee443181990d46281c2aa9125030d06660cc8617190e062a0ccc19913ee01544c8419989ee432c40c8fb91c3e26dc6a48990831f1a8c76c40158a3e0052030c06108cd06360c6869b0a1e)) (q (ReplayFast.packedGroup 6 0x23bc2e18164833b07bc57341999f12297a0bec8ef02fa0c6c58f80798eb61a6c4ae807882fb0c4c2e4883f01860414174415781c6033463182790cdd022e045866e81c718d44fe91c081870c0c0ab8053a2c618b44cf855d00a62e144cb80c280a73e7c0298d930aba458c34e86b906c6091c64440c39f3e014c8b186330c5a364c2ae86070d3a1ae4189851b0dde09fc698830317e206ec17582f520661f0461886dd02fa11f41da80c280271b0400980e2832b07cc33b418d89d629720c1c6c50d4a432c0c1882d031a16b45b78183031a16b43648495219620b446b8461148d06360c1882d219606345b1818d030620b436490cb094e26ea0c6c2fd0319063e253818a831b1b240c1882d0d8a1a9458e84a309520b6c4ff41838626432c0c186c9031a12844e8418da1962efc0c1d0cb061227bc364417d8d3a34e20bcca71149629d424b82b30eee04ea024c049051d0566024820c815f0124057410f809241c2071c6bd05fa0ad462e8ec70ab611fc7df8b2c8027132400991990baa05e40ac83630b3e190415a86bd1d5e1a642d2821b0066043c10d82b5128618341028d80802716ac75786bd05fa0ad463892fd2182004c4208723109a269c0a780e309b505e617e8b2a82d707bc09d40b78e86006a02ccd4f00b1026e4e080b280f301e436986af013605ac5fd860b0d3602dc0aa81c504fe10ac130416b97f634c41d280cc81372fec3058d0d178634c40dd88eb04ca133438182d680f31abc0e0809b082605e403c930d032e3dc4066415d8c1235c20abc40b0869055631b82990cdd05360a680ce82a7046449f414d815a1a740b18a72819f2ffc4fd8afe812317c41e740579852015c61780451761015e34d8b3f232e2a0a01bc03709da1a7c7f389b8806f264c4dc8d49012227b402b8a03006e283c50480cf142205342ed86a113bd053604c84f101220e548f081b9034e033c5088a09014a100c4e78057140600dc507814d13f2054c1818a1482a70b4c704852c829b026427891e124ea305440840cf939e02441ca829f0c1613c404c8af123c2012c7434091812208c44dc89ed006e283c0c389931a92282490681ef0ff21f8c71689de81230244067814d137102464dc8091029b35244c94091937200dc5078a09139e264c17e82ef0122227c181864a8123182c370829f11b6244c130816b202d015e4e7803700ae264c4dc81bf09d22bc43088fc5013239944a882971276057433282e080af273c048899309d206fc02b8950812307e44dc869d0c1e024201bc993006e313c5044037806e285418189ce806f00dc30289b8806f1b7c2b78037139e21b44dc899304821dac0ad81ed12e2283201bc9b9030e273c10b82fd016600dc4e14091837a264a03cc4230c16024469f407789e2180c6a4933d1086067c0aa407588162cda038c9bd151d015e416812701323a6a02ac60d0e9d012602480550d8a012435186a700ae053418188e880ab015c02a807100ee009440d87c50092011403a8079126e482c475892680ef0124022895680e301c45b9802511d6206c3e2807500f2215c4404071919a3524448405580ae0534181881b00aa01dc02481b510323ee403888df12a6256435382410dc64f6430989f1098501c602a881b00ee3524447864f00e203da073c0f7089901de02481b50fee01e403b85e30bca19f418189590c1e1a743e2807500f213144a293b51131015602481b510361fdc03c807700aa178c073830312b1039e627887480ab232c03a8049036a206c3e28079118a157407387d7117e482c43a80551181039e40d87c500ea01e407388c124162f9445f414d85fa015e45c887900ae23f4024807900ee055c40d88190fee3ee40a989010bc623ec7de93d90299054e189815282af012403886c921961254480818f105a23d424c88ec82a722e40a9815711ed054e02488d90d4e04c403a807900ba1b1440d87c5000e23c4905882d11d9015e0248153081623dc010815310f213ac03880571172322c343819f0c5e230c0468baa80af054c20588f70a3e21e4024807500f223ec90d88b90ff21ff437d881d0f9623b4865920b00ad054e0be815702a623da0bec17d11f6060c47b88791a9204520c1d30b241e486a0bec8f510f201240ab88f7004222e4189800712023a0c4784157989e21e20a9c1ef1141018e120860524de132c98d85f88093018c0248878829b1b9426141259146465a031c04911fe049448740498092018c092804900c6053401184950d36226c485884502324984442414d8092018c01184b51101049644d8ad280c72254024807111a2018c4b6839d0d0e246430282410741018e468804909d606fc03c807706060c0417e82ff12f223943558e4912ea4f8c305829f0d16018c3ac808d269e04943384049809205340a9886b009205340a9894102fa055c498417d8232126c9304157829a01240a9882d11a1054e0a9815700461a6c25886f71101055e03c807524161f1c3db869b1dc21bdc42241538d36226c7e58884829b01244a6893500461254258800910ba046493040498092226c8fc41438312061a024c04912da2254272830312f201d403c811502c20bf417f88cf11ca1aac0a1897527c6323465f81a507f232da0a1c97900f201dc7244049912a01c421e816111a209043b5926f0eaa0124630405791e2) (q (ReplayFast.packedGroup 6 0x244460f40b981720bf45d640b99676182c05c8bf308d229fa05cc0bd015a309c05c8bfd0182302427b813b16762e3c15986ab025610a42dd80b3042e307c2aa8f6e818302f4095813b03de2e3c1598b3b0c1602b461386ab01722ff481c8bf3085216ec0598217183e155437c87df261502f66a380bb805e044400c40b996762eb430580b90ae229fa05cc5010a22144c28a8a7f02c2139417f88cf196d01be010812a80a701bc36791c8803f02e400f83030d8202ec00f830300a6458c07b8a3281770c4c01440b98626027a054c2bb12ed007e189801f015202e418186c11212000a05cc09f06061b0462780c10b9a48e421b40a98626027c09283030042027c0298b24803f0c4c00f80a9017213ac04f8c8b060603048ac86c10b9648ca05cc3130042007c189809f11a60c0c59240a986262f2c04f401f860628cc189801f00ba0c0c532401f8606027c06082210d820bac5248a67003e286a04fc3030261014e316884900a5025e35386a514a50246978861104c501f60da8a3c80f7237418540758d82303202dc07d00ea172430380c301221bcc35a86d10d6e016c063808b00f608ea02dc07501861a7402d809681231acc04885c90e49024603e860700ea030c34e80230dce494c04b80c90b624eec048409780fa17242058607181d024603a807d24a6172435b860718f616342c38c710ac240a43b0407d812201f42e4831f1ca1024603a8d4280ff1a742ad85bc80fb172430386751af20efc6bc807f00ea030c2e486070cea19bc2c686f10b0e1d7c638807d0d261a3411d8ea880ff01d437984f1146501ee03a86070b9231ec34e8393125a156c1b181f7172e05da03ac69d27c601d42ae801880eb00547f88019076a04d200cc0151d3a00bc34e8041003201d415e80e080eb01ec0d2869d005e005474e80410032183c0b2807507e62fec616866e80eb005474e869d005e010403d801902ca06946c384010bce2dcc03d840107fa005474e869d081600bc020801902ca30ec27982f310fe02cc098882d0d7e2cdc1a5847305c9006603f8019005602f48cc807480f7005474e860f0d3a01ec8cc82b50bbe157c2ad80970122298a04bc0150c1e16341b1860f00f600548cc869d1d3a0ad42ef855b0abe32ec048c9a51d2901ee0178041002a183c03d892d21b21a4c34a868d0abe269431e407b8082005403d931502ca066c98a81f5005e010400a860f18c202a203dc1f5002a3a74017869d0532092c5a286970d221a547f88075066614bc2494075968a1a543488c8901760c72020c0150c1e055402086950d1a38a4071831701210106020802f062604c4307801508160ba43ad811700ea257c03d409197f6057203dc83f0212255203ac015062600bc174883f0eb61ae418b860f02aa3a7410e80a11fe21a749af80b30202055c5fd8c8919720cdc07482f504c1010600a831304ba00bc568807a802b010400a85850c1e1a7403a824b049e02446c083af0ce1024632f809080eb010400a857d0d3a2f4c8c08661205e0eec895403d8cd6197c01e4041808201d40c18d490b8600bc18983aa80eb00bc2e48d4914d901066a4802f0082458c2b440418b9200bc6a4807a802b1654205802f1a92010400a8b850d2a157c3468693004a1a740658ffd1c42124c7898bce808300bc307809f002a2e1413a855f0172170c2e48263175610641e78097008232ea00acd4906be1654093860f04c60d8c1ad8c6106be1724017809f04ea3524205810305e629b403a84b714de00344c78d37138e005471e41039a1a312c49981c9062239f204fc2a1228500be17e8105032a00bc13f809f0d064c441808d3081ab0bbc409409f8b920bbc06a860f053e0c0c01785c3013e197c34e82f90dba1da461683ff021a1c8a06ac613005e170c97085c9060615bc09d813701aa000410580b31f7a306a06ac5c905dd027e1408e6b0c9900be0cc83030206183c14f82610d3a49cc21586dd0ce20eec8c0823b18e6494c181860f053e1a740cc8261085619c408186dd0776460411d8b73005e059c3709311013e0bea017c60f053e1a740cc8261085619c4205830324a6040c36e83bb230208ec86180d516e6172401781df057a0bec7898b3c8333183c14f82610d3a44a410a41038b86040a0cac2ef0bf905f60ca855b056a466434e8e3f125d026658f809903722ed204cc1b303622ef40c1881b0fc22c7c52f809902fa0d1c2bc935103da087c5dc417d82fa2eec0d981b1177a060c41086ff10361f8458f8199176e365438f840303da194c985819c833306640dd8bbf062606ca0ddc17d17761aa430c92c71d8a2b9a0dccd4914bd06660cc8bb4836706c45de819900422ed20d8cb1f0d36465c52f419d8c2616445dc417d95ce06745da81ef02f906765b98a5e8333313c52f417d833a05f40108bbd121e297a0bec199176e154c0be8c75177905f60d88bb903322edc0be82ed177d06c658f8199176e06c45de869b0aa6067400485730fbe3ee415a831327c62efc354883b00c62ec20d8c19918ee2eda0cecae7033a2ef42058bb503323b545db419d963e182c34d81bd14bd06660cc831311de06643198bb500422ef411a860b163d06660cc8bb9042e2c7a07ec5630eae42cc315869b206a10b43b6887701fa3f1a0cccb1f177e06c45da8555033206747178bbc8363) (ReplayFast.packedGroup 6 0x335203fce4d00c5019e0348cf50b5601a40248cf119de0e1c031404b99aa01a467a808519250126025869d0d3601242ea8d25010e0222024c063009601a436c869d0d361a7c36b84950ea2175467a8cd5198e08b406d803b00fe034c02482ad014a4a0c03381490db634048708cb4814b163c1f8806919ea1c1c384908b0e2a45440428ce519260a0c2d980e9076634ac0668d1f04da0614903404987e2331c0348cf508de0df44a484771a5200c468f8cb5111a30ec1f281490092339203fc06919ea08b41e1807f10ca324a044c06300d21a6c34f86d7071e0e2468283c304ca2d2a043c6d90dae018c04490c9009e110c36d404b8096021a049c91303f1021e0318eaf01a63abc03180690d3a1b5c1f88cf50112036c69281f9099a0df423784771a5232d40c880870b663394115809307ca347c1d9826105f21dfa049c26b021d021e0c8806919ea036c36c86870d0a1b5c69585b904da0fb404380af0db63ffc0a3836a80970144034869d0dae07e48fa83c3009502261c78d0a810f013412a407f8db21b5c6638d25029e052436d80b1196901a603482fd012501a634e808903f201a472a82a901261a6c1778ccd010e01fc13b8c85014a03ac66040a58db21b5c0a7814901ba4214655408981261a7434d80ff053501a634d82ef014a018c33590fb19f601a404982a301120dec4fa40a59a021a6c177409381261a6c34e85d52475022634e869b01121734922831f1a010226044809280df348c03780628127067c34e81f910ce2d22044c68b054602247148cfe81131a6c34e819f03f202244b1831f199902260cf869b0d3a07e404485d119a902260cf869d011227640cf869d010e1284831869b0d3e184c0498d2515f212da049c69d0d36174203fc69b0d3a07e41778ccd0002258c11481b515a901be7269153071a342a036ccfb00d30e1c67c406380c601bc05c855880c7018c05c84690181018e04982c500c601a45d1406380fe018c05e8d3280c7024c03182fd173d018e056809300c60bf45d040638126030c17e80c700c622bc055807f00da04aa031c0ab00c6024c037842d206a0b9c0c5849502322c0438283950806029452e40c780c601bc07e8093018613dc05580630dca018c8c78093115e02e4120808d06e60982055c4c90125018e03180ab012501fe049806300fe02ae17e8ba680ff01bc05580b900de3f3404983930b8a16d402d86b50d3601fc63d91e90ad901fe028855b00fe086c0fb91e90bbd030652e80bd85fa024a056c09305fa032452e409380de02b404980bd025602e47e6839303da0d1c09b818b0046125406b806f012602f409585c51f4624140d08b2e817b01bc34d8163015a01bc01184b115c205e2056ca5d015a06cc27780b922ce01ba056cb79174602b45d78093017a04ac58e82b30d5603043b980c6818303043e380c9174210a475686f9072a1f7c0b58577068e26d2063c6ab163a03043f187fb02d611144b540c18aa215545d480070b2204d45d08613072a20da036c06d175102f66a48b1c8127018c5c680ad0126018c53c806317da01bc60d8c0301721a6c9da8bf90296062a049c0b908d2024a056c06306062e9c03780ad060603ba049c06314f101a617e8b8880c7032c0318a7b0276031c30f80cb017a01bc17e8a4b0126008c03180c10b1e02e402c820b00021b3c034812b00b611347944069818e187c06580bd05fa292c04980b9041e01a414f88ae819702e47aa806e819302e47b6806e806b163c01a40c781822ebc06380c100c630842ab80b900de1a6c9da814d05fa11a45698b9117ea302c21488890f663b840c540c781822a02031c063018201bc4288a8080c7018c45793d910621f8430c8093018202e4040812b122a243416f4081810203da031c093018202e4037805b00c605040f04053853e008c34d805280c701bc05c869b01261b7402d812b0276031c0f686a9122a1f7c7dc80cb056a063403180c881971dec81e8b78818f04ec037805b0256024c2c780b90d36031c7688a5d0fbe3f449da8fb901932e8c41d8ba0818f01bc011829f0dc24b840d7409380de1a6c04940c186062c740568d490606297205ec06f0d36058c52e40b980de1a6c308809382c628d2034c6a90c2e01a476292c680df02e405e806f0bfe181430084c9030101be05c80c700de060c40c8fb910361f8406580c90dbe030405e8f1f0482313c095806f011a087c1cd81ed0ae501be0608c4f00de02e2046c08d01260ad45d5926f1232057c09640cb8172032406080bd163a011409588d31666032c59884f7135a030405e8b1d0172011409588d3031e2cca065c0c1163a02e402284170255032606080c7189e34ca063c0c1017201140a840c1817202f452e8a3510fa011417e812b017603da05ec0b9018202f44f380c385fa2972060c0b9017a279c0c1881b0fee1f84060855526a24c2c1a381ed11aa0312060c0b9017a279c17e8ba8817b04ac05e8d450182352453d40c1818229741818a81025602e405e8d45018229740178c67115d030605e8d451a9204aa05ec657025502e65d68a7f017222bc05e8c4f015a04ac61380c1183e01b408a40c1989e02b4613812b017222bc48f8b3b04821dac302815b03da25c46f980b2817b0bf45c78303184e1aac05c88af123e2cec324813b025607c40f78a010166)))) (q (q (ReplayFast.packedGroup 6 0x28fc14a8a30808f206c3da89e300f9010e00880bb00221574475801f16e6018c20589e30c0e010c2e180970d8601fc0858035146e291c0238a3a80ff018c008840b11d6278c02185c316e6025c361881b0f6a0d1c012807d806a1d7451b4043802203ec00888eb00c6102c4f180430c26007c5cd875f068e102c92986c7006a206c40c87b51f7201f2021c55d0c0e02840218ce080fb007c3ae8009217e2d3203dc06305de2134051879c80e31d7401a40298d461a9c5c340118042001e0388b25105a01c403186c1003e04c45da8029164a1274003807d006a004440d407180e201ec0da8303147a2dac35189b116863d2401a88610ca901ee0da80710d8201ec2738a3d037e4c1c25782ef02e501ee0da807b00e2018c6038303036a00d45b58a3d16b62fac6cb8b6680f706d4038807b0caa28f203ed04b0c4d01ee038801d09c21b74218807d102206fc0b083bd25fd01c60368303036a2acc031807b007a01b40388091036a01fc01a80a700c6128c5578409007e064c556407f8946412c40c8fb9036a2bd46cb90bf0806184c3418aae80f700f403681b5154101c60da8aa113c60c0c0da8ab3209620647dc861114a201bc7a3803480df007481f406d803a465a035c01d232500d600e8035232e143c6278b5080d3023410f40678d461b1440c8fb909f2208c3ed877b10421bfc40d87710812128c4b58c3d1f5214c430e817b01ea05140ac405d803a06f202cc6a3219620647dc84f910461f6c2518409190e1e0c7d485310c3a13ec06f810e80af184c30c809a80a3007448b404d869a018a025c4e7016e35da01ec01d1f8500ee47980d0806b00f454e8a61130e28e401d80351442008c0318a9503de12543de882d00ad00d60118a4f110e016c30783031536033c51080491532185c0d0844d152e016401a820b0d9e3ca2024c05b0606183c040403d807629844438a390606017454a80bb007a0c3454c403d947200ec02e8a9501762a6c5308303019e293c35386170d8a208437f8063187a195c549403b85fa2982016c56b005a091c0548133069100e600e8611232e1b742748aa0806338f4004401d807600e4018806307120e4400e841d1a2100ee01880630072007420e80690dae2d1c33884ff22ad00e601c8031807601a434e869f00620ff401e804919e6342491583331faa120c6488b0b0e0632cc65080510b410126237803a807b00c401d8069007a11bc679403d8062018c1c6804900760ff400e80690db21a7434f86d7055a10742378d25090600f4025894907661bd42c785ab1922338c11581d119a60d0c026829310ca01c420a404b807600c4031838d009200742378d250cbe349c13684210d3a1a6c68e832d0ba200ec1fe801d0c9e163c6ff85db14fa33aa01ec65f0079012601d846f1a4100c6031803b0d361a7c018804900960e341c1806b1a21012e03180490d3e00ec34d806b009500c601d869b0d3e00c4689806700d714e425b40678d3e1a6c25b801d00d21b5c338869f0d3a1b64156803b0a76019c0368d0e80cf00ec29d8cc30a3e344400e80690dae19c467780db0d3a1a7c45e86d9055a13cc327839507b63fa42d487ad0f560ca439987a1072e0e6425c85d713d60694047816708e6337c65e8caf1c0603e2018c69d0d3e1b5c36c82ad00c600ec00e8069070e019c035841d0a7602fc662806f0b52346c018832907c601fc668807b029211cc658407f8d3a133203dc06919e22b3c01d801d0c9e08b494187070e1e1e1c3b789eb050e0e640eb83a50bae0924674406f80d200ec036c3b901e227aa035c69f0d3a1b5c36c82ad00c60e1c38080678076007434286891a42349420e8067091e00940d14067803a197c01d83f3007b01ec01e8e0a80930abc1c783891a0900ee024803b0d0a1a24246869b05aa0bba028c22d010a16ac66a403b803a00ec34d841d0279012601d8517003900ee024803b003a01a436b8671168e1a7434f805100d6018c1c68067117a13fc83a806c80d7348423b8d1100c633ec34e869f0706341c45e907480cf342423b804a80a332c442f806309fe0e34656404b9a0a0e1c6834049825e007403486d70ce22d1c34e869b10be168c2e8403b8db212542a380398d361a7c59b401d80d21a7434d80890d36012c028806f00ce012434e803b003a1754691401d80d22b3c36b869d03f2244c0e7801d1ac605a42c786d90d3e01fc049806b007204a464a86db027e22b42d18c9c81271c1c387908b0ede451c146826919b101fe34e869b0baa396a025c06700fe1a7434d804a80ff01a403f40898baa33d2043c38d00c5012e115804a80a3021c86e804903ba47d402886d70db20f5a043c069007601fe7578cf480771a6c033869d0076012e2ea8ce4807701bc34d8067010a05a4043803b0b1e012434e91510ea6422c38a87070d1e01fc2ea8d230096080491640878b1e019c0248cc919a222b43288ccf19aa168c66b4085810a08b41158cc8810b01a4665822919b501be033804900d21a7434d85cd19ea348c672822b02d219440378d2a80cf0124034869d0d361b5c10180670b9a4b8467a8d23010a335412f822d12c62b6c56b8ad50ca226ca042c0690d3a1b5c0ed809280ff012434e869b0baa3932033c69b0d3a019c02485d500fd019e03380490b5616cc6918d2b0ca205a41168d01211e) (q (ReplayFast.packedGroup 6 0xde01b88c9007a104201bc113006e06fc2758ecf0a960f1c02e4037822606fc029805508e600dc6288daa80ab12cc029cecf098203a427581bf0bba4c1c09180b50c5101461c18062808f0194031404180a6000a00dc04f003500ee8ce8002805b07c401d401580d6323c0208047002a0c5c016830300f1011e0288041008e182c33686350cea0c5c5fd405180a2011c0ba83030869011e18b83151a6201448d28303086a01068d2804123d500be09381431bc900b60368029000700f4001400f8c160f1401f4003805a018c01780030c1600dc25b8b37007e01b401a812700ca003c5ca834d03da041c6fb402d85fa0a7c017860b008e19c433a85d10b4600b403182ef1eee11643914047853e011c0768be6808f0a7c06a802c8007000c03f40438006015a01bc003006d00ee00180b28073000c522403580061f3a019c003165500a60018a6c8043000c44b401f800628b200ec003155100660018ac28027000c563401180062962007c00315f9002e005806d00062afa005c00316e1001e00180c5189e01fa001c01f000e004c00c800b00220bf48cc80030c0a0904034808d061e358c4618077001e38cc04a816e8007007400580110026006417e86c1000617fc2e8830f01150076005801105fa184c0108fbd17b5002e6278007800e007400986c1001600542e9400b8032001c3af8ce1003a3a742ae8e3f22c6039400540078042001c01082fd14c90076519801d05fa010a00eca43191e291c32780130032008451e86570aba28fc51d854d00de3cc2009c0210026001c15a8019003a158c02c86bd0052109c00c85630c0600d400f818310323ee440d87c5002600840368ab308e200e200ec0190c06158c009802100b21af40148427003a00cc02e8a3c806700845ad401d8032180c2b18035003e060c009802110d22daa009c657003218048b1800b00c6060c40d87c5162e1af416285630b1e004c670875f01420d744f1843301c203942b6807b00aa2d8486d81cf04360074213850b006a0e5473a8f351e4a13141378734802700640058b170ac6004c71f803b0b46078c58b916300661e7c0688e98807700ec6c040138016007c023801300161b0417e82f2808f00643008563125a170c85980a1042e436a00cc00b05fa0062012c40900c500660308047004a006421a4061803e009403080891a9229bc6338a6881130094030801f0262060c40c8fb902fa2b62037c4f70069018621a80478cae00960128047004228f2012c025003e011c0108ab2804b011c0128021155900960238021004a319c5574025804a13a40164025808e0084550806127d213dc0124061a19620647dc86a310c6011c0108aae808f011c17e8010808f007c0108bdb0d4601ac098818310323ee40108bd510c62f5a022c3b1006900860308611008e018401e861123a200840228224804300840c1881b043207bc51180210306206c10c81ef143e00840c1881b0f6a0184308882b00de00d2030c045146603140448a3309d615bc36080608113007c5968a3300422c8c21a8183013a17cc01a4085832e305c3df40818966008a030c061000501fe5588b69007a01fc6354025804a00d203fc51f002d00360068034803b00742de407b803a140a03ac01d027101ce00e8aec80e300742874067803a3f9a030c01d12b5016600e8e1080ab0074634402d803a4f8a014c01d0d31005e00e86f6801b00749ce400b801600443608017001a00a403a400d8d820044021802d0016003403182ef002e161432b84b72576213442d81ad188d00a632b84b6802f1b041778063002e002c24a84a9093a278c3148984801b018c00684a9030d0036005802d03da010c00886c100c605a400680290cae26ac364881b0ee2015441187db001210240a7853080ab25ac587400d9a92195c177817f024e06240064029803e00a435186a7163500a600f81530cae26ec02c89ae802f010c00880170262458c00f830c802f002c00f8017005a07b404c802904e5005e6b9800b80e200b402180110d82018c306835f09da06dc005801700c2403422a82ef00e6174c79e8f60801700741af875f0aba174c005836501b21aec822400b80160d7c17781b700c631c4033807b109a01543914071803a004430691ca80cf00748ec9003085e03ca016c0110c1a00b4023c4f1007f007436e402d8022010c031803f003a15743eb801f080e0d6c1a3860d1ac2458c186802d146e291c24e90cb103636243da854d00e100fe008803f0cb620bc36080430ba500fe0088063007e127402186c10c1a284c1a3809f0c820d8c02386c910361ed43ae803509c6195c6fe8449084e3184039403f80c6004401f865713c500fe0218a8d0022018c021809f00ce2a4400e860d007e10247e0800880cf027c5ce86c510321dec55e8a55158228a41598657154a019c11482c8808f027c5cd80470d8a20643bd8a55145240f455a4047813e2e6c36287d100861b04008860d1426027c5cd8063008e195c0408085051201fc13240858cba3ea42048ac8810305a452b8ac5052a2ada03fc3c922b1011e04f8b9b0d8a20647dc8657008d01f62718034808f19cc5208e0d1a79010e0218011003223ac5b980630816278c03e86f1068e009402386c880fb0044021801911d62dcc031840b142e278c00f8b9b0d8620843f88a41148e) (ReplayFast.packedGroup 5 0x24844c686ad2671001e00c806d003a00640018023092a003455187b50faa1ee437f803d00ce01f40018023092a011c51180250a6214a43298659035606a427a8006801b10a4006401d803201b40018001030e0b9c01186cf092a006c093897f108e0acc3bb898b0342088c4908dd6803300840058017008e285a005c01712f9000600c80130016011c17e82231242000200cc0130016289c009801902d2285c001805b0026006c093814311b6182c14f91cd22ce01040cb8171200a01cc0428de9089e021c01740198026006c0a1812700160c0c3278ded0b9e285c4398a2f01ce18646f7400b800610b4005802702d1002e009801b0016006400e801f143d00760058013142e00f451140198006002c55380131449002e00581ef0032000c0f78aa70006004c9958aa08033000c0f68aa70606004c01280190fb21bfc51e86590ca627a4144861707162ab200cc003004a0bf401184950a62069c193830100062a9c1818013147a222c4f48a51053a047402f8aac8017000c01184950052002c012801d04320062005c00b003b000c0149331154e0c0c009801b024e36f40fc844f003a168c02385911bde2734502400b800600a417e80130046125400d800b0fce1fa43dd877912d60b0c340844a8017000c0148aa70026008c24a801b001600240938dbd007a07e2014c013003600dc01880290006009400d82fd154e004c016801f1d2e28dc5458a4d0b221aac309802b204100b600d8a868053000c553801b0606004c559801f1521009e0098047132100860408002803f000c0128023092a013493b80198faa0d62009c003004612cc00b401187820efc01f400b8cfe1dda003c26d021d000e02c8003000e00d2001c027005200e417e80070022006401080030016004c019829d003e25c401640338072000c00c800b0c0a001c0098241008600a417e80110d560e2c0f687c8803300f401c40038052000c003801880530154014402b89e613dc0224027800e0c0c014401d80a23792005c02705fa01b400e800b00da004c0088025039a0032013c06d0051006e416801b0071000e0018038803712c4011801b05d2416a00dc01b02da0bf44168032803720b400d84ef00b212c40118a32803720b401388c700ae01646bb801b085e20b4027811f00ba015c02c8d77003622ac09086bf20ee23ac2e74027905a012c02b80591aee013c25880230d7e10bc013801b023e00aa02ec22f025a0452015c435056a01d2013c02b004d012e02c805700e2012a02cc82d0073001c01c4057905a3e5401c8f95000f005c003860300b9001e036800680ab01b4019405180a2379a029c60b0081))) (q (ReplayFast.packedGroup 3 0x282c7a74017800a001c013400f8036004c0038a8c801b000c00082e70509002e001829f00460004367800505ce249437040058006001c0b48f890006001c0b4805b144a285c00d8a1f000600040038169053e008c36782150076006c0a18127001e0efc02680051bb24a3c06d82090e35001e003801b0042002c00b89848017011c003801b0042005c50f4007800e04640068037001500360018007000204640c3801b00461b3c17386cd0c2201b490f8883010601f4214800d150e16ec483801d131e09046968b10803b000c0c381ef00461254026834e801b000c00082e7003601b404182b31106061c02481a1131e) (q (ReplayFast.packedGroup 2 0x2602003c001134d00160008a1a80072b2c000c0030002006c0098127000a008c36782e7092a0064003800f002a014c10a8f9d00760a7c0058009080600346f18083102e1aac375807c800f000c00c80010036004c0938005000e008c367801700b608547ce829f001600440068de3150e046c08c804d1e2a) (ReplayFast.packedGroup 0 0x1806d000a011c00040038006011c0034005800601b400240018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36215 : (runProg 6 (evenMask 217) (s36215,get4 s36215 0) p36215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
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
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h95 h100 h102 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s36215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4885 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5687 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2803 126),Z7153,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4083 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5001 u14 14) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2232 107),Z5866,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z2947 57),Z7379,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z5174 u84 84),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u107 Z2428 107),(R (R Z6562 u28 28) u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,(R Z5438 u32 32),Z1820,Z1820⟩,⟨Z2598,Z7019,Z2598,Z2598⟩,⟨Z3577,(R (R Z7766 u28 28) u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z4913 u14 14) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z2072 102),(R Z5704 u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2838,(R Z7192 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4139 u32 32) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R Z5036 u14 14),Z1224,Z1224⟩,⟨Z2258,Z6154,Z2258,Z2258⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4510 u100 100),Z484,Z484⟩,⟨(R u95 Z1638 95),(R (R Z5239 u22 22) u32 32),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,⟨Z3384,Z7623,Z3384,Z3384⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4762 u76 76) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u102 Z1900 102),(R (R Z5590 u32 32) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2644,Z7063,Z2644,Z2644⟩,⟨Z3663,Z7824,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R (R Z4933 u14 14) u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨Z2866,Z7223,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),(R Z4223 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5053 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3071,(R Z7484 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z535 107),Z4643,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),(R Z5270 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z6895,Z2493,Z2493⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z804,(R Z4806 u76 76),Z804,Z804⟩,⟨(R u102 Z1962 102),(R Z5625 u32 32),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2665,Z7090,Z2665,Z2665⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4030 u76 76),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R Z1126 u94 94),(R (R Z4983 u14 14) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2185,Z5835,Z2185,Z2185⟩,⟨Z2911,Z7268,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1384 95),(R (R Z5089 u32 32) u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 Z2380 126),Z6422,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7539,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4702,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u102 Z1756 102),(R Z5296 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2542 121),Z6931,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R (R Z7746 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4848 u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R Z5647 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R Z4892 u76 76),Z924,Z924⟩,⟨Z2047,(R Z5691 u100 100),Z2047,Z2047⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7157,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4098 u14 14),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1182,(R Z5016 u14 14),Z1182,Z1182⟩,⟨(R u107 Z2236 107),Z6030,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2952 121),Z7404,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4483 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1586 95),(R Z5192 u84 84),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u107 Z2432 107),Z6614,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3352,(R (R Z7595 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4744 u14 14) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1827 4),(R Z5447 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z7038,Z2608,Z2608⟩,⟨Z3632,Z7800,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z4917 u14 14) u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2089 57),Z5762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2851,Z7198,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R Z5040 u14 14),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2262,Z6190,Z2262,Z2262⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4571,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5244 u22 22) u32 32),Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6702 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3390,(R Z7632 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z765,(R (R (R Z4772 u22 22) u76 76) u100 100),Z765,Z765⟩,⟨Z1914,(R (R Z5594 u32 32) u100 100),Z1914,Z1914⟩,⟨Z2648,Z7071,Z2648,Z2648⟩,⟨Z3689,(R Z7830 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1072,(R (R Z4953 u14 14) u32 32),Z1072,Z1072⟩,⟨(R (R Z2157 u46 46) u58 58),Z5786,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2875,Z7240,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z331 71),(R Z4235 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5058 u22 22) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2325,Z6350,Z2325,Z2325⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7497,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4655,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1714,(R Z5274 u22 22),Z1714,Z1714⟩,⟨(R Z2503 u128 128),(R Z6899 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3471,Z7707,Z3471,Z3471⟩⟩,⟨⟨Z808,(R (R Z4831 u32 32) u76 76),Z808,Z808⟩,⟨(R u102 Z1968 102),(R Z5630 u32 32),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2703,(R Z7097 u28 28),Z2703,Z2703⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4042 u76 76),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1132 7),(R (R Z4987 u14 14) u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2216 107),Z5840,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2920,Z7274,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),Z4367,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5119 u32 32) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6474,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3254,Z7548,Z3254,Z3254⟩⟩,⟨⟨Z679,Z4710,Z679,Z679⟩,⟨Z1765,(R Z5301 u22 22),Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6964,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,(R Z7750 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z856 65),(R Z4864 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z5652 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2746,(R Z7132 u28 28),Z2746,Z2746⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R Z4901 u76 76),Z935,Z935⟩,⟨(R Z2054 u38 38),(R Z5695 u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7164,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4111 u14 14),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5020 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u107 Z2240 107),Z6086,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z2957 121),Z7416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4492 u100 100),Z436,Z436⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5214 u22 22),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u107 Z2438 107),Z6634,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4748 u14 14) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u4 Z1836 4),(R Z5453 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2629,Z7045,Z2629,Z2629⟩,⟨Z3642,Z7809,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4922 u14 14) u22 22),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2855,Z7208,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z318 71),(R Z4176 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5045 u14 14),Z1235,Z1235⟩,⟨(R u107 Z2271 107),Z6214,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3046 121),Z7464,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,Z4583,Z496,Z496⟩,⟨(R u1 Z1677 1),(R (R Z5250 u22 22) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6886,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,Z7660,Z3424,Z3424⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4778 u22 22) u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u102 Z1953 102),(R Z5609 u32 32),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2656,Z7077,Z2656,Z2656⟩,⟨Z3701,(R Z7849 u52 52),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4002 u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R Z4960 u14 14),Z1109,Z1109⟩,⟨(R (R Z2162 u46 46) u58 58),Z5819,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2888,(R Z7246 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4247 u22 22),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1370,(R (R Z5065 u22 22) u84 84),Z1370,Z1370⟩,⟨Z2336,Z6382,Z2336,Z2336⟩,⟨(R Z3118 u128 128),Z7517,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4675,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1734 u38 38),(R Z5286 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2507,Z6910,Z2507,Z2507⟩,⟨Z3498,Z7713,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4837 u32 32) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1973 102),(R Z5636 u32 32),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7102,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3757⟩⟩,⟨⟨⟨Z194,(R (R Z4050 u14 14) u84 84),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z4992 u14 14) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2221 107),Z5846,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z2928 u128 128),Z7283,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4439 u32 32),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5131 u84 84) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6514,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z685,Z4718,Z685,Z685⟩,⟨(R Z1788 u3 3),(R Z5308 u22 22),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R Z7754 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z887 u22 22),(R Z4876 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2010 71),(R Z5669 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2761,Z7145,Z2761,Z2761⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u3 3),(R (R Z4906 u14 14) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u102 Z2059 102),(R Z5700 u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2830,(R Z7170 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u102 Z293 102),(R Z4119 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1212,(R Z5032 u14 14),Z1212,Z1212⟩,⟨Z2254,(R Z6130 u28 28),Z2254,Z2254⟩,⟨(R (R u121 Z2964 121) u125 125),Z7427,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4500 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u95 Z1597 95),(R Z5220 u22 22),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u107 Z2444 107),Z6650,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z5501,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2637 u52 52),Z7050,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,Z7814,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3895 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1051 93),(R (R Z4929 u14 14) u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2862,(R Z7217 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4203 u22 22) u32 32),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5049 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6246,Z2295,Z2295⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7469,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4631,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u65 Z1695 65),(R (R Z5255 u22 22) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z6890,Z2485,Z2485⟩,⟨Z3430,(R Z7690 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z794,(R (R Z4782 u22 22) u76 76),Z794,Z794⟩,⟨(R u102 Z1957 102),(R Z5613 u32 32),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2661,Z7082,Z2661,Z2661⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z4964 u14 14),Z1118,Z1118⟩,⟨Z2173,Z5830,Z2173,Z2173⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7253 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4319 u32 32),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1377,(R (R Z5069 u22 22) u84 84),Z1377,Z1377⟩,⟨(R Z2345 u125 125),Z6402,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3205 126),(R Z7524 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4691,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1743 102),(R Z5291 u22 22),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2525 57),Z6924,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3505,Z7723,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4843 u76 76) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1977,(R Z5641 u32 32),Z1977,Z1977⟩,⟨Z2731,Z7120,Z2731,Z2731⟩,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4071 u14 14) u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4997 u14 14) u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2225 107),Z5851,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z2940 57),(R Z7318 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4451 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5137 u84 84) u100 100),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2409,(R Z6542 u28 28),Z2409,Z2409⟩,⟨Z3323,Z7584,Z3323,Z3323⟩⟩,⟨⟨Z696,Z4731,Z696,Z696⟩,⟨(R u107 Z1805 107),(R (R Z5431 u32 32) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7012,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3570,(R Z7760 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4881 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5682 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2769 u125 125),Z7149,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z4887 u76 76),Z917,Z917⟩,⟨Z2030,(R Z5688 u100 100),Z2030,Z2030⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7154,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z247,(R Z4084 u14 14),Z247,Z247⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5013 u14 14),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2233 107),Z5868,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7398,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4474 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R Z5180 u84 84),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2429,(R Z6566 u28 28),Z2429,Z2429⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4739 u14 14) u76 76) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u4 Z1822 4),(R Z5439 u32 32),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,(R Z7020 u52 52),Z2599,Z2599⟩,⟨Z3579,(R (R Z7768 u28 28) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z4914 u14 14) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,(R Z5705 u100 100),Z2076,Z2076⟩,⟨Z2839,Z7194,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4142 u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,(R Z5037 u14 14),Z1228,Z1228⟩,⟨Z2259,(R Z6162 u52 52),Z2259,Z2259⟩,⟨(R u57 Z3019 57),(R Z7446 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4511 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1640 95),(R (R Z5240 u22 22) u32 32),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2461,(R Z6682 u52 52),Z2461,Z2461⟩,⟨Z3385,(R Z7625 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4766 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1902 102),(R (R Z5591 u32 32) u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2645,Z7065,Z2645,Z2645⟩,⟨Z3665,(R Z7825 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3974 u14 14) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),(R (R Z4934 u14 14) u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2140,Z5783,Z2140,Z2140⟩,⟨Z2872,Z7224,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z328 71),(R Z4230 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5054 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6322,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7491 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4646,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5271 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6896,Z2495,Z2495⟩,⟨Z3449,(R (R Z7695 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨(R Z805 u76 76),(R Z4811 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1963 102),(R Z5626 u32 32),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2693,Z7092,Z2693,Z2693⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4031 u76 76),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1127 u94 94),(R (R Z4984 u14 14) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,Z5836,Z2186,Z2186⟩,⟨Z2914,Z7269,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1386 95),(R Z5099 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6434,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7541,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),Z4703,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u102 Z1757 102),(R Z5297 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2544 121),Z6939,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z7747 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),(R Z4861 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z5648 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7126 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z4893 u76 76),Z926,Z926⟩,⟨Z2048,(R Z5692 u100 100),Z2048,Z2048⟩,⟨(R u126 Z2813 126),Z7158,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4100 u14 14),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1189,(R Z5017 u14 14),Z1189,Z1189⟩,⟨(R u107 Z2237 107),Z6038,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2953 121),Z7407,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4486 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1588 95),(R (R Z5209 u22 22) u32 32),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u107 Z2433 107),(R Z6622 u52 52),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4745 u14 14) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z5448 u100 100),Z1829,Z1829⟩,⟨Z2611,Z7040,Z2611,Z2611⟩,⟨Z3633,(R Z7801 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z4918 u14 14) u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2093 57),Z5764,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2852,(R Z7200 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1232,(R Z5041 u14 14),Z1232,Z1232⟩,⟨(R Z2264 u43 43),(R Z6194 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z3031 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4574,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5245 u22 22) u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6710 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3413,(R Z7633 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z776,(R (R Z4774 u22 22) u76 76),Z776,Z776⟩,⟨Z1923,(R (R Z5595 u32 32) u100 100),Z1923,Z1923⟩,⟨Z2649,(R Z7072 u28 28),Z2649,Z2649⟩,⟨Z3690,(R Z7838 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3982 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z4954 u14 14) u100 100),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z5787,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2876,Z7241,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2330,Z6358,Z2330,Z2330⟩,⟨Z3106,(R Z7499 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z553,Z4666,Z553,Z553⟩,⟨Z1720,(R Z5275 u22 22),Z1720,Z1720⟩,⟨(R Z2504 u128 128),Z6900,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3472,Z7708,Z3472,Z3472⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4832 u32 32) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1969 102),(R Z5631 u32 32),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2713 u100 100),Z7099,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4043 u76 76),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1135 7),(R (R Z4988 u14 14) u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2217 107),Z5841,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2923,Z7275,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4422 u32 32) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5121 u32 32) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u95 Z3255 95),(R Z7550 u52 52),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨Z1768,(R Z5302 u22 22),Z1768,Z1768⟩,⟨(R u121 Z2551 121),Z6966,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,(R Z7751 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z859,(R Z4865 u76 76),Z859,Z859⟩,⟨(R u7 Z1996 7),(R Z5665 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2752,(R Z7133 u28 28),Z2752,Z2752⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u3 3),(R Z4902 u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2055,(R Z5696 u100 100),Z2055,Z2055⟩,⟨Z2825,(R Z7165 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4114 u14 14),Z290,Z290⟩,⟨(R Z1207 u32 32),(R Z5029 u14 14),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2241 107),(R Z6094 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z2961 121),Z7418,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4494 u100 100),Z440,Z440⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5215 u22 22),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u107 Z2439 107),Z6638,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3372,Z7609,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4749 u14 14) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1839 u52 52),Z5486,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2632,Z7046,Z2632,Z2632⟩,⟨Z3644,(R Z7810 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z4924 u14 14) u22 22) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2856,Z7210,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z319 71),(R Z4178 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5046 u14 14),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2274 107),Z6218,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7465,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨(R u65 Z1689 65),(R (R Z5251 u22 22) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,Z6887,Z2481,Z2481⟩,⟨Z3425,Z7669,Z3425,Z3425⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4779 u22 22) u76 76),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u102 Z1954 102),(R Z5610 u32 32),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,Z3707⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4004 u76 76) u100 100),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1112,(R Z4961 u14 14),Z1112,Z1112⟩,⟨Z2164,Z5820,Z2164,Z2164⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7249 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4248 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1372 95),(R (R Z5066 u22 22) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2339,Z6386,Z2339,Z2339⟩,⟨(R Z3119 u128 128),Z7518,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4679,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1735 u38 38),(R Z5288 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2509 57),Z6912,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7714,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4839 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1974 102),(R Z5637 u32 32),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7103,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4052 u14 14) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4994 u14 14) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2222 107),Z5848,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z2929 u128 128),(R Z7285 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z387,(R Z4442 u32 32),Z387,Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5134 u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6518,Z2401,Z2401⟩,⟨Z3318,(R Z7578 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z689,Z4722,Z689,Z689⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5309 u22 22),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6999 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3566,(R Z7755 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z897,(R Z4877 u76 76),Z897,Z897⟩,⟨(R u71 Z2012 71),(R Z5670 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2764,Z7146,Z2764,Z2764⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R (R Z4908 u14 14) u32 32) u84 84),Z958,Z958⟩,⟨Z2064,(R Z5701 u100 100),Z2064,Z2064⟩,⟨Z2833,Z7180,Z2833,Z2833⟩⟩,⟨⟨Z294,(R (R Z4123 u22 22) u84 84),Z294,Z294⟩,⟨Z1217,(R Z5033 u14 14),Z1217,Z1217⟩,⟨Z2255,Z6138,Z2255,Z2255⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7436,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4502 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u95 Z1598 95),(R Z5221 u22 22),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u107 Z2446 107),Z6654,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z5502,Z1897,Z1897⟩,⟨Z2640,(R Z7051 u52 52),Z2640,Z2640⟩,⟨Z3651,(R Z7815 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3899 u14 14),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1053,(R (R Z4930 u14 14) u22 22),Z1053,Z1053⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5773,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2863,Z7219,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4206 u22 22) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5050 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2306,(R Z6254 u28 28),Z2306,Z2306⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7470,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4634,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u65 Z1698 65),(R (R Z5256 u22 22) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z6891 u28 28),Z2487,Z2487⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z798,(R (R Z4783 u22 22) u76 76),Z798,Z798⟩,⟨(R u102 Z1959 102),(R Z5614 u32 32),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2662,Z7084,Z2662,Z2662⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4022 u76 76),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1121,(R Z4965 u14 14),Z1121,Z1121⟩,⟨Z2175,Z5832,Z2175,Z2175⟩,⟨Z2905,Z7265,Z2905,Z2905⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4322 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u95 Z1378 95),(R (R Z5070 u22 22) u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2346 u125 125),Z6406,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3207 126),(R Z7526 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4695,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u102 Z1744 102),(R Z5292 u22 22),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2535 121),Z6925,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R Z7741 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4844 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R Z5642 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z7121,Z2735,Z2735⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4074 u14 14) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4998 u14 14) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),Z5852,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4455 u32 32),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5153 u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2411,(R Z6550 u28 28),Z2411,Z2411⟩,⟨Z3326,(R Z7586 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 Z1808 107),(R Z5433 u32 32),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2589,Z7016,Z2589,Z2589⟩,⟨Z3572,(R (R Z7761 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R Z913 u84 84),(R Z4882 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5683 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2770 u125 125),(R Z7150 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,(R Z4890 u76 76),Z919,Z919⟩,⟨Z2035,(R Z5689 u100 100),Z2035,Z2035⟩,⟨(R u126 Z2807 126),Z7155,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4091 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R Z5014 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),Z5869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2949 121),(R Z7401 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4476 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1584 95),(R Z5185 u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2430,Z6602,Z2430,Z2430⟩,⟨Z3341,(R Z7593 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4741 u14 14) u76 76),Z705,Z705⟩,⟨Z1823,(R Z5440 u32 32),Z1823,Z1823⟩,⟨Z2602,(R Z7029 u52 52),Z2602,Z2602⟩,⟨Z3613,Z7798,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z4915 u14 14) u84 84),Z969,Z969⟩,⟨(R Z2081 u100 100),(R Z5706 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2848,Z7195,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4144 u84 84) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),(R Z5038 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2260,Z6166,Z2260,Z2260⟩,⟨(R u57 Z3020 57),(R Z7448 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4562,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1649,(R (R Z5241 u22 22) u32 32),Z1649,Z1649⟩,⟨Z2463,(R Z6694 u52 52),Z2463,Z2463⟩,⟨Z3386,(R Z7628 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4769 u22 22) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1903 102),(R (R Z5592 u32 32) u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2646,Z7068,Z2646,Z2646⟩,⟨Z3668,Z7827,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3975 u14 14) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1064 93),(R (R Z4935 u14 14) u22 22),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2145,Z5784,Z2145,Z2145⟩,⟨Z2873,(R Z7225 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z329 71),(R Z4231 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5055 u14 14),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6330,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7494,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4647,Z547,Z547⟩,⟨Z1706,(R Z5272 u22 22),Z1706,Z1706⟩,⟨Z2498,Z6897,Z2498,Z2498⟩,⟨Z3469,(R Z7696 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4826 u32 32) u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1965 102),(R Z5628 u32 32),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2694,(R Z7093 u52 52),Z2694,Z2694⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4034 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1128 u94 94),(R (R Z4985 u14 14) u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2187,Z5837,Z2187,Z2187⟩,⟨Z2916,(R Z7270 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z362 71),Z4363,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z6442 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7543,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4704,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1758,(R Z5299 u22 22),Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6954,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7748 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4862 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5649 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,(R Z4896 u76 76),Z928,Z928⟩,⟨(R Z2052 u38 38),(R Z5693 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7160,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z287,(R Z4103 u14 14),Z287,Z287⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5018 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u107 Z2238 107),(R Z6062 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4487 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1589 95),(R (R Z5210 u22 22) u100 100),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2435,Z6626,Z2435,Z2435⟩,⟨Z3355,Z7605,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4746 u14 14) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1831 4),(R Z5449 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2612,Z7042,Z2612,Z2612⟩,⟨Z3635,Z7804,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z4919 u14 14) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2105 u43 43),Z5765,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z2853,(R Z7205 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z316 7),(R Z4172 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R Z5043 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2266 u43 43),Z6202,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4575,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5246 u22 22) u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6884,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3415,(R Z7645 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4776 u22 22) u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u102 Z1951 102),(R (R Z5596 u32 32) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2651,Z7074,Z2651,Z2651⟩,⟨Z3691,(R Z7844 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z4956 u14 14),Z1105,Z1105⟩,⟨(R Z2160 u58 58),Z5788,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2877,Z7243,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z333 71),(R Z4243 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2332,(R Z6362 u28 28),Z2332,Z2332⟩,⟨Z3107,(R Z7512 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u4 Z555 4),Z4667,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1726,(R Z5276 u22 22),Z1726,Z1726⟩,⟨(R Z2505 u128 128),(R Z6907 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3475,Z7709,Z3475,Z3475⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4834 u32 32) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1971 102),(R Z5632 u32 32),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2714 u84 84),Z7100,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4044 u76 76),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u7 Z1139 7),(R (R Z4989 u14 14) u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),Z5844,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z2925 u128 128),(R Z7276 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4431 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5123 u32 32) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6490,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u95 Z3257 95),Z7557,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z682,Z4715,Z682,Z682⟩,⟨Z1771,(R Z5305 u22 22),Z1771,Z1771⟩,⟨Z2556,Z6985,Z2556,Z2556⟩,⟨Z3547,(R (R Z7752 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z4866 u76 76),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z5667 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,(R (R Z7135 u28 28) u52 52),Z2757,Z2757⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3840,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z940 u3 3),(R Z4903 u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2056 u38 38),(R Z5697 u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2826,Z7167,Z2826,Z2826⟩⟩,⟨⟨(R u102 Z291 102),(R Z4115 u14 14),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5030 u14 14),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨(R u121 Z2962 121),Z7419,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4495 u100 100),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5216 u22 22),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u107 Z2440 107),Z6642,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3373,(R Z7610 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4750 u14 14) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨Z2633,Z7048,Z2633,Z2633⟩,⟨Z3645,Z7812,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R (R Z4925 u14 14) u22 22) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z7211,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z320 71),(R Z4182 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5047 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2280,(R Z6226 u52 52),Z2280,Z2280⟩,⟨(R u121 Z3048 121),(R Z7466 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u3 3),Z4623,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1692 65),(R (R Z5252 u22 22) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6888,Z2482,Z2482⟩,⟨Z3427,(R Z7683 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z787,(R (R Z4780 u22 22) u76 76),Z787,Z787⟩,⟨(R u102 Z1955 102),(R Z5611 u32 32),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2659,Z7079,Z2659,Z2659⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z4962 u14 14),Z1114,Z1114⟩,⟨Z2166,Z5821,Z2166,Z2166⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7250 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4250 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1373 95),(R (R Z5067 u22 22) u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2342 u125 125),(R Z6394 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3120 u128 128),(R Z7520 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨Z1736,(R Z5289 u22 22),Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6917,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7715,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4841 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1975 102),(R Z5639 u32 32),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7104,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4055 u14 14) u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z4995 u14 14) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2223 107),Z5849,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z2930 u128 128),(R Z7288 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4443 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5135 u84 84) u100 100),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2403,(R Z6526 u52 52),Z2403,Z2403⟩,⟨Z3319,Z7581,Z3319,Z3319⟩⟩,⟨⟨Z691,Z4723,Z691,Z691⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5310 u22 22),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7009,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R (R Z7757 u28 28) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z909,(R Z4879 u76 76),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z5671 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2766 u125 125),Z7147,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z2070 102),(R Z5702 u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2834,Z7181,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z5034 u14 14),Z1222,Z1222⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7437,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4506 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u95 Z1604 95),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2451,Z6658,Z2451,Z2451⟩,⟨Z3380,Z7615,Z3380,Z3380⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4758 u76 76) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u102 Z1898 102),Z5505,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2642,Z7055,Z2642,Z2642⟩,⟨Z3656,(R Z7817 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3903 u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u93 Z1054 93),(R (R Z4931 u14 14) u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),Z5779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,Z7220,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R Z4214 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5051 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,Z6266,Z2310,Z2310⟩,⟨(R u121 Z3059 121),(R Z7472 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4635,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u65 Z1700 65),(R (R Z5257 u22 22) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6893,Z2489,Z2489⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z799,(R (R Z4800 u32 32) u76 76),Z799,Z799⟩,⟨(R u102 Z1960 102),(R Z5615 u32 32),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2663,(R Z7085 u28 28),Z2663,Z2663⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4023 u76 76),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z4979 u14 14) u32 32) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z5833,Z2177,Z2177⟩,⟨Z2908,Z7266,Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4342,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u95 Z1379 95),(R (R Z5071 u22 22) u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2347 u125 125),(R Z6410 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7528 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨Z1746,(R Z5294 u22 22),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6927,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,(R Z7743 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4845 u76 76) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5644 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,Z7122,Z2738,Z2738⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4076 u14 14) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z4999 u14 14) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2228 107),Z5855,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z2945 57),Z7370,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4459 u32 32),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5155 u84 84),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2417,(R Z6554 u28 28),Z2417,Z2417⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5435 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2590,Z7017,Z2590,Z2590⟩,⟨Z3574,(R (R Z7764 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4883 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5685 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2771 u125 125),Z7151,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z4891 u76 76),Z922,Z922⟩,⟨Z2038,(R Z5690 u100 100),Z2038,Z2038⟩,⟨(R u126 Z2809 126),(R Z7156 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4092 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5015 u14 14),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u107 Z2235 107),Z5871,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z2951 121),Z7403,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4482 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1585 95),(R Z5190 u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2431,Z6610,Z2431,Z2431⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4743 u14 14) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1825 4),(R Z5442 u32 32),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,(R Z7032 u52 52),Z2607,Z2607⟩,⟨Z3620,Z7799,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z4916 u14 14) u84 84),Z971,Z971⟩,⟨Z2083,(R Z5707 u100 100),Z2083,Z2083⟩,⟨Z2850,Z7197,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1230 u84 84),(R Z5039 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2261,Z6182,Z2261,Z2261⟩,⟨(R u57 Z3022 57),(R Z7449 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4567,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5243 u22 22) u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2472,Z6698,Z2472,Z2472⟩,⟨Z3388,Z7629,Z3388,Z3388⟩⟩,⟨⟨Z758,(R (R (R Z4771 u22 22) u32 32) u76 76),Z758,Z758⟩,⟨(R u102 Z1905 102),(R (R Z5593 u32 32) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2647,Z7069,Z2647,Z2647⟩,⟨Z3670,(R Z7828 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u14 14) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1067 93),(R (R Z4936 u14 14) u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2151,Z5785,Z2151,Z2151⟩,⟨Z2874,(R Z7238 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z330 71),(R Z4232 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5056 u14 14),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2323,(R Z6342 u52 52),Z2323,Z2323⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7496,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4654,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R Z5273 u22 22),Z1712,Z1712⟩,⟨(R Z2501 u128 128),Z6898,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3470,Z7705,Z3470,Z3470⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4828 u32 32) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1966 102),(R Z5629 u32 32),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2697,Z7096,Z2697,Z2697⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4038 u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1129,(R (R Z4986 u14 14) u32 32),Z1129,Z1129⟩,⟨Z2188,Z5838,Z2188,Z2188⟩,⟨Z2917,Z7273,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R (R Z5117 u32 32) u84 84),Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6446,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7547,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4707,Z647,Z647⟩,⟨(R Z1762 u100 100),(R Z5300 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R Z7749 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),(R Z4863 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5651 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),(R Z7130 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R Z4899 u76 76),Z932,Z932⟩,⟨(R Z2053 u38 38),(R Z5694 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z2816 126),Z7163,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4107 u14 14),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1205 u22 22),(R Z5019 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u107 Z2239 107),Z6074,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z2956 121),Z7415,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4490 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R Z5212 u22 22),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2437,Z6630,Z2437,Z2437⟩,⟨Z3357,Z7607,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4747 u14 14) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1833 4),(R Z5452 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩,⟨Z3641,Z7808,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4920 u14 14) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5766,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2854,Z7207,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4174 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1234 u84 84),(R Z5044 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2269 107),Z6206,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z3045 121),Z7463,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R u1 Z1672 1),(R (R Z5248 u22 22) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),Z6885,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3422,(R (R Z7650 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4777 u22 22) u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1952 102),(R (R Z5597 u32 32) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2655,Z7075,Z2655,Z2655⟩,⟨Z3696,Z7847,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3998 u32 32) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z4958 u14 14),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z5817,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2878,Z7244,Z2878,Z2878⟩⟩,⟨⟨Z334,(R Z4246 u22 22),Z334,Z334⟩,⟨Z1369,(R (R Z5063 u22 22) u84 84),Z1369,Z1369⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3117,Z7515,Z3117,Z3117⟩⟩,⟨⟨(R u4 Z557 4),Z4670,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1727,(R Z5285 u22 22),Z1727,Z1727⟩,⟨(R Z2506 u128 128),Z6909,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3489,(R Z7710 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z4836 u32 32) u76 76),Z811,Z811⟩,⟨(R u102 Z1972 102),(R Z5634 u32 32),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7101,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4046 u76 76),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u7 Z1141 7),(R (R Z4990 u14 14) u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),Z5845,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z2926 u128 128),Z7278,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4432 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5124 u32 32) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7559 u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z683,Z4716,Z683,Z683⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5306 u22 22),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2560,(R Z6994 u28 28),Z2560,Z2560⟩,⟨Z3550,(R Z7753 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z879 26),(R Z4867 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2007 71),(R Z5668 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2758,(R Z7136 u28 28),Z2758,Z2758⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u3 3),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u102 Z2058 102),(R Z5698 u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2827,(R Z7168 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u102 Z292 102),(R Z4116 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1210,(R Z5031 u14 14),Z1210,Z1210⟩,⟨Z2253,Z6126,Z2253,Z2253⟩,⟨(R u121 Z2963 121),(R Z7421 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4498 u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5218 u22 22),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2441,(R Z6646 u52 52),Z2441,Z2441⟩,⟨Z3375,Z7611,Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1893 u38 38),Z5498,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2635 u52 52),Z7049,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R Z7813 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1049 u29 29),(R (R Z4927 u14 14) u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5771,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2860,(R Z7213 u52 52),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5048 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6230,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z3055 121),Z7468,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4627,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u65 Z1694 65),(R (R Z5254 u22 22) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6889,Z2484,Z2484⟩,⟨Z3428,(R Z7689 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z788,(R (R Z4781 u22 22) u76 76),Z788,Z788⟩,⟨(R u102 Z1956 102),(R Z5612 u32 32),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2660,(R Z7080 u52 52),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z4963 u14 14),Z1115,Z1115⟩,⟨Z2171,Z5822,Z2171,Z2171⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7252 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4252 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R (R Z5068 u22 22) u84 84),Z1375,Z1375⟩,⟨(R Z2344 u125 125),Z6398,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3204 126),(R Z7523 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4683,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1738 u38 38),(R Z5290 u22 22),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2518 57),Z6920,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z7716 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4842 u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1976 102),(R Z5640 u32 32),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2719,(R Z7105 u52 52),Z2719,Z2719⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4070 u14 14) u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z4996 u14 14) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2224 107),Z5850,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z2939 57),(R Z7290 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4447 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5136 u84 84) u100 100),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2404,(R Z6538 u28 28),Z2404,Z2404⟩,⟨Z3321,Z7583,Z3321,Z3321⟩⟩,⟨⟨Z693,Z4730,Z693,Z693⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5312 u22 22),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7011,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,(R Z7759 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4880 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5681 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2767 u125 125),Z7148,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z4911 u14 14) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z2071 102),(R Z5703 u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2836,Z7183,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4138 u32 32) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,(R Z5035 u14 14),Z1223,Z1223⟩,⟨Z2257,Z6150,Z2257,Z2257⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7442 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4508 u100 100),Z473,Z473⟩,⟨(R u95 Z1637 95),(R (R Z5237 u22 22) u32 32),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2454,(R Z6666 u52 52),Z2454,Z2454⟩,⟨Z3382,(R Z7616 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4761 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1899 102),(R (R Z5588 u32 32) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2643,Z7060,Z2643,Z2643⟩,⟨Z3661,Z7823,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3927 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R (R Z4932 u14 14) u22 22),Z1056,Z1056⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2865,Z7222,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),(R Z4215 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5052 u14 14),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6270,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7479,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4642,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1701 65),(R Z5269 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,Z6894,Z2491,Z2491⟩,⟨Z3445,(R Z7693 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z800,(R (R Z4801 u76 76) u100 100),Z800,Z800⟩,⟨(R u102 Z1961 102),(R Z5616 u32 32),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2664,Z7088,Z2664,Z2664⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4026 u76 76),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),(R (R Z4981 u14 14) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,Z5834,Z2183,Z2183⟩,⟨Z2910,Z7267,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z342 7),Z4347,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R Z5072 u22 22) u84 84),Z1381,Z1381⟩,⟨(R u126 Z2377 126),Z6418,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3211,(R (R Z7529 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z631 93),Z4699,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u102 Z1755 102),(R Z5295 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2541 121),Z6929,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7744 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4847 u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R Z5645 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7123,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4082 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5000 u14 14) u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u107 Z2230 107),Z5864,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z2946 57),Z7372,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4463 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5171 u84 84),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R Z2423 u43 43),(R Z6558 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4736 u14 14) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1819,(R Z5437 u32 32),Z1819,Z1819⟩,⟨Z2596,Z7018,Z2596,Z2596⟩,⟨Z3575,(R Z7765 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z915 u90 90),(R Z4884 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z5686 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2800 126),Z7152,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36215 ok36215)
