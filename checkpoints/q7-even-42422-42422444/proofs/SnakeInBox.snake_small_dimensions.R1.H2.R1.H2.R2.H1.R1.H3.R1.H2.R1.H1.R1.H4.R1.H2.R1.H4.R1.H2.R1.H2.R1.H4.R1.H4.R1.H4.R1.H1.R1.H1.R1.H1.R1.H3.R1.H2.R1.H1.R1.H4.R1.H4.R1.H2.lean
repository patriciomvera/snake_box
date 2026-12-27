import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s32066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136349911965816) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 117660629778472) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 828752501456273430) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 116561118134283) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 963886880033259604) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1103486373048336416) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 972878685722574886) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456905) (lf 125351439925259) (lf 11879456905) (lf 11879456905)) (node (lf 105015911211163) (lf 1117019163908309094) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556353738) (lf 1103512763743715396) (lf 122060556353738) (lf 122060556353738)) (lf 3162411)) (node (node (lf 88521223397525) (lf 126456723374182) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (lf 3457381))) (node (node (node (lf 1138823) (lf 123151745089543) (lf 1138823) (lf 1138823)) (node (lf 56628003282983) (lf 1035944469373550632) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972615) (lf 1103503963624030216) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713584) (lf 6125039693076896153626) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552868493) (lf 12886007934) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688745) (lf 125355869323364) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 1103500666968145956) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 131948912394251) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 116561118314580) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001951) (lf 5534689829625983565832) (lf 53332690001951) (lf 53332690001951)) (lf 3277119)) (node (node (lf 2214846487) (lf 116558702559316) (lf 2214846487) (lf 2214846487)) (node (lf 13356277897) (lf 1026937271729553492) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 828750301761896460) (lf 56631493189671) (lf 56631493189671)) (lf 3342703))) (node (node (node (lf 1409392645) (lf 12886310923) (lf 1409392645) (lf 1409392645)) (node (lf 1342097980609806346) (lf 125351439925288) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132506252353743) (lf 1103472078591655956) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 936849888300892192) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 116555346771975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 954875283671515212) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076770979996205891734) (lf 1103489672254357546) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301)) (node (node (lf 1237015) (lf 125354795368488) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1080989267780304996) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (lf 3260747)) (node (node (lf 12819095703) (lf 126454307045478) (lf 12819095703) (lf 12819095703)) (node (lf 12175202411205714526218) (lf 8855464093750886432854) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870067985174806694) (lf 8191075026037589147668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 117660227526742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 126456320852070) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1103486372377247766) (lf 1745107) (lf 1745107)) (node (lf 2007269) (lf 7674638258362913259556) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 1117010364661170262) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 1026938375267713110) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043093) (lf 134703329247300) (lf 136903762043093) (lf 136903762043093)) (lf 3195163)) (node (node (lf 5972860937) (lf 11544002686) (lf 5972860937) (lf 5972860937)) (node (lf 11953940561512599404548) (lf 9150539935839179931724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 828753600028393480) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359063)) (node (node (lf 8265006124671624773776) (lf 131952938975272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 1117015860944126048) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 1071957876316946452) (lf 16175177957) (lf 16175177957)) (lf 12483526791)))) (node (node (node (node (lf 155659) (lf 11543052299) (lf 155659) (lf 155659)) (node (lf 6778331173) (lf 12885770280) (lf 6778331173) (lf 6778331173)) (node (lf 6375989323) (lf 1103469878763061256) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 8191102048734865047574) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155211) (lf 123158187999243) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1117009267364134996) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 1103500666699710496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 8781650069469870669862) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027202705) (lf 1117018060974129252) (lf 14027202705) (lf 14027202705)) (node (lf 104466155389082) (lf 1117024661466447984) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843421) (lf 1103512763877933126) (lf 1843421) (lf 1843421)) (lf 3309867)) (node (node (lf 121506572230797) (lf 12886179966) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 195719848542276) (lf 6493920523659648335884) (lf 195719848542276) (lf 195719848542276)) (lf 3408231))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 116556688949288) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62127843434573) (lf 1103466580496564236) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 936849887898239002) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552966797) (lf 1035940071326973963) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369155862660497424) (lf 11543756906) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804250415303) (lf 1103478676869480486) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 8191291225207982391364) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 9060728938) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 1008923977160851542) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 6493920521460625080328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178821)) (node (node (lf 4228112411) (lf 1080981568782991446) (lf 4228112411) (lf 4228112411)) (node (lf 14564253833) (lf 1035944470984310868) (lf 14564253833) (lf 14564253833)) (node (lf 16040911075) (lf 7674737324360576057356) (lf 16040911075) (lf 16040911075)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 123156845821963) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 1080990361923141672) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353741) (lf 1103486372243030036) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 7969876233336327274528) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1117009265149542484) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 112162669150284) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 1103503965905731626) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 10671546515) (lf 136349911810088) (lf 10671546515) (lf 10671546515)) (node (lf 14161600707) (lf 1080990367291932774) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 6051252706886319079432) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 6509830161) (lf 136349911810154) (lf 6509830161) (lf 6509830161)) (node (lf 13758980291) (lf 8855473100950141190230) (lf 13758980291) (lf 13758980291)) (node (lf 1974503) (lf 7969732111551181389844) (lf 1974503) (lf 1974503)) (lf 3383707))) (node (node (node (lf 319495) (lf 125356808634379) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 12483657854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1103496267982045206) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 972878685588357156) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1026943867054456843) (lf 5435957261) (lf 5435957261)) (node (lf 12819161239) (lf 117660227453014) (lf 12819161239) (lf 12819161239)) (node (lf 15101272277) (lf 134704671424600) (lf 15101272277) (lf 15101272277)) (lf 3326235)) (node (node (lf 1270031589404983306) (lf 123157785837664) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840311491) (lf 9150548943038434689100) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 828759097586614280) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277151)) (node (node (lf 2617548835) (lf 112162668904488) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 8855473108646722584676) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 8191291198819703324692) (lf 15906676909) (lf 15906676909)) (lf 116558702633044)))) (node (node (node (node (lf 548883) (lf 12886007848) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1103478674856214536) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235950) (lf 936849887629803542) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 125357211607140) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1080981569856733270) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1103475378200330276) (lf 1761367) (lf 1761367)) (node (lf 16376496348) (lf 999903583229689918) (lf 16376496348) (lf 16376496348))) (node (node (lf 1812111379) (lf 125353654730852) (lf 1812111379) (lf 1812111379)) (node (lf 174826577051678) (lf 1035940077366984780) (lf 174826577051678) (lf 174826577051678)) (node (lf 15101305045) (lf 1103500669920936016) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 121506572181645) (lf 112160656048204) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848296484) (lf 7305577262904345001996) (lf 195719848296484) (lf 195719848296484)) (lf 3391851))) (node (node (node (lf 1597587) (lf 131948911853575) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1080981565829988392) (lf 15503581351) (lf 15503581351)) (node (lf 12396644407632502292496) (lf 134702523580428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177937) (lf 828752502127362080) (lf 16175177937) (lf 16175177937))) (node (node (lf 7527046286980976582794) (lf 963886877550231636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607919) (lf 117660630597718) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 1103490771497566246) (lf 122609976631447) (lf 122609976631447)) (lf 3383707)) (node (node (lf 117108525670547) (lf 136348502573176) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272032) (lf 1080981571198910550) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321431) (lf 8191020976244990836744) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 6375858207) (lf 123155772162144) (lf 6375858207) (lf 6375858207)) (node (lf 14564237449) (lf 9150666041026793046100) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 828744804740546580) (lf 16040911047) (lf 16040911047)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 11543592971) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 131949851967528) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206673) (lf 1103500665894404116) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 828753601907441700) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1008923973604081750) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1008922877246570580) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 1103489672657010736) (lf 6510288983) (lf 6510288983)) (lf 3293455)) (node (node (lf 2214780949) (lf 112161730035788) (lf 2214780949) (lf 2214780949)) (node (lf 8338874188302428700867) (lf 1117024661869101168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 7674566185375712411656) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244369)) (node (node (lf 123708011454623) (lf 12483657768) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921925) (lf 117656200757334) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040049) (lf 7969741118750436147220) (lf 2040049) (lf 2040049)) (lf 3506559))) (node (node (node (lf 1368199) (lf 131953878687856) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 123158188621920) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1103475377529241626) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 123152416636939) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 1080987068354396256) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117015867454570708) (lf 1103490773108179006) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309861)) (node (node (lf 10671595675) (lf 131953878859888) (lf 10671595675) (lf 10671595675)) (node (lf 13758931077) (lf 1026932872340865100) (lf 13758931077) (lf 13758931077)) (node (lf 6778806339) (lf 972878683709308936) (lf 6778806339) (lf 6778806339)) (lf 3408225)) (node (node (lf 11208532131) (lf 125356808634408) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 1080989263351119972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929895) (lf 6125039690877872898070) (lf 62129856929895) (lf 62129856929895)) (lf 125354795368455)))) (node (node (node (node (lf 1138821) (lf 112155286634507) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 112158642372648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 1103490769484300296) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 8191246163922941165590) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1207006482650996746) (lf 131954281341040) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16040452263) (lf 1117015864433901664) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 936857586492899398) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1117019160485757030) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405487) (lf 963886881375436884) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 1103512765085892696) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 1035944472997576788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909063) (lf 1008922873220038740) (lf 15503909063) (lf 15503909063)) (node (lf 130307497435301) (lf 8191020978444014092300) (lf 130307497435301) (lf 130307497435301)) (lf 3162479))) (node (node (node (lf 872488965) (lf 9060728872) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 123152416636968) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573325) (lf 1103496267310956556) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919390896) (lf 7969741125347505913888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385031) (lf 1008922871206674443) (lf 385031) (lf 385031)) (node (lf 132504104607889) (lf 12886425706) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804116066455) (lf 1103503965637296166) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 116558702747794) (lf 112160655638568) (lf 116558702747794) (lf 116558702747794)) (node (lf 4765294659) (lf 1117015865776078944) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 6124994647185017716744) (lf 123710025162911) (lf 123710025162911)) (lf 3342663)) (node (node (lf 14966595743) (lf 125354795417700) (lf 14966595743) (lf 14966595743)) (node (lf 1712265) (lf 8486511197877514797142) (lf 1712265) (lf 1712265)) (node (lf 15503777959) (lf 6493974571253223391252) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 11543756811) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 116560716202068) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 1103472078725873686) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 6494019616045590200356) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 117654858416139) (lf 1433759) (lf 1433759)) (node (lf 12819308723) (lf 1080980471284629588) (lf 12819308723) (lf 12819308723)) (node (lf 8120901717) (lf 1103500667773452336) (lf 8120901717) (lf 8120901717)) (lf 3277079)) (node (node (lf 5972959255) (lf 126455381196902) (lf 5972959255) (lf 5972959255)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 6493992579054663139336) (lf 123710025113761) (lf 123710025113761)) (lf 3391829)) (node (node (lf 123708011454609) (lf 117659287601192) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104460) (lf 9150612004428334268512) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545429098538) (lf 7969786154746709934100) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10469310471))) (node (node (node (lf 2751602697) (lf 12483280907) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 131954281644144) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 1103472079396962336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023655) (lf 882806693175001126) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 1117015862219309152) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 1080989267377651812) (lf 16711688377) (lf 16711688377)) (node (lf 14967005387) (lf 1103492972534120516) (lf 14967005387) (lf 14967005387)) (lf 3260711)) (node (node (lf 10671579283) (lf 116561118724180) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 1080976068272013388) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 8191327221019652587528) (lf 6913024035) (lf 6913024035)) (lf 3514795)) (node (node (lf 11476983971) (lf 136351925076008) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 1117024657037197418) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 7969714098252183502870) (lf 69826572574823) (lf 69826572574823)) (lf 10470088810))))) (node (node (node (node (node (lf 155653) (lf 10470088830) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 123158187999272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 1103463281693196296) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 7969732112650693017622) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 117660630179926) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1008922876307046484) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 1103489671583268896) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 999900283486847014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940553) (lf 1080989262411497479) (lf 14026940553) (lf 14026940553)) (node (lf 102816351084699) (lf 126456320475238) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060556353690) (lf 1103496271203270726) (lf 122060556353690) (lf 122060556353690)) (lf 3195179)) (node (node (lf 88521223397517) (lf 12886179946) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 8412679184486756958292) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3506533))) (node (node (node (lf 1204359) (lf 123154362794024) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 116555346772008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 202317723467824) (lf 828753601236353050) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 95118293049477) (lf 12885934091) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695639569) (lf 126455380787302) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748119) (lf 1103503965503078436) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 999917876880851032) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 136348502524010) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 1080980471687282772) (lf 12819325087) (lf 12819325087)) (node (lf 69825498701903) (lf 5903624711100845686792) (lf 69825498701903) (lf 69825498701903)) (lf 3309887)) (node (node (lf 4228128799) (lf 1026938373254447190) (lf 4228128799) (lf 4228128799)) (node (lf 14564335815) (lf 1035944469642133588) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (lf 3375473))) (node (node (node (lf 2483134469) (lf 112161729380363) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 1117018059967332392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206733) (lf 1103473178103300116) (lf 15101206733) (lf 15101206733)) (node (lf 811059) (lf 972878685319921696) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 116555346771979) (lf 1187979) (lf 1187979)) (node (lf 1080969475564863632) (lf 963882482926272588) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 1103490771766001706) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260685)) (node (node (lf 5838659603) (lf 126454307012648) (lf 5838659603) (lf 5838659603)) (node (lf 14161584323) (lf 1117018064799334500) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 7969669054559328321544) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 14966579351) (lf 1117019161895043174) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175128805) (lf 6125057704176870785044) (lf 16175128805) (lf 16175128805)) (lf 3219847))) (node (node (node (lf 1105927) (lf 123157785665632) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 12483657834) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 7969786163542802956324) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 117656804900950) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 1035945574522470486) (lf 12416508055) (lf 12416508055)) (node (lf 15101272279) (lf 134703463465030) (lf 15101272279) (lf 15101272279)) (lf 3244315)) (node (node (lf 5972959241) (lf 12886425756) (lf 5972959241) (lf 5972959241)) (node (lf 13758931139) (lf 954875279644983372) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764448) (lf 7969741112153366380552) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490135)) (node (node (lf 1008911880453079184) (lf 136350985551912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713566560397) (lf 123153758896224) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 8781505944386189901844) (lf 16175177933) (lf 16175177933)) (lf 12483526667)))) (node (node (node (node (lf 286731) (lf 12482576391) (lf 286731) (lf 286731)) (node (lf 10773348921001831055364) (lf 131954281152552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449731147) (lf 1103472077786349576) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 7969786155846221561878) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269899) (lf 125357211287559) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 116559776301140) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 1103503965234642976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 936849889374634032) (lf 2007277) (lf 2007277))) (node (node (lf 7674638256168252833928) (lf 125352782102535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816283967642) (lf 131953878614128) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810645) (lf 1103496271471706186) (lf 1810645) (lf 1810645)) (lf 3326251)) (node (node (lf 88521223348365) (lf 1026932875696308300) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 9150548947436481200212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 195719848542244) (lf 828743704692031500) (lf 195719848542244) (lf 195719848542244)) (lf 3424615))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1008923970718318632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192783) (lf 1103472078054785036) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 8191210137324945391642) (lf 16175194321) (lf 16175194321))) (node (node (lf 6346382602072256233604) (lf 112157300195335) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795094032) (lf 136350985601144) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 134702523793446) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 8191327254005001420868) (lf 3350935) (lf 3350935))) (node (node (lf 172051) (lf 8456585227) (lf 172051) (lf 172051)) (node (lf 106115691323553) (lf 1026938375670366294) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357932668928030) (lf 828743704423596040) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195205)) (node (node (lf 6375596059) (lf 1117010365802020950) (lf 6375596059) (lf 6375596059)) (node (lf 1630345) (lf 1080980466318524500) (lf 1630345) (lf 1630345)) (node (lf 15504007367) (lf 5903633724897170210836) (lf 15504007367) (lf 15504007367)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 125355869397092) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 131948912394280) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085556881) (lf 1103489670777962516) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 8191237162221244547104) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 116557293273172) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1117004870257147980) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1103512761998884906) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 14429642899) (lf 10470015016) (lf 14429642899) (lf 14429642899)) (node (lf 15235342531) (lf 1117019164310962278) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 6125039683181291503624) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125)) (node (node (lf 1297089471455674384) (lf 10470015082) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13893198019) (lf 9150621006130030886998) (lf 13893198019) (lf 13893198019)) (node (lf 2040039) (lf 8781388850795878055956) (lf 2040039) (lf 2040039)) (lf 3408255))) (node (node (node (lf 581639) (lf 126456320548966) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 112163072344140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1103500666028621846) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 999900283352629284) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 1035951068658057312) (lf 2214731785) (lf 2214731785)) (node (lf 16577454231) (lf 1026943872825852000) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930389) (lf 134705074077790) (lf 136904298930389) (lf 136904298930389)) (lf 3178785)) (node (node (lf 155033153003530) (lf 125356809093220) (lf 155033153003530) (lf 155033153003530)) (node (lf 125908377182403) (lf 963882478899740748) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 7969786148149640167432) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 2885984291) (lf 116560715481128) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323533) (lf 1080989262411546724) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 8191327227616722354196) (lf 15906480301) (lf 15906480301)) (lf 116558702665812)))) (node (node (node (node (lf 548899) (lf 12885229579) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 112157300195368) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 134702523547656) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 972878684648833046) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1206973497100812292) (lf 126456723202150) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226795) (lf 1117010366875762774) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1103478676735262756) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 936856486981271620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 126452897759334) (lf 1812127763) (lf 1812127763)) (node (lf 1432213954964602910) (lf 112163071803468) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101305037) (lf 1103503968455868496) (lf 15101305037) (lf 15101305037)) (lf 3260721)) (node (node (lf 720662262378037388) (lf 963886878959517780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893165251) (lf 1008922871877861460) (lf 13893165251) (lf 13893165251)) (node (lf 15369789605) (lf 7453151215494289850380) (lf 15369789605) (lf 15369789605)) (lf 3441003))) (node (node (node (lf 1597603) (lf 131950455947304) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1117010363385823272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226540220432) (lf 1103486371706159116) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177905) (lf 7969732118148251156512) (lf 16175177905) (lf 16175177905))) (node (node (lf 253969) (lf 963886877818667092) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 123158188736608) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 1103492970520854566) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 117108525670533) (lf 11544002600) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624206496) (lf 1117010368217940054) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321423) (lf 5682272789415183171592) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 10805829787) (lf 1117015863360159840) (lf 10805829787) (lf 10805829787)) (node (lf 1613961) (lf 1080980467258097748) (lf 1613961) (lf 1613961)) (node (lf 16040911015) (lf 7674521155976508391444) (lf 16040911015) (lf 16040911015)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 131952938975243) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 136347898544168) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174948497) (lf 1103503964429336596) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 7305658340891777351716) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 417829) (lf 1026937275756085332) (lf 417829) (lf 417829)) (node (lf 8120901719) (lf 1103490772168654896) (lf 8120901719) (lf 8120901719)) (lf 3326223)) (node (node (lf 1543675913) (lf 116559776546900) (lf 1543675913) (lf 1543675913)) (node (lf 1613893) (lf 131954281267312) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 7969714090555602108424) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293521)) (node (node (lf 106113677893777) (lf 12886310952) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921869) (lf 9150666042126304673878) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549855972) (lf 8191102047635353419796) (lf 136355549855972) (lf 136355549855972)) (lf 9060024331))) (node (node (node (lf 1630343) (lf 136351925198968) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 125357211877476) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 134702523695130) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 828759099599880230) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 1080987064931844192) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675349635222) (lf 1117015865373425760) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14967087307) (lf 1103496270666399806) (lf 14967087307) (lf 14967087307)) (lf 3162407)) (node (node (lf 102814874558611) (lf 136351925371000) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369674949) (lf 8855464088253328293964) (lf 15369674949) (lf 15369674949)) (node (lf 6778806307) (lf 999900281473581064) (lf 6778806307) (lf 6778806307)) (lf 3440993)) (node (node (lf 11476967587) (lf 126456320278568) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 1117019159479009382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 6493974572352735019030) (lf 69826572574827) (lf 69826572574827)) (lf 125354795655268)))) (node (node (node (node (lf 1204357) (lf 116553870016519) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 963886874261880872) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 8191327228716233981974) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743109) (lf 131954281152523) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 123156846067808) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 1103490771363348516) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884026638398) (lf 999907981276201030) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 1117019159478976523) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 1008922877649223764) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 990879889489035404) (lf 116558702395476) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 1026937270387376212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 8781316788803793485836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244399))) (node (node (node (lf 1409359877) (lf 8456044555) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1080987063388209192) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595533) (lf 1103512759985618956) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 828759099197227040) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1008922874092453972) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 131954281758832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 1103512761730449446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 116558232961156) (lf 116558702215208) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 123158188245088) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 6493929528659879837704) (lf 14967038159) (lf 14967038159)) (lf 3162443)) (node (node (lf 10671579287) (lf 1080989265364385892) (lf 10671579287) (lf 10671579287)) (node (lf 1777801) (lf 9150593984532266614870) (lf 1777801) (lf 1777801)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 12886425611) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 117660227829846) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1103473178237517846) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010528450110397169700) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 1080981565829988363) (lf 1695903) (lf 1695903)) (node (lf 12416606375) (lf 1117009268303659092) (lf 12416606375) (lf 12416606375)) (node (lf 8120967257) (lf 1103503966308384816) (lf 8120967257) (lf 8120967257)) (lf 3326231)) (node (node (lf 5972877321) (lf 11544002666) (lf 5972877321) (lf 5972877321)) (node (lf 55530505150469) (lf 8412670172889455689804) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709890961569) (lf 828752500516749320) (lf 123709890961569) (lf 123709890961569)) (lf 3424597)) (node (node (lf 864779649745649808) (lf 123156845821992) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1495237412451287052) (lf 1026943868799320160) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545428901930) (lf 936849887495585812) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 10470088744))) (node (node (node (lf 9740061023700435124228) (lf 112163071557643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 136352328155256) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1103473178908606496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023639) (lf 891813892429758502) (lf 2023639) (lf 2023639))) (node (node (lf 11879456909) (lf 123154363039840) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 1117018064396681316) (lf 16644571321) (lf 16644571321)) (node (lf 14967005339) (lf 1103496271069052996) (lf 14967005339) (lf 14967005339)) (lf 3309863)) (node (node (lf 12550660251) (lf 117660630351958) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 112158642618444) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 8781650052977196253192) (lf 15504023779) (lf 15504023779)) (lf 3375461)) (node (node (lf 12013854883) (lf 12483280936) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898083468) (lf 131949851967594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856897071) (lf 8191075027137100775446) (lf 62129856897071) (lf 62129856897071)) (lf 10469851147))))) (node (node (node (node (node (lf 286725) (lf 10470014987) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 125357211287592) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1103464381204840456) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 828753600967917590) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 117660629778443) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1026937274816561236) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1103490771094913056) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924184) (lf 1071957877524906022) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879587985) (lf 1080989263955099748) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454634) (lf 136351925076074) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060556288154) (lf 1103500669249847366) (lf 122060556288154) (lf 122060556288154)) (lf 3244331)) (node (node (lf 121506840682651) (lf 131954281513072) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687883331) (lf 8486466160781729382484) (lf 56630687883331) (lf 56630687883331)) (node (lf 1035953273856082082) (lf 6124985642184786214924) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539301))) (node (node (node (lf 1335431) (lf 123151745089547) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1080980466318344232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 16175194349) (lf 7453250302382673575962) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093893) (lf 1026932874287022156) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842846736) (lf 126455380951142) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881991) (lf 1103512761596231716) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 1071978769453793374) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 136347495776267) (lf 14161240211) (lf 14161240211)) (node (lf 864796144299262110) (lf 1117009268706312276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701855) (lf 6051198663690790535176) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 6375612447) (lf 1035945572509204566) (lf 6375612447) (lf 6375612447)) (node (lf 1712327) (lf 8855473099850629562452) (lf 1712327) (lf 1712327)) (node (lf 13208400242012121219142) (lf 7674638245168773726220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 116559775957003) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 125352782102568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948557) (lf 1103478675661520916) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 1071957877122252832) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 1080980466318344203) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1026932877709574220) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1103492970789290026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453)) (node (node (lf 5838725143) (lf 10469851176) (lf 5838725143) (lf 5838725143)) (node (lf 15235326147) (lf 125357211500644) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 8191029983444245594120) (lf 53332690018337) (lf 53332690018337)) (lf 3375437)) (node (node (lf 14966841503) (lf 126454307209318) (lf 14966841503) (lf 14966841503)) (node (lf 12175328513094792527882) (lf 1026938371241181270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892581) (lf 6493992585651732906004) (lf 1892581) (lf 1892581)) (lf 3416479))) (node (node (node (lf 73735) (lf 123157785698400) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 131953878990960) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 891813892295540772) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 1026943867054456839) (lf 2214731789) (lf 2214731789)) (node (lf 16577405095) (lf 1080981570796257366) (lf 16577405095) (lf 16577405095)) (node (lf 136904298930391) (lf 134703731900490) (lf 136904298930391) (lf 136904298930391)) (lf 3277083)) (node (node (lf 1261056276323008520) (lf 112162669559884) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14295802051) (lf 8265105227498765598796) (lf 14295802051) (lf 14295802051)) (node (lf 1013431976714698912) (lf 8191102041038283653128) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162463)) (node (node (lf 1008911880453062800) (lf 11543756840) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849485) (lf 9150666047623862812768) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901)) (lf 12886179975)))) (node (node (node (node (lf 548875) (lf 12483354664) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 12885934120) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 8191147084731138834454) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1400971) (lf 125357211574372) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1026938374328189014) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 1103512761327796256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 999900284157935664) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 125353386295396) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 136351925125240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 1103500669518282826) (lf 1810637) (lf 1810637)) (lf 3178801)) (node (node (lf 121506840682645) (lf 112160655884364) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 963886876946251860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383))) (node (node (node (lf 1597579) (lf 9060565032) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 1026938369496236072) (lf 11745419427) (lf 11745419427)) (node (lf 62128917192781) (lf 1103473177566429196) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 6125057710773940551712) (lf 16175194289) (lf 16175194289))) (node (node (lf 7526974222789667537028) (lf 112157300195339) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 112163072458828) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 1103486373450989606) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 8781623065464292442182) (lf 3482023) (lf 3482023))) (node (node (lf 172037) (lf 1117024658043895920) (lf 172037) (lf 172037)) (node (lf 106115288670369) (lf 1035945574925123670) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 7674512142180183867400) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227973)) (node (node (lf 4228112407) (lf 117658214187094) (lf 4228112407) (lf 4228112407)) (node (lf 1712325) (lf 1117009263874359380) (lf 1712325) (lf 1712325)) (node (lf 15504007335) (lf 6124994653782087483412) (lf 15504007335) (lf 15504007335)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 125355869110283) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649251) (lf 136347495776296) (lf 102816082649251) (lf 102816082649251)) (node (lf 132505178579089) (lf 1103490770289606676) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 7969885240535582031904) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 116556688949259) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 112162669314124) (lf 1466515) (lf 1466515)) (node (lf 5973401685) (lf 134702523875376) (lf 5973401685) (lf 5973401685)) (lf 3244303)) (node (node (lf 14429708439) (lf 12483657884) (lf 14429708439) (lf 14429708439)) (node (lf 14161633475) (lf 131954281152618) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 6493974564656153624584) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178833)) (node (node (lf 106113677910173) (lf 1117024659453182064) (lf 106113677910173) (lf 106113677910173)) (node (lf 927853687049044106) (lf 1035945570495938646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974501) (lf 6494001592850987663380) (lf 1974501) (lf 1974501)) (lf 3441023))) (node (node (node (lf 1122439) (lf 126456320278539) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 116561118855252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1103503964563554326) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1071957877390688292) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1035951066443415563) (lf 3288473609) (lf 3288473609)) (node (lf 855785096216887446) (lf 1035951072080609376) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885013) (lf 134706147819630) (lf 16711885013) (lf 16711885013)) (lf 3277089)) (node (node (lf 1270031589404983306) (lf 126456320720998) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295867589) (lf 9150593979034708475980) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 2886000675) (lf 117660227125288) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 125352782151780) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 8781623037976501747732) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 117658214260822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634503) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1080976068271767592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 1103486371437723656) (lf 14027448519) (lf 14027448519)) (node (lf 131957436039342) (lf 999900282413105174) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9887797105876965343236) (lf 126456722931723) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 1026943871886327904) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 134702523777060) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 999906881764573252) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 126450951569419) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964602910) (lf 1080976073640771660) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101304989) (lf 1103512764549021776) (lf 15101304989) (lf 15101304989)) (lf 3309873)) (node (node (lf 990879889489084564) (lf 1008922875233304660) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503777987) (lf 8855446078252865290324) (lf 15503777987) (lf 15503777987)) (node (lf 15906676901) (lf 7674512144379207122956) (lf 15906676901) (lf 15906676901)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 136348502523944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 117656200593448) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078771728) (lf 1103489670241091596) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057660081) (lf 6494001599448057430048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647185) (lf 1008922871206674439) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 125357211992164) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1103496269055787046) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 85771907383428) (lf 12483526696) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115221553312) (lf 117660630106198) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321375) (lf 5903633718300100444168) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 10805829783) (lf 123155772325984) (lf 10805829783) (lf 10805829783)) (node (lf 1777873) (lf 1117009264277127252) (lf 1777873) (lf 1777873)) (node (lf 16577781959) (lf 7969669061156398088212) (lf 16577781959) (lf 16577781959)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 136350985551883) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 12886425772) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 1103512760522489876) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 7969741127546529169444) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 1035945568885194763) (lf 1433735) (lf 1433735)) (node (lf 303125) (lf 1035944475010842708) (lf 303125) (lf 303125)) (node (lf 66526963769429) (lf 1103492971191943216) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 5972877333) (lf 123156846313568) (lf 5972877333) (lf 5972877333)) (node (lf 55530505150531) (lf 136352327778424) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212065) (lf 8191075019440519381000) (lf 123710025212065) (lf 123710025212065)) (lf 3342673)) (node (node (lf 123705863938193) (lf 112161729380392) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 1026943867457142880) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 8781397857995132813332) (lf 61030076604459) (lf 61030076604459)) (lf 126452897726475))) (node (node (node (lf 1122313) (lf 136351925075979) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 126456723505254) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1103486372645683226) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 7969786164642314584102) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287171734) (lf 123157785591904) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14967087259) (lf 1103500668712976446) (lf 14967087259) (lf 14967087259)) (lf 3211559)) (node (node (lf 10537361555) (lf 12483526782) (lf 10537361555) (lf 10537361555)) (node (lf 14295801989) (lf 1026932873683042380) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 1071957875511640072) (lf 7181492323) (lf 7181492323)) (lf 3473761)) (node (node (lf 12013838499) (lf 12483117096) (lf 12013838499) (lf 12013838499)) (node (lf 8707800064226900869260) (lf 9150666050922397696102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929871) (lf 828750302432985110) (lf 62129856929871) (lf 62129856929871)) (lf 125354795368459)))) (node (node (node (node (lf 1335429) (lf 116557292929064) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1008922871206674472) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 1103496267042521096) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 8781623039076013375510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 136352327852152) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 1080989266438127716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1103492970386636836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 999910180299456586) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 126452293746699) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 1026937276158738516) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 828739306377019400) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 1302559) (lf 1080980469271363668) (lf 1302559) (lf 1302559)) (node (lf 14564253893) (lf 8855464092651374805076) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 828744804203675660) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 12483657867) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508168) (lf 1117015860944044072) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15101206735) (lf 1103464382010146836) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 882806692772347936) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1026937272333533268) (lf 647199) (lf 647199)) (node (lf 1080969475564880044) (lf 136352328269944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8191327264458147414166) (lf 1103478677137915946) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178765)) (node (node (lf 954848892909928580) (lf 117658213859368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 1035953271506518116) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 828744803935240200) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 12819095707) (lf 1117018062383415396) (lf 12819095707) (lf 12819095707)) (node (lf 972891882010476680) (lf 8486529212276024311894) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726941383) (lf 7674566191972782178324) (lf 135805726941383) (lf 135805726941383)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 112162669420620) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 123157785968736) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 1103478675795738646) (lf 5839151123) (lf 5839151123)) (node (lf 1108019663920054450) (lf 828759099465662500) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695919) (lf 1117010364392734806) (lf 1695919) (lf 1695919)) (node (lf 12416606359) (lf 116560715825236) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509781) (lf 1103512762401538096) (lf 123709622509781) (lf 123709622509781)) (lf 3490073)) (node (node (lf 2214764553) (lf 131952939335792) (lf 2214764553) (lf 2214764553)) (node (lf 55531042021381) (lf 954875278302806092) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890896033) (lf 7969732104954111623176) (lf 123709890896033) (lf 123709890896033)) (lf 3473749)) (node (node (lf 1008894837821505680) (lf 125355869110312) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920055308) (lf 1035951068054077536) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630361895557480490) (lf 972878684514615316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11544002695))) (node (node (node (lf 79174032212100) (lf 116561118134279) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 12886311038) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1103478676466827296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 123153758814219) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276715) (lf 125356808847460) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 1103500669115629636) (lf 14966939803) (lf 14966939803)) (lf 3326247)) (node (node (lf 12550627475) (lf 123158188490848) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 9150666036628746534988) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635)) (lf 3391845)) (node (node (lf 15235080355) (lf 112163071557672) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 136347898544234) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799)) (lf 136349911933048))))) (node (node (node (node (node (lf 548869) (lf 11543830568) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 126456722931752) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302214727) (lf 1103466580228128776) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 7969741119849947774998) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 614411) (lf 123158188318816) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 116559776137300) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 1103496268653133856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 8191246172719034187814) (lf 16711884985) (lf 16711884985))) (node (node (lf 14027071633) (lf 1080989262411497483) (lf 14027071633) (lf 14027071633)) (node (lf 104466155454618) (lf 12483281002) (lf 104466155454618) (lf 104466155454618)) (node (lf 120960373571738) (lf 1103503967784779846) (lf 120960373571738) (lf 120960373571738)) (lf 3260715)) (node (node (lf 86322065875085) (lf 136352328024184) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 963886875604074580) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (lf 3359079))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1117009263874179112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 1103464381473275916) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 7674611231267590848538) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795094032) (lf 131952938975338) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 1103475378334548006) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 7969930296323065118788) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 8456585223) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 116561118478420) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364418639) (lf 6124985639985762959368) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 2080595991) (lf 117658214023254) (lf 2080595991) (lf 2080595991)) (node (lf 1777863) (lf 9150621005030519259220) (lf 1777863) (lf 1777863)) (node (lf 13208400242012121219110) (lf 936849886958714892) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441009))) (node (node (node (lf 2483200005) (lf 117659287601163) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664867) (lf 126450951569448) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027432081) (lf 134702523645972) (lf 14027432081) (lf 14027432081)) (node (lf 1666396739890462770) (lf 7674728328156437577760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 417811) (lf 1035940076964331596) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 1103500667370799146) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 131951865233448) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 126456722964582) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 5903651732698609958920) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 1318945) (lf 131951865233514) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 1035945569153761366) (lf 13893214411) (lf 13893214411)) (node (lf 16712081639) (lf 7305649324896429572116) (lf 16712081639) (lf 16712081639)) (lf 3359103))) (node (node (node (lf 188423) (lf 125356808634375) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 136351925502072) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 1103492969447112726) (lf 1761491) (lf 1761491)) (node (lf 8523817079) (lf 936849888569327652) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 1117010367815286870) (lf 12819259543) (lf 12819259543)) (node (lf 16711885015) (lf 134704134553680) (lf 16711885015) (lf 16711885015)) (lf 3293467)) (node (node (lf 1269787) (lf 116560716070996) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 8486466156383682871372) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976446263456) (lf 8781397851398063046664) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244383)) (node (node (lf 1335331) (lf 12886425640) (lf 1335331) (lf 1335331)) (node (lf 130305886871693) (lf 1117015861346893920) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941)) (lf 12886179851)))) (node (node (node (node (lf 286739) (lf 12885229575) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 963882476215304232) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1103475376321282056) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235982) (lf 882806692101259286) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1663115) (lf 125357211287563) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1035945573582946390) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 1103473179177041956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 936853188446388286) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 125352782102539) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 963882483328925772) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 1103512764146368586) (lf 1810589) (lf 1810589)) (lf 3211569)) (node (node (lf 121506840682637) (lf 1117004868243882060) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511622) (lf 8412724220483030745172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603336999258325028) (lf 7231790286609372577804) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359083))) (node (node (node (lf 1335443) (lf 9329000488) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1035945568885194792) (lf 15503515811) (lf 15503515811)) (node (lf 62127843418129) (lf 1103478675124649996) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 6493992592248802672672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046280383705464964) (lf 112159515197516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 116561118969940) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 1103489671985922086) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 8781650087062056714310) (lf 3514795) (lf 3514795))) (node (node (lf 696341) (lf 1117024657037197323) (lf 696341) (lf 696341)) (node (lf 106115624272048) (lf 117660629942358) (lf 106115624272048) (lf 106115624272048)) (node (lf 12913288357382309134366) (lf 7969660047360073564168) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3162439)) (node (node (lf 6375596055) (lf 1026943870812586080) (lf 6375596055) (lf 6375596055)) (node (lf 1777861) (lf 116556689129556) (lf 1777861) (lf 1777861)) (node (lf 16577847527) (lf 6493929535256949604372) (lf 16577847527) (lf 16577847527)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 126455380754443) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 8456585256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079633) (lf 1103496267847827476) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 8191327234213792120864) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 963886880972783700) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1103486374122078256) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 963857191810515078) (lf 12886311068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235375299) (lf 136352327729258) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 828750301493461000) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211601)) (node (node (lf 123705863954589) (lf 136349911859320) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 1117010363385987158) (lf 1679437) (lf 1679437)) (node (lf 2040037) (lf 828753600833699860) (lf 2040037) (lf 2040037)) (lf 3473791))) (node (node (node (lf 1237127) (lf 12483117067) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 117660630483030) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 1103512760656707606) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 8191246171619522560036) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 123154362876000) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287270054) (lf 123157785428064) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711950553) (lf 1103489673596534846) (lf 16711950553) (lf 16711950553)) (lf 3326241)) (node (node (lf 102815008792731) (lf 12483526762) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369609413) (lf 1008918475173527628) (lf 15369609413) (lf 15369609413)) (node (lf 7181475939) (lf 936849886690279432) (lf 7181475939) (lf 7181475939)) (lf 3375457)) (node (node (lf 3422904355) (lf 123157785346088) (lf 3422904355) (lf 3422904355)) (node (lf 130305886822541) (lf 9150666049822886068324) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6125012669280108625942) (lf 1957999) (lf 1957999)) (lf 123155772399712)))) (node (node (node (node (lf 1106053) (lf 112159246352424) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 1117004865827602472) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 1071957876451164182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9887797105876965343236) (lf 12885770251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 123156845903968) (lf 12819226791) (lf 12819226791)) (node (lf 65426915254343) (lf 1103486373316771876) (lf 65426915254343) (lf 65426915254343)) (node (lf 1720444884563640382) (lf 1071964475802632260) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1080990361923141643) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 112163071967308) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1103503968992739416) (lf 14832804045) (lf 14832804045)) (lf 3326257)) (node (node (lf 990879889489084556) (lf 1026937273742819412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101703) (lf 9150593983432754987092) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 7969660049559096819724) (lf 15369543845) (lf 15369543845)) (lf 3506539))) (node (node (node (lf 1089541) (lf 8456044551) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1026943867054456872) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 1103490769752735756) (lf 14027448525) (lf 14027448525)) (node (lf 16174948529) (lf 828753601639006240) (lf 16174948529) (lf 16174948529))) (node (node (lf 385035) (lf 1008922873824018516) (lf 385035) (lf 385035)) (node (lf 132503030833297) (lf 126456723619942) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 1103500667102363686) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 12886179880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 1026943873228505184) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 6051207670890045292552) (lf 123710025162959) (lf 123710025162959)) (lf 3293511)) (node (node (lf 12819112095) (lf 1035953269090599012) (lf 12819112095) (lf 12819112095)) (node (lf 14564335753) (lf 8412724221582542372950) (lf 14564335753) (lf 14564335753)) (node (lf 16577781927) (lf 8191029990041315360788) (lf 16577781927) (lf 16577781927)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 136350985707640) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 112162669690956) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906966672) (lf 1103469879702585366) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 8191102056431446442020) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 117656804737110) (lf 1695879) (lf 1695879)) (node (lf 169328146415636) (lf 116560715661396) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510288981) (lf 1103496269726875696) (lf 6510288981) (lf 6510288981)) (lf 3227927)) (node (node (lf 2214780937) (lf 125355869569124) (lf 2214780937) (lf 2214780937)) (node (lf 55531042021443) (lf 7896161338824648720460) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 6125057697579801018376) (lf 123710025179297) (lf 123710025179297)) (lf 3375445)) (node (node (lf 123708011454621) (lf 116559775957032) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 828759098391920660) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523915))) (node (node (node (lf 2751537157) (lf 12483354750) (lf 2751537157) (lf 2751537157)) (node (lf 3288719399) (lf 12886311018) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1103492969715548186) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 855785095410728998) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 9731940489) (lf 9731940489)) (node (lf 1107989973884518550) (lf 125356808683620) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832722075) (lf 1103490773510832196) (lf 14832722075) (lf 14832722075)) (lf 3227943)) (node (node (lf 12550643867) (lf 112163072213068) (lf 12550643867) (lf 12550643867)) (node (lf 15369543813) (lf 1035940072937799756) (lf 15369543813) (lf 15369543813)) (node (lf 6913024067) (lf 8191246156226359771144) (lf 6913024067) (lf 6913024067)) (lf 3490145)) (node (node (lf 15235063971) (lf 131953878499368) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132620) (lf 1117019159881777254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929839) (lf 7674566193072293806102) (lf 62129856929839) (lf 62129856929839)) (lf 126454307012619)))) (node (node (node (node (lf 1597573) (lf 117656804573224) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 1026937269984591912) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 1103500665089097736) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713616) (lf 8781650060673777647638) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 112710479126669) (lf 136352327729163) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 1117018063457157220) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1103496268921569316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 131950455947370) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 1035944475413495892) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701911) (lf 7674476113383164837896) (lf 69825498701911) (lf 69825498701911)) (lf 3211583)) (node (node (lf 2214846491) (lf 1117009266290393172) (lf 2214846491) (lf 2214846491)) (node (lf 1630405) (lf 9150611997831264501844) (lf 1630405) (lf 1630405)) (node (lf 61029808365639) (lf 7453178237092054122508) (lf 61029808365639) (lf 61029808365639)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 12886310919) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123153758814248) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 1103469879568367636) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 891813892027105312) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 1035944469373550603) (lf 647215) (lf 647215)) (node (lf 1080961229026328720) (lf 12886425726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 134702523826218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 116558702747780) (lf 123155772080168) (lf 116558702747780) (lf 116558702747780)) (node (lf 13356277955) (lf 125357211336804) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 7305586267904576503816) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244363)) (node (node (lf 14966579355) (lf 125354795581540) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1026938369899003990) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 116560715898964) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 125356809224292) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 134702523662358) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 7010555471708161441828) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 1117010363385823243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308711) (lf 1008923976758198358) (lf 12819308711) (lf 12819308711)) (node (lf 14564384981) (lf 134702926594110) (lf 14564384981) (lf 14564384981)) (lf 3162395)) (node (node (lf 5972959253) (lf 136350985846904) (lf 5972959253) (lf 5972959253)) (node (lf 11953868503918561476612) (lf 8855392030659290234956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709622460577) (lf 8191093033839028895752) (lf 123709622460577) (lf 123709622460577)) (lf 3490133)) (node (node (lf 1008911880453079196) (lf 11543593000) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912724082885) (lf 1080987063388291168) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164155175485482) (lf 999900282278887444) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 11544002571))) (node (node (node (lf 1138699) (lf 116561118552148) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 112161729790028) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 134702523744288) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 936849888703545382) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715081) (lf 1035953265466703883) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276699) (lf 126456320311398) (lf 105015911276699) (lf 105015911276699)) (node (lf 14161633435) (lf 1103503967650562116) (lf 14161633435) (lf 14161633435)) (lf 3457321)) (node (node (lf 6862900449933387776138) (lf 125357211746404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182341) (lf 1117004866230616140) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603)) (lf 3424613)) (node (node (lf 12013887651) (lf 116561118134312) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1117024657439916144) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 6493992586751244533782) (lf 69826572574767) (lf 69826572574767)) (lf 136349911810059))))))
set_option maxRecDepth 524288 in
private def p32066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc32340158d520052351c6a300291a8635080148d3b1a7400a4f3580d23cd2790c6731e413bde0468ef6849f02341274ee380b63b8a057c089015d0f3604783cc846701c41194253811a094a128c08d04a112263318488815b022405640ab811202aa058c0890161053e037814e8b3719842cd448f8cc6123a245c6630915121e3318486891b198c24646898cbe1a220bfc08b02fd3fc62f386909e7b09e407882a48e1f01340378f3c8e071c3c3814fef8bd60fc21cdc07307353fb6241813e9fd714fc7f4c4670a0d1c8e3b587228e871c943a14fe78d7a1b7e3e086de9fcb08247604fe383e20a647e2c0711f893f860da80de9fbf07c410b4fdd873213027c8c4231f213f6e14a86188d9f10842e040c18d9e03027ecc04d00da3cf27ebc0511da53f5627185689fa701447724fd18212105406f4fcf82123f3620b80de80fb0404012801d00f93f2e22785689f930ee42b44f2b80de053c00d8f2a9f0b0a3c7c24fc78c3a10ca7e2c5b304653f0e39786b28d4f019404386a71f4d3b7e0328ede8d97030439e86ca9f830cf47cf4f499e92030279ac27d1e693efe0848fba9f7b1cc439ec7c30e793eee046828901bd1b2603280c10d921f04359807b000a3e627dcc2b701bd3ede08281dc9f6b03ec7d84a499492292c3008a509f672b245668601158d3ec6038828b01bd3e4614c8f909f5f186c21a4fad8352020c0898f509f57111c06f4fa981960b0204bc039012d3b7e11c82ab1dbe3cd27d3c3ff00ca0cf41c54fa580ca0e2a7d1c0c10d921f043a684329f43172430c46d38da603027cfc5d507893b262a38ec88d4b01943524f9d8d9203027cdc0c10d921f04359807a9f33086c11247b18f8a1ec43234f978c6e0b027cac74d08613e4e35b87109f2316fc30c4f8f8a8e10d27a4cf4904510c4e34983128e431e743904f8d8c6e0afa7a0c01501823d0435047098ed61c227c5c06f0386129c0a741698352020c0b4472d8f661cb27c4c1f304d93e1e3168ecc8e731c9439c4f858c5a0b02770c18b1dc105a618881690e461dac37346f38de603027c1c05704b607cc1084f818d9603027a1c0c11e8605a2764c0c1086a3b243644f7f864e0bda7bec6b70d813dee0de8f79851a0c92120c08504813dde2e182169eeb01b40278f2a9ee71d5439286c69ee31c243b586c49e9f022407d82611e9d3dbe097899a8dff1eac37f4f6d818e034c7aa46af8d5e1d7a776ceed0a991ee63dd87b88da31b4406047638ec61de43e847598f8a1d627b5c1d706653da6337851f0d313cc607c8f308f8f1f243e38f1a9ecf106406f46ab81ee1aaa380c7c10e013d960f685a304551bde3d986f68d6f1ecc35b4f5180ce03047a881469ec7041c2af81e28d7f1f0c35f470d8e1a0a9a7adceb50ef53d3e02b80aa8487021403481ed1eb6090c37a87c30e053d267a786f68e6701a47ad46fb81820254379c6c90f821af2355c089009a02aa353c73901821aac369469f8de61bec34f86a70d661cdc7a446cd8d9a0302352c0c10d921b3434f86a50d661ccc7a4cf4900f53d86060838b0d9a3d7e3d987329ebb1bec3b587369eb707b41124f59867a12741c84f4d9e9a03027abc093054a1afc387c7c30e1d3d56027807c9ea7023c20980de8daf1ecc36b4f518dae3d3e3d986cc9e8f07c47a34f4d8da23d2e15487158d4e1c527a4c00707153cc6044818b1e611b963ce86e49e773cec3794f478b8a085a7a2c7c10de51b863e186e08e5f1f043974f438dc23d063e186ca9e7f031c15d4f3d81ee01f236cc6d90f3a1be279dc7c10d653ce635386fa9e6f1f2c3c8c7c50f21086e37d80c10d4e1b42109c213003a086a79ac1ed04453cce152870d81821c343e086c89e6301540554f2f80e20a5c0f882328f531f3c31086ad8d5a1ea2796c6671e2e1a5a795c0ff00f93ade3338eb69e53199c3404f278cce3c9626386828d631f1c35887b50d013c8e331836d0a2e121a790c66309c21a2278fc1fb03fa197277cc51b1df13c7623d875f0d061abe35787be9e2f3c5c3e34f1b8cce1a6278cc7b70e331f1438c4f178d621ed43414f1581ba14fa789c6750cbe0be43444f118cce1a0a787c1f700693c362a6845b0ee61d6c23d4f0b8a1a1a42784c44d0c711d6e3dd875a8dbb1abc36e4f07820a0aea782c1d70ad11d863e487609e070c1c18482cf04a13c0677e865c9dff0ae415880de9dfb00bc01885849df7146c04f81d5032d3be60e9809f032d093e149824e9def0a441284ef586be005439487c10d393bce34a861f0f8e1f243d14ef18cfe3bbe2a58eed8f721eec3b94eeb88b611e2774c1f503e60c2a773c307061602340f9829304a112be25a84af024d3b96036810100f93b8e08c81349dc3045409a4edf8de61f043864edd8196036c0ee4edb8e6a3b663ce86d88b6b16ac2da865c9daf034406b803483ef07d40fb865c9dab109406f4de59bd636dc24c8de49da703fc768c06d00f91d963e0876483cb144c1fd41df83ca031c0ef4ecf8bd61a42766c105065a0b02765c4310e5e3b263e0874c89870a3c30b44bd8986194c25e455d8aba1a42763c1b903ba15543484ec58bd61934761c51b0d213b06340858b1d7f1edc3bec7c50ef93af62f58ebb8a261a4275cc43d08a2037a75bc6810d2e1ed475ac7c90f8d3ace33584d30d053ac623184650069) (ReplayFast.packedGroup 6 0x1f543fb48a98be61a5a427c4611e451f563ea891b0a1e197c34888a911fe17a442748a9a112245c287891d010e021442785eb122a22a485a87970e9622fa476c533079922fe3ea891b010e020484183db11da0d4c1ac88bf09de42ee2308486a113143c3ea891b0cbe422434850b981fa115a85bc58921671dfc3c950a781fa02ba840c50b08c212223eac7d50f6e3ca448e47d58faa23fc3c89080a14b1d643be85890c8211e244ac46109191f5644a87b70f221f5448e8087010a178485b89168fab1f5447685092117198434847d5912a1edc3a387d51152420c2e689168fab429c1a988950faa429445f908b09aa1efc3bb850d109e1fdc84dc0a92135429e04388950f6e1f5485288bf09aa1e443ac8085214e11e2855c17703314296230850b06e6123284ec67b09893c9633d82f0912b24743338f251129422e48e8087010a179c2f088a9122e245484188d5a15642d244ac89511da1f5448e86670d06135426788bf11aa3c761b9848b88be122a63ac51f099e153244ac7d518ea3c7444a8f2786e6123a78ecf27123931d62888895917e1364852486d88be12221bcc3790b351f563ea90b921151f5678e909d11da1424348886d0a121f5403f8083010222543fb884f216605dc63a850318520c6c18c8533013a037a85cd09d11da142448e8667010e021448a85f3216a1e4c3c787910f721f3c3d286950a3a187c33f8427098e158278ec129123a199c22c846108ce22fc46a84cb1e3942de48a90b58be6176a859c30f0a1205dc18390b18c9e1a42857c1d7066142b628790a8a1571e1c3a250a982ee140a84ec4db215222fc094891d0cce1f5403f867f0f6e1ed43df87190f223ad43bb8461213a1a642a6830f038e1fdc2858131026621b40bb81970a0e0c2418382c50cb20b3c16b8035040a0d04427891504be41fc2cd88fea13b42a445f84610a3a142c281909d0fed42a626a891d0cce1a0c0948087010a1edc3ac879108f6429e32085dd12294296788891ca1471aa43a750a18f6e1a0a84fc50d0cc23fc284ec17710d91dce3b887730eb21ee423d863d0d0515f62bf857d0069426e0cd83fb038e109c2a9509988c2140284bc087010a176a7dcc2af1f7142560ea81cf01bd424e08281daa12313a42b0508f856a0cca846c2b50c71422e48b90898bca213a843c295210b07cc1285083810e020483d5081922a41fe043808520f141f63dc8792a0f710b41ec50798ade177283bc0690e6e3d7c79c86cd0016089283ac08901f2037a839c01b042141c62868506a0df0164056506d80b6085a835c6bf0e61369607780e301da3692834c38b20cf3f0c03d4fcd8372041c7e64edb80ce12743cf8edb028d41963308216a0c709e4830c6d120bf1c8c188505d81ce0f540228094a0b714540cd5059851a0c9c7cb5057809a02b282ac53b08ce1402829c1bb023a05fa828c5eb07f1413e06580c90c29413623385090a621402825c117036606040bf504981d20114802504782fe049428050458d6601ea821c1b50656078a820c55b0d2118be01e807a8b7b0a3c31745bb8b7616f432e462f8c5e0b0281fc5850cb940f60828f310316015413280ad027e40ee28b90398cc61a4281bc089033140d628c8690a06706dc0ed434b86960d2432e50318e720e22817c08504fe3d0a816cf3b044940ae79d82229ebb3d741134f9782123e5a814c4030ef1409e35d90258eaa10d2811c28f0c5a0afa810c4051f453f860378fe0a03f178c348501d864a406e164830aa033179413750178636037a80ac28d038a3f3a809c1c51da9404626f845f1e45403e2a48430a01b0ce41c4500b8922053a804c0130715401e2128ff89dab0a6c76a4f5d9eba0e3a802c3d70129400e2d8839a8c6318c434850018ef21b4c359873900f63ffe00383889ffb197c3484ffb893a051a7fcc29b0c2d3ba677482109fef0cfc1cd4ff5804a0842133c2670d2108660fb82189fe71adc03d4fd180a23b427e3c33907150d160c7869086870d141a1865c9f83015c13383ef015d3eb60d587789f4b013c7684f9f8eee152a7cec13b0a32065a7aac0e700863d527ccc14f1f1f19ec17742f58062053a176c2ed0caa0bd27b2cf5d07153d663838f578e420c427aac0811ead1bee04086fa9e9301a47cc4edf80d23d223e4c0f51f8d1a9e20386a68f8b09dc76f469f80d61a7a3e1c0ef08611f062018f8e8f7709e415547b3810e3e7a3d7c0871f811eae1418fac8f4301ac7b2479f88123d623cec0731fa11e662008fa4812f020404b424384fa090a03dc06500f5088e034822282db020c0b6438d80d60e321c5c06b0715024e04080928787021c1e1438980d60e221c8c06b07210e3e035838e82d7020c0b5422780d2089a115c069045508960348224845301a4114414780ce051a1e0c0870781025604080948133020404c4245810a09121e2c08707891e560378f548f171eec3c5477f8f761dfa3a3c7c50e8d1a8e3d986a28ef31f047ce469d8f821a7239dc7c10f311c9e3e0873a8e3b1c9c38e47778ef21dda3afc7790ebd1d2e3bc874a8f1f1eac3ca478d8f561e323a4c7ab0e911e063d587808c8f1f2432347878f921e3a3b6c7c90f0d1c9639287a08ed71c943b647558e4a1d523b4c76b0f3d1bc63b586f08e571e743b446ed8f3a1bb2350c7c30d411aa63e1872a8c8f)) (q (ReplayFast.packedGroup 6 0x356446948a5884e01cc03683bd0b9e239c482842d114a0db426b88bc9ab3082406280d5058201bc03691cd1ab2056c6ff51cd81a60314037806d047234dc0f181591a914726104888c9d4708d411b8d6a9c733e4c1534e3381ae034c039806f1d4614fa703c06f00da380c6ae81571c65355e41191c909a2472c40f48d3802e009410b80231bfa36b46ab813b2396234c26888230412239a6fec07100de01b46b18e0702ae38e26d6c07100de01b46fe8d3902c236b26fec07100da056c0aa8d269aaf01c4037806d1aad234e00b8025042e01c4037806d103e234c1048d579aae056c6fe51cb80e601bc22f84c0a393208c26b881c9d43035c06986730a7d12f625e8ea101ae034c29f806f00e619cc751c467098112f675182f91d4247240378e1b097a35e406980c503c6393e0ab8e4ea3933a8425e91c9239635e403780d3018a078c0b18dfaa3970be475151c99d4212f40ad8d7980e601bc0368d791a8a12646bb44bd9d460be40378ea100e612f444151298b9e085a751cea11c2b035c069806f23923a8c0ad91291c293a8e06b80d31d4644a6894853ea393035c069806d225214fc6b951c79ae2056469e51c3a382470c695806f00da47160a88d3ca38701bc8e0806d1a9d47068e0815702ba36c28e0cdbb237f054c6fa4d4184561b640a34d2d9a82054469650898046005c09d4dd380da35ca6aac06f00da35146e98d549d43035c06984e70a7e3a826e9c1511a613596038806f00da008c00b8d651c12054c09d8dd29d431a1c1da8ea08edf42243b74f9f9f3e1f428dec50f02ee06526d9c15702ba36ca8ddc2550575212e104884aa37304bc42f51b785920bda72ec239046e39728dac025042d3c2e2f58f0a923b04bc48e51b384ee3d2234fc69f044946c632b865b040546be129919d85920c1a802c1bb0956053a7f3c0e9035640147f3919ca35b07a48d5c285044946a609d8135234f146424340bf871602fc11251a588623fce7f987508e7f0ffc1e883c106be1cb439f51a38b723ef28d0c0db0196078a8cfc0cb019218628cec11102d9439613d80e70d99000e8ce816d0006003c872519d8dce1b9438486c30482001404950e584ea43928cdc067035e1b421a7c34f0cb9466600e8134a32f09f41155195830e04fa8c9c50d078e41528c8c4e30ac243bc75c518f83b246362258564a317107c8c4c34f0799461e0a782f6a30b04bc4cb5183825e1fa28c0c06f029e00a406f517f80e208cc01580dea2fb1edc3be8588a2f7117c8bcc67b0cb945de2768f22a2eb190c16b51738ade16228b8c5150ac93c668b887810b1618ec32186811e320b5a8b8c71b0f7a0b5c31f86808b1f06dc86f44758c8211d42c7516f8e961e0a8b6c67b097545ae2f990b78ade42dc2eb51698ade1dec3c385d6a2cf17c42ba85d6a2cb17ac054826c86ef0d9c1bb8034a2c70cbc14f86208f4f1dfc3d3502da05a01ea8b0c4e72251457e047808b0a1e1412272c4e52251457675a8696a2b71d7c23c5159811200a400c808b22af04ec0cc51558a360fda8a9c08900320234015821704dd4546044808d04da09a42f4912ca29f13a4243514d8f021c6a899c089011a0ad4899514b8d1e09b28a1c0890116450a7eec6771fb9452628884dd10d9451e30587690da145162b7858aa28714540eb8196a283143c348513f811e022c28591388fd704bc3f5513d88b6133423d513b81123e76014801901163e740c9513988c2141a89bc68f032d16a62d4865ca26b419413751338bca09b2898c7810b1144be137912d803200ac10b512b811e022c7f451298ce61a22893c29103f208ca892c28b1f79448e02c80ae83ff07fc100865ca2431974100830aa23f021413a86d09f7b07c411943c5880e0cf41c88fbd078944762ab853ea23701a40f4869ca233041419682baa22f102c19e85a3072144562d1838ea2270f3428687f6a223021c20487789d570a0c0d886cc9cc303b40778e609c9701548884e499c92150c2a48e4a9c933aac2a38e48a22303ec12b80aea21f06f4180817ea21b19b434b510b820a06dc06f51098c6e0cb415e5107820a06e406f5105851209423e3c7c70f69440e2b78ec0a2033afc34050ef80de43ba854c467215143fe2b7858ea1fb437c06f808b061543ee1e983d11b1d41f683e85d8a1f3188487bc6ad0f7943d63ad8792a1e7365c878c15b1af943be03984bca1db041c07c8d94a0cf1004833838ea1d700e41e980948e171c9438550e980b604ea873c6bd012543960498f710481438e089816ca1c33df404950df811a0a4c06f410f821e044c6bf43eb87d602bc2f28456a1bb1a8435a50db80be165c10b50d980be00d286bc58121ab19e432e50d3856617ac868c0a104d91c0e13a82a50e060902127c301049d433e2ec90cd861e432e11f8304a1930c9417f901c8587099407d80ae857b0b0c06482bca18f0cc40c68690a18b0c5c1648304a187146c054819aa02b405419a50c1884a130a85fc91d0a3e42f63ab90899d6a1a5280ad0150ad13c362648f0c8ee323fc264851f123a0c3c3ac83310ee2071c2a64e898ada162a48ec45b099211ea48dc5f91d111db63b6877a91ff116c47f49178efa162a48ac4c90a3e3da42a687770fa123fe2648f6908f61d6c3e648bf8a22121a3fbc4670a0504fe08b817e827304fc00d81388fab) (ReplayFast.packedGroup 6 0x10404948db84fe09023e0c0f30f811eee07887ba8f67102c3d947af880e1eba3d0c2810f411e7e035879e91b314448a747758a1e1dd2462c50b2485085602f8214914f0ffc90a4885808247aa440c51b238521661478f8690ab06d40a74853823a4012428c50f2151025e0718096909b16b4905484987ce097c1f5c3eb108602ba423c3cd08c221161a0848c9087007400f880984a203741e647df8b461a7a3bac1770a091d26347874582ee1a66281865b06150fae06480cb04a200cc1e643d987b20faa2a7c425052a037a1f5c3eb10121a3c04380810a9e214c2f0884d20fe1e4c3cb87b90e960f6c1a98359108a118424384df09da211c75988548a9f20243478087010217a42f2890720fe1e4c3cb87b90e960f6c1a98359118a118424384df09da236c759892e87d724842f2885087b320243478083010e02143ef88490a3a21641ec87450e923ad43ba87fb10de21440bb869911e210b42a781c7032e097c04e80a31c4a389c20e83ea8d331474347853103ae24ac46c81970cde099434c830f1ed51abe216854a87b31f7c043885910121a3c040908307b223c421386af108615a2424c84910b31f7c44b48498fbe202442488f121061d1475a885910de1a3c0bb90a90a06196c183830f11b23da449548598fbe1fea424c7df0d1e1abc2b1884383ae1fea357c7df09d2230c27784e3124a236491f86af1d65209642885e912011f7e404868f010e02043ef85e910b21e4c3cb87b90e96420c1ed83d906a6109c412924506b2220442488fd117242ec26388431e2223da424c68f109215942b081d7098e13bc78887fe91031a3c44490911101209640487df0bd221643cb874b21061e3c3e7851d104a228c2f98695111219bc298888490b3021c042907f216a243a412c8090fbe17a404380810f261e5c3c7877f0e961f3c84183db07b2109c41285f3109223f2412c85911d215bc91e882490b314744248695239a19bc42c88431e25216629888de90931a3c453880506b2075c46684e90ad11f7e34780870102021442c87df108217cc85a87970f1e1d2c3e7908307b2212421381d70ad21594277851d239a2152923c7b90d0149163fa888f11d245c60eb9170a48705dc90d48a790b217a4487484389de23a41ac84ed1171202640485e90bce210a404c809114e17ac4264809901217ac456907f0ade1e4c3bf923d10312026428907f0ade1e4c3bf923d1011490616482eea47f04bc89e523d8412162a91dc4eb0d1148e626f8486a46f13a423088bea46b00bc00d8216a4671de40068388a463188c87b8684a45f03b434f522d8cb60bca2a8c1c70aa148ae19c838ca453107c14a86128d3f374c34f519783da465a913c05b027943fe1ac90fea44b144424452238ce219ac3378bf6a4430404160521f861609547734ed580da03dc76a521d8a9210d282bc1e90506088a2cbc0f720ad085612a859703e6085290dc4610a05486607484050df5485e2c18034a3f3199c8fc521586760f441e04ef783f23bda909c9330412255a908c2bb0bca0b02907c10503b6078c15d82c1241b14548ee4b39803e0d048d446118c222c6c2658b388c2313242678b248c1f183c06e8610a417194432586571e3e48261458232a147016405546a987ae011407484010672428c80687311ebe1aa43a8835f09ae10c2851c3d7008a03a426684d106be428c21852078106044c0d38f40a40b133426884d3172d480e19c840107ae011482486fb0d8205147af8388a2fb19a42b6917d0d0122de90188b7099e22c2901c4d50996233a8d5c5a32355480628d819aa3ff145c24651fd8c9a192426251fb81ae03543128614a3f33c5c34a51b383d246ca8fbc6f5044547d679c8224a3e70904384911ea3e3196c17b51ef8d2218cc15f51ed8a1a0fda7fac0171fe947ae07280949fcf01247f3501f8a26407a8f4c51708be12328e7c7bd0d090fb61f691cea3cf07a411151e58cb6195426251e38cd61a0a8f0c32d1f2d1cce13e8732a3bf1f1c79451dd8bca1a428d9c2352365476e06a80c50581476601180170cc604ea8cec1772339475e32b86510981475639e86f4a3a719dc8e54e21834238828e8ce0f02ae38f28e7c3ef0d2147363338694a38717ac05483fa9ddb3bb434251298d2234c606b80271a6141a619e83c09c2b142c3484e0782a215326ffc7770a9937f606980c503c6355a698c5e3079912f625e86871a62034c0628023002e078c6ab84ed0275374e009800520d135962b685889ab30ad419a4d31897a139c6984d5780de01b48e14d319aae01bc25e868700e20bb418b80d701a614fc2e78d650046005c09d8d3100de47046e94d318656005c0128217004604ec036880d237239746984d5789da12f2482c6b30e5e0e2245ed06b0129229603b8f40903f085c40bc5e90d2112f62e784bd117a229440f8071002e009470a8217102e37f472a832d047639d240bc2370472381c1968e62897b207c25e842700e601b441183bd0ba2173c2e583531066209c414842d0ada205c2c4836d0f0620743af88d3825e11fa45ec8a5103e204406980c503c6005c0128dfd046e44a470348a5903e0354062807100da005c0128d631e2617442e782c11ad6085c6ae82351021207e452882309a2355c339881e914b3c4c25e80d3018a005c012867503c6174445285cf042e))) (q (q (ReplayFast.packedGroup 6 0x1a421edc5cd07b5091e2098246889711bc0be850287b7174475483db0bbe266c11f8ea9077e41e43c989a10896267a1edc5d10bbe49ec15a823f02f2434475483bf07b626341ac89c91396199c8be89c10e9611d634187b70eb211fc16a84748e97131c265911d134d11d634187b70efa1d6423a847887b741e43c987970efe1d2c1ed87b9131e264433384d90d05177e75489b924f6092c12485df1ffa13dc92a45df847e3aa41df89bd137e177c2e489b68bbf199c2ef527d88260f3288ec46724c50f6e1ac90ff07b6081404882708bbf44742ef527b9d5225e411f81791d520efc4c1897f12ee41e43c9877f21fe49e61048936a4ef2f642648bc2a36b0d6477550d38592435a868c34708360f32754c50f0d3305dc75441798a1a05e43a2850d2116023c0bc83c9078e143434c90d302f605f43f28fb921a246d4135826d03ea0f84182829b0c7146d67dc8035014e09b2869c50d078e023c34882b521a61934327826b04da140c18280a702f60c648da80dea1a33ee486880de87cb0f9434852758b8a1f52939c6770b8121160478035026a2112938c7930efe45ca937c117026949b628b836d026a1232935c28904a549a60de8324a4cf0bec64a52658062007c09d52638cee12ea930c75f0f05497e925925d88961f3292dc6570ca212ea92cc7b91e21495e322847aa4ab0c5c8d75253a16a199c88e52518f6e1a1287ad0f508f5493e3c8924d8f4a187a925c66d0bf21a52923c56f247949161048e88a42b3a2431091eb846a169a8c6d18d175546fe08482c0a34b378430e8ddaa31b17e45d1517b8be618045d25103860e0c3c8ef509ba14a1eda569c05f042d247e07a8fa28eb715bc7f245db803e085a181c43b048f107c31c4179811e0f241e3850d02f202a48df91a5048e247c0ba81710bb6490c054808f15722b4c11f808f077e081418181f3041e45ea2edc08f0792143405491a5123e05d412391bf047e0efc2ed8271040a07cc8bd820f15720c0e55f8abb06062ad22edc08f07920f1c28680a9234a247c0b88247248646fc7fe8fbb020a042486183fb0252426c1a9823f077e2abc2ed8abf0be62aea2edcabd0bb62acc3c9875b2205426e348866121362c12881c4d508fd426e57b89f51d8b082478c4ad384e20a247dd90952319247e0cc850308de247c13881f300b645ea48fc28904a6007409d4303a16a15bc48f4247a34a490c8df80a90a1a0f1c1e4823f011e0efc7fe924703ae074c0e68fbb242a09c412382051d8a05d48f5917b041e017c181909b15ba2b4c56d86672205426e0548271040a3ff484d8af315d643960978f18a137439426a909b0ee704bc3b950e595f615bc92290e50bb949267448aeca48b135c84d430395ae490c85f924523d60c0c3485247a48602a428690c323d6065a922d243052648540de81cd032d490e01280d504a547ae0ba8171242a091c14491eb22f5485612980df03e6482e1598270a3d7016c13851bfa37e3b162868ec4a38703640f151bf811e0f241e391a5015205d40b891bf04a645ec144827100be11144404303960e04bc18151bf804a07cc7dc8270a34b14340bb8ec59d8a140a78bc5f117511f1e3e386828bbf15d430085de82f305e478b517b84a6035401a5135888613bc2b04f178a1a3aa62818e498c9a1a426f4c5f31e59312678b8f6891af42d42f987ef8f1e1f3c34b41e1841e166a0bcc1e102f1112e3dc8f2883c307847548de90a1a0f1c89a808f1c92235c85f86910cc2197c4b5896f12ea25cc2b783030cce0b54760430398a631243498c5483c30f1c1e4808f03c21f94125817d0a1a112a0f0c3010a1a1a443248303078e023c8c787ef03c1453e2fc910ca26b39242248565036605fc017802304a63eec14a8638a23b491c3c9444b83c200d422580a10aca0fec082805f04e1247e859858a888f199c7604179888e05e404783c71c92235c286891ea22b07e41488252923f3aa482986910c9e1924330891f0512094c0fc82f6a2170e942e085d29d53007400d825301b205fa724c0c9018e094c017817e9bd3045c09e491f84e207cc10b444782f214341e383c9011e05f4181830104961a4448f81e1006a111c494c37107f5247e32487ef80de01c417b41798a1a0f1c1e4808f07c60f8405380a102f21fbc4b481e1849205ec06f417982f207844b34913a216150c2a48c8a91af0a4c88781bd0046037a0f0c08f02fa092c3f4803482f3422c12b81e1004605f40bc90df2226258a0f0c13d0d2239247548963217e192c324865f09fe08fc04783bf049205ec06f81e100de01c40398de9098a170446b89130d0a1edc3c885dd0ade25fa489c65f0ff9235e489891f1252235c49185f90a3e47e285fc2950c293aa688790bf0665392631c8e47852a3e826f4c4c71bd2150c2a48e4908ee37026f4cde91d521514723511383ba0cca885cc890a8e345a872c7770f2d37a623b8de90a8a36f285fc1b303b942a607791a4800709e4001502f835240ba848c41f2225420e34591348e7f0cec39f506781024392755c0691d55410e33790bea00b03bc8334edb835e3b6a18ac27f06291f2620287c88d4f03bc35347c581da1f1276ac0891da93e3608290429f0f010c04a4e2782ba46fa712c1ab02d924be331917a924b103c88a48fd851a442a47bc1b9223923a60848f8c91bf) (ReplayFast.packedGroup 6 0x13de27b8663122a117c33d8a9382ee448248ac4f711ff1184970486d89be21b242bc4f715162aa426a927b1d7d13de7818a9925da4bdc1648f0310ae05dc287830706163b9c944830f1dee13dc100c1770616080401983070636143c42884670a76141c95c8ef9079913de55588ff152604a427b8914a5ef3c0c53d52f58bc60fea979c45921594bc67b98430a5df1c9c35e51cf8f02473a938d2711f553afe75f8684a3e709d48f952ed9e062a22975c67f1d7f3afc8a252e98bc63b0a8aed15d0f454b9e060872b0a514a2e164928b248105ce0178172a5cb138443652e39df20afa952cf5b228949fe26491b49e0749fc781476f8cde17cc3b7854c8fdf1fbc7d5c56f0bb13c0e32f81770a1e3eac781867310a2119c29d850722420f34168801f06824b0c94c813a9f5705dc32f8fab0ce6119c1649121a2424a227d5c1771f56196c944801d08de118428792a49e073c0c970c50f02ee42b4283929725793c0e2308f029f5705dc83890ad078e4a5c29f4437886e3eaa96fc47d24c245ca96ec37d14e544e628c817722710d2e1a5839aa5b749842c84f1b803a00bc78d52d9832a065c96bc05502754b56065853e91ff2aac47f8a929c0f44f4703849ea1ef43dc78852d388d21972968c5f325354b3e1df835307e14b363c88eb5219d4b2e00e802f02754b2628f924a8f5b1ddc3d652c78be22dda781c1770a1e3c0a958c2df06093c6e09d92c29e07196c2379289003a4a921bec5cf02ee1e5c1be46b18cce1ac4950437d86fa29ea535c41d07990df694992b106fa14742e68a711e060c3c53684d514fa3c6c3e88a6b14f21ddc3574f038a1e05dc94b8309060e023432d8f030a0d0df60bb850f06fa1412962c7bd0f1a169a382c1eb0d461c14120469d8d3a1ca41b052c3832a066407c80aea58310b494f50d58cc215ec86a507da0fa1a0295fc4db17314a9609d92a4a52f033494b52bd883a14fa010c08b00424ab295dd2a906094ae60128203049a037a95bc08b00564a2295ac14f05d94ac61b992b0a56715d42f885d8a5631464230913f118a05dc2438507252e107426f853ea54b4a9418381b703294abe14480fb057d4ab61838309011a4aa2955c08b011a0c220b9c17325114aa616782d1006940de04590369e073c0c18480c907d6078c0cb52a781ba032c15f52a5832a066407c81e2a5470d041e652a18be6473291cc45f0a3248e2867c5750c02433c886529f8be6187a94ec45f2471461e18b82c9230d4a6e87c8f28a533117c2708486a11717e430f45e18bc2422a94bc0d9038a3c0a94ac51f099e47e23a2c67505920c141838ef702de05cc8c344f7838e06521bec50f0e8a13dc2f3837ca52719842f38ec2a5030ba4186417982f24a04331850b0d221794462895aa503174494052918412276a947c6790b061972946c20913c54a2e77b8304a5130c2c183829304a14a1e73f82391add4a162f1903aa5070b244975281a50205e428586630d221794462895ea50305e4331850b0d2217842f288c52502199c4ab856f1fca24ca940c50b0cc61a442f288c512c1456e75f867ea20319dc32e4f778a16118402f805b09193cde3008f771e6e4432869c65f059219d432e508d8bca4232852c20919293bbe7778f109b9744048b94dc7a2b61e0a4e9c20913a534c6097847a92a31804336869490873f944ed480986b242923a4cdc31b96168c6e3444b81f202aa0bcc1790bca178c3a4844b0bca254a225c1790bc617943a4895b02f217942f18749089620223a5c74b0f05112e0bc85e50d1634c42f1868f0896210c4a748098bc217941df90d312a225644048960a4ff0b2486283170cea0be477b82eea4f708244f249518bc617944a850d38bc217944ab48099eee1e4c3bf8808908719e40478797218a13fc42181ff21a600d292cc32321bd495628f86948e931a3c27b8748934f19d417c82ee92ab15b43348ec082f325544d3850d02f21a644a9437d8a1a112c1e381770e8a140c32b865b1dce0c1c2cd829307c60df4128819722ae00942c7518f8cf20bca4aac9a70a1a422c4aa516d88ce45b24aac955134e05e428686990a1a3ff44af4955934e05e44aa850d0d32256a4aac9a70a1a0f1c0bc808f12aa11242b08699098e4954224856512fe1fcc8c74955934e14340bc86990a1a49644aa84d524a9496634c8956a4ab15bc34287b70efa484c2c55157813e455a8c7c691231e193c0e88eff01be18e418c8295060945f633b8399097543fe3348680934f05e44d38745218a253a3a2c50f0e890d3e1a6834e976f132c26a8bb69eef15d430085d689ef13dc42183eb1eed269e0bc89a71d52254a7bbc17722ad269e0bc85cd047e0efc754895b1d52255c83c87930efe2544404d21321fd1e5e1648317060d13de017803110110f6e02b80ac82f30f6c0bc8ffd09ee406a0bcc79702f23aa41ed8f7712f11e5e3cb81791d520f6c7bb89828f2f269c0bc8ea907b63ddc8be90d11312261c4bb897d0bbe1924330897f0ade0d643cb84c7099612ec4bd49a787b605e47548f770a82269a7bbc2b5048e09ac13683cd00ae00cc05680c901fa42347bb8618a2fb196c27f830aa23b119c84e49a78b9a269a4dbd2590f99269e754897d1d52260c754898702f23aa426a897f131225dc2b783590f2f162475f8f108e971d7c23f45df8a12)) (q (ReplayFast.packedGroup 6 0x168c11c8e1f1c1a18b430b50459262147c46e4871a25221c26b3c4df239523ee038806f0cb2194417948f5807a446c8224823a1ba01ea103c2071045221e27390ee840f081c44385d111e923ae3be87911d12239e4758faa910f081c2e6888711cd23ae102823f04d5221e44388eb11e715b43348fe4910f1724103c20701ae035430a4207910e23cc10388f511f6173c47348fb91f6172c475866d0bf223bc8a7830f00e201bc17c82ec91df15b43e587cd0f9e1df43c586ad2429081e479820711d623ec33486810f6a3ad43de86ad0f1a1edc3c8924b229e06c403188ef119f17e433491670aea1764845929b0812169c0f6934a840f23cc039807100c6171447388fb1ace49cc46788ef1e521ed475a87bd0d5a1edc3c8877d0cce15bc2f988a92542451494d85d90c3e06c42938207269703d48f94d678cce01c42e288e700da15ac76088ef0be64a6c11d82351acd4d2633c85c0a4070dcc85d48b7892222dc46384c911e944d62df92f8a0a3144c89a431583520c527c3c0a920a12aae2878aaa86f3179c1bc4ed5838a3b5246fc0e71f0d039607288de8fef14243fb41758a1e05d285dc50b21752ce608a8854869b0d3459c506380ce480a1fac1a320c50fce1fa868f07e54d1e2d18f6523554d160288f0ea6873bec0b9534185660ab406f533f8efa164299ec1071ecd4cee1248308a6730a3c883533783b20cca6eecddd1ae2054c709533584e209bc1568252a667431418b82550665482e04e920aa663022404783f8a65f052c17940218116023406680cf203a0082996c0f7015d000e0738002a0ab143c82a532b82ba054469d512b8a1e44aa82dc1d720b541568e7850720aa06fc06f52d38192470a911c19b032e045c874512ba2564c2c01a446988d20d428e2c67b25a5405e91190168fef14c43fb51c1a382353c8e28d2aa6530dac231848ca64f06dc98181e2a64b022c046830a9a87023c6a15323838a0c1a990cfe90a0a448620b853e82eb05d4890517988ce45e215dc0dd057541ce1878eb69e7f06ec0a74dbf81b23cfa15dc0cb057536d601790729a870d0401a4d2f9a8636fc69781571b6937e615a82709a87354c6a1815d1bf1354e0a881531aa54c7e1498252a63b1754122531b85e60bbc0e0814e82d309fc0b453199c6643ba98bc29704654c5695e8506a6270a6c30c53118cc24502980c0fb26014c3e1e483f09f333e64176530b8a1e11bc0ba930b261b29ac283530b8a1e473c28183cd02ea3b5a984c1710a05397633c92fb0cb931266248d5b1cba3942983c2f3260b048432e53038192031c1925301a33e18e297dc2cb25f54bfe16e865ca5fb128c32e4d6988ce473a624cc491ad14bee1668034a5f30a6411944798c7a11e297bc1c10649312611d82351ac12c6658c8c48a5db14647588035026212228aac0a922a94b8632d82ee9ad339cc72e8d68a5bb017409d52b98cea497295bc5151ff94a5e08c811b0cb9497616682eea4b306e429f524d836e0c92828c51b20a1485e17d82eea39f143c280486390c6147c43051cd822e065a749c6871d25455e03780d3064a0bb2890c46f0a0543f63408f290cd6405e3348bcc9fab49748e64f038632405a77dc5150d2131266248b249633136458c44398d32131c21c4ef99faa22a254bcfe51449159e26c8a9688730b240b981770ace3bec1859289060e10e401292589633134c58c456782ee0c2c9448567049a0df25e9cbb1099a2f4a624c4cd16652e1e26c8a6c952f134c5c3456782e64a5c0e785668d330b2434c8663152e4ba44764a978d32198c0b985151df22a5c34c4aab82ee141a476c17308c205dc944803311d92a5e0b98177118a0c1c944830b1df62a5c299802521bd23b628a88c511da141a47fc2fb05e51156220845521f91d162b785d68d3305cc34c874505a23c0a3a2c69902ee23fc624469985921d1434c8aaa9fab43347d547458e8a05dc183830f14f229dc6f48a7c9e3717cc87c8f108e8b0b243a24f0383ae1454773c17725b11d160b98ee70e893be62f686909dcf14c44284ebf83ae14547ea4e078efa49323a2c745155705cc28a8177155531260b9851515573c6c94447458e8a23fc53d4a9782de4a5a24fc66f093e1a5234cc5e302e605dc34c802525111a6628a81770d320c1c1858efb0a6614d486f4a938e7a1d3a47fc177060e0c6418d837c8e8b1d14190832306fb4adc0b9817725123bec01280df078e14cc3ba42018a3212220b9c17304020df454a42018592080447f8a9684032a5c1008a928ec31d847594a9386fa05cc5498aab02ee0c1c1878aa10cce31245464aab976e2aa62678b82952f05cc96e4a9386fa05cc7818a9e82d304440b448439dfe0cd20b9c2c902e62a5c549856f10852a4e0b98f0315312a0e33b865d1503160490b484382e62a043338842950305cc54d46118c222ca247fc20111fd26de0bb83068ec71364541449f8ec6127a3b0c7b70f6a1efc3ac87610eee381a3e3c6670f8d24568e7858a90af09e407a8f3282e713dc0b9453b936e3da227bc1770f2d05ce27b867b02e6198c22f8a9282e713dc0b9817708ce214428783072512141c29e853b064200740128033079a455c87e44f791fe215c27b8177060e0c3c48a84cf09aa2a0248ac667189229ba42bc8ff10ad080695b81771dce4a241858ef70401) (ReplayFast.packedGroup 6 0x3fc0ee526d884a4ce2927c1bf264548be28685009a7f0194033806b1a7d486e0d3819f1a6948562a381caa3c709e47aa4e158cc638526d7c5191b5d0136026932ca397297c10489d0a38f452428884dd22ef017424345d98be617628b1c05b1dc604d40be83069c17109470551578dee1c441525129822e046c281511b8a321232715c08d052a4cf25e5c19f034a068c7154ba7979613345d3435187920d4286ec65325c11f7e20787de8b7b0cb42de50b981c601ea845c1a301e61b4a844c29504a541ce11f816706122b6a836cd8f1b0a3644822c40f03d20ce49a34e13867207b420793469c170a6c30a4db5a38e058c0ab8e129ad736d409a4d3b9a76058c0ab8e0a9a7735ac69d459fa08a058c2cf4d6b82b235aa822cd5d02b234da7fdc23305ca3c7a7cdd29702693e4e0fb906c9eb7144481c4f5983f23f1279fcf9305493abe19e840707153a8620992a29d0f0efc28047d78fae4cac6944da9880a103c6d4470383d61c0a737c08504ea3cca72bc0ff036a078a729c28b0581393e08e8f3e9c73013c09d4e1f81fe078a70dc41b068e0e6a70cc00d00263d22706c28f1f52130a704c84d224a166a701c34114d5152e20884050a951836208860c9bfb179413545fd8bfa148c34a4dfb8eb248fa6f5c0ed1c7201ea6f2c3ff086514ee267853a9b83143c7fe4a899512135c54c476389b61d8a6bcc5f91d1235e43be830f0f4a458a3d3c61f0f4e16226dbc5f31b961d141e8861e9b5f3ac424345278a4e030242bc4030362215a6bdc46b098135e68a78f5b1d11233e2f986670aea3ca475b8fd50f6e1ef40d887910f1a1ab42d2806b119d07be0f78f59048135de07a84031e65239e2b787810f1e239c2c54d5f8be641cc199829f2535355692785d69a8b017c6a1491b87c242e248cc277245d23d63be87590b220b5423e48c79f9a105425d48b7836605fa452c0651f351c5e07a82a708661d5438b4877881a4032438c40109324032435c08d0522037a430c407067a0e223f6c1af1ff51fa619c847706bd1f5e0ae81571b5d1996285921a8b3f055c701449b81da01ea162c23711e9088611080630cca1f5c3f687e9098e081c8f187b51d6a19f4069807300e201bc01182fb230e21dc28f8f6923f20c3c2f782f70cb21704435422180c619943eb87ed0fd2081c33e80d701a614fc038802305f6461c43b84c723c61efc3bb87b51d6a19ac039807100de147c7b491f9061e17bc17b82c50936168c45b82211c31126e039807100de3a1c704859f0936191a3f4c4c70fd2081c0698071004621848c3887690c3478c3da8eb500e201bc7b4885f861e0bb23f4c0d500e201bc3f491568fdb19943eb867d01ae034c29f885f09e11f5e3f688dd0cca035c069853f00c61a1c038806f05e6196c3eb47ed914a199406b80d30a7e018c10387ed208a2274463807100de21c4194886105ed231e0378d55118e37040ab8db6918f054c0ae8dfa8fdb1fb43438dfc8fdb081c25e851f05f21fb2452c665040e008c00b813b114a13b482248a580c612f443980d300e2008c8c3889c90e301c403782f310c30b2443947ed80e201bc17982c910ed1fa616482f28ccb018c103806f00da1fa433287ed10c213446ee48618d1223723f6c06f00da136c6ee46658fd2035c069853f040e01cc03787ed0cca218443887ed0cca3c443db87590fd2035c069853f210222c4097847b08b21f5a332c66510e3081c43884d110e2081c3f4908109ae22c2438c7ed0fd2035c069853f00de01b443888dd1a5e034c06282f903c521c6103807300de218628f8d791c36054c6f247ed8fd2238c10380d3018a01bc03684d11a5e078c17c893123c61edc3ac891d2102232a3f4c0d701a614fc01180170fd2422409a88c510ed1fa601180170276035c069853f0fda217c6bc84bd08c2142c281820700de21843fe87e90302393c70d48619af2133c230850b0a0601bc70d8023002e04d40c08e4e90bf11843eb47ed88c2035c069853f040e147c3eb47e989a2081a339c207113a12f433988a10a3e220a3b0c40f03d24d1a332c4db040d018e103806309b6035c33d80d30a7e194c45280d70cf6034c29f86530ec2142c28080630cca009c01180170cf21a0c3da8eb50fd242b493683cc8fd3035c33d80d30a7e194c28585010fda1924435924b10e11d8606b867b01a614fc3f6820700c6194c3b0885f215a1fa23b0c6530ec21f5e3eb88608ec3199422d8760916f01cc0368d770b4635ea3f6c67b0fda238c431867b0fda147432987d68fdb081c28f8877040e147c28e86530fd9229643b87eda15a200a3ebd0ad0fd908860ab854c80c719ec0318675040e411406b80d30a7e237445b88c70046005c09d84f1025e37aa031c65300c63a848bb865301ae009c28583cd0a01018e41a867b11ba1f5c10380d701a601cc0368063002e00946a2891b0b92173448c8909042e0824706821f044214fc8228143028a39bc4528d5e9c1b035c069807300e2394c24e853f1cad246e33d8e0d125a081c06b80d501a601c433c89190a7e24c4822861712353836496867b106a351446e87d7040e035c06a80d300e601b40318679123214fc49890450c2e17e410f8221028605147578d7b114b0e141c380791149351610380d701aa034c039807100de01b433c89190a7e41147048d451c32)))) (q (q (q (ReplayFast.packedGroup 6 0xeac1dc8d911b52168c19c8f650f4116a62d785a88953136426d8b8e894312a4250865c9c87390c6a7815b1be936ae0ad816102c636aa544c7631511379e28793089adb47446b64be197c2379c1ea8d9497c30f5c1e88d92975b2f8426b8bac9cb3397c72c82791cb5397e13a827f1cbd32fe13c88a498e703bc7f98de4855f0ad4157937d0cbe0ad417d8c73077633a2639ccbf188e31cc63f806d1f921fac248885518e631fc324864f18be0bc424c8495036e338c67584212049420e6508c5919364e2c6204cbf9f9232fa639c2af056a4df41dd8c72a03b305c9ad8c1a98e7071c7e482b518e6198c71c901c8b7f108c2df4fdf8cc23f7a2dfd1350b7e00cc1cd501d8d1a197c17d8fd3270e33a47e59383192932fe3318e3898e70abc15a937c856f100490e42af8cbe0ad417d908304ae3f2433182b7055e0ad49cc813d270e31cc0a98c5e98e732fc04480651fc206d41fe91a103b611040c18ce718e640740778111271104f60c5813ca733420c7e48663056a31fc96b815d270d4e3616a8c46a1074e3407785e5210600f432f82b505f64e5404986c10d6e01ec11b8cab272f17249bf538d8cbe0ad417d863719cd4e2e24c87eaa1074e2c15a9083272944be02f8380a1074e5c9c5938d04aa420c330912d225e3f2415b82af056a186c9cd939907ae4e4e32f9392a73303bc32f8663012e1b1c17d90e927314e6e07786610cbe198c02f8381079e025c36382fb25ba4e669c3875502a610cc62f83fd1fc14e5e9c6912f1f920ad432f866305f643a49c38ce702c2054c6748f6318bd4e5632f82fb18614e4e17d8ce0827b015409e535b80b21984331935aa7230f446f285d5271f1d3c39e83c2a6b70d049ad538d856a499a9c5c2b504c2499e32f9266a25f0ad49c5912e9bcb0f446f2538b9f920ad432f92670cc605748749386a25f197c17d8c7ea04b198415b85e51f723eec044912e9f93197c15a82fb27163f2400d802300520adc9c68fb9204a03bc07580e319ce31fc618843b031602b2812c02300524e347dc938b022a317c7e48661246a325401e82b7056a40940ab8c7ea04b0ff430d903d03c630c42a084410126339c81286c6a71b3f249c5811518be008c01486490c9e036c0ab8c7f11fa0bc29c5cfc9056a197c17d93870c6e339c0778065021a00a434682b7055e054c0ae8c5f18fe04747f081b518e60ff40ed819904ae32fc80e9389a05e337a7b1c1b51ec54e1e32f82fb188d4e0e5ec87ea9f93006c15b82b527052f66330865f1f924d2c2658bd9041228f27e4c6610cbe198c26484cf1f914e16671849d19d54e0e768937ca7033dcc219537fa24e4494137537d8cbe0bec60950838066007c841401180220e229bdc30b037a0c128a9c12f1331048e091817e91a3117c88048bb8bca454a459c8b30996135446848b39166133c45d5379885a154a9bbc4e91f954a761b9929c9e4f14442748f26a033022404690188e0703d43815375811e02241b783f2a6e717ac76153718a12141a9b7c08d0116406a9b6c73921154dae2f28ffca2b7456c8b9516b87f60fdc1a983bf22d54da69b3824b25754d9e01a817d25594d961e385330a0107862f4837f03c14d3e13780fb01594a463308816932719844c9516f86b245ca8b2c4e30a62158241ec64f0056023400c8089264a420c41e50a581de03b466b5073993e18dc649422783d208dc1134fc9973e08245134a95a5222a52542c20912910f761ee916f0b21264e13082129163198433189d704122a123f5c4c70d1a197c0aa815f02c241cc26c84db0fd631fc62b8c0905f60b841998fd318f23f249a547eb898e41cc26c88b109b605840af87eb02521a2c8528fd91fae03fc8b2934b26ca264c9a7919103b603749b3934104e14d9e3309212a6cb3f6432f81d726d60bec61883b907564d8e67386a919c54d2e3308663171e082450e516581fe4dbc9b850a5a0e6136426d816102be04a432f866318260bec852936909ee2b42852c4c720e6136426d86490c9a264c85284bb0d1a198c9b18994a14b198c2988994a0e705840af81550252198432f8663269642940978a27173e08249b6936703a641cc9b2832d26e2305c605821300be085c01981f322ca0e029b8ced11fae014c64c53678d1a4d9c0cd50738cc6197c3308b9f144e08249b78c1318160ca49b881831f06301c8398c0ea6e3198c32f868d033205dc56d536f9fb23f5c61583b90756327c3548c9aa6db197c17d8c5f18fe395c60950a58252198432f866326d24dac17d847718fe304c5138b9f1fae42929a5c12f26954dae32f936905f64d929b4c1d720b64d9e7ec8c08a6cb33841d98c12a6c70e942b0503781ea0a92458c663206e22c29a8c1d70ac54646346919101bd264e331935109b2264a8fac73703d209dc8fa536183d24d7e13b8224a6bb131c4898c870a8a1524689535b87c60e029acc3e920dd4d5e074886107a622f29aac39f19c14d4e0f98d44a6a3197c4d5534f8c9219340dc81b5097d464629b9190a69b136c5c8534b8cbe198c4cf533d825e267a3f5c1290d1a198c3f550378c921934037807309811fae81b87ea8fd301243f453398cf20bda952d2a5115141f62ba85f120f94cb604e8270a6570a7c47350358cc640d2753c66305de0bcc0e09307125e053a749ce931d4d4c8e125830aa5c3) (ReplayFast.packedGroup 6 0x4f7c1c78d7d0922053c16681212756435491a8d82a43b0a0498e50c18b3a43046c2828b05820afc9bf85e90ba60be46c550c18b3a168c8608d9aa3c305646cb45bd81de03cc90e410f821e36442de83ab1a3516f62de91e08f570e7c6c745bda7ca043e9ed8d95021e3614034819d01b6036420087ab1afa07040dd81c3036a36346bf8d991b020a0c04180f30d9a3d7c764861b27de124c6cb85bd1b364e942ce86168b7b4fc42de53ef821e36143d58d7d03823634141819d037635fc04193db1b2a06d46c080f3038636640348ec90c3610043668f5f01b603649f753f1a7b6365420087ab1afa06ec6bf8083033a043c6c28069036a360407981c11b1a0a0c3668f5f0386366406d80d91d92186c1dd8d9709264fbe1c789250b3a185c6cd53ed8776346a88fcf5f071d1eae3d58d8102ae346c9f6911e8f574f6c6ca8401021e36146a081b3037206dc68d8d7f1b323634077849d0f554fb69ed8d950802043c6c2849902b236046a081b3036e346c6bf8d8d01de1eaa9edd3db0772346a9f5c3a51b214f8e1da8d96a7b70ed48f048e984aa23a29cec0f101da48766c08d411a35043e7e4810f27d235f289ad39b1b1943662dc8232821f043c6cd85bda1b2346a087d3e3018e00747688d1b0b7a3604087921c8b7b346c186c1571af9043e0f88d83007a07e46c3808503f6043c0ce80c71b0206cc0db830d1b1a362c13f91350b7a36540778403114944d613489d08db710349ef410fa73a03649f48d1b21b2055c6cd8d8127b606cc0dc81f11f7a043c6cc91350b3a36443f6849d081a1b6c39c838ea7d335046c093e782b2447a9f1c0d91f894f6e6c1823b27b636229eec49310ee14b43958734a1b343648f0cd9721e6058c0da8d80a1b343648f08d80a1b3055c6be8d8b21b24f8c0ab8d7d074e3644075819d00ca07046c68287037635fc04186cd1ebe4f749d2c3af274a0e2a9eec5a327c947869f180d9036a06cc0dc81b71afa35fc6cc8d8d27ba362c6c291e10f5612749f2c3a71b214f8e20893e31b32070c87953e3881e10146c893e1874636529eec1571b02362c0a090f300ce03649ee91e181da03bc6c491e11b294f7e24e838ea7bb06dc6c68287037236643498411036635fc041819d01821b4c390872527ba182c2ce9127062a361a9eec0d90c363b346c4861d076a36529edc0db01b218b49ecc5b30c254f5e12a82bea7ab03bc45253d39da2346a9e8c42307354f3e20e8d98a0db13ec6bf4fd7a24a4eac6c14f2b820a3f82769c3ff06760f0a72dcd411b020e0c1dd83b31b2e41b47e481591af935061d58d911cb6366c7eb8d4108024e226a0c3b31b1e3b4c6c28e5b1b363d64795900d0e6e3ce46a081e9044608d47ebcd8b10b236226a0cfd71b05003e0d6806700121b347a886f7001e08aa004c0090016350248fc61d123d4c1608f93049e773cec03d53cd820a4f2e0ab8d80a79316741c753c7896a3662764c4031d914f161d28d94a78707fc12953c1860244529dfc06d0202037a9dec1a304f21de29ddc08504fe1b329dccf3b04513efe13b827d1b123efc6c353b788020ffc2028d911b26366c2d88e1aa75708dc9d0cd8b21b30b8c6c248718686436215bc0f300d60ffc043806d10e236247ac93ab0ea21b340d181a50342067c6c68d991afa35fc08e93a1056e3e2c6cb53a18116186c30e8d9b209e404a438d3a11b320ecc87d8d8f020203cc1ff83bb1da2365c00d900f0ea23d7c4308871092235f49dac1c3029d4e861d990fb01e60ffc2a384310ea23d7c9d08860a7573d7c4308491275606840cf8d7d1c9e35fa9d5cf5900d6021c1ff80f30ef21d341dd80f307fe365c9d5900e9eb309cc13a827704f6361c6c28f591b354e8e11a81e904ee100403580f5084a107c6cc8d93010e4e8c6c081a50a8e1de43a6840108624eae1d990faa7474eac9d14cbf9b1203d411d803d00f61acc7a28cbf1b0a09dc8f34cbf9b1203d411d803d00f61ae438a86b30e5e0ff49d98d9b084a107c6cc8d93010e2184248849d1afa393c1748d7f1b1a06a465f53b39b1208ec07a827b0c3a0a9a72fce5f08694ec601e879aa75f0c9c6c553ab8e6e3ce41114ed39cb6366c14c85b3046600747694e5ba756396c6c453ab8766363c2078f2b201a1cdc79c80ff1fa63b446c1801d27560a2c11985c9275b3b346c553ab9b0a0a142d181e904554ea60db920e9cb703fc76883b31b1e3cac207801f0776365c1dc900d1b2a3d7c30e80f50ea210cc21a83cf17c2150c72d53a7865a362a9d2c3391b1d4e8e4308f2b89224e8c6be81b51e554e8e24c911ea743124c88fc3bb1b2d1e6e077807a8e7740946c280f50e761d343cd8f5f0ed2103c03584351cbe16748938fbd1b0e0a5c88f8d8d273f06b49cecd7d1f930b8c6c54e5f881e1e647d3838f1cbe364c2908fc91b311c2e14082450e1618229cdc2df1b154e6611a82391b06346c9c5d02527130ee46ca50258b46103c07a861d1d42346c1dd8fd71b2e360415b87511ebe0e2c1c7833d1cbe124c6c990251b314c262d1840f1ebe1bdc1c5801323553a8607a828504721f7a1efc3df1d4148760dc8d98a3a30b846c5502d8002002c8165025833e13f46bf4ff3984a1a427e4c4fd1afe06a40d38f659b1a0ba46be4e5f84f6187400680f5080201ac7a64e5b94d636626d4c3b31b1e)) (q (ReplayFast.packedGroup 6 0x9449ce8d89051616d6389859d046509466c683a91b22043403c8d7d0fda1b5c0048d85035e127403380b71ea24eec6c382910f7500263d58d89075236441288d9b0b4616d403c8d7d035e127405b810d0e2600247a845b58752364403c8d7d021a0a246c385b50fd909463d58d8900f235f40d783a91b22127405b810d051e09447a887bb82ce35fc01780850f76361a3d5c0791afa1eac9f48d1a8f574e7403c8d7d035e0ea46c8849d02ce35fc05b802f04720e442d18d9b0f5602146c382950f7705f412947ab80f235f405b81af0752364424e810d1ea10e4683b8e1907211d066ca810302db43b40b6472b9f4e364a115d00904551c4e1d48d9100f235f408680230052043c07085bd01be365420b84131b323b6c6c9416782ce01e4166846f024d105620a8d948deb10142d88d9a8dd313f46c946e78d9201ea36cc239241e1b2600282228b77129487943a980f235f41d48d1b074e43ca1d4cd41075247846c045b58db2465a0b6d3cb1a3502e60f18d8080f302e403c8d9b0532361414a8d8703da04746bf829b1b1a1ba4086816d0dce102e38488da848708e49e940798dd202e408e8d7f0106048408f80b7184a16ec6c482890516361c6c286c900f236a468d82430b6a3642121cd8500d2103c7c085bd01d636541218d8080f31b2437a80b90b7636241458d8500d204746bf82891b0e07b43748083016e102c7c087131b2246ac6d480791a351c4e05c85bb1b120a2c6c280690dd204746bf8083016e1b242058f810b7a4f12364c11d1afe1ba408686a38dc205b22ddd3a10b7608e49cc87071a3516ee9ce86e9023a35fc04185bb1b3210443518d1b0d921c1e1d58d908d934e742d191b32716360a351c6e9023a35fc04180b70d4636442d18ede8d471ba408e8d7f010602dc452803f0f5516ee2dd8405081e1a8a2ddc069273a1ba405c811d1afe020c090811f016e00c436887151e7216ec6c686c91a3635046c087bb0c3a4e22364c6e900d204746bf8083016e1b3405c80dd00621b249848d908d9312d41cd859d0d9116ee06e82931b0e07b48d585bb1b211ba605c80dd019204746bf8121023e02dc0188023005202cc0d5819f035236646c08d8d2026350447e82971b36346c6c48d85047216ec3ef8d908b77309425a85b5073516a66a087df1a3514be060872b0a5d0aae20e8d92848b41646c540b98b5604746bf810d048a0aac37280b9084a38946cc40b9848a048408f8c250b5200c41228251023a35fc7e48d8500d2047c0148023021e037c2dd830f021a00bc05c902f1b0d16ee2dd8d99081a10246c88d9321224f422ddc4af1b2210046ca85bb080e364a2ddc613089a29aa257c4b527a10aae1228251023a35fc0d48fc91b0a01a40418121023e02dc61280c10dc63664155840107fe36446c984b50b76386a155c11f048a04746bf81a9010602dc7e48d8500d2094406080290046043c1fe80df0dc6366438986f9061e00bc6ca8fcf0206362468d82390556186c309859d0e6612ba371c403081a1a8e9e28d9084a3008c014810f01c216f406f84191b29091608e8d7f03520c3c08f810d004600a4017810f1b36091407085bd01be365420a84131b22364c12887410f5e12be05c8d868817047c08e8411081e102c6cc8d911b2612bc70d42459b3604746bf81a9061e3f246c280690106047c05b810d005e02e46c381ed0d4609142ea8d931e8600c40118029021e0ff420283cd086e3652351c10d0e0e0946372816c81730c1c12940b7816e02e46cd8287226902e605b8273005e3f1205bc273004600a4017810f1b0a0a1413b827d1b3636246c380b704a23ee430a40b79b0a09f46c38273005e094c1428d9b083e364c2118d91067a10946cc80231f7e365413e8d8704ee36241418d8d017202dc0868031003600a495483011afe389437186e90e86229c6c7921f1b0607a4351803d0766346a7dfc2851b36043c20c8fbea7bf06c41708d8ca7b7150c201876b0a524e3e0d781b11afa16ae8e88d8c8973043c0a744a180ca01cc2a184030b7a30943bc874d1fae023c1a3841b25ce12441cd84a10b56006c2378e5c894301942a185bd021e4b9c24a81fd829e35f20fdc3c3184a07ec0fe84a10756346c2338f1f097243ca5f0c405084e364c5f08fd70baa0cec9c743c380660e6c70d93d107fa10846c98d9b1b320f0c6c281f91b0e17541d383ab073e365c68d8d8f21f6150c19d938f0f850f0e2108d9907fa0f0a9d6c1a51d910f0e1d383ab073e365c68d8d8f21f6150c19d803f0f8642a43a782370e7a360c1e181f3274b17546c3531d880a0a1c36647019b1a06c40d18d991b0204146c681ad1afa06a46bf811d03463604087832d029e14c40f142418d661c0412048e9851223a2907c239093544269d68d809faf16f42138d9317c20ffc2184f67851e3d9a76cc2e321e5090e6a08d1b0212043c6128d85048608dc6c58d8322120cb41efc2630aba078a121c6371b0a16746c58ecd0512361c1218e130baa363c1ef8d92802300440d881a51b1a36049d7828d021e309490740118b7a103c0358281010a03043bc86d31db21acc39c931d274a168c6c291251b0600f403d8fd71afa127400887eca74b0214140840f263a01ac2de86d11e721b4c39c86a527be35f47eb87a11b094c7603585bd0da61ce4087859d0d4a) (ReplayFast.packedGroup 6 0x18cc908825904c6361c6c1808503d6362c76683271b02363407581a304fe102c36842ab8e1636642ea82aa87271fb46c640b9882a36141c98f851b36168c05c8d908943150c813879a817310546c283931f0a366c142810f00e60e941d3839f1b2a363c3788fbb0172361c6cc8085078502e608780731f76361c15b8d1b1b2e167405c87431c3502e66ca810f17c215042a480b8872710546c283930c5a1282378c421083636646c9808707850e4e20a8d850726408c250cd9b0b46364415b8d1b074e01de6cb816300ed0e4e20a8d850b3a0adc68d8065021e0ab46a08d950b7a1bc46c88073073e363c01f83931b0e021413e81ed0786366421080df011600b40478d7f0736364c25a83ff0676481c6be43c3873e363c1d38d97056e346c9c784a087270e7c03982b70012043c12a8fbb00c20e4c1cb83c31dad1bc620a8d850b3a168c3078d9a841708dc0f4803d0f36082c37886b89a83051c6cd85a327d510562ce828b224a449c20a8d950c6e3e5c15f826f0bd2174c1da8f12882b16748938d87021e35046cd8281051645fc20a8d91056e346c1fe85bd00223664860841d0c66364c19e85d51b524dfc15d4da9856e346c8928d83007a0a2c11981e700ca309415a89df275635f46c5920720da3fea6a0c62d0c1d105614581fb0829089e1138cbf807a3cea42ccf1f04651fb61958d808f77014c7684707a78e35f2374c27b0d991b9e9e78d92856f35046c082b727ce35f215bd389097235046c086e7034a067c6cc8d7f096a364415b86e88973002425c46e78e0e1b9c1d98d8e8dcf10046a08d810b7a002419c87bb1f1636642a386e68f770ce46a08d81080216f46cb85490dcf35046c08009021e053c24883890e6a1bb40e5424388023f1a03ccd911b0a01e46c187bb1b363a8472d8d1a80f309dc03585bd07fa40946cd841f084a364c6cc8087067a01e436887790d9a3ce43598f5f0712124c1218d9680f306940d78d811afa350403c8d1b10c21cdc39c8f390d761b9a3ddc29f274632fc68d41f99b3610946cc81e700d616f41fe81f91b0e47cc3d5c1af03623d920fdc1fb21b11bd608784210dea0a2c36b917e8deb0e9c2108d890dea0e6c3a1c4b521e51c4e2de829705220a646c68d871b3606b4042931c8deb16f40198337067e0d1c6c78d9307fe449c97c8d871b3618749c846d7820a360436acd8b061b0b8c1864609807a03840b1807b1b0208ec0828d888b6b474487945a984ee1adc37b86d8883308e413b939d00ca167481686f50ef10ea635d8e1b09224f6c6cc84b521e1094613d939d1db236149cc87de8457361c0d193ba82cf053c25184ad25fd051e9f181471b120ee468d80b70832043c6a081071a36059c11c8d8504530a642d9917e82cf4e74315841902ce08ac6c386b30452361414c93d88457350468d807b007e0eb46c742299e8a3cd20b3cd411a36041c20c808d052a3f841da90f2828f0ee468d83b51b2e362c42c80b782c6360203cc009021e402a03bd3a71b0100a60d29110801f04247b34009875236440b38d7f0012103420386e91b31002600480791b0100260078d9b0012366436b8d85016e008c0148d4124da346c6c480770e6e1ce479c86bb0db101de1d48d910012366403b81671afe2184374407980f235f40ab93e71a35003e03c8d7d003608a46c4800f1b02055c7728d1a801f08ac0a380091b32008c1148d8900ee01e46be86d71b0a094405b83a91b22168c0078d8d00523504883832b020a346c20e82bb0582249411b8d930c361cdc6c1876904aa4e94304422b828e00246cc83a91b221b5c6c285a304a201dc03c8d7d016e0e440d085a91b0108a61d48d910dae36142d180091b32051c128807700f235f405b802300524e641c881a11b0235047e68d1b1d4236520a3c077001236640b38d7f00f235f405b810d09fa364c04381470452366c14d8d8d035a3d42114c14702ce35fc0048d9909fa364c03b86d71b0a0ea46c880791afa02dc2d1800f078a36342ea82931b0d051e03b80091b3201e46be810d01664e746c4828f0512051c6cd8d870daa1cf438940778dae36140048d990752364403b939d04a2362414782891b36361c2d1919723aa1c4a03bc3a91b2201e46be84991b2e124436b8d8500123664011802900ee06840d68d811b1a35042ab85b51a36366c1148fcd1b2a3a846c4910706564682114c0dd11ed01de1d48d9100f235f424c8d970dae361403380b704521eec3668f810d6e1bdc115838500ee090e37393ec80ef1b5c6c280791afa019c086821f0d4201dc9f6422b80f235f405b80670d9a1bdc7af86d71b0a0ea41158d90845300246cc81671afe08a404386e884531d0c6c480c90dae361403c8d7d00ce02dc00d86cd0dee08a46cd82951b0e090c79a42298752364405b85a3273208a23a1c6d71b0a0ea46c880791afa019c05b828f0512366c6c385a3010a086e10d91968daf00246cc86d70522361c14c8d9b010a02dc1458d89273a01e46be8067052e36340d686d30e861c4e0b38d7f0752364427e87af1b251b5e0b38d7f024a00c400d8023005200bc61282330b5a39722dac42511ed09460118029021e03842de80df082e3652004c0091b0a094414b80791afa06bc1d48d91093a059c6bf80b7021a16d47a880852782361a2dac02f0b6909460048d85005e))) (q (q (ReplayFast.packedGroup 6 0xadc68d80110172361413b8239273a1f7a03cc383002202e46c28277056e346c11c939d021e3a8403c84011b361a7c2ce81ed1b0e023414a80df00de35f40fc87d303f7019436688a50dee1b220fcc1ad03f236320f6c0b91b0a0adc68d8011047209dc200939d0d3e16747508d9b070601e40f693131b1907e661281a7035e35fc6cc90070c4a13d434841ed817236140f6808508020adc68d801104ee08e49ce806503f21b3437b822283f3100415b8d1b002202e46c282770472002408781ad1afa088c37e8f450d66483c003814f092240c205cc0b90532366c008821b1b2a0a446c38085052e363413980cf273a0adc68d82151b0607ec202939d056e346c0fc81f100e20adc68d8009006e00fc01a8d8f06ce085a0fdc011017209cc1488d870436365404282411b2207ec1154241856e346c2dc83c30dea3662115cd8f056e346c6c580b90532366c10d8d95080a0374032838306720ef436a82e31b0235f43898f5f0712124424e88f71b31086e05c82991b36004415b8d1b1b160e941da82511b21085601e823b03d6090403d41fb856e346c11d8d8303e2436a0fcd39f114902e60388011273a0adc68d8065021e02e46ca8f531b26021c0fd8d9103f2101c19e823b028e360c6c58d9b1f7a0b7c171827b0b3a36346be81ad1ec107ee05c93c483f302e46ca8071021e07e46cc841710d6037c6c38147045507e6203808701723654008939d056e346c0a38d9b04f61eac35288a50b3a00f47de8d828173004415b8d1b184a07ec6c88401017216742d985b70b5a366c13d861d03f2085411d8d831b161cec16f82e30c16363416d8d7d0d2619740d68d990d4e13e46c94215a73a0adc68d879b000e1e6439b8715054d07e630e8401056e346c9ce86b30d761cbc3aa8e5e817307ec6c88011053e0adc68d810f1f7a360c01e823b0f361ae438a93b3046607e48bf407784ea0a9a008cd89002201dc6ca80b91b0a0a2c0fdc5b903f502e603b8d951b120044039810f048a02e420283ff1b36364c147808f01bd02e615582151b0e09f404282b71a3601dc6ca85bd1b1202e4032821a8557091410a8d8703da362c6c4801100e602e408780bd0e020a3419380df1f0a0b040478d9b0c36364c2ea870a848b08546c381ed04fa0adc68d8d8b00ee36542de8d89002201941fe84210836108c6cc8d931b3609149ef81af1af9091604286d10e12487210ac2b71a3608546c582371b0601dc6ca85bd1b1200440398065021e3eec18682bb0842106c211861b065a0c9c6cc8d931b3636046c68087050a068c764421580ee36542de8d89002201cc05c810f1b1609147dd821507fa108420d84231b0636646c98d9b03d2021c8d682851e720af47a442459b1601dc6ca85bd1b12004403980b9056e346c032810f1b0e021413e87330dee3ce4155824501be0ff421086d11b320af69ef919b1af909166c3808f105609146c942ab9b0e02142de82b71a360194147828d1b363634380931c848b16c4115cd9b0baa20ba10ac0771b2a36240088073056e346c0878fbb061a085420d861b1b1e364c114c03f18e501de6c483a50023004411482b71a360ed403b4229802218dc1148e531b0908a66c880110c6e0eb46c78339028e366c20780b9056e346c032838b04523d7c12282ab058236346c0828901d608aa155c0110c6e0adc68d810f184a08dc15e83df1b0508a620793470ec207b46c188e91b0d00461558d9101720adc68d810f1b2a16f420080111b263e9c7af87510452361c0468fbb1f6236141c984f30c3618b42198d9b21f60a143788215046e360a1c9c06f1afa0adc68d83930d4e0a0c3a14393834206b41c942299b2202e415b8d1b1b2a00446c98fa70e6e3ce411491971b0908a66c880b9056e346c6ca80111b263e9c398873d0556043c11487af1b3500466c88d9508020adc68d85bd05560194087808f1f623614008841509e6361c1608f851b160a346cd8d8d0e02102a279c10f23b63eea20ac2ab021e023c7d88d851b2202e420a8d9b09e642fc6c344f388020adc68d85bd00ca362c1938d8d0e024eec37b9196882b100415b8d1b0b7a019414286f1046e360c6c5832d064e36046c681a3061a361c205d3bb0dee1e82186c28927ad0046155810f011e3ec46c28d951b220adc68d862d1b360a1437882371b06004415a8ff51dfd00463168d9b1b2a18cc6128691056e346c14286f1046e360c15d8d87002213cc6cc42bb851246ea155cd9101720374205868f05760c347c28f970582366c6ca861b05564e5c6c242ab87fa0adc68d82850de208dc6c182551b0e00440f682aa861b0aec1fe80b9056e346c1868d85274e3604075872b1b2a1b9c6cd8425083e10546cc8d931ebe021c7558743a75e3632373c2b71a360a1437882371b06362c12a83271b0e1c0400886a70dcd1cae15b8d1b274e360407583fd01ba035c06880650012043c0a38fcf08263efc6cd8d991b26069404386cd1ebe445c3cf849103f91bc615b8d1b0b7a1f7a20ac2b71a36051c20f872b1b290c3615d82b501ba442415b86d51a350aee05c80dd20460afc6cd82b71a3618dc6ca861b057610546c28d8b065a0c346c04415856e346c1fe82851b160cb41938d811b1a068c3538d93083a36643e086930ea61da4305440b81ba30948f783fd01ba0adc68d80651fe6) (ReplayFast.packedGroup 6 0x17cc70391728d93457430f41fb8bf207ea352c57b22011a7e08281e28d370bc4179829710b118a671b8e0502ae3582304c5f90c11189e2b683828c4b135c2638a6d1e261504544460b880210ca2dec4db1e2116d626792ea8b5b084c10b85e51f110c962538e4e85b3109428781c5032e0c940cd85bd0b5a0b64705808b1dfe198c08b8e3908a6042a16cc5bd0b5a07142878197064a066c08b808b084a13ec2db86910cf216d432e82d91086382a304c7a90d3516f6287819b23b2143c8fd86908b7713a409d45b7884a4c4a2daca81209e013c313862902150c9614d81c50a1e065c0bb83248b5b3e7480945ab85ca161477e91988b5305fc0df8500816303e4058452d8be63eaa27fc409078113e63cd8401120913ce02d8057033112e61ac92de893f3f6c9898304883703e420cc055015910560bb91bd1c96065a205c5351bcd0f7e1ef840b1a9a08dc71a440b847608d46a543df9c5e352411c8e2c878719bc92a849f20861f440a88dfe875310b430f43938efa1c648ba858a87231e5c8628317023a449c17b438386b216221bdc37b23fd0d9e31e847a861b17ac13842e58062007c09a42bd825e2672155d2050556136426d8b80857713649a642aba40a0aac5dd42b788860792155d20509ae2e2a153c1dd020a0cba14cce111bb6054c6b7425183664b82127cddd049e36c40b08d3c849f056c0aa8d2a848b3b7429f42418ca6196c178422b84f63d52112c2b5065d07f632f86751e26269c178832f109a4bf472741fb8ada1e9a0fccdb51c85051e164814683db17a42cd416d86a60efc7c34167899646d20a3d0ad1556493c95e410f838a14fa084c5eb22a902f632c865105dd02e603193188027100c0d88778802304e48e0400b81f6015c0578ec31e9d002607886e8800b03cc8144001802635f415b8d1b279600440828d891eb2000400484031b3200146c88013056e346c2dd93b68013004c6be8741002100160098d7d00220adc200816c800300146c2939b000100160028d8303d202e481580051b060adc68d803d017202f2002c0b9002635f400880c5056e346c00481571b0243b400586b30436363c00286fd0dee1ce40848085010e361c9a98d9282130adc68d8011002635f40ab8d8121da086c6c790f301c2019436681ed073a36447ff879a800b02e400880131afa0adc68d81571b0243b400586b304460adc68d80050f35002e00082b71a36004c6be81571b0202e400880e100ca00246128f4500161de40d382231e6a35fc0f38d87221e093c0c2825d0d21002e00582228173004c6be8011056e346c11c93cd1b1100066c680010172361205ec01101c201ea05cc0b9010635fc0438d93010a361c61291271b1616b433c82db09fe197205cc0131afa06b400880e101920adc68d80650ef21b343598f5f021202e405e8d891b1e086c11d8d8323463ef46c8859d0485042600880e1056e346c0328d9521da04246c083f51b1102f60098d7d035a0adc68d801101c203140618009184a02e46c48d8b05b60b9405e8d83007a08ec45240bd83e221c205cc011056e1b5c68d4001802635f46c681ad0022038415b8d1b02ae36040828d89047207ec000800b2056483a03cc4e705f5004e00880e1056e346c03284b90922004c0828d8100f21cbc05c81630daa362c6cb8d8505c212ac6c68d9103460a0c91940b98022004c0848d950972100420193c71b2102de2a3852c80f34e843a686b30022004c0828d81056e346c03c82371b06362c05b81631b2d02de0088013020a36040848d95097203840658009021e309425584a3095a129c0b38d9103ee366420090db0a8e10c46c783cf23123f5a03cc011002604146c081091b2a12e424882b71a36058c6cb84ab094e36446cc8401034a01e414185aa802712e40098d91096a36642558d97056e346c6c48fc91b0a08e400880e10b521d4405b8d950806150c2188435073e43ec30e8d8f1b26366c10d85b1075102de25c80131b2212ac6cb82b71a36004408380b6802736247e48d8504ee0adc68d82390972124405c86b30e5e3d1405e8147044a004c1c640bd8972124405c86b30e5e36247e48d8504ee0adc68d82391e8a365420083890026088a05cc2b71a3636247e48d85047212e4248801101c203140618009184a19ec05c8d990962129c6cb860900f6360c01f81fd03ee21c46c740b984ee0adc68d82390022103403c81a51b0243b43cd86d9000e40c437e40798022038415b8d1b00ca0e440a38d95200200043cd401180f2364405e801108424e3c6cc4011817a07e46ca80791b2201cc05c8d8500220adc68d810f045635f40d681a7035e36346bf8d9921be022c8098d871b3618743e2422b897202f403c8d91056e346c1158d7d035e16ec6cc422b8456363403c8d91056e346c25585b4845702f403c8d91035a06c438340bd83f2365405e80110172361413b82b71a3608e49ce822b1b1e00fc10d88a50d66002c7a28222845701e41cf8d90843700fc3cd41fd85ba362a0fcc07927d502f615b8d1b03f243cc03c8d91017a366420193e0817b01e46c8839d094a363c9f082b71a3600fc05e80791b22004405c8d8504720ffc3cd8d930d66106470d41f980f23644004810f029e12d43718d9883db00240878491028a07f20a3c5a3028d01e603c8d9503da051e0a38d9a83db)) (q (ReplayFast.packedGroup 6 0x1bc03687d70fe6316c11c8c048fe7055c0a88c02804f01e41278023002e009c196825904ca43143f0905b0276185623084e9117e034e1d68568804f009c2f580d7079a17a403c876901aa01cc03885d30cf2034c0eb8333061e18542e086570ad641348e7851d0fe624b4484893111ba248c104866f25491fce8ef88e3121a19ac7f2459f80e201b41ef806f1a76167c69782351b59034e2f480710ba619e42f5807901a6031401180170ffa02b43f987f904d215bc1048f19248624548c19187098e474a3b4c017004a419440f424f934e349412786910bd223ea127cd250a2a093c3b44d2581aa0314038806d002e009415f82111891269e038806f0c9e192417948fb91f6035c06a807300e218549a485d291431984395424f804a005c832806f00da008c09a82172382093c2f490408ed31da4036807100f201bc011801705da0cac09a91c0913b01c40368dc31a4a08e46e2489580f2005c037806d049e008c44a81f8913301e4062801720b6483480f80ae912b075c09a48938a162252446cd39046a34da441cf450d66483a43fc5e9206920a62e4882890bf19a42f88752861b02a4186475d8eba15b4898481180e601c403789a72139121624292dc8af3139c277822080f315e403c80d5018a01c40368017004a217c44e85cf10220b0410b8c4890bf217c4498579113201e4038806f21fe1ed475a82ed061e453c450485f8af203540628017004a171440882c1042e01e43b4c07100da31222bcc5790b92224a2bcc07900e601c42bc876910be399472885a31cd9217e2e691c910211e9e22786388ed3005c0128ecc8af301bc03c807110be15e2339c56d258915e62f78edf1d6e22822bbc5f10c3d01e603c88a083f715dc2bc40799e0a07ec3398ee500f2220a339c22100e601bc87791d70a3a38cc3d3867283f707ec782876905f51f9611d8d628ed3186c06b80d500e601bc2e584ef1126185c43f866d0bf2220c7568e1d093a1da20fdcf05098e21fc44181fb0fc91da62e7888d0ed2204243fc07300de43bc8eb851d0f4e22742e585cf1022224c3cf888c8f4f1e9c92f88928f4f01cc03887a724e507ee7828f0f03f6134c44e41fb8a2a131c2e585611126109c266887f0b9e22340fd835321753c3e2638f050a3a134c44e85cb1126492c3e5877d099a21fc85d85cf06a635944464f059132174417d4ee58922088276fc5d111393b6e28893769db3414c08e81bb230d175e2eb861e9daf0f4c04b4ed38d1a15826cfc081010e367a766c5cd042d00a62a380289d93103c1c74ec38baa361a750c3ff07a610c472fcf730129396e2748511091d394e758848c8e3f0ce4370c06b081e3d8218ac1a9062a1c7c370816a8b6b19ac2da4e3b8cba11be237846d00691ebe3d78e3a9c97014476880c91e8e3ef2724c4cb09aa28aa721c4050c3a10d271ac1151eda053a710c569037215821b3c75906cd37c6334907c9bdf015c10b4d4797ae2f0428f8bf0833f351c0cf81a71be1351e7108dee9a67486c6a381a11a6538be03d8d5300760002716c41f079938966c28e19a0d641222a7c08d0a9d0bfe0418fac80530ffc07980291f29048e0de82ff024516362b682090b19175e1e885d69c2f0ccc4a7491f880a247a5f3cbb509ae2f9a383c08504ea1b32380c7070e011d2e1ac874b0705382e1fb90a307e1211e17288469c0f0ee41fd4dff885a188a6fcc4df0271377609491489a4305646904db58466449c14582689b6304bc4d041278296049a6d4c241052e269a6cdc45f117d366616082689b2f17e41d44d959d6a443234dc6590d352f965f284d71761364e141827f1ce136461dc86389b1f1954327865b278536362d48506862706c418946e98cda1ba21c8c2cd0721362e337925491a3198c4684bff805e2ffa21cc58708711a662c38698800706a40014d89880e41a26c3c3d11da53616200900c9b07095c9574d818a124d926bfc0891f6935f615a8dfc9aa700e485c491b8826246a43bc49310ed352e26f8f1c804300b40104bf78cfa2fda6a0c5e51bf134f628590988837062c20d4d2b88be471a07ec0fd26b1346e036934498e7119c82a4c25859a4c1a1fac0f107e92ffe00d930a97fb4764348415582aa354a010c01900412fe6286930e97ef199c80b4bf585964a3a181c5e306050d2619f834909192fce07c906e97c3016c7874261826a04e402e90ba801709840054bbb88120f442a388a715261f0a5c0c5130ad10c4e1438312934f194c916490583621a4c8a348e9826604c4540447586b2135423a4871a1361a12435c29f084e188a426c51d1189210e2b6927f24c20e0a417c5e5206920ae9b981728d3b4f0c13445798ada15e434e47ed8b0e174a3e9c5e5056a16b46fc410b813a042a3d7c61d1c891eae276884e8f531a1c7204245837209123d3c5ef1fa91546846908f084e15423d0c22f04051e7e33687698bf223bc92547618a2a40548574753a1f21a023a1c5151e091d0627492028e7717a43308efa8e5717a42ef41458a2a4d420a1c14502863d02389c359236a49842c4470b9c921402384c5090ac11c1e3838bf50c022fe2383c5f30bf22fca380cbf717fe17c45fe46f59c8a385c0ab8d748de308d407391568cef19dc26046e98aea18042d346e7834a068c3e3453d8a7a379a371c44f09e11b5e26c8b8c8dab) (q (ReplayFast.packedGroup 6 0x3ac608a93b49ca7449c7294ead90724cda736c0350afa4712612c2c9219d298682690d118492566530817312b139ae26c84db172929964ae817314c91c667ba856908a23e92341c6830f6e1d6438c8e65a4ae0b5a08dc11b25b9397606c80c7057d394e72982329c930c144e84d639c92358a5b2c4d509962d92729c28b04d52b3e56784cf15a138ee1ed826c9c67113421d80de9707134c26c8b82970b13642698b849c570d9440e4e1da24e3ef41354859848221626e6c665083a370a6e3c5ab1f3514f6233853c9b8b349c09a4dc388c2142c6c681170a0d36fe06392d49b5f1e5c0bd91869b5b3d7c9dd4d9b8cc6118432e4d81887e114c06f4d678a021a3432e4aa995522e3a6b1ca1b099e28726abc3210646037a6a2c53f037e141a46dc5190cae236c2444d439c22055c6b74579859215e269dc26b1bde09b269cd1a1079934de1578dbe9a53052c09a4d27a2ee122236bc4d30dad34961df8d3c98e70d9401a41d98b7a076406f4c258a6245b22bcc579060d2f861648be1060d2ff629985011b0245c41e5927c97c3393c17b4ad3826200d2541c27900252a06612931a934f0c7c06f49318252446a496c4dd1b35248e054851b032d03162f980c48ec3075c8a187610289211e4238a6a921b0ae47844909905e05ca3c3c77b0f0e3eaa463c45f118d23f6853856890d721ac44048fb84d609bc475c0fb058123a60fb8ad283b307642b44017802e394a2a7c0170a9d238e00b8e3a88df005c23748dd802e2f8246dc01711d11d8600b87609197005c54048c7802e2a0a44ec0171ea5226600b8d44801f005c0074895802e4642446c01726d1221e00b8e5c90e7005c9b3457d802e15f2431c0171b5d212e00b8e2a908b005c95d4839802e4d0241ac017118d20ce00b926c905b005c8954829802e31ca413c0171a85207e00b8f02903b005c9764455802e1152408c01725f510de00b8436901b005c9544809802e4ab2403c01710890dde00b83768b1f005c2c74803802e3eea3fec017220d1fe600b90de8fc3005c47e47dd802e3ee23edc01720e91f4e00b90948f8f005c7e647ad802e404a3b9c0171dfd037e00b80de8b7b005c75c4035802e00d22cfc0171d6115e672782f0897b3b3c21c4221a08e1412103c641070507ae16987b081af0d6423a863b0c7a371c2c440d59012428205cc4d901710316356932b0c4102e6404925080f31eb41d44071836606040ed406f8836062c09a813902363c8a021c04303d6024c7b888da80c70cac9d44027822a053a012d305029d005e012807905f2005a012c027112a0092013c579002d009600b84bd0a3a221c110402386720d7a00bc063004e01e4038806f002e0cb405c4017804a005c40e8079106a3b6c419882d1abe20e200bc0c50046005c238813a818b01e403180c51aae075c2cf40c580c6009c03c807100de0c9c062859f01ae193c17b40c5804e018c32485090d2218cc06a80c5004e0afc031864901ae195403c83270d22096418287e081af01e406a80c50a2a416c44c80d70d21018e0128063040d02e619582ec804f009c1da859f0172009441a807903ae0514199851d061e477c41c459f804a1f6a013c025100e009c33085e9101a167c2ef8062804f00940138079100e209c2de88331052179484690ff0bde1edc475882c8b7b009430d85bd0ba51da63568d770c3d16f633c82078b3e203205cc0b90441009e41a8025804e018c1108025004e1da428782068b3f01e4038806f05920c5c17b4025804a009c0318d67044108467188e6b0a8e399a039c235181901b66a78d730a8e35ba012c027044201b41088023002e04dc03c807300e201bc33d8811213a196c8c182f7064e00942cf421180da009c33d82078a3a38cc26387fd00e201bc40187c70fc20c3c8db406d80da13dc03c406d90e601b40e38027040e136c3b988cb0b7a1efc3bb854d0ee608444654773804e21cc036820709b6071c3e987730a991f4e03c807300e201bc28e8221102219ec84e832923e11da6039806f22390846013851d00e601bc431846700c61312012c017004a1da410840d784ca0afa036c017004604ec013806301ae1f4c3b4819b00e201bc03687dd0b3e0f7c3eb815102ba22323eec07900e201bc13286910c9e3dfc4d347d380f2005c011813b01aa031401282bf0422167c1998079062e46e206bc19b018a01bc0368017004a178410b80d7109602bc2f1869118f2302c0ab8c5881af01e4038806d056a17941ef87f90d21009e03c807100da009c06b82b50bca3d6c3e9876917fa1a442cf918303ae207a3e9c0790b9a031400b85150a2602b43e940d78a12035c013459f80e201b444e859f1a4e08d4694459f846e08ec6e640d781ae167c00b8023026a009410885cd0c66212c81c918318821a422cfc0170046035c09a802504221734425889d2306093e274908081af113c03c80d701aa01c40378023002e075c76d813b11321a2c3278649134e0bdc1938fa10c71009e2848027049e1f740948025002e084406a80c5057e01e40eb83330b3e0c5c27491b8849f009400b821101aa031415f80230fba237409d824e91bb01e40eb8614849f01c4036807903ae0f7c062801720b622743fc80af1fe2212a013c079049e01c4037806d0ed2009c348864f0c92476417b8329064e207e1ef87f980e2) (ReplayFast.packedGroup 6 0x1862e280010b9a1a143de86ad1286026c14f80610e560dde16490c5224e4904128c67b1ca9018614f80010d0a1ef43568943114204e4395936f218a1e5c12582511b06254c0be857d06ee0eec03042518bd21984164936f218a1e5c7eb824b0d2205f40bd84f506ee20e42cd86511b5e0e5c8b6409b865e00042e688a10bd209ac893915104e219f412884f10cf6254c32c82f7029605342be809b2225250e4e389cb136227046cb898c91431a143db8791129a43144ae895b047e4acc4ac42518b9a1a143db879104a217a4138826b0b2e08fc89387e5128e2514959894284a300044a682c90f2e3f5c49987e504a20cca395c96912e237fc3108f1b258d000600084c724061caa42fc96f12e21d06968885f17511cae4508ff500031d04330872b0001254e1d781ec83b3199c33489c4800317344a980010b9a25349b790c505124a9c72e850903b10006330872b0b9a00044a9c4e30cc2403c4ae895312b6253434290c50f6e08fc6f8875922a644f44d240018cc21cac0004dc583da15fc98f400186fe17342e2894d065e0ccc34282c9218a3f5c0e380b10f7e08fc36e813912ba256c6f89153000237646e48dd102ca039c113437f862e25321b5c37f06d63e7209fcdc5210242ec1a0813ea03314443cb8461244a349c9374a5794d243dc52b4d3d85920c5c9458d3d0ca224ba69ec2c9062e431477b8e548a7f14fc1e68d3ca02f382405e5015836a0bb2809d3711c06140a807c57b201e25323d0c2cb0f41403e33c82c9062e43143cb8ef722f23b6676c9338a01714fc89084250c7140263de86ad14af05cc52b8a64a00f0c5c98f5001a4ba4ed417640d3875e034a7aac23f1be1295e52e895914c63d5452b4fff83ae14545ff4ffb898e42ea7fac4d912a523ee0df80de845b449c11688fa9fe7232420c80c904a53f5e89392b09f9f449c3f24fcda20a0c9c1824fcb8a12140a6ccc43707f5033e04680890186033c6cc402d805600b42c24fc9888a0ef27e3cfd91fa609b27e2c2591ed51e1e3c391449f7f07dc81f4fbb95e62b6c2648ae69f7313cc96147058bca1c127dacb93085a2d72501ca0513fa280c06b89fe88eb27ac4f7847513d13b9626d8ee49dbf250449f893b01ae24e26f9c4db1dbd358e156832d16db16f42b44b6996d22db25cfd277173d28ae26d84d3145528f66b18a3d146613245134b6989922da26dccfb1066501e603c93789b6749a492681969a5b36cc6964d4d91260ebc84047d78fae36e46a681531be5395672a83069ee3023c06184451c153c5e335866917792f4e2b685a687e33dc41f84acf959e132c26a8ade8a97152c29191f88e071c0c310440b8816037a5c4cb8917a511be8af846f0a053a8e3b6858a975f468447b48e191c245ec8c648f98192032c30b48e3803e00cc04788e291c32ecc78b8bae91934d3c13548b39166232447c84c911c114f698a8502879714f41e588289ceb195432d84c5897e0e9c2624e63846e1f7a72ace4f05d90f2e1e580de9abb0a3415f49e39d02056c70249db93c6276c4ec929513c91f963f28ea31aba08e473147e59cea1f9472a4fb1819203640ee4fada2d24512364c5f30d913eae2f3903a9f43041c22b4a6189c62982710c44f1f9638848494f9d8afa20444974f978efa1e448b992cf0e892fe62308bf90682141a443d0d71196221a5eec6690cce2f7246dc8db2505128620184a0840f081c47a4f95899603527b9c08d011209ba70ac5e91c292d66285929c8e0b40643ee932d01bd0a0683f874520f20a043824b5796b2133c5ab4f719c360ef27b6c37703d92fe6230930d0cc90da62f3836917f123462bd88d09dcf17a49884bff97fe3b9a7b3c26f24d609c27b2c12f12f13c1609981310af9209e11c8f048213220441381089ec304a4449486b90d60c326f4c5f31e3637a4950885790ae187a7acc33909f13d562f883a89ea7433c5a44f5183923cca301c5750c060e1c2d24f4f8b3e092c8d840d181ba0342781cf03129d24362f1890c81af135406b44bd8a3612f2721c0f51c8502de20180b69e7703cc79d427f81e609fa08dc48102353d2628790aa97ff00c45ff4d9f8106367a241c18d090604e20a1c0670285247e03590008de309dc37841fd85f207f2411c06510450d36018834c882b143c20a421584ea0852250c0ef094120d613d891e81a3034441a4f4781d2418a36cc2770db13d0e07893bc800b069400240b7834a02da5d3c40d27b9089e11b822690e74aac4394b85970a2e9a3efc2850fbd3cee200900e84ff069490a41ef84fe07ba6e6c2391231211695588449b8706cc3ed413f9b860f3406d813f1b993cd604f92009e47131c2b482aa8b03075c28a91cd20b50e560b98a5e86a316041ca836308da0d42298c4e30a613c76490907f120d14c6233853122f92e2626984d91711223628685eb07f60fc405380a1078e207c4464f0f9f863aba784c4df09153c1613b8dea802f04d401a8365002d2ede8b188928a0b05ec5db85050cb6493a5dbc17b0a0d2aa65db8aa8975313645d44bdd975213545ee4f0382e62952482c41112093bfe02d80349dcb13644ca4edf89a62b7a76dc359162d38ee71d826a9d9b03e41364d25a54242d428e8d249b8b370c8404847908e37148404eb98bd640ea463c663118d211e0be851108c219942838533108d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40eb857f06321f9410589f51abe27da2bfc47f03ae02f479487b70efa15fc42b8943040e25824a1c9431446357c51249438412451456b48578afe11fc0eb80bd00021f9657c8d5f15ed102e8a1851517fa102a3adc819041245141c9812f16b915fe7ff847e88eb0c5c7b544418a2a1a44137864f06160c140c38327271a325205ec47f02de20bc05e857f08fe05bc2208f290f6e1df4333874110be11d23a0cf290f6e199c10384750eb62b5a382cb93248e28722bfc16f08fe20bc0b78d411fb202f423f85e5241611048998d7d056a000433e84a913e244543f284f10e0a172414a8fdb048e20a229fcc1f19b208ec65040bd88fe05bc2f280bc88ff14fc23f8f290f6e1df42bf894312a6215c79487bd0d5a1d044ae457f8a7e11fc79487bd0d5a00042bf898a92bb24fc960894492873ca43db877d00023b7c10491450b22266c1ac898c8a7f11fc0b780011afa35044a1853f12d5250e12483170f2e423c76e8dc28a7f24d410489550b9225b223fcf290f6e1df4000894308fe14fc4b5895d12c3206442fc209228a2b2223fc85f08fd215e40c8209228a263240ccf290f6a3ad43de86ad0cce28545098819102a22a496886b10be6215a4aecf290f7a1ab43db87910cce254c1058db71289254e33389470eb6271a23fc9431e521edc3be847f12a624e410491451ede0e4a4a9c94308fe3ca43db877d040e24ec923899a840f1df4103447f8002262c00091851e521ef435687b70f221d644cb89bb09b211fc23d86410bae26e229fc96b12ca3ca43db877d12ce24d491e83590a7d250e0b785e51afa35044a1895312ba3d6c3338ac109b204bc341820913d125764a9816f1afa35044a185e51eb602e44b3495382de35f46a08943000225aa4a1c2b50bca092418b8797211e06cc3ed8509048e4774299864d0a010c6681a83171f8a4312172c51509c60b946b183191ed523d65ef8b7901ae2eaa382c6390b920ed47e744419afa0ad47b5830f05260c7c8ef87050a3a11048b845d78be6175a40bcaeb25822bda2bfc9af13764b044dc416f8afe05bc1bbca6902e625820b7c57f102e23d44a18a69062e43143cb816f1ed60a241bb49438afe258247aca7f24f62a2c1ac85910f061d7c26c847986b211e406a457f902e15fc47a874111411cee104873a91eb1d04499473b87261cec2c8420b8efa08241c985910252082a450c4f713a1217e27490188aff205c0008f290f6e1df42bf8209228a0e4c0978a86902f00044ab84f714bd1d0679487b704120e4c0948d4c8e770d4c7b0469b825246f22bfcf290f6e27743be89d513ae081e1ac82068a7f190447a45378732138c33b44f586b21642116d36d0711082e1a98e5a817b05dc75491410a3a193c8814061889e14248b240018b8a0004773806081372d347a98b528003026c0008f028137018428a80010cfa026c1b984e91e4e4a7446c813302620bec32986570cb63a9c0f68ef7017a082c1208da9260602bc6d9420b96724ed42b140bd8a2a0084945937b06160c840c08b6c8137018439d800114aa026c2638061000219f40108b190cf6145417d928b06460c842de85690ac214dc3e9409b8b9a0004330867d0e821a6c2f4820b03da1964328857f045a0bec29f84f5017a4c6c0a4809a84171a6c000867d0b9a17a42c383af07660eb417d8e691ae23a7c1058e81045b08b4729469b8d361d0603085150002198440b87408ea703a47504741859229f434287b51d6a1edc3c88a77219e29d234dc00114a904fe230850b210204fc85d8d270d3604d2395c0551fe5018603080011311018600080608d37142c2bec17d17f114fe17d837e80c3018479444f59ca619ec1bf80bd0382026e98f8f7904d501863db87b50f223ad44c1898912c630944c040018b8a0004030887f01350dde28c81d7228613a45b6409b80c20dcc0009239246e05cc6f980610b9a00041b992370135076632b8f05223501860308ee700010186030831f062e0c7400085cd03b20ddc567809a86ef0c5c18f831d061e00048a185bd22e214748ef8a6883b30764172d1430b7a3afa030c2e500020ddc2e6829f0cfa13dc0308b890e82159a030cbf70cfe1ef435687b70eb229a403084f50c423c6c2fc8aa289eb48fc548437785ca0a7c00085cd14c2026c5ee8e6b09ea1d4a172c0011ed617340ecc763013705cc52b406191c2188456c40018b8a00041b98061062e0c74330809b064e0ddc2f482b303da382432b86590ca215fc9e193351192106400d8d4b2635026e000837300c20c5c29f894c8003018404d832b053e0c5c00085cd10be076433f87bd0d5a25c44b789690c42357c6ff92c681370b9400085cd01363fd229fc5e91b8a09aa1bfc6570d350dde1bf806085cb01842e683170d0a1edc3c8894d0bd209c41358597047e4c7c88a857f12a61f944b8896f256627ca030c06106e6171417283770afa34f44a6437780c2385403083730b9a00041728e5d254e25341648fcd217600cc26f853e85cb01842e280010e560b941bb472b80c20dcc0008661129a17a413581ed0cae19446dc93c285cb0dcc2e282c90f2e3f5c85d84df1c9e0bdc32986510b361a3c199848d1dba06cc172853e8afb17a480b81ec89eb1364470406180023b94030409b97ba1a043de86ad0f6e1e442f48e6b057609ac11f92b31285) (ReplayFast.packedGroup 6 0x5566978dab084205540af8d34884336ac6908d2286970ef42b0842106950b0606382c0915f03747d448ab869e49f2440c69f01b221c608282c090c7179c75d485f9b7a35440a98df690b319d434448578822103c74d484da34a375a423c2c91c9e4a02418c2cd1e01180e32986028f3b1e742e046cf884a1b3a416ce7b081a3a0a3b0c4c70ec20aaa10ac24b042920662768f12854f0a9c19841e18cae07842cf48179d9a38ea395c67b0e55049e16681268fcb0dcc46c47b18cea48ea36ace030779183630683308baf07c42eb46338c66174a2edc6790bb505b636a816d1aa9088628682208f4308244f0475ba6363cbc7de82f101b2053a3a0d261247d1cfe32d82cb059a349c244858302691cee33a865f10b20bb218fc31f029a0bb2306d0150c190f7630083dd219a1e1a395c2cd265d09060a681b904824272392c0251dfa053a0fec2c9062e07f43cb470584da09c40f990068d37137c2c1863b82660dd488d460da5724ad229ece4f0a79180e32b865b150117f65bf8359176917de0ff88c88beb2d945ab45dba31e045498d446b8592221a093c46b024d175e97c91250c7116d618b92408b0738ac43140a58a360294494457f89b24afa2b5c3a70b81152e1d783b5110114e60b98a628a5f31fc62f8157182512a608a92d888ff151c54a44798066176a23ac4db09b22b42237c267244511761098014888317bc7cb442f8bd60ad447385ef088a4232214c24901bd105611285c91ab244cc0db8fb11dba360430c908c87bb3a246ca877a81af0054000897f002a035c4bb435b8e563d9a06bc01512c60b2406b897b0cd60f744c1841512fa133c8ad867f06b626243da8eb50f6e1e44267851f1ed23bbc39f830f219641e220ac3dd12f2258c05ec4e901790f763358f9481af00541ee898912c60b244be80d712f224bc2b5866724f23b021eec015130626243338dcb06a60d64496897887970d6423e4319899628a2172c50f08dd0b4e2858bf8850319c430141678472059a10ac5830f41082e0618eac840f0a1c482416f81e64eb2031c28d00c501be02a806e82cf100448c414581da0852005c993001502f6230850b108d01262788ce8802b00040248145040e02f40b78015143222bc5b78b7b041215bc2da8955122a059c5b58b77098e236a00ac01513f6059e1048b0702ce2bd200ac909002a20ec41b8a3f149e294426d842d0d0a48c43de87bf0d5a1ddc1d486af26f217dc2fa81a51ea1005610480150ade451448a8ec10f0a131c31f871d05ae04a48404015921208244aa8be317f6249c495842d1e32136c3428915246204ac09687bd0c7615c42b982a10d5a3bc400a83a90e4a18320b7cafd16ea2f6c4848bf109b61a143df87770afd02f61038145009205bc27b80bc82df01240a2820702de00045228b751216243c5f68bdb1742135434287b70f7a1efc3ac86ad0eee2bf41058bf1075237fc35793790bee17d415181a5123a14ba105c001122217946be8d412416092c12480a3123a2f141e5882c840f0514024894b000226fc10489b51396059e2b784db12290516024816f0502051418c89fb050205140b78319041601241048b070ade3c6448a81292292134c5744145809205144fd81450502082c0248acd0412081c56e41458502450c105804902de0b4c50c8a29149e45bc3c1875f02ce11e451a84c70ec2051429c82e485a70a04105820903ae1a6c78c420786b2081c43885910f6e131c3c286810e861c7431f842705ae0f74094809120b50a0610580490502252c10489cb0ade3c6476081290cd645244d64281841601244c880b91341082e024800115fa01240b7820b03ae11d4140844104ca05dc89b428188ea075c20a420b800226fa05ecacd15ea035c56e404980023ca43db877d017a082c02482d308520a044b08f290f7a1ab43db877d0e824b0439d89f485033ca43db877d13ee0a043a0885e88533ca43db877d13de0d569238aee85a72be45628f290f7a1ab440b42819e521edc3be873b13ed012610580bd08fe3ca43db877d0cce00042148471085e0a0440c82091fca45142c883930ae215cc45688ab009204ac77a42819e521ef435687b70f221df433384a90ade372c8a28fe506a60d542eb835b147620c416984db24721ec4518851f08ba3bc41e8828089533ca43df87770952152c2bfd139118a14747018ffb0d5d152e79487b70efa1cec51c44a99e521edc3be873b149510be79487b51d6a10bc5b9854b16e110be79487bf0eee1ed475a842f0952152e42692a089533ca43df877717ae241c481857f09b6477c7ea854b0a9a0a1c37381c920c110be5f58bd509b621343574429817a11fc1058f290f6e1df4214875b1e521ef435687b70efa199c1038705085e3ca43db877d040e1c143da8eb50f7a1ab43338a2311ea230c4608fb504123f9426d8dff0bfa0ea47788591072615c42b9827b054614941ad812b1e8110be2b792c1152d10a679487b51d6a1edc3ac8001095210a45b98b7116b64a84698851d25e510a62548f290f7e1ddc3da8eb50f7a1ab43db87910eb2199c3f2894310ae22a42f992d125824a8484b861f04f223940d88429085e48fc973485789522f5c2bf88570a99250e5f58bd526f2215e0e388518a1e2ffa3f2cb8f173a4b045cd457f8a3a21446a3420b817a11fc79487b702de)) (q (ReplayFast.packedGroup 6 0x3fc6b08403067a0f4c76b86bd0e4e0f02002ce83092a39ec0068da3000a38dc07f82eb85d61d4c73e42eb81fe35840818e7f0806038417584310e9e1afc04b42eb820639fc0658029879e0f5c9518e78800b020403581031cfe100c07081a500520014366874d05d610c46b083d701330ecc73c40298052040c73f84030b6a35840808e7304ea39c42d7874f0e7a1afc04c8e7d067a0f4c1e04099820639fc0708099079e0f5c1f145af820639fc0708cab086210d41e783d30c3616bc73e45b58052040c73f840301c20bac3a88431079e0f4c1eb8e7d07c739e41a08e2c85d701d40e381031cfe031c7af81630c5205747408dcf022a009c2488d85016f121473c40299d0a00a473981011ac2041471b806b020639fc06382eb0b6a1f043a8874d07c61d9430380b70c52057424889d28b6b00a473981051c6e06940808d61020639fc20185fb0bfe0f8c3b3852a87c7031c7af8ec90db61244702815d13a50bae6b08e37034a02040818e7f0806038406386cd1ebe058c74083af0b6900a6040806b020639fc20180e119560a7c13d861d1c8605bc3a8874f0e9a38dc35b86bf0ef2004c17f80ff0c2606bc73b8e231ac21d4c70280391cfa047404a83d71c9e39e4175846703ee2262006c4951cf601ac74181031cfe03ec07c8e731c6e003473e808700523a1413d861d02dd00a673e833d01f238dc07d8e7301ee358403581031cfe3a0c2f7802907c639e2014c403007e236c1e890a90ea21d3c014823b0e5a1cf413a83610f0e361a1f1ce7d067a03e471b81a501f639cc03581031cfe100c07083e31ce21c1c7af838909261daa1f1ce7d01f603dc6b081031cfe03241f1861304b64212309cd6118924ec472843e3820639fc20180e10196032435986bb0e5e1d547d384350b3a186c309400d81f639cc0818e7f0806038400686b30d761cbc3aa83e30862390c19b83cf1c5a3a12006c0f91c6e069407d8e7300d6040c73f840301c232ac0068431086a390c1e7861b1d0a16bc73887070f323d7c1f145afa31638b491485af11c51e6607c8e3701ee358419c81631cf21dae1d78e8087c7040c73f80fb1ce6390c742840301c210d430d80f71ac21e642ce88f8801b03e471b80f700d6040c73f840301c21d443a68f5f07c6001417f800d0c52388c1c4849f8922393a1f1c0fb1ce603dc6b081031cfe032c13d82751d0a39c41f183cd00660cdc84487990b3a127a1f1c0fb1ce609d4738827b1d0a03dc6b0810307c639fa24ac1031cfe3a0c201849510a639f41a388a71b4603dc07d8d611ce609ec13a876b1d0a39c43a88e2d0d6e0f8e05083e3210e39e4624821a914f3a0c0818e7f0806289436387550ed639cc08281011c6e229c6b04a259d0612544298e7d068e030c5128d61020203fc7398e3704f609d47428e711c5a0f3c46f88850a1a39446e7912903e63bfa512c8531cfa289473981051c6e229e453815d1b9d28961a3827b1d0a38b41e7809693c3058c74048a79c6e01d406389e090a7040c73f840310a61d3c39e88a693c3058c3148e810956009a453c1031cfe229c5124853820639fc070843107a2289224ac1031cfe3a0c20184951b4603dc07d80f91ce61dac6b080651c6e040c73f840301c21d3417f81630c52388c4298e808ed7040c73f80e1086a390c30d8e850b6223e224ac1031cfe3a0c20180e1010227847028067035e1de4369874d0ed610c41eb8e790a5212541cec39d1d0127860818e7f1d06100c07080cb0192030c4f08e3701fe3cac6b0806500721d4c73e834714760bfc7118a4f146242a2527cd610186312408e8cab1c9e19ec25584b31d022374525c1611b9d28ee0818e7f01c21d342188a3187ae28961cf8e788ea7358401c81030ea639fa4f0c081020639fc741840313c2289400249e1820639fc070874d08620f5c73c839d1d020e844f04a2580ca0eac6b04a1580ce38124fac0271c0927ce314815d094e3ac46e7410382060ed474045b59ac238dc314815d1b9e009c24884ab0b6a39ea081c103020e38dc4f0c1631ac1275e35f809293ab13f473e49d3804e373a0b6c56f015245ac213816c9397197c41549c59c6647b24e1c705065d26d615e933d22a637c47b747ef90223e3a3e7c51b252104264da8b4a814b17ac21b80a502111c0e0bb830a8d9322a43e786ad0fde4a9438186c8936b26d458049c182e6423c0c291dc936b13dc4e1446f88de084a4d8c51f1f3e362a4c8c33b07aa13fc9778094931718ec56946738cd219cc87f42d99daa0b622dad00d071e3a5c2d18e7883a7074c06f4251862e0b2412885b492f304cc2cf4977a51a2a7a4b2c1c50ff125863308e6c92bb0b247eb8be087bb0b241ee495389fa05e24a1c20f041a00d2496c67505f524a62bf8be6924f2da45b043db81f20f6a3f6c277046a479a378c3d70c15164e2c992348c171b1c3aa86c10e5a3d7c19c82430c160d842ce861b0fd9088e0f482350de209dc11149198336065c08b8e389223274c539490b80be01647b3490984122822483c1c1004d11ae9b7846a920b022404783f68993168c6e644498c9e0c2a1e1c4c90a3e116c1e144418892144c2f184410c71218e330886291eb236c54988a684ab095410948e587ae3b2c12148db87fe0f443e148c39c32090a460c2671f7110868d088f92386185a160c0d90581) (ReplayFast.packedGroup 6 0x2240708665027103860e090dd1bcd022605b8075038e058c74083e302ba373c3148115029e02246d184df25ad0226711882d1cf63a0c0d280eb007204540a784910106019400284851cf240344c887311ebe022473e40b780ea071c0b18e8107c620b40068e83034a05746e78629022a03ac00281bb1c9e3e6407080b71b4503860459195030e355c8c98418816f393c2488e7b022a00e405b8e7d090a39e443083d5117902de0408e4f092206ec08a8065000a121473c900d0e623d7c044c6bf0d9a4124139889d1cfd003603a81c702c63a041f18e83034a05746e78629022a03ac03280051956196c32a8659001a368c040803905ce0b241658e77090a39e40708e7b105a02dc0448e2320a606ec7278d69113a12447128e7e81133a0c0d280eb011102de06c8273004a1b342488f5f2019022673b80391d06019405b80931ce2364c0444093810242247428093050e1bca070c115195612ac0a780cd132239f41a38e1b11ba15ac7289089008639c205bc0b7007240344eb8730801b01d40e381631d020f8c74181a502ba373c31480eb00ca00340dd8055022a0b2c17281348113020c0b583150dca149a006c0550112196432a83e30c5232ac01282e705920b2c3f78491095639dc8ca83371cf620b4711808307123d7c9dd86cd1ce20a1c8448e84800f3df48244005820639fc0038e83000a038407b8da30102046471b80ff020a35847398065007207d42a1800d1d0239ec116811f1c0a09fc8718e230246024c73b8a830d7909fe01c86e50d86024a091c0ff1ac20014091818102a6373a08fc11f09562152116c0071d0600140d781b1076107d608c8e3701fe03dc6d1800705d63a0a08cc0f71b46040c73f80071d06100c00280e1038e151c08c8e7705ce38140e58e790c52056424a41cb87ae4bc48244119800e3a0c0818e7f04fe001c74181a5020639fc2a384030dd61bbc3b287550a561f04349861b209e3a1207bc1031cfe001c7418403000a038407b80fb01f235847398e3700ca151c0d2811905ce39dc13c827f0dd61d9417f8529093e388a08cc0f901ee18a2003c1f5045a39e40818e7f01ee368c0e58005023238dc1e990490d7a1b7c00382e7024638148718e22800f001400386552001072e0fa822d1cf2001400381191c6e0f4c32c8655020639fc07080c71956040407b8e731b4601141eb90490d861b1436386ed0e2a1d543e48e8505b239dc13c81cb055210ac0128a150df508b61168d61074212521e9c1a303420ec673b82e71c090e8608c8e37000e001432c8655018e32ac0ac80251c0908b608c8e370a42001c002811f276907d608c8007000a196432a80c7195600943144119800e001432c86550196031c65580ff1ac2009447b89e280a708b4740400780a603fc71b80071cf6129425a8e8102b23812003c0071cf203dc6d18045020639fc1eb84911b0a1cc435f85b480a7001c73c81031cfe35840298e7b0232129c74086a907a6368a08cc491000e39e40818e7f1ac2014c73d8d850e621afc06580c7019218a43ed8da307ae025a029c4a5096a278a003c1031cfe001c200839f1cf5001e0038e81094e38141d880051ac2054c6e781190909001e0038005098e014c6b082e713c5014e26380050caa196c02983a10981014e1738004800f001406580c9018639dc1e98da3000e38dc07f87fd1ac239cc13c80531d0207d40d48e23045b05846e782c9209507d66b080390102001407088a5189207d486d40539cee030c06580c9000e38dc3fe8e7304f20f4c6d180ff1ac200e403280810922001407084a5094e39ec70281ad0da622940a987391892373c43081f50232226473e40079cee001c6b08053045a12561d88e80845b001c6b081011ce609e41e98da30102124400281031cfe030c0ac8e05096a39ec408806b066e08b21e9c0f701f2358471b80078b5e2782002c4951d02001c6b080051b4603e40b18e36800b001c6b084951d0200140818e7f018e0f4c73c89e302c21aa46e78e7b096a009a1e9c6db0186032c00280c907a638dc3fe80071ac2125474081031cfe031c65589e302c2373c0138115096e12c41a188dd0f311b6e00281031cfe0f3c3a943d3800e358424a89e0800f001c1d58e7a800f03dc6d184951d0200140818e7f0db639e400383cf07a6380c73e4007820639fc20080ff1c6e03dc6d184951d02031c79d87510e9e3d7c35f88851b9e16d40038389092212644fa45b581ee16d46d146db81fe38dc07b8da3020639fc07083d7008a397c79d4495877612546d181031cfe0e9c73d8005019603240618d610db638dc3fe87670f320f0410280c30196032471b87fd1ce6040c73f80390672025c36086c71ebe1cb43aa8d8504860d843e4867117a61db474447999ce639443098f7d11bd1d9e1e78005092a368c0818e7f0ea70f4c73e83d71c0639e236dc1c707c5181e4ea8e228b6b038404a45af894e14860ab8e04892b001407b80f907c738dc4f98d60800b040c73f8e83000a150c740800d00530e9c73d400d818e032406581031cfe3a0c2a38e370fb6368c0068e7d0052031c06480cb020639fc2a38e370fb6368c07f8d61007201940828e730a863a0420180e1012e1b043638f5f0d6e1d546a9843305421bec2908d8507830ebc73c400d820639fc2a38e37018e032406587db1b46))) (q (q (ReplayFast.packedGroup 6 0x3e847389011008643a47284041801a38dc020818b1b9e01546b081611d02026601183b51cfd015601183b91cfd01060118e7f001a38dc0028fd91ac201040ee855f1d02278c0b080551b9d01067ec8d6100ca008c73f80fd1cf2003471b819d036606e40db81b51c463a0c73b8e050106054c6e7903d083639cc1e783e101da09e473e833b08121b2c27f4023804601047ec8d608083010404c8023001a38dc00280af03ba156c2898e810832292a057c0990046003471b81b7036a03dc70281df02a60cbc81e8dce808302640208e7b0802008c0068e37000a32ac057854101ee076c07080b71ac202cc05880050132003471b80af01ee076c05b80b3017632ac01180e10d22099c1328e7318923cfc30940f780463f640068e37036a381404c8d6113c6054c6e784e9027102de05785410132010473d84010046003471b8cab03a203846b080ef016e02c679880b10896373c1e7801b00b2054c2188e791c0a1d4419c814f1ebe12441c440b79956008c04c80e11ac203bc0208e7b080201ac133869104be099405b40e18b2e3b3c35540af80463f640208e7b001a38dc002809903ba06d470281b91d0612740d98e23010606dc73b819d1dba077c7d8840100d6008c6b080ef02a6373c20d8f31207a0f3c1128e73106a09e474286cd0c2e3d7c9e44099808239ec200806b0046003471b80051956062c0c1818f1b9e388c08880991ac2054c0b08e051d0206d405781e30206038473c833901ee04641c484910c06183424684f082331a8c39840f7831e03dc0da803b0d223e3408c8491095a128c27c8c4900ae16541338218823305d40a740f7836a03da081c00d1c6e06d40d58e8301ef3e2c25381210a7903866b080ef19561a4402c80051f820fbc89182c304be02de7398c491cde39c2057c023001a38dc0c58dcf013235840b08e8101de060c711818f008239ec200806b000a32ac2ab8e830d2206ac05b8e7900b23f041f782c3015e184c739825f0d6e1c1c73840b78046003471b81831c46062c6e780991ac2058474085571d0606ac2a081531c0a06d401d80410222020c73d80b701c223d473e40e1801a38dc011818f19561a4404c8d6101de062c6e781831c4604440208e7b080201ac1f38849118239c4624902f00c639da05bc33901de100403d88a52152208c35d827307a2374c3aa87db1cfa10d420f85fb1d0902667ec80228083008c7ec8023084e003471b8cab1ac2010404c8dcf08363cc42f580b700ab015477040b793c60f9479880550316106c7f68fee813335840b083a71d010106011800d1c6e32ac0208dcf02c20e72020c3ed0835008e0118e79008202646b083af13c50266011809881273d7c7644041808202dc0498d60816f003471b81b5029e006c05b4093801a38dc0208b391b9e008c73c81610ed501066d180231cf2038407b81031b9e01040748081001a38dc65583b31ac201940b08e810956128c2538e83105a024c0318e770362364c3bc90e68127368c6e780410cf6003471b8cab051207fc08c809306560c0492640939cee49040d880928233368c6e78041001a38dc7118199035614547c68e772482024a081cdcf0e56003471b81b5000a076c19582511cee3e6445b82cb1c4605a47388289235d03de248800d1c6e03840118e791b4632ac1d9810301ee023c73e8d6101d243ac3608f5f073e218473d41039ac200e42488341020503de02e80630fdd03860118e791b46003471b80050f76358401c80e11d02278c0b08dcf167203dc248834d02070cfc73e93571cf503de0068e37000a008c73c87bb1ac2038474081611b9e278c59c867b092204546d18039073e39ec9ab8e7d0236023c65584bb11ba1e641e78e0281c3008c1e040899cd62f92014c0e927020252011cda307ae0d4c213800d1c6e32ac07080230112018c0144089801a38dc0448d6100ca0f5c07480811956018c73b80f720921b1c35f87550f8610cc2a0861b1102040c7db819d036a3e0470289e31b26054c12c8dcf09061a42081c2ad001a38dc82486bd1cee022465581cd1072040c6c9828704b23a1434890c7106606146e78e831fce388a081ce7701d202040028779002606b40d48e831c0a388c20e88291c9d03de0068e371956018c73b80891ac201941eb80e90102001482486bd0d8e1c9c3aa84330c360afc1398289051e1de40098e711d0a06a47418ec30c0d025e2ad87088053023c95583f310b9008e0708d611b4600a439680e11ac2368c011802987ae1b0404b40239ce6358403283d7008a0d4c040800d1c6e3d7c35b8d53189208ec0148dcf00b603dc0118e7b02062ce425984ab2351040e1d389e28047373c0068e37067210041c580231b0a0d843388471092215b409b8b39122e060470287891c46069c41a8bd281ef373c032810d022a045c70289e31c46069c41a83a71cf60ce4200838b1b0a0d8433881fb1d462f4a014c00d1c6e05840a98e811c0a00a419c8d8506c212442c3923510a903866d183bb07563a043548e7a811310142018e8510663a0a006c005001a35840448e0502a23e946e740b7800a3b42044c00d1ac200141dd8e8102be1e546e7400d838e01d40ae81630c52373c740811507c63a0c00680890956053c2ed80db1fee386c73c8e7d07462eec73f408980ea071c0b18e8107c605746e78629016e) (ReplayFast.packedGroup 6 0xb2c164867b08be198c81a8d3b1f624f0a175d13f1d720b3416486590bd221fc1b5859b07b60c541968fb105d50c5632c85e9227e0b341b5859b1d7221fc1ed86631386041476382a71ce90b9e34782171ee50b7606b8972854f053417382dd054d0c061b28f0885f30ebc33d814b05f10bfe0a5867b1bf20be61cf8d7a85d7363c13642e5839a0cca16dcc470d210b66378904885a707c46f742c3903e0c1a144c1391fb23dd448c427f870619041e5416d8ba226a209fc13f0c8a05b2133c209151909667ec8fd104e1094691a90e8827f0d6496d83ca823317e41e140c5818a19f415586d7023214242638f290f6a3ad409f8b89089e158428e89510b922e1209fcf290f6a3ad43de86ad0cfa0aac26385f32542187c28e84270ac103162639081018a42ec169811700ba04d426390bb06e604fc06282d302ee134c570413f898e42ec1b29081018a0b4c08b835300ba118489f8663023245cc40888870f021ef487e4119818a131c2b390bb06e604fc08c84d317a104fe2698bbe8233420485d82d3022e0d941a9805d08c244fc3318f291022221c3db877d027e05dc6b28afe818b131c12884c7109e1434263867d0556110c36b80c51706179c1b785c50231031612c867d0556131c79487b70f7a3fd42f580c5171211042178e2084b319f41558443098e1d0c58c4251909e159a126c181027109061048d78845b26048ce8ab68457369407a80e71a3d08962f28dc0843304bc49d420b9416251c27b89f683f706dc12041e58ca207920fad3311b310796325837e83b3142480941d185b63f5a0d3c0c704150036022800c833b00f444187ec831b3ddc10b417f89da42ea0bcc45f0d3505b61048591229a0b5a0b5c1230ba22bcc2e485cd15da27bc4798aea8247048c579816b0b9e2baa0b5c12315e62acc17c881913de172c8b080af041249243a08ade82472acc4b4816b0a3227bc091886d253a04a47628aea824705ac4f78adf1d661edc3be816d0252048c1aa8aea8247146443283732652076488d812308ca250c52e416d93de3b145758ee714b905ae57880af08ea04bc3428a5d12d21edc3de875906ce1ab4469868306a608144358014826f17e494d40e981d2072a096c0e321c238ba095c95f02e6299a091c3790001047e1e780d68237084c06b411983ca3f641f841038cf6485a07bc6610d49028628685e301ee02840bc84fd08921a4207ed27b1541028605085e301ee03f408185e30a1a3dc2088c9771929040e28685e3216203dc081844d0876044440f8304822303dc2f180a101fa253a081c5e30a1a03dc05080fd0b92178c1fb93011c1503f60bb8449268503de28685e301ee02844a986910c9e4a241268179249e0df41e3864f249e0c1c3fc8e47121a253a07bc5e30a1a1a442f180f7088a47b207bc44501ed03e66018c0b2706307a07bc64d155641c405083010a1a178c70580fb01f2385a050c5e30a1a03f407b85050bc21a4445d82af020609c413580a10492153c7198638820703dc2f1850d0d22178445d850501fa040c124825b1389040e157864f1176178c136830501421eb431c843b1aad03de07e85e30a1a13f41e381030d22193c157924f060e0c2c3fc80a1089a03da081c0fd07920f1c27e808f0bc600bc00d82d110e6493c18587f90fba0284138850d0bc248d207ec1790a1a178c38540f78bc609b413892f504962262070c5f30a3617ac0b640d18be61b2205dc2050f0d02de268851f0edd02ce28c929c809b013448c402980522922057c0b10ba202cc05b8b8f015e2c6a05bc5cf016102ce2e580b196362e5c5c980b115a20c5c3cb8995138219849a58b8f0ade111c5cc40b1972622d445c8b9517323ca496885f30f7a3f5475b86ad036209e430f840301ea4182057cb91173222d445c8b950bf202bc5cb89551d6e497c794929b0ce606c43de8277046a1da2057ca1d04122e4417c8d7881331004472406380c629ec53c8a731222084c17d883f14e2210426d8f19025e1a1448a8e69025a04ac3db85730ae20ed499f8e67085a3bd2031ca7b1222084c031809905f62e1c734409980c6084c53d8a7312220bec73484d31e323774537406394f613a426386850f6e29b42718dfb14dd0156289851501ad014e7008d5b02ae38c2021c3351aba0cc2020c6690d0240244a640298bf217cc523402386024c7a006c40107ae00a2002c7271b11000e0068e3700aa358404c89e31d0205846e78115036a008c73f8005000610f40208043011606046ab817e8087003471b80551ac202644f180031d0205846e787f7167101060118e7f001a38dc0298003995600140068e37004639fc0208da300aa358404c89e3036a3a040b08dcf008639cc0318b390cf604540ee81811c4602bc73b90dd000603447388fa11096404474290e91ca2312411540af801a38dc02a8d6101323a040b08dcf000a278c0da81dd030206340f180231cfe0c7444e932080c7113c0ee818d0c61010e02a8d6101323a040b08dcf001a38dc4f181b5004639fc0028cab0086113c31a81dd03c63e348634043801a38dc655804300c6008c73f800d1c6e014e2ac80551ac202644f18e8102c2373c08a81b51f3243740298fca8087003471b80551ac202644f18e8102c2373c59c867b022a06d40208da301c6008c73f80051f1a39dc86e80d11006)) (q (ReplayFast.packedGroup 6 0xf8c5de43e5951e0f945dc86610bd23bec4d243e582120f8c5de8a8f01061ef44d286ad0f9e2d9c2e68bc9178e4b045e643e38212020c3db877d145e08248a28bc6845b08b458f85c5163a0f9459280830f6e1df41f18b2087cb0f9c116c3e516460fb41168b1d07de173c592434981ea100c1a443ef964e0f945918eb7061e2abc16483051eaa2c821f6c5f1164108b659383e51646161c2ce83ef07da08b44ff43ef87ca2c8c33685f9221a23bc4ff43ed87ca2c8c2fc83ed07de187a1f6c3e5164617e41f6862107df1e943be924513fd0fb620181b110fa09e407a83eba0be0d221f3c5cb163d0f961f28b27164217445928b1f21fe1edc3da87911d6a309455743e387c645121f2cb21164e170c58e856f0b8e0f8c2238b2487c708244ff411b87c6028408d43e18cf21e5c18b90c509ee3bdc76c41e183c2083410a408381061a043348f2907c200b455283e107ca34ac016845f1e5214dc0a5866308d629a21f2c3e1005a3ca454d84db0d090f8e33e806287c30f8479486810cd21a142988ba887c31a14794857e87b70dac8fb407f80fe40821ecc07f1bd10f4e03f871e879701fc370420780fe081a0a1c07f02850f2603f8f42801301fc00443c780fe247a009c07f00250f0603f93d482df01fc0b743b180fe20d21d0c07f21150e7603f88a4870701fc6bb42c580fe0b121bfc07f23650df603f8eaa86f701fc1fa437980fe3e8a1b5c07f0d410d6e03f86d2818301fc060435580fe1de21a6c07f0d990d2603f86d0868f01fc386434380fe3d321a0c07f1e650bfe17f8ce8867f109408742dd9a560b7209fc359041204fa19dcb451db62c9a18ec12f0d050c56874866311b90bfe3f58c46854f4b6409c425b836a212a116cb1d164e1e7c58f419b882e23ea0bfcc511806056c61e4117939a27242f989ce810f3ec43e3408587de44dc0cd811709090206104820a80ff05fc03f868102fe19a43ea866700fe1a1404280870592020448784d911a22332043c17f0cce21e2042c0c502fd020e0628684810320ec4958209054d01fe11687b70f220bfc18a8f1d0f2201fc83f831d09ee1fea03fc07f0106021c040808510d202843fa850f02ee0f643488c291d52193c63b8c71083a26dc1f58d5704b6482a18ac7b70f2217340438085124217742ba927485ff08b418a84f70f6e0bfc18ec79120fe21ba18ac22d0f6e0bfc3c8907f0ff50c0609c86631f350bfe17f87b70602198441283150bbe23c218ac747010e020483d909f11590bfe17f8879062e467440243019202243c17fc17f010e0214929422d845a226c043808505fe1edc3c888a3216a225a17fc17f1e52228a116c2ff060208b44474301840a1f9c0bf80010f9e210217fc897054e173444742a7a28a42cc83f422d8412204a0bfc17f045a1f9a0bfc22d113e08b4153817e85f319d44ae4261825e02ba0bfc84104c2143c42d81771b3e065c4e591a1254605fc4e5807f1e9205dc6cf83d924ca29ac2878177032e3d240ba850321d2196c13887e1060d09861128889113602a443d889704c2228a175c41b11f90b9e2778f12854f0f6495b426f83fa05aa116c26f03fa08b43f1426f90ea13dc3ff4261810e020404288d520f508b632f83d9228108066278c450c3a31520fdc443170105e618e89a6824f34b442f40cf9f1209c2053c3ff0869016601a880d264500b6016866300b22d64053867b08be23a2053cf092472016c49785ab09be117c6948fdc805b2d6402c867b08be198c06780a7005a1972053c1fb24720d9422f863b02f204c433d8663006a3c7c09380a700b219ec47f81fb2472117c31d836502f204c401a80cf024e2d6405380590cf6198c0a681ff0cf6485c100830b030e09bc319826884033de46fe85d283f705e426f845f0a16121c69382dc82f3137c8088b5900b219ec22f866310da0c04784892f04021a3c1ba82f91ee6231c0fd412789be40445ac80590cf6117c33180cf125e049c436830104021a3c0fd41278cc619ec02c845f019e2d64497802d0b5605e40ff8d7d014e174a067c4df08be3f740a580590cc6435c5fa80cf227e05e413040cf90da3c2434783751ee600d2011c67b0296049c01182f6814f029c1b9805908be198c33d80a709c20a9c69392e505ba0d0c7908f1326d63e4c067881d03fe0e7c26082e1060a24bc92d851d0262221c55d8ab513ce2afc3cf822c85bb0bfc09a42a7814e016433d845f0cc61a3c28b8519125e0d0c2e581fb8b0a3efc00e85f6814f138485d4059814e016416682cb0592137c7849239054e04d2053c059059a0b2c16481fb0a2e17ac99880a723d200d409a83471f0d07ee02c82cd05960b2432c85170bd64cc40538035079211a202cc05905960b34639837305960b3402c81fb227604d4173886c80b307ec16582c9014e017402f805912160a9c34784e103360b720fdc2c9059607ec05384df054d029e22f85eb014e0dec02d8f66854f117c693868f0a32242c2458ee306b507ee89f81fb09ba144439f41fb859644fc0fd817903bd07ee75c82cb05920bac0fd90351f62363c10b88c883f744fc18a82cb059a00d4164845f0d1e0cec40385a9026a3b74153834903f63fac8f2433ba27e0b2c0bc431585d60b2c166913f006a3ae4164867b065a11e418a868f02f2117c33181351f6212345f9869c862b) (ReplayFast.packedGroup 6 0xee41fd80d6801f003c33181390d1a1a2c03a8c3f05b6055c1718c3c80eb054c0ae83f718fd003e03a86630272002c32f80ab001e13c41558c8902ba3142055c6490c9e197c8e08f7f05f5003e34686630272003c2b483a70aca034c00586610cbe1a2c0e193b501ca00bc00d906505f602ac1478425230220e407d82b7002a4cf414240ab8cc604e4330864b0c92197c34585c10ba60abc15c80ab056e0054158400f8d1a198432586490cbe18dc1da856302aa070c007910a82931a343318e4f095103ae6098c7f0d1a198c345852f02ba06ec16d8115054d039663f868d0d16304c297815d004e0b6a024c1d70ec20122052c0db01b21924327832d06563cac178409998f21a34331815d045e31040dd8149054d01f6117815d004e3102026c65f05f631fc9be815d0a5e009c9c34019961a2c242f98b0480170394026859d092219243278663014a06840a5809905de0cb400c807d0956129c1d783b5029a03ac0058227196232bc65a88c302ba30b496b8c42829b019463d8c851902322c6438c83050606c420680ef245602d639c835a801701f433080e50c9e0294324809905de01340d084ab076a0ebc253801900ca0cb40a5814d0b3a124434686630d16193405a912d001611e41099333062a0e6491183fd20a62f2c1c7831302ba310a1c7ccf319de33c47128c32862703ac0328283069a3d7c1c7815d189902d66478ca31936325c64c8c9f081a0a0c189922a80fb0064072864f014a192404c82ef065a06840a6804d0b3a1244325864d072e498c367839900fa02d40b18c7883eb07d400a40b5816a058c63d40b583d208dc11380b501d63d74642407d991232dc67a8ca101d60a0c03e43998cc244b441c8212872f0e640264019809a0e641d080a50c9206840a6804d0c9619349399263051e1b3c1cb81011da200649df4397814a192c0269273051e06840a5814d09221a343318c1f0fd6300c09c92dd22b20e5c1de43a181ca193c052864901320bbc19681a1009a167424884ab094e0eec6108c0d1812306460a840d00d20a0c1da838f183a0c4e39c83a0813306840728491064e026460981010f2a0fd204cc0e506560c9c04c8c7f02c633a204cc0e5064e06842538ceb0956338c1958c7f01d60294001804d0b3a1a2c1d783b5044e33846738c950a8e002c04c8c3083430294072804d0c92193c179832726710296072804d0b3a1244327864d0b6616e4052867707fe0eec69f852f064e06841898c85191a315c6408287035a0ebc1da8c83190e03bc1e9431381d6055c6328c6f18c2103c14381a3223e0d320d0c04d0c9a19dc1dd859d180a30246118c19182a068414383af076a305c60e80f307a508be330866302ba055c61e825118b1029602685b90922198c34582e30296338c0528c9500163f7c8748c3100be0bfc67083b51c4a339a052c20505d203941718331020a01342dc8ce30b6633b466f814b029a08bc145859d0922197c331868b0b923b2415f87351ee620e439088951dba0c4c0528ceb002a129c6748089125217cc5d643ff865a0cac79241118cc2197c109811087eb0eec17f416f9a6e0b02072c6490c9e197c072828d0516485a072c16f10e201348df88eb24421674248865f0cc60e6417d937d272a31fc6738ce3080238940ab838f19c2317c398814b0d7e4b740729386872f192c324800f0f390136330865f009a174a18fc6630ec509561da83af074e338c6738f5919c101fe330825480fb07a411b902b0c5d013603f810100fa0abc248868d0cc2192432f86630c9a18dc1d9862d04260eec1d584c10f2a0bfc38782fb25ea0cb422e804d056304244bb933d0e910a164bb8c4080ff01fc0b7c2af0cc2084c488926680ff197c33082af04260ac403e861b053e1924327807f12ee302c6478c9500ca44641938c7905ee325c0b182831942129c651816f20e501fe157807d0cc2084c158861b053e11741e7807f1816323c8398c9500ca18b40779119064e329463c8c97050a0fd203fc2af0cc203f4458807d09b201fc1ff8003063e0e5a1ffc2af0cc21364158807d0c92193c88c832705ee05341cb8c7b196e18dc25384e3196a11fc65c4397855e198426c845d046e0e5c7ea8f2d03620a0c82b8f570df10e5e11b803d050a479c37e8f450e721acc248868d0d1618dc4828773124a1e6c1cb8d0280ff1984157845d079e0ac430d8c0d182601a488c83270c6e18b46048c15183a308c07986e7050601fa1fac1a300fd046e6068c190b46308a03ec2af00fa0fd4892828b0cc608cc893801d005e04ec08d8c1305c6446460287f31811046e27184c7055e0ffc316811b08120e9c20244098cc20b8c17484a7192a33b466f8ceb0d2603f2202d1fd0a3a101208dc661218a05cc08d440582d63bb40ab815d18790ffe15786610cbe25dc9338c95188205740a9832d07ef0b8c62b407d80fa48221fac28b055e198c119801d005e0fd41719119027605521fac4910cc604ec17f40d18cda17cc06888ef22190fc62f983ec87df068c1bc43ed8f261f3477c41a7860a069c21443e781ce0a921f2c75d1dd50f8e2fa8926852b38ec84480ad803a02b40674247852a091c30c4225965a28bc1f18bcd0cbe2f1c1f28bb912b20f9c5de8209228a1df457189a50f4a12f45b392c1044a2f221f3c5cf07c50f9617383e387ca)))) (q (q (q (ReplayFast.packedGroup 6 0x4f41d283ad01ca038c16f814502c631fa0d0c00b02c631f40b48c78828b041c2c740e3852e0eb4005868b04d6051435980e302c6002c34686610cbe1a2c0b48c7d036e1f6c4bb81f500c505a611d849a828b0a5c1d6872f029205146608cc3245621dc19c8eaf092233241c58cc5038a103c04785bd067e332a0a4cc9b19320ce4757922b10ee0e2c64e84911946103c04787c701d232920a2c72f001605146698cd1245612641748c5c828b08ec07682751e7e01ea09ec59d0201047632f8661023a16742e9411d874a30641d68c1700fe302c60f800b18220024330864b0c92197c08e8c0d22160a6c09e823523e904f69158eaf10ee2f6460d8c2108a2071444e411d80120b7c60940ab8016334c9b08cb080130ed4080859d00fe002c1d280091926302c64d8ca1075a039464c833901c61acc397838b081e32942d980ab191d038e0058c93241e323c0ad8c9505c63162046c1b1081a02d443b4009874a04042ce800b0c9219340b7808d1822305460c83ad00d6305c19c80e3046a30342d98c23081e0e2c7af8009184212ec0d88693001e15045d340e3811a0eb460b8101074a30640058c1102de167403f84270cc2198c10580e3181a047c9b086fd0e7221dc9158c21092e2f64221855906663bcc19d40e398320eb460b833900d630542ce86490c9a16cc611840f07163d7c0048c2109761a4c2498a348013002c608841701c600248338c09180206e411887da81c7105c03f868d0cc61a2c0d181ad035230246028c07020e156408e84fd08ae03e409e83f8811b0e94080859d001600f40718cd319e208ec076827900f61acc35c8f450e2a4d8465885b31a1205140a48cc31a0e023414887c71e7a3212071c3ad007a019408083a502de167400580e319de334413c823b01da01ec359872f1e8a05a467f9361195e16cc680840f1d920f245ec8559190505a60d8816881c7167400583390342333c0ed8237199a32a42d98cdd02c631f40fd80e300de31149c187eb0ab2124c66d41fb850e002c1e981ad05c631720edc03d0b3a002c0dd86b30e5e3d141c580bf081e32a42d98cdc8377002c03d816301c631f40b0806f1889068619c803d0b3a109c32f8663047603b4105807b0d661cbc43b838b071a103c24b8ef30632294a0b7c59d0016307c66c8d05075a00f411d80ed19fa01ec19c86b30e5e3d141c5840f1a3216cc65b80bf83d202fa0b4c40d073905363f58c44820b041466e4149836210441ce411f982e30646059045181904160058cd119a6324c8228ca881c7002c07680e3185d0406330865f0ba5039604c8c170096302a03fc0e500fd03a6346829b038a2db419f407f874a01fc07440879a76084a03fc6610cc60ed491a807f21d205040a9817e80ff198433182510cbe198403f85d30b3a021c6258c3d007e002c62282e30156310a043c65f0cc201fc2e99235042644b41da800b0d1a192c324868b0c9a0bec08082e105c60ccc2e081b504b6053c136917d0ab2021c48d81831fd104060b08c6a81d3198460c83b5246a307c0748c0501d6300c3f5849109264ed461040eb8cc2198c12840e98cc2198c24c87eb04a2300a03fc07f19c2039602f800b0cc2198c345821308f241941c083e9019d01fe00586610c96192432f866308f23334609803f0ba60e941da859d19c633a403f80030b8208e49078dcd0d66101c3978ce52456124451e84431c5901fe346868b00fe058416d40ab847209dc9dc920e814b289c1ac8a16813300fc01e8c98801720f4005407f80b63f7a03ecaa9173d011e67a82df19d1003e330865f0cc628f45ec820915522f0a005c00b053e1a34324864f0cbe198c345800f008e04e403f80a5065a0cac16d82ef05e24cf46d880ab0516053c01782330b9201f47b78f1b057901fe082816f03b5011e023800e809300f41d383b5075e155c12a8ce319ce3384675849d01de0ce462f82c5021a2152023c049008e0414005865f02de0bec9be81e31f0a33b403f8c311326499c03e8ce9074e0ed46718ce701de398c001828b1e0e0abc438407f8cbe0bec331807f163233a203fc541074e0ed41d7855710ae339c0748ce080fb1a34345815b02c2317c59c82da8093002c32f8663065a0122023c00b0cbe198c1d983bb07560ee47ec8047065a1d8467440478cbe0bec9c9939526c633a2007c68d0cc6003c02380759fb22462023c00f00ea002c0238c0b18f2026403e4047801e002c023807f01d6039203fc00f0cbe19840238977001601fc007800b01cb039432f86630412289c5198a17025e116c25c8a4c81cb198432f866310a22bea023c00b00ea197c02382fb002a03ac03f80e481d7197c33184c703f60aaa072c66109ee472a03fc54b2186322460f814902ae31aa023c00b008d01d634686631326488a023c0eb01c9003e00781010cc604e4005829f0cc21924327865f01560bec19382f71c9e053499e80831b621ef43568075181230546068c0703460a0c0348169181e01fc08f8c0b2426011c1578257057a300494d92190c4501d6346868b00e90536005868d0cbe198c60183bb07723c8c62841018cc604e432f80ab05c6040499e8c3f180630f41dd815918a1040610e866302720a7c346868b01061ef437f823d043201d460140ab8cc604e4346865f0d160b6c609933d00eb04047e98fd90f76) (ReplayFast.packedGroup 6 0x1b64621403d800e186c039803d09410206005868d098e158432f866319b631b41558ceb09221fac171814b18a632e4874819d194501be2a184031f5e001a01ec099007600e401e83af188201bc615400d983e30743318c211da6150c057400989961faa003c00d0012002c080859d000e021c0408c11197a32a485287331e8a1acc00586610cc618bc03d8c93006e00ec91a813b188902060438007020216740068009001619843458081042634ec0f38091214a024c65a827722ae4d7a049c00b214a1a2c33082131a76079c00e923504161674331809300f600ec09d8c430402059c2d88c4c81271acc35c8f450e2a4d7c1528275194d0246003868b0016198404082131a76079c1368087041604042ce800d00123074606861d26be308c37e85b10e72024a043c00702020034004800b0cc21a2c039821304da021c0488c1d181a303c13b80f50b3a465c37e86f70e721c44154861d184616c404940918016198491a859d0cbe198c03290a5047232d40018ca704a20bec621816102ba054c65b8c7b18b60ebc1d383291f1632bc6588cad1972100412181b11b59021e003800b001a01cc080800919ae304465e8ca9012233441d7808681231674005809119a6090c39b8f39232d024600583a7010f336400586610cc605841288c44800f0024005865f010e07cc7c19065006e017c02d800719ae30446178cd1188a429482483d70c16334c0b083a719b1001e003808703e6419402d805f006e3e0c080800d0012002c32f822b012208e465a8c2d195e310c82483d70d8e182c3aa8cb102c21f242d883a71a3102460058009010e3e0c11581f320ca017c01b81010cbe30746008c1720920f5c363860b0eaa30643e485b11845001e0438f83001207cc832805f00b600dc080800d0016197c10580070456024460e8c01182e187482483d71846182c2d88c18812302440968c388123167430e8091195e34040b385b119ed02462ce821b0d661ad439786bf0486412461d85b1186d001e0058cd7182230bc66880070435021e0058081192600346548c1100124294080859d044d02060068073041604042ce800900161a2c0438091183a303430e936118461bf404085b10e7209c4049cc191d5e090c80e409182020034039820b010e1674004800b0d1642940488cb50c3a32ec04085b104e232c431786b30e5e3e9c1218cb326b632ba048c101001a01cc1058087007a16744419360810f167400680091816323c64f81670c3a326c2d88ca480e7021c0398c0b0472323a039c23b00e5021e0058c11192608dc654408182021674040800d0012002c10580871822324c65490a5044d021e2ce861d010e302c6478ca502ce16c464d408781ea198432f897701fa3adc7ea8279080606c41bf8c0d007a0f02040c00d0012002c60e8cb519ae327c8528239197e4d82006c6610cbe00342e9407f8016198434581f1010d003604880090cc216e4006821300fe307460585b3184618743d08a9c80ff16e40068091001201fc2d9865f0cc2084c2ce83af0102024c30e8ca51a3208ec01e897711623424265900481271924326820b04763254650809305c61302049c65f0cc62e22040cd151a06327c13d823b007a05a435986b90e5e1c5475783e71a164d6c61c407f8cc216e400682130122167400485b300fe0254681407f81ca002c00490a50b3a01fc6848d01194a090c7e1816880ff09ec30e820b0476326c0498c98801b02442ce80090cc2197c326800d183a16cc611861d182602ac03f83af1816307c0408bef05c63f7406240ab983a187413d8c1901ea305c049c2431e961cda006c09100121984032800d1a0616cc684861d041608ec6718c9b00fe0b4c16f82e319ee30dc6788c6507ae06b41d8400d8b6602442ce80090cc2024c04a800d1a0200fc12187310e721afc35d904902d230ec1698ca4801b002c00490a501221674330861d041608ec0558c9519c20b4c0068c308157187433082df05c602ac62c8c6305a6003461340ab84f619840558c9719de0b4c7a38c328157187413d8065035a081c1d883cb07a61a9c67f83cf066e29ac67c40958016429468a8cfb04f60f4c67382df05c633cc0d68c688127002c345807f04e24d6c0498c9f1a1600f478781688127024c6528d0f007a05a47e18fa6812709ec30e820b0476327464a86a705be0b8c64b81ad18b102462ce80090016335c60885b90b6603bc6698cdd012230bc66682df05c6333c62e8287035a0f4c35380ab19a102460058cd701de02fc649803d0d1a198432f868b012209c40318977002a0f3c1fd83af19b2025436084d3012502fe00586610cbe01fc7ef82d319a200dc16c8c2e81574d6c66a407f80be3f7a004c3b50c961924327864d0012104c20b8d66801301fc330865f001232841d2816f0ba5002608e800900fe002c09e83a5075a039407180e9028a02ac35980bf1926483c64740bf801605a46548237037502ae005868b04d61cbc7a28149017e197c331823b26c202ac657922b10ee124465c86250ab2031454c41498016324c6478c9104721cca074c00b03421acc3978f4501d2324c64d8c8f029203b411c87df05363292074c00b01d202fe6698ca919a20ce411b80be81d308ec9b080ab195e0ce4757922b10ee0e2c65984911972103c04780e91975038e03f8009023a)) (q (ReplayFast.packedGroup 6 0x11e4072807300f61aec3aa8013147a002c85280e500e601ec35d87550026001c30d8541009201f40538cfa80fb002c852807300f61aec3aa80070c3602046f28827196901260ad8c668027001c30d8cfd1a223794686400f801a001c005868b038612d4007863905ea024a007c00d096a070c003800b0d16113c805400d801a0ed40068007088a113c024800b0cc2192432f86630c9a024425d8013012a01f41f180990b920eb451e800f015602346688ccf19a633741ac84930d262e32046c06501da08e405a8cb1195e32b413c808c816b002c893807f1cb2326464b808d193502ae0058cdb194608e465c912700fd0266003862b0019025600680070c56345c0488d05081a004c67a81b10016336413c804901da019400680070c3634642e48207012a168c01f8cb7073a449c03f806e80271934324809109760034003843f088a113c22980130092019400580990c5617240558d1719b2341468c841101da09ec1708c6b093a06bc05a900c8157198c330865f00fa22cc1f1800f06b202bc05584cf1aae3eea055c65f0cc608944aa8b8a8133193432480910976001c006801300920254227800b0cbe198c1d68a3d19a208e416f8cae812b0eb467e4091874a0032043c6630271004e0068007002633ac043809118fe113c1da8ce90a8a0e946748ceb0c92193467184bb09262ca2048c007001a004c04381b5020e113c0f14087887e113c0058335020e0cbc0e0868d0cc607748ac8178802719243268013010e12fa009c00d000e004c003800d0cbe198c3718ce88093003400386490c9a01240488c1f097e004a048c00d000e197c33186e30092021e00683a323f90126006804900cf0ed460f40498016001c32f86630d16004c24887eb1806045496b90e904e2113c54440138cbe198c22782aa801b012460980490026019c602800d183e12ac60c806b183a3084201803d0922021c60b8d851ebe0b8417180911829021e0068049075e307a024c013001a001c005868b0c7242940248087001602541d3839f19b2345c6748cfd08060b8c01f82e1196e026467a40958922002c324864d09760ebc04a8ce319c2333419c803f09f208ec11c8c951fc6000a04ac00b05c20b8c04a8cf719a233fc6778caf080209e40d88239078d0256005803f012a341c6698cf11962100c04cc1b104f208e41ce4095807e019400584011b0a0ce47af84f9012a024466d8239197102560058cad0472333a048c00b03620df41a682791951021e00590a5092234446898ce70956340c20683af19f60b84171900d19e632d47af837c8093192432684c48027019c006868d0c9a004c6358e4f0a05004e0058087214a019400380670c361a3432f866309e215042b2804918be31746348c6d05f6100c194843518c21d3413c80128093197c33184f1000e002c2e4868b0c72198459c8855005e48d497c8073012208640eb82fb24ce0124001409180163104622819d1885021e003800b00ce003430d865f0cc6304460e8c21180a307c01e8403074e306403584f11c9e304c2a08c0705c210d40d58c150e9a09e41aa4081800e186c0058cd7182208a466a40678282192432684c5001a001c005868b0c7217bc3308081040a084c7f18067010e197c3308bc30d1a19345e78e871f59021e0a085ef0cc219243278091178a021c7964091828217bc0488f2d0106002c34587bd11ce2f42048c6490c9e021e18782f680cf002c003868b0c721984040847901263f8c00685ef0c36197c33180671a26308466d8d07197209dc200823902ce1c5c2e480910b42021c3898a2681231984331866b0cfe1edc3be8fd51452189c522406780ce06bc24e80908127108c8014091800e186c0058d0319a63064658803d080609dc11c834681030034003800b0d1618e42f786610cbe020404880730b66449c2df826b012625dc07e91f9093a334c11d8c188127328c24e8c9a8123002c34586390bde186c346865f0cc617240438091144e0424338856d0e26285c5268f970f122f4c2d28281093a344c66d82770e2d0246005868b0c7217bc2e480870cc62fdc33f87bd0f1a02445108a290ada47e424e85a48123002c2e48bf70cfe1edc34586390bde021c3468f950122035c7cb89448123002c34586390bde197c04889db061a284494a8a1881231a3432f87090aca075c1d382fb2709021e330865f0cc6290c50f8f170cfe37ec3db4081800e172432f800d001619843318081145a28cc50d8bf701aa24f4507830d13b10206005800700ce0034345863900e6449c2df826b00de0ebc0408c0b193e328c6498c911936326485281af08061c1c7af8d8481031984133406f801614fa006c68d0c92197c331864d098e15840068141097e0aaa01ec00b00dd0036005803d001a01be85280f5182100f634684c70ac2001c005868b0c7219846348d13007a313c3f584910926340c2e4842307364e0c23c8c9e807b045433192dd00161a34330865f0cc61a2c87492d719ce327c97a827105f600544bb400d898e198c01e8c21001a3014201854300de300c08a92dd25ae305c0e58c0080df1fac23b8493182e0e7c60c403d810201bc3a886b70dee1a3426385610016192432f86630c9a0aac24884bf09761fac01e8ccd05fe4d5408a90e9007e05a464a403d8016197c17d82e305c20ccc01e80eb188a) (ReplayFast.packedGroup 6 0x198c2f780090a3a00f47ea80311b6100f6004851d0cc617bc003868d006e00c40438c511faa0ee42b4857e806f0eec0034009801200c633180070d1a01d2009cfd9000d002600383b9000e0eec04380130cc6002401880371a22244c13040378cc611dc9ae80ae8063021c62880070c92197c331864d05560eac25d40098cc600c49ae80af0066002462540338766001a018c007076633f2009c0070d1a15941db8562801f0034673800707560eec1d98ce319d233843548fd9186100361dc8007802600c4007800700161924345864d001a18e41da84c105c2002c6098ccd0c9200c4007864d000e002c3458639076a1304009803300fa33b403f8002801b003400980070b9216da009c013006201840034013800e00c4009800f0c96192401985c9001a002c34686610c9e197c34582f7242e070c253814b006e3f24222890506e20d8c31c8035084a3fac9ad82470b5a080a01bc00b066600c400684a70386001c24880130066186c005868d0cc2198c34580370c72105c22983ad00923fac7f0927d04e611e4932807301ca02346f580f8806f004c007800d000e1a34212862b0daa3faa018c64f006e001c018844f001a00cc324803d224100de00680070062113c20b810e8063004c346864d0a0e001c005868b0c72172400685b7000e002c3458639001e00cc2e48247077e17bc0068661008a14d401880370aae0ef41a9935b06e209b42d6807313ba42dc4ef4045801a001c005868b00661924327900b007b070c17b403780160ccc0264031801a001c005868b0c72003c019842500261a34330865f0cc619340ec83cd077a00c423c88f725b201cc06b89488027003427e8033001600f4022801300e6039401b90a500f61aec3aa8080806f001c022801301ca00cc039803d001a022c007861b0016114c0cd862b04e637ac0824013800e004c01e800d037e00cc30d800b0cc23e0c2d6803700b6017c22783b5224212440468827196e1fac621405f801a001c005868b0c72109472340458026001c2e4800d00161a2c022403d8026001c2e4800d00161a2c01e8045875a011431c403d800e003c01985c91836003460b803d00e6047c6118045884a3f6a01ec007001e30640058c110cc2197c7c18c010b5a039c022905d07aa016c360860b18061cb460e87e900cd004e0068007001e00cc2e4861b00161a34330864f0d16193403785ef0b6e0c1403b8c111832303460d8c1500d609dc20380130c56084c91a805f183a09b46c68c17007a060c1e883ef1811004e006851d00161a2c605826b00250236005814d19b101de03b80070b92003403785b700be193c019807300161a2c1358e4880bf193c182800b0d1a1984331864d00be11e410992350b5a44bc0548d8c80ef01943278007001e00cc2e4800d00de16dc18281bf0c36002c03b808d214a0ef40488093196232bc65a8cad1966100413c83d106f206b41928c5a8127001c30d88268123003c1de800700661724006806f0b6e186c0058cd719a633446678cbd19aa32a4200827d07a20de40d6832518b90236003862b00dd01de01d803f0072312c8ca8c3480df00340df808b000e00cc005868b0c72114c0cd829d000e002c3458639089e00341da8033001e1924326912109221304037807d00ee32f46658ca700ff103c2644077800e002c3458639075a00cc03b8cf919aa343c65982391c2501f600782e119c501de003800b0d1618e41d68033067a218439887390e7a1aec3d98cdd1a0232ec01f920e80df00cc0078c191836303c611811b0baa0f12024c68d0116023c0668fea8067001c024844f001a17241da806f22420364019406f80161a2c00385c9224e01fc1358049076a113c00786490c9a13041718ce9063e0442019c007009211142278453001a105c007868d0c921934119917f0066070c93e84c11a890126007800d0a3a001c30d800b0cc2198c34586390b923f8c2f792f9224e09ac00e803303ce004c6058c9f1926326c7308c91192a0194200827505c60b7c62c8c97035a1c1c1bc8f5f079e0e040728c991b0a0ce40a140138cc2197c046400f801a1474003800b0cc2197c345800f0b920e9431c85ef00263f8c89380911815004e00783a7183e0e9460e800b0d1a193c32f8663002630242b4854900920ccc081861080930e9400580070d1618e42e485b70019004e009800f26fa0ca46094013801a06e4003800b0d160e9431c85c90c92193c17b84b505ea12ba007c3a5000e186c005868b0c7242942e483a7073e003c67e8cd91a2200fc0098ca100de05a411486b91a1a1c5403b8247198d004e0058cd9000e172430d868b0bae209c65b400f8092004c24887eb0016001c1d3800f0cc2198c03e8213246a05fc913809300b616b2049c0a921a101f6024800700161a2c31c85ef0b92003428e86610cbe01f4123809184d602364bb8fd501f901f6007815b18b101260098491073e0e9c007807d0fd6002c85286610cc601243a886b7011a01ec0bf825100e501f600580070d163e4431c40498016001c852861b011a012403e80070c36002c66b8de519a90126003861b00160122046c03f02b6318a040c0070c36002c024800b214a001c30d808100fb209c6598de5196901266688827195d004e0058007073e0e9c2e490a50d1618e400786610cbe198c04985bf1c36))) (q (q (ReplayFast.packedGroup 6 0x9e41c140158162118400a80830f6e1df4058805101e2035c0828133026203948d3835322e6359405c40e58162040c016805101e2035c08280e50262121446c814681cb039400a820913cd041607280b100a203c406b801501061edc3be911b06a645cc48440f1840a039604187b70efa16441a980b1228a00541c989311305005604187b70efa02c40288015040a16441a980e5223604a41c940e581061edc3be8051002a081405891450b0e25bc07890c481732ae40728b468163014408280830162043c05c87b9155a0b245898b150216199c1f8410f8162020c3db87590efa043c13f82d509e9043e028801500a2020c3db877d040a451456484f71319042e0588051021502c60588051020a2d7c5608b630cce020c3dc82c907e22d72058c10f016213dc11640b181061ef4356810515b219f4081810f155e03fc0588add25822b5a087c05101061edc3be80d7040a45144cd410581061edc3be810f040a0414028811109ea020c3db877d228a2c4a088c10501061edc3be810f040a4514590410f8206014406b809100a2041408786670b0e08b450180b91fca15bc589410f845a042e05c8b16820b014400a810501061edc102877d1d12020c3db877d040a45142e48ba2820b0814872405180a2040e08581050206020c3db877d228a081400a85e3014202544a641058206020c3da8eb50f6e1e443be8105021615bc8a28205002a49ec33385f30d6214b445487450a3a06c40f783bf0c8e1164917410b8206256c27b8a62820b020c3db877d0f4245145534103929e040c53e866714da295404187b70efa1a6453b856f22e6451423981ea8207253c52a805b059223b207fc51501fe3f642c0905b0e32013c2dd410197621d2c5be40ff81fe3dac08091430206105c0824103820214cc081410588a205e2081c1d701fe042c7b5914302f1040607f8f6b228645c4228843d02f103fe15982ad0a2a075c0238265032e450c0b8840b0b7a13ec8b840a5840a005404b82090149025e4de8b4309ee2bea033c5e50aaa019c04b40f989ce3c4a079c0830f6a3ad43de86ad15fa219c2f98667253e4b447ea86970a4a09e401940ed81f203b45ce802d26de0b2402d80ff0cf204045f780c501e6144427484611b3642ec693857d119503ce5eb80830f7e1ddc5e0866b12062fc46a3853b252a31d477882870c0a03cc37383ea81ff03fc080c1fd168103fe5f482c917de020c3db87b50f223ad48678bf081db03e40768b2301da0b240fe8bb1010617143db87b5174a4b345d940ed81da21fc4c240ed86e603b418b84f7176d03b60768b5901fe431418b912706e607b43288be081ff173c7d5800116a103e65a68317233a271a076d36f0592078486a40eb86d61cc2074c0e914de179404a897a81d32cbc59a8a0101d22cac07c8b0f166203b407587a525822ca2074c5cf01d103e6537803d12f503c60f9818c81d703a42e580ea81df18748f540e9966603bc0748b2a81df2ac42e2822501061ed475a87b70f2203bc59740e98cfa2cbc59980830f6e1df4074914481df309459a400b8d5e0ea46ff841104f6002a076c2090efa451459740eb9656082411280eb12aa2cca075c225165603ac116851109d603bc094848f244a0d4c329858d0d121dec75a80ed156103be59580eb045a08241c987cb044a2ac43d880ed8ba20be4598830f229e2cd2075c225041204bc1c9813f0f962c3c82885d10a3a2cc49258b3481d308245004007800e371a073c00708dd0396003846a81c7001c1a540d5800e180a05fc007115502d600388308157001c39240a9800e177a053c0071f7d0266003834e812b001c8a04025800e0092049c00709790246003920c811b001c7c94089800e0d12043c0071a350206003929680ff001c77d407d800e4ba203dc00723b901de0038f1e80eb001c0ff4073800e435a037c00703ed019e003855c80c7001c32e4061825e259a02fc0071055016e75c800706da404489f889308c21eac942805b0b8a0d445fa806300be262c4a6405f85920f8202dc0070a2e3fc494287ab0ba5012e01f804b1a9101460038f0a809b04bc024c3670d05011e0038690808b0ddc4a6895b219e2562005c6af26f2002c0d28340807b001c9b94037800e17948a0400d8be60032019c3110e460d22018c0f10681004e28882dd2531003e0038ebc801b1dfc1f6400b81ea07242a9400981120aec2fc8928800f0024005868b0d1a001c3318289001a18e47ec8013001e131c330864b0c92197c32683ab0ba613042e08b891c96080484182710fd6134c4bb4013800e192c00483ab0c92197c330800b0d160ee431c85d30b82392c019868d1fb20fec138806308ba0b8c088400f8012002c345800f1b22001a007c00f0012001c330864b0c92197c1dd83ab0ba617041718ce8801f0024003800b0d16364400480371a32002c66c827b18d6001c330864b0c92197c1d583b30772341467e8d1101ea174c2ce85c107a606b40234009800e1984345800900a2084c83281f31f8d002600383bb002600c43f5849102520024007865f0cc64cf415580070cbe3f6482d82fa80630024003800b0cc2197c3458ca112ee3f641384013800e1a3433182890d16002c00982710012198432f82848013003c003800901fe002c34686610cbe1a2c12c8fd90f760bec703845c8013) (ReplayFast.packedGroup 6 0x15ec33c80148167176486688a8815b0efc8b380228143088c001407d9c7e1a1c726407b823600dc08740678166020c09f807a806f008c15a80370bca111431c807d00ce036c181842501420882033c2b50bca00dc22286390b923f6c2e685c9006e111403e82b50bca18e49898d7d04da015c23c8845021500de03385e5056a1e9c846843f08a644cc15a85e502f2423c01b8e3b03ba3ec40d980ad235d019e2e482b50b9a179430d85ef0172033c14d8067066a38748cf861904b20ff421182e10e0a0c5c69f8295105e011c0c88189024e1f5c07a80a504ea0d0c69987c5033d029604b8787014a49c2044c0010f0d019e06783290bca0ad42f785cd012e011c03384150112452c6a0823f0175033e2e4919f211e179415a85c90246037406d804700ce07740238089030a452c067879704a5048e15a85e5006e3f6c71d40b9856a179421f9313211e02e47ed88168173011c172818f1096452a011c023017100060008a848203000408040978002025a00cc0010031047e000812a822f000408b411d80022c22084c0010211046e0008abc822300042fe410f8002299a085c00112e50416000933c8207000438040f38002261a078c001100103be0008ae681db00045be40e58002252206fc001131d035e00089b2818b00044e640c18002257a05cc001169d02ce0008a528163000453d409b80022d52041c00116fd01fe0008b0c80f700045da406980022b2a031c00115b5015600089f8809b00044e74049800228ca022c00113550106000899e804700044e484f7004500ce00084392526025a018d33b01bd008e0008b04802b0b24031400180660002005c53912b500269ba836906de2232000c04100aa00c400580150cfa020c3db87bd0f6a1efc3568eb50dba01ec00080090592431418b823f0b8a183c8938023027226d405788e11bc63754034804501da188430f84db047210ac1bd8164808b1e44022402380aa002486282c9264a000403d80410062449c011909f01ad008e33e823f136a04e404187b51d6a1edc3c8820503e60114107804900462582024c0c5009100260008975006201ec000897112de233c2e2896c800300c4005804100f6015400484f70002020c3db8a59009a1ef4356878d05aa171403f404d810601343db400189ee1f3c00082050b8a020c3db816b0f7a1ab4026809a8013015403d8041006219f4062857f0cf617140048a891d6e1f3c187800108ea4aac107820d05920e444b0409b95b22b74470861f07523ed44678ac680ff1d6452c847b0c8218f41bb8a6512b204dc2fc861f01de1a0a02ac05500f7173401840558062015403d8ee70b8a26244c188cf130101ee01880830f6a3ad43db879115761714164809a80ab0104781405194fa13dc5344041806201040008595015101064318030806700cc84f80308067142c0189291006601440188001016617342e2804112b1014601980310002118446c859900fd00ce01880011eee118428583731ad61232018c033006200544ab4033806600c400a89be806700c40198015137100ce0188015006626ec79487b51d6a1ef435686670062002c95092d1253e22a415182a1080606c418880150e421fc40604033806600c40284033806600c400a807b00aa25fc03d8067266500ce0188015006626ba028c01512d500ce00a8031006625ac79487bf0eee005402891df1faa0c3c2f780b9132e00b406280b081730c3c00a84d5016315444bf4051802a147c4d1802d0142265c06b84d5040a02e2019cf290f6a3ad43de86ad0cce00c400a800b00a202c495092d1253e22a429282a10fe200ca058c031002a26ea028c031002a26ba018c05109ee005457b803100a202c400a8af901e6048a058c0ff09ee005452f4051802a2d14333803101061ed475a87bd0d5a00540058b3f11162d04968929f11524a8415081b1006500c6018851500f601f400a845d14e500c601b80150729002e01889e501e202c42e6820b00620144072883709aa252c34287cf0f7a1efc50c86ad0eee002a078ce150161039651480318162014401885cd1e52082c3de87b50d5a3ad407880e50752040c94f854307b2205402d881a8207288c02d8a1281cb02c42e680e481e302c42e68fd501cb17140144031816200c4000820500a2135405cc667063900c605880b90f9e1f6402884d51e221ed475a87bd0d5a00c4050820b07b2251205cc03100a215040b989328167143c0bb80b8816300544a080b109ee00c2058c015140900c600a89f1126a02c402880b3006213544f5403180620394105403180a21a143de87bf0d5a1ddc40589e913f60ea46ff93790d5e148c29285ff006102ce0288541016202cc51586850f7a1efc3568777101627a42e6800b0415039601b89d081631f3c4e8405180a224d405885cd01ca014449b40e5a18a08fc072820b0162014404187bd0d5a1edc3c88759129624fc4a2893b0bb2218c94f90b50c8224e41e8821908f9039611f820b00a2020c3da8eb50f6e1e444a58d25128902c602880151281014600a8051140a005402880b103ae03fc522845d1482357c03e820a80a302c402880ff114101462e6820b01061ed475a87bd0d5a203c5068a090cce014205cc4f31dd102c64108015146e020c3da8eb50f7a1ab451f8667147217341058051a54222a4968929f0362)) (q (ReplayFast.packedGroup 6 0x25d44b692c912e100a600082e70ba200a401a80af006e124400581390036147c6ef8245066a0cc414f830f133218244ce4037800203e4005816d000203e400589ad0036089401b85cf0482268a01bc001001603e449e4029801600d44d04017806a002c03040158bf2007a005c00103fa000400a81d7005a00d40b5800b16162b640978771002d002e000801503ae05ac0e38f13098e00d4005802915ba2b0403c85f90b962b52014c001001600540eb816b025e03e42e585cf00521dc45668afd10862c0a014cac315c204fc4f6400b800200540eb816b038e00f40058051016e03e452d401781f22b9200ac015005a143c0218196802b05dc0008331066a0a3407c8e4f0b960b9c00a802d1e26173c1dd8029057e183c04a826302d6014c37a8037002e10b47d9402980020cd42e78015005a0acc2f68094802b00041988335051a00b401a8f130a3600f417380f90b96173c02f9159008e06f47278437254e0afc07393bf0986005404f8ffd0082021498b83f302d6000c27e80530dea01b411b802901f9011e1988335051a00f401692e2806f0eec1da8036808b000426383af076a3a4a020c035259500de00087a90d0e350a01ac819000100ce000826f166d00b62e880008037172c00040198b9e000200bc20b04122be2000c001002d0026045808e800300240008019005a3ae407f80bc8033043c0938001806a002402d80010026006c0b580ef00fe006401b80b8800300cc01a800080670244060402d805a171401940018002006a019c033008238540044041801200cc23087e5023d00ce01985d280471184037402181b23c5200fc66f217a44f2004c0170042007c004810a8043030400fc01f008200840978062803f01040108055003e186c00b804101fe0084031816b00fe008c07780192085008e0208021003e01fc0318045012e04fc03480e100450116010801701fe05ac00f87cf00d200dc2e281090bf219b477983a90a3a1e9428784670f2202b42804041813a043a01bc16b085a01a200fc017003e00d601b85cd0059007e00b801b80f6026c0624017808e03ca00ac0cb0192030c0248f34801307f400b801503fa4dbc004401783fa4dbc1648017003e006c33d800908ce083c053401b802e007c00d81fd006e0c5c86281030136008c125823f26de02ec32881230112025a00bc1fd006e4314081860f0136092c3cb936f059200240be825d015200d42858016806b04d4082821712c20aac2788dec802b02c4862824b0f2e4dbc0208217002a04942368034808302c48628205004208fc01b820f012e019c0114001804602c401080f1009a035c0008097008208140044041804202c401b8117009a03c401182c9218a08fc039804500821c6c3c792b301660422039c0b1218a08fc3cb82c91b1600240be87cb12861e44236807325660422020d0c5047e004c020810509ae0b5c321864521ea1762004c0b100120c6c0bd8309006e031c06d82c3047e008407280bf0046025c0678067822e1e1a004c0b10012142494882c9004600dc2e980ed001e00843cb90c5062e08540be823f034e14cc033846101ba201c2748d2680cf025c03380a50be6020c08e820a80130b2400440d18a0e29ac28140bf8cb20b3c1688f6c801302c401b8021018a02c405f8023004200242e28097000317cc0008787047e4312059c46701ed002601180b1004204242ba866d0166034404b8577084e035c960800901bd034608485750cda02cc2f983f10efe1e2c06886e9228a15dc310923d04ee40dc38886f720ad02fe010804c81671e943d187911d6a02ca058c02101e500ce01b802d8066043a009c50b253a00b4009851901621384789894e802700b400980b109c23c4c781401390da02c494c805d09c23c4c33d802d08be1394009836501a60e7c0c084c105c2202452a40b1805a043c016803380660302023c0470235023e0478506806702440198515012e008434c84c702ee025405185ed0162196c281850714d6007c93292c2816305dc28a9325060e0c2c9448293003a4b0c1758197039e1f4c22a85330ac1028e23086650a0e22fc29992a280670084019409d804202c404dc02101f502460108172809307340e94047804202c2018c25f226d00860bb804701fe008428a80911dce025c01e8031032e0664094809d061e026c3ba81750cca140c1df92dd1c72194c32d8467017e0c2c01190d1047e15bc1de9079098e1e4c3bf85890b160404088820911ae19bc024409b808e03fc01085150062065c04e81d50135027628a8309060e092432d87d30a66140a018c04701fe008428a80a3013a04b429981310a6a00c2098c0470a2a03fc01080a3025a027404d412d82ea140c23680588137011c29989650259011e02f81770f2e143c0bb804701360c24183825f0cb60b440cb81990a0e140c535841d003e4964016813a8137143c0bb809b061e04b412f82fd032e06dc098877523423faa098c023077e3cdc0848679013234e2096c1772035026e27b809a82570c2c18481c52191049e07f810a8247250c7b6411d827e010207dc79702ee0302076c2e701da047408240ed85ce03fc27b810e80870cd402380fb04ca010a041c0ed0be6020a08ec129049d03d670881511c8103762858500819f082404b407b80f6047205dc95d0af102e626889b0802b) (q (ReplayFast.packedGroup 6 0x142c002848f020e01c4243865b001200540658306802b00249b78978801300240428015000a48da00ac0090a161852004c085016e005400480b2802b02142858013091e00141d981551c9e0652008c6010bf200b40374005800a4202000c1d10001002e0318000800b0d94240805d00b6142c068818124dd000e000806307790006021808b0036010c0238089008600142c380850002000c0058479225a48d43ad90e90cb6021c8e0400b8002079400180150112010c04283bb076a0e9c01c800b1bea38f46a78e3f00960ce42008e272382020496b8da107ae412436086c71ebe1cb43aa8d8506be1f0c24e8f0c8017010c0028085011200540008003076a00e41dd81e50042383c700800b002247042a592cb01024b5c6da80171b39008600280150002000c021808501120ed401c83bb03ca055c00891c11ada014c965808100164b5c2a58db51a3a005e06a83d7012a035a001c0890192000403e80730466449c16582f10e06031a000c089005a000400180c9013a21540da802f004a02f42c9820b04663122001c0011c9e005c044802d008600142c3820b077600840a780cd0382030400180d51892009c0468192800700840a780d90006010c7278017076a000401680051f7a449c423803b02d61e841084027811202b462482ef00ae2042010c089000a161c09080b48007010c01080168003005c0218003000200860108f8b1d6246f402240019c9e005c001800102ea00ec06e4003802e010c026817510a900067278089000a161c0138001036a02aa000c02d0c1e001400b8129032600047ec8e4502ba35d2000c043074e00b404284c70bde17e40478001007e168c06080c51afe000a01fc0430f5e0ed401c4027805a010c042803f013617bc2fc809f1b764b2c0138049022a00dc06c80c121d208cc1ef409f8086029c59c81b5017a213204dc02d0136030c59c8de0813736ec72280db004d00fe0028e4f002e010c042803f011f071c2c38043098e010403d804f1246033c1f2403f838e022401f816b0af2241c8de403f8bf201ec821804e802f00b40218085000a04e40398017012200fc6dd83b5013e029401c879f0a8e023a01fc043010a00b400b80911b6209840278119013500561d780428017161c0514005803202c40028043010a00b4034851d00be005400592c90f961d6448e804e800b001402f851f0065001602f8043010a00b40348005002b02bc130801517ad001603480e11d360e1c1c2806b008600b426383bb076a0ebc6b980391d2a00fc0028e9d00164b242fc842d0fa23a941b087770142107c7fc87291d1a3a441e4854c800b00fc1c283d106c2001439440e1874e010a06dc0d901b6185a06fc51d0e1102b6624801908f101f617982ed059202b2005c00b1681000603e800081bb002c53a40d780162ab2067c00b0675032e00590328193002c96940c780164c9a062c00b115d030e00584208183002c16040bf801625fa05ec00b0d3d02e600589e6816f002c4b140b380163c0a058c00b165501c60058070815b002c92640a980162ad2053c00b1ec5029600589368147002c48840a18016383204fc00b131102760058e568137002c4bd40978016468204ad0d3000102460058980811f002c4be408b89de0002044c6750001021627680008107002c58b407f8016281203dc00b01d101e6005889080ef002c4fe407580162c42039c00b03bd01be0058b4c80db002c504406980162cf2033c00b169101960058a0680c71a1c0004061801629ca02fc00b168901560058ab680a3002c4f39279012627f2027c00b045901360058bae808f139c00040458002002c166802f0cea08cc17992f7257100ee000850f25b2065427680088073000400580471ade174401c8e4102c605746a18e9f1bb613b42738115120e43a496b80271d1e399c6d382c11d1608ec8f14039801600040238d6f0ba200e40da803b00261394273814b23424b4c4408e9f0b961f6c74581611b4e376c96590e904660284733403b8002002c01c81b5008e35bc2e88b39029e376c0b08e9f09de4b4c4408e8b00760e9c74c403b808e35bc6ed81611d3e00ec000810d005e011c6b780650b96173c0228233246a0ce400192871cce09dc0f483da8073002c00080471ade19d42e880651c220a640ad8e9f09de13b427381df25a62204965824d03163a2c7148da7022600e40268e990b96173c02282330672000c06a928704ee0f6c04681e91ccd01360238d6f1c22056c1d38e9e8093000408a84ed1c71011e0238e4100923a7c0ac815f1c22376c08a8e35002638e2024c0010092011c27684e7009a03d46ed804f1c7204e47688dbf02e90136000800b09ce13b47ec80471c6a393c6ed81931ec9011e0008047001600049698e1f1cae06dc2e5873a80930004023c4ef0087216400040098016118428584870766010c099800900264a4481a803d0062160c1b280d11c9e061c0c08047125a07e2023c00b0026393c28584610012023403a807704d21cfc7bd82f680870004285846109d622fc01e80a30302034a020c00b14f900de0058a0c8063002c28c801308c205dc4628507004204ac20e9259006100d60058b3a8053002c4a74017930a002e0008f130d0e000400581fd002d002e00080370016006c78984c70052116c173847b0eae3ad40fe85d102d6) (ReplayFast.packedGroup 4 0x32001c00080050036015404980908003001c00480010c36013c002801b000601d4097813e8013001400d802d00cd001e002801b00d10016000800f009e00640038009001a04bc02f8011011201e42ce800b000a01ec05d83c3003e0c8c19080330b7a037a002c03d01120012007c019000e02a2006c007003202fa004c01900c2001e000804f025e001c92280070012133426b8209072604fc2b687830f0a1d7c38e82d70c8a18fc163847d06ae0d740068041006a003c041400984120024922400d8f961e2400886950b4a169c206806b043e03ac1c440098f061e143af871d1cc9001e01680038416001c00d801900060f3c028807e800700dc00180b900ca01fc03b806d059219b40068626800f00dc00c801b0172019403f83dd00d9001628782c908ce05dc283809901a1000e027800180124dbc00180290016142c002848f06ea12242cf8007003600240008f4e800f0224011400580060014044801906ea006c003400380120014285800301a640d40188172800b002c85d40038036002c285808900260014243848f0cb6118c7ba80150006038c04b839a802b002c2858005090e118c2328657091e0224016805b003200240838071002a007401580590bda40d418040158016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32066 : (runProg 6 (evenMask 217) (s32066,get4 s32066 0) p32066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h90 h91 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4116 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5118 u32 32) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,(R Z7205 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4431 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5268 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6314,Z2171,Z2171⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7593 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4679 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1487,(R Z5579 u29 29),Z1487,Z1487⟩,⟨(R (R u109 Z2342 109) u125 125),Z6626,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3517⟩,⟨⟨Z679,(R (R Z4986 u14 14) u32 32),Z679,Z679⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4161 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5152 u84 84),Z924,Z924⟩,⟨(R u71 Z2021 71),Z6018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7294,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4466 u32 32) u127 127),Z289,Z289⟩,⟨Z1189,(R (R Z5302 u22 22) u127 127),Z1189,Z1189⟩,⟨Z2217,Z6386,Z2217,Z2217⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4711 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),(R (R Z5613 u32 32) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2408,Z6731,Z2408,Z2408⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R (R Z5020 u14 14) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1848 100),(R Z5778 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,(R Z6936 u28 28),Z2629,Z2629⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4203 u22 22) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5179 u84 84) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2064,Z6114,Z2064,Z2064⟩,⟨(R u57 Z2945 57),(R Z7448 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4573 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),(R Z5532 u29 29),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2239,Z6462,Z2239,Z2239⟩,Z3375⟩,⟨⟨Z493,(R (R Z4915 u14 14) u84 84),Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z5640 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,Z3666⟩,⟨⟨(R u71 Z748 71),(R (R Z5047 u14 14) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u45 45),Z5804,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2665,Z7079,Z2665,Z2665⟩,Z3866⟩⟩,⟨⟨⟨Z87,(R Z4386 u29 29),Z87,Z87⟩,⟨Z1114,(R (R Z5230 u22 22) u29 29),Z1114,Z1114⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6198,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7517,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4616,Z334,Z334⟩,⟨(R u91 Z1373 91),(R Z5553 u29 29),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2271,(R Z6538 u28 28),Z2271,Z2271⟩,Z3443⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1735 u36 36),Z5715,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2501 u128 128),(R Z6808 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3716⟩,⟨⟨Z808,(R (R Z5070 u22 22) u84 84),Z808,Z808⟩,⟨Z1954,(R Z5848 u117 117),Z1954,Z1954⟩,⟨(R u126 Z2809 126),(R Z7136 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4066 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4123 u22 22) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1992 7),Z5970,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z7224,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4443 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5275 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,Z6334,Z2185,Z2185⟩,⟨(R Z3120 u128 128),Z7631,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4686,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5584 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6650,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3524⟩,⟨⟨Z687,(R (R (R Z4990 u14 14) u32 32) u127 127),Z687,Z687⟩,⟨(R Z1787 u36 36),Z5758,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R (R Z5156 u84 84) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨Z2908,(R Z7357 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z293,Z4535,Z293,Z293⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5309 u22 22) u117 117) u127 127),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨Z3327,Z7809,Z3327,Z3327⟩⟩,⟨⟨Z440,(R (R Z4718 u117 117) u127 127),Z440,Z440⟩,⟨Z1638,(R Z5618 u32 32),Z1638,Z1638⟩,⟨(R Z2423 u45 45),Z6737,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5026 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1853 100),(R Z5782 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2640 116),Z7017,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4227 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R Z5184 u84 84),Z1051,Z1051⟩,⟨Z2070,Z6134,Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z7464,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4584,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5538 u29 29) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2243,Z6482,Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u91 Z531 91),(R (R Z4919 u14 14) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1700 65),(R Z5644 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6779,Z2472,Z2472⟩,Z3675⟩,⟨⟨(R u12 Z776 12),(R (R Z5052 u14 14) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u109 Z1902 109),Z5808,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7091,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5234 u22 22) u29 29) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),(R Z7527 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4651,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1384 91),(R (R Z5558 u29 29) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u100 Z2279 100),(R Z6554 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3449⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4972 u14 14) u29 29),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨(R Z2506 u128 128),(R Z6829 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3754⟩,⟨⟨(R u1 Z814 1),(R (R Z5104 u29 29) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z5854,Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z7164,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4138 u32 32) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5986,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7252 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4448 u32 32),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5282 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7738 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4692 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R Z5603 u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨(R u126 Z2386 126),Z6674,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩,⟨⟨Z696,(R (R Z5011 u14 14) u127 127),Z696,Z696⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4177 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z5162 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2052 u36 36),(R Z6062 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u116 Z2916 116),(R Z7401 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z297,Z4554,Z297,Z297⟩,⟨Z1217,(R (R Z5512 u29 29) u32 32),Z1217,Z1217⟩,⟨Z2228,Z6422,Z2228,Z2228⟩,Z3341⟩,⟨⟨Z473,(R Z4730 u127 127),Z473,Z473⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5622 u32 32),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u109 Z2428 109),Z6745,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R (R Z5038 u14 14) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1859 100),Z5786,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2645 116),(R Z7043 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4239 u22 22) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R (R Z5191 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z2074 100),Z6154,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2955 121),(R Z7491 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4596,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5544 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z6502,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3388⟩,⟨⟨(R u12 Z547 12),(R (R Z4926 u14 14) u22 22),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1706,(R Z5650 u32 32),Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z6788,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3691⟩,⟨⟨Z794,(R (R (R Z5059 u22 22) u29 29) u84 84),Z794,Z794⟩,⟨Z1925,(R (R Z5813 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7103,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4410 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5240 u22 22) u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z6246,Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1390 91),(R Z5569 u29 29),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2291 u76 76),Z6574,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3495⟩,⟨⟨(R u109 Z629 109),(R (R Z4976 u14 14) u29 29),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u100 Z1751 100),(R Z5739 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2515 57),(R Z6844 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3759⟩,⟨⟨(R u65 Z840 65),(R (R Z5109 u29 29) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,(R Z5861 u127 127),Z1971,Z1971⟩,⟨Z2826,Z7189,Z2826,Z2826⟩,(R Z4097 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4147 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5147 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2013 71),Z6002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7275,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4458 u32 32),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),(R Z5296 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7749 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1581,(R Z5608 u32 32),Z1581,Z1581⟩,⟨(R u126 Z2393 126),Z6698,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩,⟨⟨(R Z703 u94 94),(R Z5016 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1799 100),(R Z5773 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2605,Z6898,Z2605,Z2605⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4186 u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z5174 u84 84) u117 117),Z976,Z976⟩,⟨Z2058,Z6082,Z2058,Z2058⟩,⟨(R Z2928 u128 128),Z7419,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4563,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1228,(R (R (R Z5517 u29 29) u32 32) u117 117),Z1228,Z1228⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,Z3357⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4910 u14 14) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z5636 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6751,Z2434,Z2434⟩,Z3651⟩,⟨⟨(R u71 Z740 71),(R (R Z5043 u14 14) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5797,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2649 116),Z7071,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4251 u22 22) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z5225 u22 22) u29 29),Z1106,Z1106⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7501,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4607 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1368 91),(R Z5548 u29 29),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2258 12),Z6518,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3427⟩,⟨⟨(R u12 Z553 12),(R (R Z4932 u14 14) u22 22),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨Z2489,Z6795,Z2489,Z2489⟩,Z3708⟩,⟨⟨Z804,(R (R Z5064 u22 22) u84 84),Z804,Z804⟩,⟨(R (R Z1948 u46 46) u54 54),Z5841,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4419 u29 29) u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),(R (R Z5244 u22 22) u32 32),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6294,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7589 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4668,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1427 91),(R Z5574 u29 29),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u109 Z2332 109),Z6606,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3503⟩,⟨⟨(R u109 Z638 109),(R (R Z4981 u14 14) u32 32),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1755,(R Z5747 u117 117),Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z6878,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R (R Z5113 u29 29) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,(R Z5869 u117 117),Z1975,Z1975⟩,⟨Z2830,Z7198,Z2830,Z2830⟩,(R (R Z4106 u14 14) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4118 u14 14) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5120 u32 32) u84 84),Z859,Z859⟩,⟨(R u7 Z1986 7),Z5958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,Z7211,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4434 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5270 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z6318,Z2175,Z2175⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4681,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1490,(R (R Z5580 u29 29) u127 127),Z1490,Z1490⟩,⟨(R (R u109 Z2344 109) u125 125),Z6634,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3519⟩,⟨⟨Z680,(R (R (R Z4987 u14 14) u32 32) u117 117),Z680,Z680⟩,⟨Z1765,Z5755,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z5153 u84 84) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7322 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4467 u32 32) u127 127),Z290,Z290⟩,⟨Z1201,(R (R Z5303 u22 22) u117 117),Z1201,Z1201⟩,⟨Z2219,Z6390,Z2219,Z2219⟩,⟨Z3321,(R Z7763 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4714 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),(R Z5614 u32 32),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2409,Z6733,Z2409,Z2409⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R Z5023 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1849 100),(R Z5779 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4211 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R Z5181 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2067 100),Z6118,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2946 57),(R Z7449 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4575 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1234 u84 84),(R Z5533 u29 29),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2240,Z6466,Z2240,Z2240⟩,Z3376⟩,⟨⟨(R u12 Z497 12),(R (R Z4916 u14 14) u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u65 Z1694 65),(R Z5641 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6760,Z2459,Z2459⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R Z5049 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨(R u116 Z2693 116),Z7082,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4394 u29 29),Z88,Z88⟩,⟨Z1115,(R (R (R Z5231 u22 22) u29 29) u117 117),Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4618 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),(R Z5554 u29 29),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u100 Z2273 100),(R Z6542 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3445⟩,⟨⟨(R u12 Z564 12),(R (R (R Z4966 u14 14) u29 29) u32 32),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1739 100),(R Z5716 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2503 u128 128),Z6814,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3722⟩,⟨⟨(R Z809 u76 76),(R (R Z5071 u22 22) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1957,(R (R Z5849 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z7144,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4067 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4133 u29 29) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z887 u22 22),(R (R Z5124 u32 32) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,Z7244,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4445 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5276 u22 22) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,Z6338,Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z7692 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z386,(R Z4689 u127 127),Z386,Z386⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5585 u29 29) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6654,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3525⟩,⟨⟨Z689,(R Z5006 u14 14),Z689,Z689⟩,⟨(R Z1788 u36 36),Z5759,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6891 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R Z5158 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2038,Z6046,Z2038,Z2038⟩,⟨(R u116 Z2910 116),Z7367,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z294,(R Z4537 u117 117),Z294,Z294⟩,⟨(R Z1207 u32 32),(R (R Z5312 u22 22) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,(R Z6410 u28 28),Z2224,Z2224⟩,⟨Z3328,Z7812,Z3328,Z3328⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4719 u117 117) u127 127),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1640,(R Z5619 u32 32),Z1640,Z1640⟩,⟨(R Z2425 u45 45),(R Z6738 u28 28),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5027 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5783 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2642 116),Z7038,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4230 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5187 u84 84) u117 117),Z1054,Z1054⟩,⟨Z2071,Z6138,Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z7465,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4586 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5540 u29 29),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,Z6490,Z2245,Z2245⟩,Z3384⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1701 65),(R Z5645 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6780,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u109 Z1908 109),Z5809,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7094,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4402 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5236 u22 22) u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z6218,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),(R Z7528 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4654,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1386 91),(R Z5566 u29 29),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2280,(R Z6558 u28 28),Z2280,Z2280⟩,Z3469⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R (R Z4973 u14 14) u29 29),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨Z1746,(R Z5724 u127 127),Z1746,Z1746⟩,⟨Z2507,Z6835,Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u1 Z817 1),(R (R Z5105 u29 29) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1966,(R Z5857 u117 117),Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z7167,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4139 u32 32) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R Z5990 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u117 117),(R Z7253 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4450 u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1169 71),(R Z5283 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨Z3231,(R Z7743 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R Z4694 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5604 u32 32) u117 117),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u126 Z2388 126),Z6678,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3548⟩,⟨⟨(R Z699 u94 94),(R Z5012 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1792 100),(R Z5770 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 Z2590 116),Z6895,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4178 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5163 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2053 u36 36),Z6066,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z2917 116),Z7407,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4556,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R Z5514 u29 29) u32 32),Z1222,Z1222⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,Z3351⟩,⟨⟨Z484,(R (R (R Z4904 u14 14) u22 22) u84 84),Z484,Z484⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5623 u32 32),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u109 Z2429 109),Z6748,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R Z5040 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5787 u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2646 116),Z7048,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4243 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),(R (R Z5192 u84 84) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z2075 100),Z6158,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2956 121),Z7494,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5545 u29 29),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u12 Z2252 12),Z6506,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3390⟩,⟨⟨(R u12 Z548 12),(R (R Z4927 u14 14) u22 22),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1712,(R (R Z5651 u32 32) u127 127),Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z6789,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3694⟩,⟨⟨Z798,(R (R (R Z5060 u22 22) u32 32) u84 84),Z798,Z798⟩,⟨Z1928,Z5814,Z1928,Z1928⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7104,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4414 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5241 u22 22) u32 32),Z1129,Z1129⟩,⟨Z2138,(R Z6254 u28 28),Z2138,Z2138⟩,⟨(R u121 Z3047 121),(R Z7578 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4662,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1391 91),(R Z5570 u29 29),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2323 109),Z6582,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z631,(R (R Z4977 u14 14) u29 29),Z631,Z631⟩,⟨(R u100 Z1752 100),Z5740,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2516 57),(R Z6845 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3760⟩,⟨⟨(R u65 Z843 65),(R (R Z5110 u29 29) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,(R Z5864 u117 117),Z1972,Z1972⟩,⟨Z2827,Z7191,Z2827,Z2827⟩,(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4149 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5148 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z7287,Z2878,Z2878⟩⟩,⟨⟨Z285,(R Z4459 u32 32),Z285,Z285⟩,⟨(R u71 Z1175 71),(R (R Z5297 u22 22) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4703,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,(R Z5610 u32 32),Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3568⟩,⟨⟨(R Z704 u94 94),(R (R Z5017 u14 14) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1817,(R Z5775 u117 117),Z1817,Z1817⟩,⟨Z2611,Z6900,Z2611,Z2611⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4187 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5175 u84 84),Z982,Z982⟩,⟨Z2059,Z6098,Z2059,Z2059⟩,⟨(R u57 Z2939 57),(R Z7434 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4564,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z5518 u29 29) u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,Z6446,Z2236,Z2236⟩,Z3359⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4911 u14 14) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R (R Z5637 u32 32) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2438 109),Z6753,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R Z5044 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5800,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4371 u29 29) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5226 u22 22) u29 29),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7503,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4611,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1369 91),(R Z5549 u29 29),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2261 12),Z6522,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3430⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1731,Z5711,Z1731,Z1731⟩,⟨Z2493,(R Z6796 u28 28),Z2493,Z2493⟩,Z3710⟩,⟨⟨(R Z805 u76 76),(R (R Z5066 u22 22) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5842 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4427 u32 32),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1139 7),(R (R Z5245 u22 22) u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6298,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7590 u28 28),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4670 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5575 u29 29),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2334 109),Z6610,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3505⟩,⟨⟨(R u109 Z641 109),(R (R Z4982 u14 14) u32 32),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1756,(R (R Z5749 u117 117) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6882,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3775⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5114 u29 29) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1976,(R (R Z5870 u117 117) u127 127),Z1976,Z1976⟩,⟨Z2832,Z7199,Z2832,Z2832⟩,(R (R Z4107 u14 14) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4119 u14 14) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5121 u32 32) u84 84),Z864,Z864⟩,⟨(R u7 Z1987 7),Z5962,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,(R Z7217 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4435 u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5271 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6322,Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4682,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5582 u29 29) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6638,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3521⟩,⟨⟨Z682,(R (R Z4988 u14 14) u32 32),Z682,Z682⟩,⟨Z1779,Z5756,Z1779,Z1779⟩,⟨(R Z2556 u117 117),Z6888,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4163 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5154 u84 84),Z940,Z940⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2905 116),Z7337,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z291,Z4530,Z291,Z291⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5306 u22 22) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2220,Z6398,Z2220,Z2220⟩,⟨Z3322,(R Z7767 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R Z4715 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1603 u127 127),(R Z5615 u32 32),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2411,Z6734,Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5024 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5780,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2634 u52 52),Z6987,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4215 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),(R (R Z5182 u84 84) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2068 100),Z6126,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2947 57),(R Z7452 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4579,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5536 u29 29),Z1235,Z1235⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,Z3378⟩,⟨⟨(R u12 Z500 12),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1695 65),(R (R Z5642 u32 32) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z6761,Z2461,Z2461⟩,Z3671⟩,⟨⟨(R u71 Z751 71),(R (R Z5050 u14 14) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1897 u45 45),(R Z5806 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7084,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4396 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5232 u22 22) u29 29),Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z7524 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4649,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1376 91),(R Z5556 u29 29),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2274,(R Z6546 u28 28),Z2274,Z2274⟩,Z3446⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4968 u14 14) u29 29),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1740 100),Z5718,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2504 u128 128),Z6815,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3750⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5072 u22 22) u84 84) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1959,Z5850,Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z7155,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4070 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4134 u29 29) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5126 u32 32) u84 84) u127 127),Z897,Z897⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,Z7245,Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4446 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5279 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z7694 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4690 u127 127),Z387,Z387⟩,⟨(R Z1499 u125 125),(R (R Z5586 u29 29) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6658,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3545⟩,⟨⟨Z691,(R (R Z5008 u14 14) u117 117),Z691,Z691⟩,⟨(R Z1789 u36 36),(R Z5760 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6892,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4174 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z954 91),(R Z5159 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨(R u116 Z2911 116),Z7398,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z295,(R Z4539 u117 117),Z295,Z295⟩,⟨Z1210,(R (R Z5510 u29 29) u32 32),Z1210,Z1210⟩,⟨Z2225,Z6414,Z2225,Z2225⟩,⟨Z3335,Z7829,Z3335,Z3335⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4722,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1649,(R Z5620 u32 32),Z1649,Z1649⟩,⟨Z2426,Z6743,Z2426,Z2426⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R (R Z5028 u14 14) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5784 u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2643 116),Z7040,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4231 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1060,(R (R Z5188 u84 84) u117 117),Z1060,Z1060⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨(R u121 Z2952 121),Z7470,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4587 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5541 u29 29) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u12 Z2246 12),(R Z6494 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3385⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u65 Z1703 65),(R (R Z5647 u32 32) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6782,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3689⟩,⟨⟨Z787,(R Z5054 u14 14),Z787,Z787⟩,⟨(R Z1920 u117 117),(R Z5810 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7096,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4403 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5237 u22 22) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6222,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3029 57),(R Z7530 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4655,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1388 91),(R Z5567 u29 29),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u100 Z2282 100),(R Z6566 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3472⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4974 u14 14) u29 29),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u100 Z1749 100),Z5736,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R u1 Z823 1),(R (R Z5106 u29 29) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R Z5859 u117 117) u127 127),Z1968,Z1968⟩,⟨(R Z2821 u117 117),Z7169,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4145 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z5145 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z5994,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7254 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4451 u32 32),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1171 71),(R Z5292 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6362 u28 28),Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7745 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4695 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5605 u32 32),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u126 Z2390 126),Z6686,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩,⟨⟨(R Z701 u94 94),(R Z5014 u14 14),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1794 100),Z5771,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2599 116),Z6896,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5164 u84 84) u127 127),Z971,Z971⟩,⟨(R Z2055 u36 36),Z6070,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2920,Z7412,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z306 7),Z4561,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,(R (R Z5515 u29 29) u32 32),Z1223,Z1223⟩,⟨Z2233,Z6430,Z2233,Z2233⟩,Z3352⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4907 u14 14) u29 29) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5624 u32 32) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u109 Z2431 109),Z6749,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),(R (R Z5041 u14 14) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5788 u127 127),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2647 116),Z7049,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4247 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R (R (R Z5222 u22 22) u29 29) u32 32),Z1103,Z1103⟩,⟨Z2076,Z6166,Z2076,Z2076⟩,⟨(R u121 Z2957 121),Z7497,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4603,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5546 u29 29),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2254,Z6510,Z2254,Z2254⟩,Z3424⟩,⟨⟨(R u12 Z550 12),(R (R Z4930 u14 14) u22 22),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1718,(R (R Z5652 u32 32) u127 127),Z1718,Z1718⟩,⟨Z2484,Z6790,Z2484,Z2484⟩,Z3696⟩,⟨⟨Z799,(R (R Z5062 u22 22) u84 84),Z799,Z799⟩,⟨Z1931,(R Z5839 u117 117),Z1931,Z1931⟩,⟨Z2735,Z7106,Z2735,Z2735⟩,Z3955⟩⟩,⟨⟨⟨Z141,(R Z4415 u29 29),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5242 u22 22) u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6258,Z2145,Z2145⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7584,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4666,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1392 91),(R (R Z5571 u29 29) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4978 u14 14) u29 29) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u100 Z1753 100),(R Z5742 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),(R Z6847 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3761⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5111 u29 29) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨Z2828,(R Z7192 u28 28),Z2828,Z2828⟩,(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5150 u84 84),Z917,Z917⟩,⟨(R u71 Z2018 71),Z6010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7289,Z2888,Z2888⟩⟩,⟨⟨Z287,(R Z4462 u32 32),Z287,Z287⟩,⟨Z1177,(R Z5300 u22 22),Z1177,Z1177⟩,⟨Z2207,Z6378,Z2207,Z2207⟩,⟨Z3317,(R Z7756 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4707 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1584 91),(R Z5611 u32 32),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2401,(R Z6721 u28 28),Z2401,Z2401⟩,Z3570⟩,⟨⟨Z705,(R Z5018 u14 14),Z705,Z705⟩,⟨(R u100 Z1846 100),Z5776,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2613,(R Z6907 u28 28),Z2613,Z2613⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4200 u22 22) u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5176 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u100 Z2061 100),Z6102,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2940 57),(R Z7445 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1230 u84 84),(R (R Z5519 u29 29) u32 32),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2237,Z6450,Z2237,Z2237⟩,Z3372⟩,⟨⟨(R Z491 u90 90),(R (R Z4912 u14 14) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),(R Z5638 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2440 109),(R Z6754 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R Z5045 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1866 100),Z5802,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2656,Z7077,Z2656,Z2656⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4380 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,(R (R Z5228 u22 22) u29 29),Z1109,Z1109⟩,⟨(R u57 Z2099 57),Z6190,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7512 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1370 91),(R (R Z5550 u29 29) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2269,Z6530,Z2269,Z2269⟩,Z3437⟩,⟨⟨(R u12 Z557 12),(R (R Z4934 u14 14) u22 22),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1732,(R Z5713 u117 117),Z1732,Z1732⟩,⟨Z2495,Z6802,Z2495,Z2495⟩,Z3712⟩,⟨⟨(R Z806 u76 76),(R (R Z5067 u22 22) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5846 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7133 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4054 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4429 u32 32),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6306,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R Z4671 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1484,(R (R Z5576 u29 29) u127 127),Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z6614,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3506⟩,⟨⟨(R u109 Z644 109),(R (R Z4984 u14 14) u32 32),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1757,Z5750,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R (R Z5116 u32 32) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R (R Z5871 u117 117) u127 127),Z1977,Z1977⟩,⟨Z2833,Z7202,Z2833,Z2833⟩,(R Z4114 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4122 u22 22) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,(R (R Z5122 u32 32) u84 84),Z868,Z868⟩,⟨(R u7 Z1990 7),Z5966,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z7223,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4442 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5273 u22 22) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,Z6330,Z2183,Z2183⟩,⟨(R u116 Z3117 116),Z7615,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4683,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5583 u29 29) u117 117) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6642,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3522⟩,⟨⟨Z683,(R (R Z4989 u14 14) u32 32),Z683,Z683⟩,⟨Z1782,(R Z5757 u117 117),Z1782,Z1782⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R Z5155 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨Z2907,Z7338,Z2907,Z2907⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨(R Z1205 u22 22),(R (R Z5307 u22 22) u117 117),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2222,Z6402,Z2222,Z2222⟩,⟨Z3326,Z7808,Z3326,Z3326⟩⟩,⟨⟨Z436,(R (R Z4717 u117 117) u127 127),Z436,Z436⟩,⟨Z1637,(R (R Z5616 u32 32) u127 127),Z1637,Z1637⟩,⟨Z2418,Z6735,Z2418,Z2418⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R Z5025 u14 14) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5781,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2635 u52 52),(R Z6996 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1050,(R (R Z5183 u84 84) u117 117),Z1050,Z1050⟩,⟨(R u100 Z2069 100),(R Z6130 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7463,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5537 u29 29),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,Z3380⟩,⟨⟨(R Z519 u27 27),(R (R Z4918 u14 14) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1698 65),(R (R Z5643 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6764,Z2463,Z2463⟩,Z3672⟩,⟨⟨Z758,(R (R Z5051 u14 14) u117 117),Z758,Z758⟩,⟨(R u109 Z1899 109),(R Z5807 u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u116 Z2697 116),Z7088,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4397 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5233 u22 22) u29 29),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6210,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3019 57),(R Z7526 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),(R Z5557 u29 29),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u100 Z2276 100),(R Z6550 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3447⟩,⟨⟨Z599,(R (R Z4969 u14 14) u29 29),Z599,Z599⟩,⟨(R u100 Z1741 100),Z5720,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2505 u128 128),Z6817,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3753⟩,⟨⟨Z811,(R (R (R Z5102 u29 29) u32 32) u84 84),Z811,Z811⟩,⟨Z1960,(R Z5852 u127 127),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4137 u32 32) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5139 u84 84),Z909,Z909⟩,⟨(R u7 Z1996 7),Z5982,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7249 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4447 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5280 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z6350,Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z7736 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4691 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5599 u32 32),Z1553,Z1553⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6670,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3546⟩,⟨⟨Z693,(R Z5010 u14 14),Z693,Z693⟩,⟨(R Z1790 u36 36),Z5768,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6893,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z5160 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2046,Z6058,Z2046,Z2046⟩,⟨Z2914,Z7400,Z2914,Z2914⟩⟩,⟨⟨Z296,(R Z4552 u127 127),Z296,Z296⟩,⟨Z1212,(R (R Z5511 u29 29) u32 32),Z1212,Z1212⟩,⟨Z2226,Z6418,Z2226,Z2226⟩,⟨Z3337,Z7831,Z3337,Z3337⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4723,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5621 u32 32) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2427 u45 45),Z6744,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R Z5036 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5785 u117 117) u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2644 116),Z7042,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4235 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1070,Z1070⟩,⟨(R u100 Z2073 100),Z6150,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2953 121),Z7483,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z5542 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6498,Z2248,Z2248⟩,Z3386⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5648 u32 32) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6783 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3690⟩,⟨⟨Z788,(R (R Z5056 u14 14) u127 127),Z788,Z788⟩,⟨Z1924,(R Z5812 u117 117),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7097 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4407 u29 29) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5238 u22 22) u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6230,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3030 57),Z7549,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4658 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1389 91),(R (R Z5568 u29 29) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u100 Z2285 100),Z6570,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3475⟩,⟨⟨Z628,(R (R (R Z4975 u14 14) u29 29) u117 117),Z628,Z628⟩,⟨(R u100 Z1750 100),(R Z5737 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2512 57),(R Z6843 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3758⟩,⟨⟨(R u1 Z828 1),(R (R Z5108 u29 29) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1969,Z5860,Z1969,Z1969⟩,⟨Z2825,Z7175,Z2825,Z2825⟩,(R Z4094 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5146 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),(R Z7256 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4455 u32 32) u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1172 71),(R (R Z5294 u22 22) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7747 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4699,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1580 91),(R (R Z5607 u32 32) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2391 126),Z6690,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3551⟩,⟨⟨(R Z702 u94 94),(R Z5015 u14 14),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1796 100),Z5772,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2602 116),Z6897,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3808⟩⟩,⟨⟨⟨Z35,(R (R Z4185 u84 84) u127 127),Z35,Z35⟩,⟨Z973,(R Z5172 u84 84),Z973,Z973⟩,⟨(R u100 Z2057 100),Z6074,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u116 Z2923 116),(R Z7413 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4562,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1224,(R (R Z5516 u29 29) u32 32),Z1224,Z1224⟩,⟨Z2234,Z6434,Z2234,Z2234⟩,Z3353⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,(R Z5632 u32 32),Z1659,Z1659⟩,⟨Z2432,Z6750,Z2432,Z2432⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R Z5042 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1862 100),Z5796,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2648 116),Z7050,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4248 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5224 u22 22) u29 29),Z1105,Z1105⟩,⟨Z2080,Z6174,Z2080,Z2080⟩,⟨(R u121 Z2961 121),Z7498,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4606 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5547 u29 29) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2255 12),Z6514,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3425⟩,⟨⟨(R u12 Z551 12),(R (R Z4931 u14 14) u22 22),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1720,Z5708,Z1720,Z1720⟩,⟨Z2487,Z6793,Z2487,Z2487⟩,Z3707⟩,⟨⟨Z800,(R (R Z5063 u22 22) u84 84),Z800,Z800⟩,⟨Z1937,Z5840,Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7118 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3967⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4418 u29 29) u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u121 Z3058 121),(R Z7588 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4667,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1393 91),(R (R Z5573 u29 29) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2330 109),Z6602,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3501⟩,⟨⟨(R u109 Z635 109),(R (R Z4980 u14 14) u32 32),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u100 Z1754 100),(R Z5746 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2521 57),Z6866,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3762⟩,⟨⟨(R u65 Z847 65),(R (R Z5112 u29 29) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1974,(R Z5868 u127 127),Z1974,Z1974⟩,⟨Z2829,Z7197,Z2829,Z2829⟩,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R Z5151 u84 84),Z921,Z921⟩,⟨(R u71 Z2019 71),Z6014,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7291,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R Z4463 u32 32),Z288,Z288⟩,⟨Z1182,(R Z5301 u22 22),Z1182,Z1182⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨Z3318,(R Z7759 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4710 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1585 91),(R Z5612 u32 32),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,Z6726,Z2407,Z2407⟩,Z3608⟩,⟨⟨(R u7 Z707 7),(R Z5019 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5777,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2625,Z6926,Z2625,Z2625⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4201 u22 22) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5177 u84 84) u127 127),Z1023,Z1023⟩,⟨(R u100 Z2062 100),Z6110,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2941 57),(R Z7446 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4571,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5520 u29 29) u32 32) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2238,(R Z6454 u28 28),Z2238,Z2238⟩,Z3373⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4914 u14 14) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5639 u32 32) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u127 127),Z6757,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3665⟩,⟨⟨(R u71 Z746 71),(R (R Z5046 u14 14) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5803 u117 117),Z1871,Z1871⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4382 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R (R Z5229 u22 22) u29 29),Z1112,Z1112⟩,⟨(R u121 Z2112 121),(R Z6194 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7513,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4615,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1372 91),(R Z5552 u29 29),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u100 Z2270 100),(R Z6534 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3441⟩,⟨⟨(R u12 Z559 12),(R (R Z4935 u14 14) u22 22),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1734 u36 36),Z5714,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2498,Z6803,Z2498,Z2498⟩,Z3713⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5069 u22 22) u84 84) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1951,(R Z5847 u117 117),Z1951,Z1951⟩,⟨(R Z2745 u61 61),(R Z7134 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4430 u32 32),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5267 u22 22) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6310 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4675,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1485,(R (R Z5577 u29 29) u117 117),Z1485,Z1485⟩,⟨(R u109 Z2339 109),Z6618,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3512⟩,⟨⟨Z646,(R (R Z4985 u14 14) u32 32),Z646,Z646⟩,⟨Z1758,(R Z5752 u127 127),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩,⟨⟨(R u65 Z854 65),(R (R Z5117 u32 32) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5872 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,Z7204,Z2834,Z2834⟩,(R Z4115 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32066 ok32066)
