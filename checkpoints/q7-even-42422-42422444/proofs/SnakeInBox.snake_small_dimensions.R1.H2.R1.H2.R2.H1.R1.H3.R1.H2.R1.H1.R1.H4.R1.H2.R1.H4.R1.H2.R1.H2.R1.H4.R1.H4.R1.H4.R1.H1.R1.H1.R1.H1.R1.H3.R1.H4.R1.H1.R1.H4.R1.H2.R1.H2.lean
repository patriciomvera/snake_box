import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s29084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015862219309152) (lf 155653) (lf 155653)) (node (lf 1333088032240467976) (lf 14228652116) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 828753601907441700) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 1008918477186793548) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 1035937878343729224) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 1130507971080994852) (lf 15101272265) (lf 15101272265)) (lf 3252619)) (node (node (lf 954848892909928580) (lf 1117002666804314152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1859779) (lf 9150639012831959007304) (lf 1859779) (lf 1859779)) (node (lf 6510338137) (lf 1130534361105285182) (lf 6510338137) (lf 6510338137)) (lf 3309887)) (node (node (lf 12819095707) (lf 1026932876770050124) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 9372026973210245202010) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459)) (lf 3473785))) (node (node (node (lf 1597603) (lf 119858311430234) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1130507970007253012) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1026940572277702746) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 1008923977160851542) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 1130507971215212582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 963870386419851410) (lf 1026938369496236072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111747322053) (lf 9150639015030982262860) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 8781280757807751200776) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 15101075613) (lf 1080990365949755494) (lf 15101075613) (lf 15101075613)) (node (lf 5167947789) (lf 9372063010803357253738) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574823) (lf 909828289194442764) (lf 69826572574823) (lf 69826572574823)) (lf 125354795368459))) (node (node (node (lf 10000375941) (lf 1573020) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (node (lf 14564384919) (lf 1103486372377247766) (lf 14564384919) (lf 14564384919)) (node (lf 16577650871) (lf 7969876249829001691198) (lf 16577650871) (lf 16577650871))) (node (node (lf 401425) (lf 1144050655263965304) (lf 401425) (lf 401425)) (node (lf 69823216672799) (lf 1144039662563606628) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 1103500667370799146) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 972878684649324680) (lf 12215222326) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14430101705) (lf 9372062998708729348180) (lf 14430101705) (lf 14430101705)) (node (lf 1612353545167495266) (lf 6125012661583527231496) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3342687)) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 6493947550754970746902) (lf 140203907735727) (lf 140203907735727)) (lf 13422362635))) (node (node (node (lf 13490004101) (lf 119859653607514) (lf 13490004101) (lf 13490004101)) (node (lf 1369155862660497424) (lf 128657893703776) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769417) (lf 134702523695130) (lf 66526963769417) (lf 66526963769417)) (lf 2089087)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 1144019320927797406) (lf 8265105225299742343240) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862863) (lf 138001461477438) (lf 140202833862863) (lf 140202833862863)) (lf 3195179)) (node (node (lf 121506572230797) (lf 17047060606) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973286921) (lf 9371972927815693402198) (lf 5973286921) (lf 5973286921)) (node (lf 15504023753) (lf 8191120055436793167880) (lf 15504023753) (lf 15504023753)) (lf 3162479)) (node (node (lf 88859811084653856798556166) (lf 8265105215404137693238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510157841) (lf 1103466580496564236) (lf 6510157841) (lf 6510157841)) (node (lf 202317723713584) (lf 999900282413105174) (lf 202317723713584) (lf 202317723713584)) (lf 16107266160)))) (node (node (node (node (lf 548883) (lf 112160655638568) (lf 548883) (lf 548883)) (node (lf 1342130966160039946) (lf 15302393956) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1744981) (lf 1130485979774369812) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 7231889378995314442276) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 1080976071224852556) (lf 112711552966797) (lf 112711552966797)) (node (lf 303125) (lf 963882483328925772) (lf 303125) (lf 303125)) (node (lf 1794139) (lf 1103500666968145956) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 1026932871938015272) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55530505150531) (lf 9371900864724097204300) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305049) (lf 1103503967650562116) (lf 15101305049) (lf 15101305049)) (lf 3227973)) (node (node (lf 14966841503) (lf 1026937274816561236) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 9150621011627589025888) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 6124994649384040972300) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 131952939335792) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 125358016593996) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406036) (lf 1130534358286712852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 7969876236634862157862) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 1035951070067343456) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 1117010368217940054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1103500667102363686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162383)) (node (node (lf 1515671) (lf 1008926169741606952) (lf 1515671) (lf 1515671)) (node (lf 125907571875973) (lf 8412679184486756958292) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 15101075601) (lf 1117021361992040554) (lf 15101075601) (lf 15101075601)) (node (lf 121509793849485) (lf 1103463281693196296) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 8781325800401094754324) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 125353654517800))) (node (node (node (lf 13221666949) (lf 14362574934) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (node (lf 16577650839) (lf 1130514567211335702) (lf 16577650839) (lf 16577650839)) (lf 25233924214)) (node (node (lf 1187977) (lf 117659287601192) (lf 1187977) (lf 1187977)) (node (lf 106115691372719) (lf 7822338331533634011208) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701903) (lf 134702523875376) (lf 69825498701903) (lf 69825498701903)) (lf 3195163)) (node (node (lf 1270064574955216906) (lf 1573036) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 15503843523) (lf 8634058128869695373398) (lf 15503843523) (lf 15503843523)) (node (lf 15504007335) (lf 8781343808202534502408) (lf 15504007335) (lf 15504007335)) (lf 3514795)) (node (node (lf 6778331173) (lf 981890284097585206) (lf 6778331173) (lf 6778331173)) (node (lf 16040714443) (lf 1103489669972656136) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485263) (lf 8781343815899115896854) (lf 140203773485263) (lf 140203773485263)) (lf 14227767307))) (node (node (node (lf 221195) (lf 128655746629738) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441764553) (lf 1130511268944838682) (lf 119311441764553) (lf 119311441764553)) (lf 1720444884563509310)) (node (node (lf 14161240211) (lf 16107044904) (lf 14161240211) (lf 14161240211)) (node (lf 12953526449) (lf 9371909869724328706120) (lf 12953526449) (lf 12953526449)) (node (lf 122610245099679) (lf 134704671424600) (lf 122610245099679) (lf 122610245099679)) (lf 3326251)) (node (node (lf 1302559) (lf 123158188621920) (lf 1302559) (lf 1302559)) (node (lf 1777865) (lf 9150666042126304673878) (lf 1777865) (lf 1777865)) (node (lf 16712081637) (lf 7969786148149640167432) (lf 16712081637) (lf 16712081637)) (lf 3441009)) (node (node (lf 100617059360931) (lf 8486484158687564480566) (lf 100617059360931) (lf 100617059360931)) (node (lf 12396716473472877395984) (lf 1130494775330652172) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 974931) (lf 7969903249436533407766) (lf 974931) (lf 974931)) (lf 112163072073804)))) (node (node (node (node (lf 1204357) (lf 128653330300968) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 16644571256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 1103473178103300116) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7969786163542802956324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980976582794) (lf 1053958871507091540) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 1080976073640771660) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1130534359360454692) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3383707)) (node (node (lf 12282159251) (lf 963886874261880872) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (lf 3244363)) (node (node (lf 1581215) (lf 1080983768879988826) (lf 1581215) (lf 1581215)) (node (lf 8043708269824413548682) (lf 9150666047623862812768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126030764498763978) (lf 6272586616372495335436) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 918834390011314230) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 139651667968076) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 1103473178237517846) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 882806693846089776) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 1144037461124431968) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 1080983770222166106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 1777813) (lf 1080987063388209192) (lf 1777813) (lf 1777813)) (node (lf 125908377182341) (lf 8855446078252865290324) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848296484) (lf 8781316786604770230280) (lf 195719848296484) (lf 195719848296484)) (lf 3359067)) (node (node (lf 2885984291) (lf 1144050656337707128) (lf 2885984291) (lf 2885984291)) (node (lf 120960038027404) (lf 1130488177992351752) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507192090855) (lf 7969786154746709934100) (lf 132507192090855) (lf 132507192090855)) (lf 128654404313194))) (node (node (node (lf 188423) (lf 15436316774) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 1130525562327777302) (lf 48934106603593) (lf 48934106603593)) (lf 16711884985)) (node (node (lf 1543675923) (lf 136350985551912) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 9150503904843137646664) (lf 140200686117023) (lf 140200686117023)) (node (lf 105784551419033653416149022) (lf 1103489672657010736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162407)) (node (node (lf 711654513434574986) (lf 14362706006) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 126457663258818) (lf 8412724221582542372950) (lf 126457663258818) (lf 126457663258818)) (node (lf 1892519) (lf 828753600028393480) (lf 1892519) (lf 1892519)) (lf 3506533)) (node (node (lf 125355869642914) (lf 9150485880549023481910) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302231113) (lf 1130522262853320712) (lf 5302231113) (lf 5302231113)) (node (lf 9372026984762366017742) (lf 6494019608349008805910) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 14630871130))) (node (node (node (lf 1269899) (lf 918844285615964232) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 136355146301546) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272279) (lf 1130525562596212762) (lf 15101272279) (lf 15101272279)) (lf 1148555360443547838)) (node (node (lf 1243039678052057092) (lf 116561118134312) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5570601027) (lf 8855419050058031251528) (lf 5570601027) (lf 5570601027)) (node (lf 140202699579551) (lf 138004682702958) (lf 140202699579551) (lf 140202699579551)) (lf 3309873)) (node (node (lf 4228112407) (lf 136352328155256) (lf 4228112407) (lf 4228112407)) (node (lf 14564270217) (lf 8634085152666482901082) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664420122824) (lf 1071957875511640072) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3391859)) (node (node (lf 126456052375714) (lf 8855446061760190873654) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 7453232287984164061210) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117004867103031372)))) (node (node (node (node (lf 1335435) (lf 12886311068) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 117661166649416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510599237843) (lf 1103478675661520916) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 1080981568782991446) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 1026937276158738516) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 1130500274633703462) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 14429905047) (lf 1080980466318344232) (lf 14429905047) (lf 14429905047)) (node (lf 125907571876035) (lf 9371927886321861476428) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 1581213) (lf 1117015864433901664) (lf 1581213) (lf 1581213)) (node (lf 8634058124478159274122) (lf 9150639029324633423974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 828753600296828940) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1277963))) (node (node (node (lf 9463472261) (lf 1035927980323160118) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 128657088397396) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557713788950) (lf 1103478675795738646) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 999903583229689918) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 1144040759659315302) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1080987068757049440) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 138001058709546) (lf 14832804045) (lf 14832804045)) (lf 3227925)) (node (node (lf 1515657) (lf 1080992560946429992) (lf 1515657) (lf 1515657)) (node (lf 8412670170696942895236) (lf 9371972926716181774420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 7453160220494521352200) (lf 15369543845) (lf 15369543845)) (lf 3162463)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 647243) (lf 1130494775062216712) (lf 647243) (lf 647243)) (node (lf 140203907735783) (lf 8191327227616722354196) (lf 140203907735783) (lf 140203907735783)) (lf 981884783653765174))) (node (node (node (lf 9740205138888510980100) (lf 17046929534) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (lf 2056411)) (node (node (lf 5570256915) (lf 1572904) (lf 5570256915) (lf 5570256915)) (node (lf 1144019871287656622) (lf 8855392028460266979400) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 1130525564072607792) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 981871590588432522) (lf 15436447846) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 828755799051681800) (lf 16040911015) (lf 16040911015)) (lf 3457383)) (node (node (lf 125355869642884) (lf 8265096208204882935862) (lf 125355869642884) (lf 125355869642884)) (node (lf 7583932489) (lf 1130534357481406472) (lf 7583932489) (lf 7583932489)) (node (lf 9372026984762097385646) (lf 8191120063133374562326) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 15704342539))) (node (node (node (lf 1206973497100812292) (lf 1053952274437324872) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080969475564880016) (lf 954873085050912840) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 1103475378200330276) (lf 15101272277) (lf 15101272277)) (lf 3187075)) (node (node (lf 10537312389) (lf 918844280247222312) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 8634085142770878251080) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 1103500668712976446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424567)) (node (node (lf 1302679) (lf 1144024268058640456) (lf 1302679) (lf 1302679)) (node (lf 99739700883462732043010058) (lf 9371972930014716657754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549855944) (lf 7969876220142187741192) (lf 136355549855944) (lf 136355549855944)) (lf 3375481)) (node (node (lf 22542605918217) (lf 9372026953419035902006) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 1103492968776024076) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 7969786158045244817434) (lf 2007251) (lf 2007251)) (lf 1008922874092453972))))) (node (node (node (node (node (lf 286725) (lf 11544002600) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 14362869846) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1103512759985618956) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7969741127546529169444) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 1026932875696308300) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1080973874617516104) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1103489671851704356) (lf 16711950553) (lf 16711950553)) (lf 3285391)) (node (node (lf 1237015) (lf 954875276826345512) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 9150666034429723279432) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818520) (lf 1103492972534120516) (lf 193520556818520) (lf 193520556818520)) (lf 3350935)) (node (node (lf 14966579355) (lf 1053954474534322252) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 9372063002007264231514) (lf 120410416455883) (lf 120410416455883)) (node (lf 58830516477995) (lf 5682263784414951669772) (lf 58830516477995) (lf 58830516477995)) (lf 3506553))) (node (node (node (lf 873787397950750852) (lf 123156846313568) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 792728653582860428) (lf 117661435084876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1103489670777962516) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 972878685722574886) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 1053962170041974874) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1026938375670366294) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1103489671985922086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301)) (node (node (lf 1237141) (lf 1053959967663112232) (lf 1237141) (lf 1237141)) (node (lf 125907840344261) (lf 9150666036628746534988) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 5534689829625983565832) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 1581201) (lf 1117019162968784998) (lf 1581201) (lf 1581201)) (node (lf 1495237412451287052) (lf 9372063014101892137072) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 972878683977744396) (lf 69826438324327) (lf 69826438324327)) (lf 136349911965816))) (node (node (node (lf 11074117765) (lf 13423050824) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (node (lf 14967038163) (lf 1130507970141470742) (lf 14967038163) (lf 14967038163)) (node (lf 9372063017957162926262) (lf 7969903274725300846660) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9731940489) (lf 1409064) (lf 9731940489) (lf 9731940489)) (node (lf 1432179319744348190) (lf 1080990367291932774) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 1269787) (lf 963870387358842934) (lf 1269787) (lf 1269787)) (node (lf 15503843529) (lf 8265123247394833252438) (lf 15503843529) (lf 15503843529)) (node (lf 13208400242012121219110) (lf 6272586614173472079880) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408225)) (node (node (lf 12013887651) (lf 136351656640566) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 7010456384819777716246) (lf 140203773485287) (lf 140203773485287)) (lf 13422911560))) (node (node (node (lf 109960827576452) (lf 123158188490848) (lf 109960827576452) (lf 109960827576452)) (node (lf 11216124826914795094032) (lf 136354475212896) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438565960) (lf 138001058578458) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 69826438225983)) (node (node (lf 10403111059) (lf 15033172008) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 8634040106774604464200) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 134703329247300) (lf 140202833862815) (lf 140202833862815)) (lf 3244331)) (node (node (lf 10537312397) (lf 109964049088584) (lf 10537312397) (lf 10537312397)) (node (lf 14564270277) (lf 9371981935014948159574) (lf 14564270277) (lf 14564270277)) (node (lf 16712081639) (lf 828759097586614280) (lf 16712081639) (lf 16712081639)) (lf 3285391)) (node (node (lf 88859811120682653817520134) (lf 9150548930943806783542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396644405983100600336) (lf 1130488178260787212) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16175194289) (lf 7969849206241004863510) (lf 16175194289) (lf 16175194289)) (lf 16643981323)))) (node (node (node (node (lf 548899) (lf 117658213859368) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 15436611686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369477) (lf 1103466581033435156) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 7969759141945038684196) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 1144026466008154188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328146415636) (lf 1008918479602712652) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232909840411) (lf 1103503965503078436) (lf 52232909840411) (lf 52232909840411)) (lf 3482023)) (node (node (lf 10256777044239291965446) (lf 1080976068271767592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412161093) (lf 8043744298613848326220) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1103512763743715396) (lf 123709958095064) (lf 123709958095064)) (lf 3342661)) (node (node (lf 1302685) (lf 1035945573582946390) (lf 1302685) (lf 1302685)) (node (lf 129207314784459) (lf 9371981940512506298464) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 6272568601973985820684) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 139649520730238) (lf 2483101701) (lf 2483101701)) (node (lf 96768634421388) (lf 126457528238156) (lf 96768634421388) (lf 96768634421388)) (node (lf 9002984002601856041108) (lf 1130488178931875862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 828759099868315690) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 1053965468576858208) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 1008926176184107098) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1103503965637296166) (lf 15101305051) (lf 15101305051)) (lf 3211535)) (node (node (lf 1777815) (lf 1080983764853276712) (lf 1777815) (lf 1777815)) (node (lf 125908377247941) (lf 8855401042256591503444) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542276) (lf 7231790284410349322248) (lf 195719848542276) (lf 195719848542276)) (lf 3490135)) (node (node (lf 1008911880251736208) (lf 1144042959756312682) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 121509793800333) (lf 1130484879457419272) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567638062) (lf 7969687075554907602964) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 136348770959400))) (node (node (node (lf 13221798021) (lf 14631010394) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571222) (lf 1103500666028621846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716307161176)) (node (node (lf 11879456905) (lf 123156845821992) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 7896125307828606435400) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451415) (lf 138001058758704) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 10404368998033136959498) (lf 13423181896) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15503909059) (lf 8855419057754612645974) (lf 15503909059) (lf 15503909059)) (node (lf 1958119) (lf 828752500516749320) (lf 1958119) (lf 1958119)) (lf 3375461)) (node (node (lf 125905692565667) (lf 1080969475899916342) (lf 125905692565667) (lf 125905692565667)) (node (lf 1827023) (lf 1130511267736879112) (lf 1827023) (lf 1827023)) (node (lf 140203773485231) (lf 7231862349700968775702) (lf 140203773485231) (lf 140203773485231)) (lf 14362001419))) (node (node (node (lf 352267) (lf 131954281513072) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 131956831289446) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 1130514567479771162) (lf 136903762043093) (lf 136903762043093)) (lf 140203773386943)) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 8265123239698251857992) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612367) (lf 134705074077790) (lf 140202699612367) (lf 140202699612367)) (lf 3178801)) (node (node (lf 2080595991) (lf 125357211877476) (lf 2080595991) (lf 2080595991)) (node (lf 1646729) (lf 9372026971011221946454) (lf 1646729) (lf 1646729)) (node (lf 16175112393) (lf 882806691161735176) (lf 16175112393) (lf 16175112393)) (lf 3457393)) (node (node (lf 127005875364007) (lf 8855419040162426601526) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473472743178256) (lf 1130496974353940492) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 811091) (lf 8191327228716233981974) (lf 811091) (lf 811091)) (lf 119859653468250)))) (node (node (node (node (lf 1335429) (lf 136349911810088) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 17047224446) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522516036) (lf 1130494775867523092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040053) (lf 882806693040783396) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 981902376980660310) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 1117004870659801164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 1103475378334548006) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178761)) (node (node (lf 14429642899) (lf 1008922871206674472) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 9371909871923351961676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3391821)) (node (node (lf 1843359) (lf 1144034163663290458) (lf 1843359) (lf 1843359)) (node (lf 8634004080183119200394) (lf 9372026976508780085344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498763946) (lf 6493947545257412608012) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 963870386285101110) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1130494776001740822) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 909828291610361904) (lf 16712130775) (lf 16712130775))) (node (node (lf 927837191354318986) (lf 1080989265364385892) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953526455) (lf 1026943873228505184) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1103478677137915946) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 12416360585) (lf 1117015860944044072) (lf 12416360585) (lf 12416360585)) (node (lf 8412670172896167502018) (lf 9150593983432754987092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789637) (lf 6272568599774962565128) (lf 15369789637) (lf 15369789637)) (lf 3391835)) (node (node (lf 2886000675) (lf 12886392886) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 1103472077786349576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735787) (lf 882806691967041556) (lf 140203907735787) (lf 140203907735787)) (lf 12214255623))) (node (node (node (lf 319495) (lf 15704752234) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1103512760656707606) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521802424)) (node (node (lf 1812111379) (lf 139649520484392) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833775) (lf 9371864833728054919240) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 1103492971191943216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211559)) (node (node (lf 8043492070650799079562) (lf 14631141466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126458200129730) (lf 8486511197877514797142) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911075) (lf 7231871349203642138632) (lf 16040911075) (lf 16040911075)) (lf 3359079)) (node (node (lf 1026915284114751620) (lf 8855355989767643299894) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510207049) (lf 1103503963624030216) (lf 6510207049) (lf 6510207049)) (node (lf 9372026984762366017710) (lf 7010528442413815775254) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 15033171979))) (node (node (node (lf 1400971) (lf 954873082634993736) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 139653681234026) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384969) (lf 1130534358689366042) (lf 14564384969) (lf 14564384969)) (lf 1148555359906676926)) (node (node (lf 10537312403) (lf 119859653066792) (lf 10537312403) (lf 10537312403)) (node (lf 5570650179) (lf 9150566955237920948296) (lf 5570650179) (lf 5570650179)) (node (lf 9371954918371161194702) (lf 1103489673596534846) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3391797)) (node (node (lf 6375596055) (lf 954873083708735560) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 7231979435594699227144) (lf 136355549855972) (lf 136355549855972)) (lf 3473779)) (node (node (lf 126456052433063) (lf 9150593966940080570422) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107619411) (lf 138001058463756) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7969741122048971030554) (lf 2023669) (lf 2023669)) (lf 963886874261880843)))) (node (node (node (node (lf 1597579) (lf 109962706780232) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 119860189937736) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 134702523645972) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817079) (lf 7969786164642314584102) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 1117010365802020950) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 1035944475413495892) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (lf 3293449)) (node (node (lf 100615985488019) (lf 1117009263874179112) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 1843357) (lf 1144037462198173792) (lf 1843357) (lf 1843357)) (node (lf 1679437) (lf 9150666050922397696102) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7969741114352389636108) (lf 1957999) (lf 1957999)) (lf 1278091))) (node (node (node (lf 10000343173) (lf 1053942378832674870) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 131955623329876) (lf 7449468971) (lf 7449468971)) (node (lf 14564384979) (lf 1130500273559961622) (lf 14564384979) (lf 14564384979)) (node (lf 17114783927) (lf 909834889216999492) (lf 17114783927) (lf 17114783927))) (node (node (lf 139277) (lf 1080992563899269226) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 1117015865776078944) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1130507971483648042) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 1777801) (lf 1117021358502264872) (lf 1777801) (lf 1777801)) (node (lf 8412670172895966150788) (lf 9371981933915436531796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 7969669054559328321544) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244383)) (node (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (node (lf 778319) (lf 1130496974085505032) (lf 778319) (lf 778319)) (node (lf 132507192058063) (lf 8781623037976501747732) (lf 132507192058063) (lf 132507192058063)) (lf 1116992772475125814))) (node (node (node (lf 79791760605864921497911300) (lf 109964048957512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 139652607492186) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (lf 2056413)) (node (node (lf 10134659219) (lf 13422362664) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287656606) (lf 9150539933640156676168) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025162959) (lf 1103512762401538096) (lf 123710025162959) (lf 123710025162959)) (lf 3457321)) (node (node (lf 10537361557) (lf 15704883306) (lf 10537361557) (lf 10537361557)) (node (lf 5973286981) (lf 9371954913417183887446) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 7010528434717234380808) (lf 16577781927) (lf 16577781927)) (lf 3391851)) (node (node (lf 1368103) (lf 8855392018564662329398) (lf 1368103) (lf 1368103)) (node (lf 7584096333) (lf 1103463281961631756) (lf 7584096333) (lf 7584096333)) (node (lf 9372022478413690945710) (lf 8781415873493153955862) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 15704612970))) (node (node (node (lf 9887797105876965343236) (lf 1080973872201597000) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564863632) (lf 963880284305670216) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762026697) (lf 1103478676735262756) (lf 136903762026697) (lf 136903762026697)) (lf 3195139)) (node (node (lf 14295474325) (lf 954873077803057192) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 8855446071655795523656) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918370892693662) (lf 1130522266477199422) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3522871)) (node (node (lf 1564831) (lf 954875282731991116) (lf 1564831) (lf 1564831)) (node (lf 99740291179273090748661770) (lf 9150621008329054142554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549839560) (lf 8191237149027105013768) (lf 136355549839560) (lf 136355549839560)) (lf 3408249)) (node (node (lf 26940786663433) (lf 9372062982216054931510) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 8191210137324945391642) (lf 2007219) (lf 2007219)) (lf 1117009265149542484))))) (node (node (node (node (node (lf 548869) (lf 1277992) (lf 548869) (lf 548869)) (node (lf 1342097980609806346) (lf 14631305306) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 6494019616045590200356) (lf 2056419) (lf 2056419))) (node (node (lf 112710479093893) (lf 1035940074951065676) (lf 112710479093893) (lf 112710479093893)) (node (lf 100067571941522) (lf 1117002671636545608) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885001) (lf 1103492970386636836) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 963882476215304232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 9372062992111659581512) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 1130514570298343492) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 12819095703) (lf 1117004869317623884) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 9150612004428334268512) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 6272559594774731063308) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321))) (node (node (node (lf 1089541) (lf 125355869569124) (lf 1089541) (lf 1089541)) (node (lf 96768634470564) (lf 119860458373196) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510330671253) (lf 1130514567077117972) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 999900283486847014) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 1144034162589548634) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 1053959973434638422) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 1103492970520854566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453)) (node (node (lf 12416376981) (lf 1117010363385823272) (lf 12416376981) (lf 12416376981)) (node (lf 125908377215173) (lf 9372062994310682837068) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 5682263782215928414216) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 1843345) (lf 1144040760733057126) (lf 1843345) (lf 1843345)) (node (lf 121509793849541) (lf 1103458883646619656) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324303) (lf 6124994653782087483412) (lf 69826438324303) (lf 69826438324303)) (lf 11543052299))) (node (node (node (lf 13221601413) (lf 13691486284) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (node (lf 16577716439) (lf 1103489670912180246) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 8781623064364780814404) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 12886310952) (lf 1187981) (lf 1187981)) (node (lf 11732696719070564040734) (lf 1117021363334217834) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 1103512761998884906) (lf 69825498701915) (lf 69825498701915)) (lf 3326231)) (node (node (lf 1270031589404983306) (lf 1008906383632629814) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15503909065) (lf 8412697199984778100822) (lf 15503909065) (lf 15503909065)) (node (lf 1612353544697692198) (lf 6493947543058389352456) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3440993)) (node (node (lf 15235113123) (lf 139650191573046) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 1103486371437723656) (lf 1695947) (lf 1695947)) (node (lf 131407411994831) (lf 7453178242589612261398) (lf 131407411994831) (lf 131407411994831)) (lf 13690830859))) (node (node (node (lf 1138699) (lf 125357211746404) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 139653010145376) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449987498056) (lf 1103486372645683226) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1720444884563640414)) (node (node (lf 12013723795) (lf 15301640232) (lf 12013723795) (lf 12013723795)) (node (lf 12953575609) (lf 8855401035659521736776) (lf 12953575609) (lf 12953575609)) (node (lf 122610245099727) (lf 134703731900490) (lf 122610245099727) (lf 122610245099727)) (lf 3260715)) (node (node (lf 14832345229) (lf 112163072344140) (lf 14832345229) (lf 14832345229)) (node (lf 1646789) (lf 9150639020528540401750) (lf 1646789) (lf 1646789)) (node (lf 16175128777) (lf 7010555456314998652936) (lf 16175128777) (lf 16175128777)) (lf 3309935)) (node (node (lf 88859811120685952419553286) (lf 9371909859828724056118) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716463577138528272) (lf 1103472078054785036) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175186096) (lf 8191210135125922136086) (lf 16175186096) (lf 16175186096)) (lf 17046683659)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155772080168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 15705047146) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972369429) (lf 1130488178797658132) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 963886878959517780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 1026932878112227404) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1130525563267301412) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 1117004865827602472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 8265105227498765598796) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1130534361507938372) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 12953313437) (lf 1144031964640034902) (lf 12953313437) (lf 12953313437)) (node (lf 129207314800843) (lf 9150639026026098540640) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 6493929530858903093260) (lf 131407411962059) (lf 131407411962059)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 12215091254) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 128656551526476) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1103472078725873686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7969876238833885413418) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 1080987066341130336) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 1026940574693621850) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 1220745) (lf 1117012562409111592) (lf 1220745) (lf 1220745)) (node (lf 117111747289221) (lf 9150548947436481200212) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542244) (lf 7453151213295266594824) (lf 195719848542244) (lf 195719848542244)) (lf 3277145)) (node (node (lf 1335331) (lf 1117024660526923888) (lf 1335331) (lf 1335331)) (node (lf 120960038027460) (lf 1103464381204840456) (lf 120960038027460) (lf 120960038027460)) (node (lf 110621361578709332299202606) (lf 828753600833699860) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1409035))) (node (node (node (lf 7231862348606289805445) (lf 15033663584) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1130522263792844822) (lf 1777753) (lf 1777753)) (lf 25233924184)) (node (node (lf 1450129) (lf 126455380754472) (lf 1450129) (lf 1450129)) (node (lf 140200686117047) (lf 8043699260418551283784) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451359) (lf 1103486374122078256) (lf 69825364451359) (lf 69825364451359)) (lf 3277083)) (node (node (lf 120407194837147) (lf 13691617356) (lf 120407194837147) (lf 120407194837147)) (node (lf 15503909071) (lf 9150566962934502342742) (lf 15503909071) (lf 15503909071)) (node (lf 16040911015) (lf 7231862342004387381256) (lf 16040911015) (lf 16040911015)) (lf 3391845)) (node (node (lf 125905692565637) (lf 7822320307239519846454) (lf 125905692565637) (lf 125905692565637)) (node (lf 1958095) (lf 1130514566271811592) (lf 1958095) (lf 1958095)) (node (lf 140203773452495) (lf 828753600967917590) (lf 140203773452495) (lf 140203773452495)) (lf 14362435670))) (node (node (node (lf 614411) (lf 136352328024184) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 136354877866086) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384981) (lf 1103500666297057306) (lf 14564384981) (lf 14564384981)) (lf 1148555360443678942)) (node (node (lf 1220629) (lf 109964048269352) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 8412697192288196706376) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 138003608961118) (lf 140202699612319) (lf 140202699612319)) (lf 3211569)) (node (node (lf 4228112411) (lf 126456723505254) (lf 4228112411) (lf 4228112411)) (node (lf 14564270277) (lf 8412724223781565628506) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 909828288926007304) (lf 16711983305) (lf 16711983305)) (lf 3482023)) (node (node (lf 100067236438178) (lf 9150566945342316298294) (lf 100067236438178) (lf 100067236438178)) (node (lf 1728595) (lf 1103478675124649996) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 8781623039076013375510) (lf 811059) (lf 811059)) (lf 1117002668079775816)))) (node (node (node (node (lf 1597573) (lf 139648446742568) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438154) (lf 112163608428616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1531272257522515988) (lf 1103475377126588436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007269) (lf 972878685588357156) (lf 2007269) (lf 2007269))) (node (node (lf 385041) (lf 1008923974744932438) (lf 385041) (lf 385041)) (node (lf 11437512784544503578646) (lf 963886881375436884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 1130496976098770982) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211529)) (node (node (lf 12282224791) (lf 1026937269984591912) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 8265123241897275113548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 15101075615) (lf 1035951071141085280) (lf 15101075615) (lf 15101075615)) (node (lf 8634058124478226456714) (lf 9372063005305799114848) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1126030764498567338) (lf 7453178237092054122508) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 981884784794615862) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856315822162) (lf 1103475377260806166) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130743) (lf 1071957878195994672) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1144039660147687524) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 1035951072483262560) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 14563844233) (lf 1117018059967332392) (lf 14563844233) (lf 14563844233)) (node (lf 7822338331541218279556) (lf 9371954912317672259668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789605) (lf 6493929528659879837704) (lf 15369789605) (lf 15369789605)) (lf 3440987)) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 120960037978252) (lf 1130493675550572552) (lf 120960037978252) (lf 120960037978252)) (node (lf 132507192090831) (lf 7969849205141493235732) (lf 132507192090831) (lf 132507192090831)) (lf 12214255627))) (node (node (node (lf 1122313) (lf 16107405424) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (lf 2089211)) (node (node (lf 1812127763) (lf 12214255656) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833759) (lf 7896161336625625464904) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 1130514568956166192) (lf 123710025195735) (lf 123710025195735)) (lf 3227943)) (node (node (lf 981871590655615114) (lf 15033794656) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 126458200178888) (lf 8634085150467459645526) (lf 126458200178888) (lf 126458200178888)) (node (lf 15504007335) (lf 7969741112153366380552) (lf 15504007335) (lf 15504007335)) (lf 3408231)) (node (node (lf 125355399856260) (lf 9150503894947532996662) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096335) (lf 1130525561388253192) (lf 7584096335) (lf 7584096335)) (node (lf 8855513644349823500462) (lf 7453250300183650320406) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 15301640203))) (node (node (node (lf 1663115) (lf 981894680399265864) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880044) (lf 139654083887216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885015) (lf 1103473179177041956) (lf 16711885015) (lf 16711885015)) (lf 9408965512754617893054)) (node (node (lf 14295408787) (lf 128655746220072) (lf 14295408787) (lf 14295408787)) (node (lf 1614019) (lf 9371927884122838220872) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 1103492972131467326) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3359031)) (node (node (lf 6375858207) (lf 963880282963492936) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 131956832239816) (lf 7969849198544423469064) (lf 131956832239816) (lf 131956832239816)) (lf 3539315)) (node (node (lf 1035927981531652258) (lf 9371981917422762115126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107586579) (lf 1130507969470382092) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 7453250302382673575962) (lf 2056437) (lf 2056437)) (lf 963886877818667092)))) (node (node (node (node (lf 1335443) (lf 112161730035788) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 138001058529300) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1144031963566293078) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 1080980471687282772) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 138001058676774) (lf 122610245066907) (lf 122610245066907)) (lf 3326217)) (node (node (lf 118209782145171) (lf 1144030862041055272) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 9371954907919625748556) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (lf 3391829)) (node (node (lf 12953297041) (lf 1117018063457157220) (lf 12953297041) (lf 12953297041)) (node (lf 5167996997) (lf 9372063008604333998182) (lf 5167996997) (lf 5167996997)) (node (lf 62129856929895) (lf 8781442889593360089100) (lf 62129856929895) (lf 62129856929895)) (lf 12886179847))) (node (node (node (lf 11074084997) (lf 1080963976596946998) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (node (lf 14967054551) (lf 134702523662358) (lf 14967054551) (lf 14967054551)) (node (lf 16577781975) (lf 972885284000301124) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473609) (lf 1144042958682570858) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1144037463540351072) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1103489672254357546) (lf 14832738461) (lf 14832738461)) (lf 3211543)) (node (node (lf 1777849) (lf 1144042956669141032) (lf 1777849) (lf 1777849)) (node (lf 8412670172896167501956) (lf 9150639019429028773972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (node (lf 909391) (lf 1103478674856214536) (lf 909391) (lf 909391)) (node (lf 132507192058031) (lf 6125012669280108625942) (lf 132507192058031) (lf 132507192058031)) (lf 1572875))) (node (node (node (lf 9740205152082650513412) (lf 112163072213068) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369121227842846736) (lf 125359358771296) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (lf 2007261)) (node (node (lf 10403094675) (lf 13690830888) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287591070) (lf 9371900862525073948744) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862871) (lf 1130534360165761072) (lf 140202833862871) (lf 140202833862871)) (lf 3522857)) (node (node (lf 10537361549) (lf 16107536496) (lf 10537361549) (lf 10537361549)) (node (lf 4899512329) (lf 8855464093750886432854) (lf 4899512329) (lf 4899512329)) (node (lf 16175128805) (lf 7231889363602151653384) (lf 16175128805) (lf 16175128805)) (lf 3441003)) (node (node (lf 56628540153895) (lf 9150539923744552026166) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583932433) (lf 1103464381473275916) (lf 7583932433) (lf 7583932433)) (node (lf 1974385) (lf 7010555464011580047382) (lf 1974385) (lf 1974385)) (lf 16107044871))) (node (node (node (lf 9887797105876965343236) (lf 1117002669220626504) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 981894682815184968) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 134702523777060) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 14295408773) (lf 981894675969933352) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 9371950412022486253726) (lf 1130525565012131902) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3244351)) (node (node (lf 1826975) (lf 963882481986748492) (lf 1826975) (lf 1826975)) (node (lf 99740291233317385855918090) (lf 8855491117547673960538) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 8781532959386884407304) (lf 1925227) (lf 1925227)) (lf 3424633)) (node (node (lf 26940786647049) (lf 13423345736) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 1103500665357533196) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 7969903251635556663322) (lf 2056439) (lf 2056439)) (lf 1008923973604081750))))) (node (node (node (node (node (lf 286739) (lf 12886179880) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 15033958496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 1103464382010146836) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 7010528450110397169700) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 1053954473460580428) (lf 112711552835717) (lf 112711552835717)) (node (lf 417829) (lf 954875284074168396) (lf 417829) (lf 417829)) (node (lf 9150593986187843240136) (lf 1130514568150859812) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3350935)) (node (node (lf 10256777031044682629126) (lf 1008918473160097832) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 1103500669115629636) (lf 15101321433) (lf 15101321433)) (lf 3195205)) (node (node (lf 14966579351) (lf 963886880033259604) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 9371972933313251541088) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 8781316788803793485836) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))) (node (node (node (lf 872488965) (lf 128654404452458) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 123158993305676) (lf 96768634470540) (lf 96768634470540)) (node (lf 9003002018649834406084) (lf 1103500665894404116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 1071957877524906022) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 1026943870812586080) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 1080981571198910550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130514568285077542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326221)) (node (node (lf 1237129) (lf 1144031961552699432) (lf 1237129) (lf 1237129)) (node (lf 117111478853765) (lf 8265105231896812109908) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 6272559592575707807752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408215)) (node (node (lf 1843393) (lf 1080992564973011050) (lf 1843393) (lf 1843393)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 7231799298206673846292) (lf 69826438291535) (lf 69826438291535)) (lf 11543863336))) (node (node (node (lf 11074183301) (lf 14228357204) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 1103492969447112726) (lf 14967038103) (lf 14967038103)) (lf 206716307161176)) (node (node (lf 11879456909) (lf 116559775957032) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719070564040734) (lf 1117024661869101168) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 1130534359763107882) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 10404368998033136959498) (lf 1116992774689718326) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14430101699) (lf 8486484176279750525014) (lf 14430101699) (lf 14430101699)) (node (lf 1892579) (lf 7453178234893030866952) (lf 1892579) (lf 1892579)) (lf 3490145)) (node (node (lf 1351717) (lf 918839889314283574) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 8191048005539336503318) (lf 131407411994799) (lf 131407411994799)) (lf 13691347020))) (node (node (node (lf 106507) (lf 126456723374182) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 131956697071716) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509781) (lf 1130507970409906202) (lf 123709622509781) (lf 123709622509781)) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 15704342568) (lf 12013756563) (lf 12013756563)) (node (lf 12953575601) (lf 9150548940839411433544) (lf 12953575601) (lf 12953575601)) (node (lf 140202699612375) (lf 138002266783818) (lf 140202699612375) (lf 140202699612375)) (lf 3309867)) (node (node (lf 990878240020267148) (lf 116561118855252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490495625) (lf 9371999949413457674326) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 7231916385199915925512) (lf 16711999689) (lf 16711999689)) (lf 3342703)) (node (node (lf 88859811120685952352403462) (lf 8265123229802647207990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716473472877428752) (lf 1103473177566429196) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947)) (lf 17046790270)))) (node (node (node (node (lf 1138821) (lf 125354795368488) (lf 1138821) (lf 1138821)) (node (lf 129204227498147) (lf 16107700336) (lf 129204227498147) (lf 129204227498147)) (node (lf 46734814781461) (lf 1103472078591655956) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 7010555471708161441828) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 1008922875233304660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 1035940077366984780) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 1103512761596231716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 10671546515) (lf 1144026463994478632) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 8855401037858544992332) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1103500669518282826) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 15100797085) (lf 1035947772606201946) (lf 15100797085) (lf 15100797085)) (node (lf 129207314768067) (lf 9371999954911015813216) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 900819991501799478) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 131955086458956) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1130493676490096662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 8781650071668893925418) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 1117015863360159840) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 1035947773948379226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 1103512761730449446) (lf 14832853197) (lf 14832853197)) (lf 3260687)) (node (node (lf 1515669) (lf 1026943867054456872) (lf 1515669) (lf 1515669)) (node (lf 125907840311429) (lf 8412724220483030745172) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 7969660047360073564168) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342681)) (node (node (lf 2617548835) (lf 1144046258291196016) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 1130485978969063432) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361574202983892762670) (lf 7969759133148945661972) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1409163))) (node (node (node (lf 73735) (lf 15302099044) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1103503964563554326) (lf 53332287348821) (lf 53332287348821)) (lf 16712130777)) (node (node (lf 1204243) (lf 128654404042792) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 8265060189303468556360) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418591) (lf 1130507971886301232) (lf 69825364418591) (lf 69825364418591)) (lf 3293467)) (node (node (lf 120407060603027) (lf 14228488276) (lf 120407060603027) (lf 120407060603027)) (node (lf 117661570236610) (lf 9371927891819419615318) (lf 117661570236610) (lf 117661570236610)) (node (lf 2023655) (lf 7969732104954111623176) (lf 2023655) (lf 2023655)) (lf 3457381)) (node (node (lf 94569074278532) (lf 8265042165009354391606) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 7969741119849947774998) (lf 140203773452463) (lf 140203773452463)) (lf 14630469643))) (node (node (node (lf 1155211) (lf 139650862907518) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 131957099724906) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 1130522264061280282) (lf 136904298930391) (lf 136904298930391)) (lf 1148555360443678910)) (node (node (lf 5704425491) (lf 112163071557672) (lf 5704425491) (lf 5704425491)) (node (lf 5033730115) (lf 8634058121173113978952) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 134706147819630) (lf 140202699579599) (lf 140202699579599)) (lf 3244337)) (node (node (lf 6375596059) (lf 131954281644144) (lf 6375596059) (lf 6375596059)) (node (lf 13490495625) (lf 8486511200076538052698) (lf 13490495625) (lf 13490495625)) (node (lf 16712081609) (lf 972878683709308936) (lf 16712081609) (lf 16712081609)) (lf 3359091)) (node (node (lf 126455515504802) (lf 9371927874227233570870) (lf 126455515504802) (lf 126455515504802)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987)) (lf 1008918476045942860)))) (node (node (node (node (lf 1204363) (lf 1409180) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 116561655005256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1531270608053633044) (lf 1130496974890811412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 828755801064947750) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 1053959971018719318) (lf 253963) (lf 253963)) (node (lf 11437512780695877238806) (lf 1008922877649223764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 1103478676869480486) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 14429708439) (lf 1035944469373550632) (lf 14429708439) (lf 14429708439)) (node (lf 117111478853827) (lf 8855419052257054507084) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 1130534362850115672) (lf 15772459235) (lf 15772459235)) (lf 3211601)) (node (node (lf 1286289) (lf 1080987067414872160) (lf 1286289) (lf 1286289)) (node (lf 8634058123378647646346) (lf 9150666049822886068324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1126029114627145898) (lf 8781343810401557757964) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1008906382558887990) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1130496975025029142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7969876242132420296752) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 1080990364876013670) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 1053965470992777312) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 134702523826218) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 14564139157) (lf 1144039658134208552) (lf 14564139157) (lf 14564139157)) (node (lf 8412634141899923931268) (lf 9150611997831264501844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 7231799291609604079624) (lf 125909316706469) (lf 125909316706469)) (lf 3473755)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 1103473177297993736) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 7969903248337021779988) (lf 132507192090799) (lf 132507192090799)) (lf 105565330522123))) (node (node (node (lf 9740061023700435124228) (lf 16644276344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 1103472078994309146) (lf 66526963769431) (lf 66526963769431)) (lf 2056427)) (node (node (lf 3422773267) (lf 918834384642424872) (lf 3422773267) (lf 3422773267)) (node (lf 864796144030826654) (lf 8265096218100487585864) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 1103500667773452336) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 981870491076804746) (lf 15302230116) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 126458200178882) (lf 8855446079352376918102) (lf 126458200178882) (lf 126458200178882)) (node (lf 16577847527) (lf 6494019600652427411464) (lf 16577847527) (lf 16577847527)) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 9371864823832450269238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510190665) (lf 1103512759717183496) (lf 6510190665) (lf 6510190665)) (node (lf 9372026984762365821102) (lf 7969759134248457289750) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 15435874315))) (node (node (node (lf 1155085) (lf 1008916278163537992) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 918844288031883336) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622493385) (lf 1130494776941264932) (lf 123709622493385) (lf 123709622493385)) (lf 3162371)) (node (node (lf 117108525670547) (lf 131954281152552) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 8412724213885960978504) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194654) (lf 1130514569895690302) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408183)) (node (node (lf 1302683) (lf 1117002670294368328) (lf 1302683) (lf 1302683)) (node (lf 58829979607107) (lf 9371954915616207143002) (lf 58829979607107) (lf 58829979607107)) (node (lf 136354878750920) (lf 7453367386077380771848) (lf 136354878750920) (lf 136354878750920)) (lf 3252619)) (node (node (lf 26940786663461) (lf 9371999931821271629878) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 1103489670241091596) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 7453277323980437848090) (lf 2007267) (lf 2007267)) (lf 1008922871206674443)))) (node (node (node (node (lf 1597587) (lf 116559776546900) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 131954818023496) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 1103486372243030036) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 882806693175001126) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 1008926173768187994) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 1117009268706312276) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1103486373450989606) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 118209782210711) (lf 1008923970718318632) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182403) (lf 9371981929517390020684) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 15100780689) (lf 1144039661221429348) (lf 15100780689) (lf 15100780689)) (node (lf 5167996941) (lf 9150666053121420951658) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574827) (lf 882806691430170636) (lf 69826572574827) (lf 69826572574827)) (lf 112160656154700))) (node (node (node (lf 13221568645) (lf 1144014371380248630) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (node (lf 16577667287) (lf 138001058545686) (lf 16577667287) (lf 16577667287)) (node (lf 16577781943) (lf 1071975470918910040) (lf 16577781943) (lf 16577781943))) (node (node (lf 139273) (lf 1144046257217454192) (lf 139273) (lf 139273)) (node (lf 69823216672815) (lf 1080989267780304996) (lf 69823216672815) (lf 69823216672815)) (node (lf 8265136760400524181660) (lf 1130514568553513002) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227927)) (node (node (lf 14564139145) (lf 1144046255204073512) (lf 14564139145) (lf 14564139145)) (node (lf 14430052547) (lf 9150666041026793046100) (lf 14430052547) (lf 14430052547)) (node (lf 61029808365607) (lf 8781325793804024987656) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 12013854883) (lf 128655075131446) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 6272586621870053474326) (lf 140203907735759) (lf 140203907735759)) (lf 1573003))) (node (node (node (lf 9740205152083120300038) (lf 116561118724180) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11216124826914795094032) (lf 126458870415456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865737) (lf 1130500273828397082) (lf 66526426865737) (lf 66526426865737)) (lf 16779215068)) (node (node (lf 12013707411) (lf 14362001448) (lf 12013707411) (lf 12013707411)) (node (lf 9371810785588483047582) (lf 8043744296414825070664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025162911) (lf 134702926594110) (lf 123710025162911) (lf 123710025162911)) (lf 3162411)) (node (node (lf 86322065875085) (lf 16644407416) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 9150611998930776129622) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999717) (lf 7969759126551875895304) (lf 16711999717) (lf 16711999717)) (lf 3457387)) (node (node (lf 88858040197222780681601030) (lf 8043744286519220420662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096329) (lf 1130485979237498892) (lf 7584096329) (lf 7584096329)) (node (lf 7584210993) (lf 7969786155846221561878) (lf 7584210993) (lf 7584210993)) (lf 16107044875))) (node (node (node (lf 95118293082253) (lf 1144024266984898632) (lf 95118293082253) (lf 95118293082253)) (node (lf 450611) (lf 1008916280579457096) (lf 450611) (lf 450611)) (node (lf 16711885013) (lf 138001058660388) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 117108525670533) (lf 1026930672914726952) (lf 117108525670533) (lf 117108525670533)) (node (lf 1728707) (lf 9371954905720602493000) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1103512763341062206) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 10671579287) (lf 1008918478260535372) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 9371999951612480929882) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 8191327221019652587528) (lf 61030076801099) (lf 61030076801099)) (lf 3449251)) (node (node (lf 1333091880732508196) (lf 13691781196) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698602707) (lf 1103503963892465676) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 8781559990880253329434) (lf 2023651) (lf 2023651)) (lf 1117010364661170262))))))
set_option maxRecDepth 524288 in
private def p29084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c00081048de31bc404e47b1987e3cfc0b587b093230ef479a47b180a202e411d806b0f62264405983b71e65264632c8655014a06a42f284f90bbe33b44d78991098a265a3d8c65700ea1ec42c08ce69e7f318c79ec1991e093c966658f1d84a23bfa78cc2511e3a06d4792817b1e313cee79b809c8d071a0c04e4f398eee1afa79bc6bf1e631ddc35646838d061aba78cc251018a01bc78c82db0caa0b8405982a31e423cb47988ccb187e01441db8f35846a0304799c09d0bbe1bc635882610d0b1a143784f31987e05ac6314f2f9e5e31c40b98c2a9e5f05ac0b78c509e5b01a40358c5c9e3b09440378f1905b619540bd82e105320a8c06280b31e423c7465c8c3f1996318c11d816b00d20edc02880c11dbd3cae62f816b18753ca662e816b186d3c7e3c386ba9e3b195412882e105323c7c01c8f1c9da3027476886929e4b0a640f64f1f84a201bc78c82250caa0b74062819901153c7663f8ccb03fa2f0a466c6570caa233c46985a311993c6632b81bd04313bd632a82e305320b624ccc28d1e390b6e16d8f0919b91a0e34186c102090b6e4cc82db04b208941268eff19e13bc611880531dbd26660bd89989d933bd436849999e320b6c1108cdd1e3e2f64778899903f63b2465849999e323c846398ef1051a3c7c5ec804f05b6088466e821f198e08bc79286790d761b447718cb1054631544cc8f2782d60412792cf1905b6088466e8f1f17b202f410f8cc7045e1bac12e4f2384a20ab2790c15d1e093bc632a8ef105b13c7e09c8cf09e3b097474881de9e371e1c3684f1985b63c5e7848f129e2b1e243644f138cae3c46113822b00e609347864f0f84563c360db82189e171e243554f0982f619541238f0785ce0b72782c6591e0701c40aa4f018cf21a4c02b4eff8caa05ec77ec2e505b93bee0c08ed69df31b043b186d69def041402b86bb1deb1e1c3494ef38f121ada16dcef519e20b8c66e817b11860b6c32a81d1192207dc6588ef305320b8277ac17b0caa0b74779c8c305b609441238cb119ba07dc0e88c909de30b946784eef8f1e1dba776c65703b301cc0ec4999819e03544cc4e7b80ea39ea775c6850db13ba609c8bd88eb71e2c3ad4ee78db2027434286b09dc3196477041d9849a08520e8c1d10026076214dc65505363b9617282d89dc706cc0ef4ee181c6056276fc25d1db702743758ed18f0e1aa2729c6590cae0efc344ce951a290b6e16d86891362195415e8edf04a2091c6588cdd1da2234472988d29da307ec5ec869100c63b4476d4edf8d121954769c17b05c126c632a89ad8142028c1704977836a07b216dc2db0d131a244bb865119e125c6128876b836a07ba345c68b0ed51a263448971056633c2344c977089a195415e89a9135a1a2430e861f134a26342ae8655135e25e423883df13351a4630285f5007a00fc29d4689857a25dc22689a90caa195c4d586470ef21a443a98689135e15744d889a48d1325dc22686470efa1a243b487790d220af44d486550bc23b4c4d288d302762f640fd855119613b4e3a986550cae26ac4d8c5130a8126b632a8657135611341b8856b0ac22f644d789a511a6187428986470ef21df434886890ea61da42a181fb0bc126a630d8eb70ccd25de7698657135a25dc4d449ad8bfa17d415b86529347005401081ce92ef3b4c32a89b112ee26b42ae89a30c46144c76f87930d121d5c2a04edf8caa26c415e866692ef3b4c76d897693333b5c639497792ee345c32c865706b60d841ec83df1a1a2f644c289991d2a00fc73b8edd8186018a76dc56d12bd3b6632d86070bea0c942134ed78cb23b5603881589da70af4768ce531d993b3e3bc86910ea61502766c65512c1394e30d8e529d970f2c2254ec9853233c2763c61b0c910b6e32a82d9057233c216cc2db015a0b62762c6570caa09542ed8ec3815e0b72760c6410566046414082aa8df7185c19084b9084d1a3e34786fa9d7f185c23586529d7b06fc0e086108d1b1a343c14eb79d6e1e3275dc11905593ae630d86688de71e2c3794eb78d221de43254eb58c5210d2759c61b0c953ac674180228deb1e3c37a4eaf8c2e0fdc23684bb01f610a2756c3f108293aae257865e8e3f1dfc38f4ea98caa18bc33741d3808e074a398c7310f1e1de2753c0cd04e51c963c787249d4b09c413480b29d4709341084ea189720cac1d64e9f895e0e2c1d64e9d8efa1dfc3a24e9b88a23a661f784129d2f004400f83349cc30bf47304e9580ea0f1417e83989d27097c748c6d10f0e1baa747c6550cbd3a363b186c09d170f14744c3511d0f151c2a786109d0b02ac0114e83837206ec3084e818c7a0f141a84e7f878a0d3a73ec0750cae2f5473dc3c7073139e61e780b29cef12d41d84e758bfe182c2254e7382fa13d2738c3b907cd1ce63c387389cdf12d41da4e6d8c2618bc3294e6b815a06aa539c6550cae29ca734c0cb00c5399e1b780629ccb033417482789cc709242ec4e6180ea0f141c844f7979a122c5ea44f389ee02bc2794e5f897a197a72ec24f0429396e0de82109cb319242968e578ef61d363c5874c9cab12d432f4e538c92199c3bc8e518f1e1e32595cb2b1662114c5ab4b2b88ae11745954e4f87f60ff401141f5837a092c0fa4e4d8986392e1f9848c9c93392422b845914fd392653d84611541391e1ec83df1635) (ReplayFast.packedGroup 6 0x3ed617a834e9923331c10b8c909f6708e41178cce9d7302bc05686550cae0f044668d189827009c0148be91d72304a63bc6590cae31da798c241198d3bde05f809c932f195432b88cc8007013c4cb873f0db2077c00380031ded265e027869b0d86265a729c3c31ca5079679881e49ea7085c65d80af014202b4053865b0cb2195c13c8a710bc634042c08cf7072a3d4c1cc4fb19f4e2f7a7d7c6590cae0efc74a8c489f5b333c1488c3a9ec719541238f628d973ce43654f0d8bc6174a380c0731e190b0e0d982c30caa195c37e87010eee1cfc36a86b103ce027429e83c31ca609242ed4217836e085a367c16d00d21b3a384c7770e113eae0db82269f53178c13c4fa780de195c10e82149f4b09247d1c5e30bad1b3e16181450e021cfc3674fa19e8a02727cfc043043e3e760db81ce9f371aac04e4f9980e63d7a7cbc0c704e5085e32b80730436085a7cac04f016e01e402c8f938d2e1a8a7c8c0d502093e3e2618b869f1b19540c08f6f848e0b72467c3f108251b7603582048cf33dbc0aa8f8d14e6233c33c8f911f1e1b72382c71d0f011b765f980710c1217f432b81771e423c5c15582b103b63d7c1138259019a0ba4122827903de158c0ff86dd0e0a1e147638ac49f2319e4467807102ee3b5c790801d1f151b6e3c0876d0db607fa7c7cbf30c1217f400e81b51df60ac27c6c8cf00e2071c0bb8f211dae007433c8f8b8cae08ac1148f89848608627afc6571ebd3e1e3b186e4919f233c606812f18c53e1638d87030d4d1a96373873f0d4929c6063822104e5233e0aa828d1ede03b46318129027204f46158bb118de01440148a7118ce05c446786bb0f0e1a4c1b080bf00b129c614c8f0914e13d2e03780c704423d2a7c0cf0918bd1a1e343871a9ebf06f4125821894e3316c0fd8c5e94c309140f6471d8eda1b6a2fac5fd0c0e04a409e844a82ab3dac38e86570fb63d7c32b82b914e21f6c32d85f50cb2181c0c88199034e04f40aa8a6108523e146374f5f8cb23e04631471d8cae1f6c7b586590e3a29c415c8f5f18c51c7632b89bf14e6189c7b5871d1f123e1c51c4f898cae11740d38a608e3b03b432c865714aa192c3bd878b0e3a3e1c7568a389f0f195c07d88528d1b1a343914977848a25da74ece9d0a053e1622e8a389f07195417182d89f0305dc0cc81548d031a0464c4f7f8aa207ca399c78b0e653df679c86e29ef7140c74e864a8efb1dfc3be4f798d6202727bbcc6717e6310a7bacc3f1ee72fcc6314f718f161c727b7c65711cd3db610c8cba9ed7195c5064f698bbe29ba7b3c2e318c53d9631284c70cd13d8603886571ec13d8e0c082e09ec3085c10a801d015a3b5a7afc17701ba05627a3c1771e412fce0bf8bf29d7301c432c8eb89e5301c432c802700522fd46108eb981ba057c0ab478d8f1e1e3475c46b78d6e1e2434a429b8536230a77ecc5d0b0231aa14dc2591dfa1ec414d8c9d03ee07ec63f8bc3019200f477fc36b00c53bf614d86090bfa195412a817b05c23bf415688c3193a07ec0938bc289ef13dc5d84efd84aa19540bd82e105363bb432b82a30a9a174c2ed81ef0bba0edc1e7801d1df63cb4797865505c20a8c61f8051197208bc06086f09d9b0f3c27c4c77877e3d723d2c1fd18ed0a6e12c829b0f4a1a02466c54d0bb50a6e14d87a584aa3bfa33ec6551df90a6e09c829a8cf3195c4ad429b8cae256c33e809701260b6c776829b1dfe02a405887a51e522eec0fd86788f4b08c40ed80530cb2195432b85810f4a07ec46688d30a7a167c74a8f468f4b05a432c8657175e2f340b583991762007c76b467d85b608c40298eed05363b347af867d03f604e40978baf17762eac03581b301a20414360876301821e92467c10501aa034460647a580a61abc36b809d0b4e079a33ececd05b608c402986590cae233c3d2859f0b4a3a5476d81390cf93d7e32a828d1dc9081e1038f0b813a3c2c37046df8f0e1b7a7abc6590cae3a5465f4f51820a30da79ac0bd01722e9a33ec0bd0cfa16045e649ab83ee07ec5da46978eee1a5a4d3c05303f63d42340c29b0f6226ac7ab82db0cb2195c619868102d205ac62d8eff00e23b5c79080b1049a007c78985e5192a0e642ef8ca70b02269a4d5c65700ca01a40358c5b192a060479a46818f6230cc4d5805105b60ef411a8655013a1ab434086bf05ca0b6414681049ebb3a546534f5b833613e27acc051013a3cdc0864f57817a04e45dc49ab819e03544d54f55818202727a9c2f7076926ae77d8c5a8ddb02bc170467d9dda02f409c8bba8cf33bb40c08ed701ba305c02982350cae19541728f2105b22fac146802f00f21a7c35086790cfa1b4437681e504be16742d089aa9ea300a402b4f4f8caa18242fe817b1dfe0ab41704f4d8f121a8276dcedb04bd3bbe2f88eef0e953d2e021808a8da71b4c7a4c7890dc13cc679886d49e83014c7a04f3f87963cfa7a3cca7179a3d0405e8e929e8b1aa43c3869e9343196c01c803b02cd1ace2cf89a08d0f027434386b29e871ab404e4f418366078279fc6590caa3c7279aced7049a3cce00e82189e4b093410c4f198caa0a3478c82d89e3b111c27e4f1985ca332a770ce9519a92fce0388ee08f633c647898eed1e3a1ec465c49af9d2a31aa3d8cf2505b63c6478e8f1304a219540bd82dd05c20a8c3d88bf2932f)) (q (ReplayFast.packedGroup 6 0x1b846568d01198616040d9820a9a030b146568fd51a320f04034816d009e090404e8d0119b207ec2ef82411db5340635487870d3e0b1403482431f4e30040138078990f029413c46818d023272640c2f7018e0ed237fc2db1a011b56013807c858b195c32c8e9505890b1e158812905510b167ea848b1ca605bc034804f017e0b14116809d0d5e1d8c37f82c7197e1b5467b8251048e329c66a87e783f63bc236ac48b1a2a195433186d5048a321a36ac48b1fb63452163cd150caa09341218cf70bca33543318c80858b122c05f8fd51a2a394c0b780690586013c32a82c7058a32fc11d809d0d561ab43c487770dc21afc36a87e719ee0b841468fdc8fcf345432a86630fce02cc0668c878bca3354640c5df14e91b5665381b3047601a410242c5809e195c0398f5f0432329c01081ad036e08fc643809d03f200ac35488d50f0e14f416242c7891602fc7ea8d151ca605bc03482c3009e19546408cbf0476027435686af0eee1d8c36a86ff058e3f2417082dd051a3dfc653829919cd3dfe0278ee303f6339c1718cd4858f122c68a823b02de198c163828d1efe3f6e0b7823b0cc60b1c2458ca705223f4c7ecc12919cd32060558fd509163454729816f00d2013c32b8f5f0432329c0db823f190e02740fc802b19013f5632c86571d2a3f646898069009e195432b80bf07723f54058822d0492094c12a824f19b232b467e8cc303f606cc0b68fda9fc717442ee8eda9d2307ec1318e911dc53f8632a86571f7533b61718cec9fbb0a8c7c88fd297df02f405b8bee9fb33f541298249045a02c4245816f00d2196432b8fd91d2a3f727efc7870e2a0f927eec04f0caa195c66a8ca7017e0eec0d981fb1fb7027446a86a90a7a1e1c2e886eb0bba097a7eccfd5049e122c7ab4fd58caa195c1e68fba9f63000402c4eb99e1233624cbc0c501650b0e05f82c3015e02b432c86571d723a544cb8fb09d7305dc1618f991e5a05a405780ad009e3f540bd817d1f9e3ae404e86ab0f121b240a44fd798aa03540a54377988631241bb837e9fab05dc1618f991e5a05a405780ad009e196432b817902f605f47e78eb9013a1aac3c486c91d2a3f4c06a81449fa731442458c489fa3346424586889f9f3f3c11c823b132e34027e7cf991976265c7984fc39e623f0a75cc0af015a196432b89971ca63ae43db46898cb2195c3444fc98cb2195c67e8e95091633da7e2cf570916330a7e1ccbb047634027d8c2c31f3205dc7d7c6791dfa31ca1bfc58106fd3cc611c8f309edb0a340f64f5d88623c0606a81069deb3bd46764ef78d2e1c62104c58104110dde11c80090016052c1bb820a9dcf1aa404e4e939f6608cc65d42c382f20b0a1dfc6590cae0efc4d74c819e021aa2617cf5318bd235e46b823f0482328246bccb1047a34023dbce951a250b163498fce858705f4161817702d202b4053804f0cae30ac6198c5100d20b147d787b7186e086401081b7185e07e446b8c55047e320446a80bd016e3ec461d4c81815e17f4303853d18ef0d5c1a88a7186d2112a46bc2c302ee30ac0be8c51014e02bc32b80ad0f6e30dc10c8c33036e30bc0fc8faf058a01a40b4804f0caa176c29e80bf11aa08f47a78c4291ab3b9c0f047b7858605f46288faf18660b140bb8c2b00d205a405780ad009e195432b82370f6e31542ed853d11aa078436c873f0d623bda46ac1fb1ea630ea3dbc2c302fa31440bb8c2b0cb2195c7e68c4909161bf62c08a54858b02b40538657035a06cc10c8c36832b05a432c86d90daa1cfc3bb86c30dfa043416284c709963ef40ca89e6858731dc46b8291020618242fe82bd05622354148823d02ee05a4057804f03f607e45388fbf18c6317c62c82e9042e02fc3db82c318b929c60fd829102fa29c47e18ced05d23362538c6591eba26e246bcc77020605dc056817d1f8a3f24633806911ae07ec0fc8ce1199e0ba453848d782ee3f246338c77020618242fe82b1015a05f47e288d719c232047494f53815e195c32a80ad1f453a4e0bb8c670cb2195c74a8cf7091623ca640c17718ce01a47b68169009e0ba47d680bd0462320468083c31dbd320611880af015a195432b85db0bae14f42ee8e9303c129c60b480a1015a013c7b68ccf190209e410b8a710bc63d4c65d8bf51a0208dc05b83c3040d3f3e1a8835900b53f3632c8fcb8cae3a527e3c78b0ee31dc42f848d79eda05a402788d71f8e077a46bc0af015a029c32d86590cae08c411b8ccf197608647d3802117ea0e641d88cf7073e235a7e4c103015a3d3a7e3c6d90e7e1b0c7c84fc59e9e33f27e1c069047a05a405080ad009e07ec0fc8cd9191a09e410b8a710bc6330c6008d19036602dc1de8fc19e1608127dfc17d18e13eee2a585da9ebb19544e284c5032626ea63bc17d195a31dc05681031e9e32840bb8c5b00d205a405780a7009e196432a86571f7632c42eb85dd1eba325410c821500420e64653848b1f7a09b464c80bd04661bc27dec65914093d760be8cad02ee316c32c86571f7a28142458f5c9f7b02b40818f4f194208e405786570caa3eec65885d70bba05f46568c771f7a32641748c9c9f7b05dc62d806902d2013c05e86f09f7705f465680ad02063d3c65086550cc606445094fb9809e07e401580568ddf1a5c3774fb79da2017a7b6c0ad014e195c0d681b31ed9) (ReplayFast.packedGroup 6 0x27435587890d92295452d814b01b2035c2a58a530a26188c2a08fc70ea91dc62cd8149000601a402786590caa195c667816d1d2a0f3475c8cd51ebe32d47bf8a5514b6152c04e858314a61aac31187890a821b243aa814b0f16036406b8770800300040a54b7d99ee16045be4007800601a40a5800704090dde32c86550cae337452a8a5b0b3e295a0a4c37702920edc1de83b91ebe1a22676c73d1e3a310a37ec6590cae330c68c8e950dfa344a0a4c14906ee091400182c30cb203343e880b282933c240a44b4996fe2dc42638b48829305241e5873c82930ddc7cc83cd0006196432b814919761bfc74a86fd19ed05261bb8f99079a3f0c034804f02910b1632c865505891cf60b6816f19f90dde784837683cb079404e437f846e3b8a1bbc73d06ee0dfc03482c3009e196432a83cb09fa33b421888d71fd51c3e3c4870e86ef0ddc39ec3b7077a0ee4676868886ef05b41bf800300d20b0c02786590caa195c39e84fd086233b446b809d0d561ab43c487770d921b8438786bf1e023f9474a8f3f191a0ddc7e480cd19f701cc12180b2992301d41ca473d87960dfe0018069009e196432b8f1909a60dfc67e816f1d2a33dc67688d70dfe027435587890d921c3c7ab8f5c89a7196432b83bb07721eda1bfcf1919da235c32b86591d2a01a40b6804f013a1aac3c4870f00061954795836119f6134c52d837f02da01a400186ab0f121b247eb812b1a2d134e35787630e7a1aac3c4870f02da000c03484d3192133ee034816d009e027435587890d92000c67d4f2b8d561e2436486a90f0e1a4c0b6800300d2013c7d8814a86ff0dfc7954fcf8cae01cc10a8fcb84de02ca78cc00300d2013c32c8657076e3c6467e816f1d2a0f3467b88d70dfe027435587890d921c3c67d8f5d86fe0de465d839f0da22fd27abc00300d233ea795c6631a25134e32d86590caa3cac33184d307ae0de458c8f570da20ec2795cd1319860de4368839f18013c6602783cd076e01a40b688d70293052404e4cfb8012052a162c66314b5052635587890d9205b400180690291000e05f8fcb00060b147af86ff077a33ec3d88ccf046a3fb267dc2c5048a3c240018fcb058a3d7c37f83bd1f9e3fb2162c659058a19541618fcb09fa10c40018cfb0dfe0ef47f78f090bca3d7479f8f190bbe3cac0b58c3303f623a2795c3bd00d2013c04e86ad0eee1afc3f38fe49e3301a40a18f2b1876035478c8f589fdf235c7f6c2c50cb219541618fcb09fa10c40018069009e3fae79f8c4301aa05ac7ddc09d1e6e041a67dcfcb0caa195c67d822d1f7533ee0018fcb19da196432b8fb719f63a541dc8cf69f6f195432b82551f7533ee16286590caa0b0c7e584fd000601a40278ca1199e07ec79f843d188633ec0b583611f6d3fa615182e09fcf196432b8fdd80ea0e627e5c3cb05893d7611a823f1931000e05f8002919b091405942098dc20822375c6550cae0ef44668688800719647e580028b4b0d741f140038dd605b416280690586013c32c86551eba0edc27e84311fba3cfc62480d5020e1b043b186e500063d7c1de8d14800731241db8239057a18242fe8655194e0ac40d982910416271400185a503f634546768cd49fbb0ee47ae4ced8caa33b27aec6eb047205b416280690586013c32c8655013a1aac35687890eee1b8435f8fdd04123cfc1e58f5d18913f76375823900d205b4027809d0d5a1ddc35f82c50586196432a83cb09fa10c47808f5f1fca3f746468f3f18913d7e32a865711993c0632c865505860f2c27e8431009e3c047af4fdd8cb20b1432a82c3079613e427f84fd08621bac11c806902da013c04e86ad0eee1afc35587890dc21aa43c387150cae3f940d9820b06ea32347af854b0ba217747384f5f9e7e3152646c16d00d23232104c23900d20822375cfcd1ebe0ef47af824102da0b1403482c3009e196432a809d0d5a1ddc35f86eb1f323cfc1e58f5d186d1bae7af82c51f923f74162816d048201a4027809d0d5a1ddc35f86eb1fcb0b0c02786590caa3cfc1e58c331ebb3d7427e46eb8482013c04e86ad0eee1afc35487870dd60af416186590caa3f9405884fd08623cfc7f381fb04b93f9e0278fad021630ea7f2c0730586195c10a8219036e08ac1e589969fbb01cc16282c304863f6e1e58fd5819a02ca7e4c24100d205b416186590caa325479f83cb1faa30da7afc2c51f9234541dc8cc700e63d7c65882bd11ae05b403482c30cb2195479f83cb18aa3f5627e80d5052210c47ac4c918d521e1c3498cc700e63d7c6588fb919213f2632a8657079e3f24466c25311993f2616183cf02da34047bf8f3f1d72325465a8c371f4f07ec7d2c29100053dfe119823d19313bd632c8655079e13f4218816d00d23cfc75c8c95191a30da75cc6550cae093c7dd4d018caa0f3c676c6571f49323606a82911eb10b1632c86571d2a02fc16246d184863e9a162cfd5058a34646898d0119fa1b446618581191a32b477a87b0991b0b1432b8c8d19b207ec4734c8d858619541238ced05b91b46161804f0caa195c0398f5f049a32b410c82e1047e06b40db828d191a07e40ef86d10f0e1bac12e8eb89a033f541628d19078201a4027816d0482027435587890d921b846808f99198616041058007028934067ea82c51a320f04034816d009e090404e86ab0f12))) (q (q (ReplayFast.packedGroup 6 0x7c00e80030d922fcc798804f029631246128cbf005201ac36b809d076e1baa36bc04f0d521ab43c387770d261afc02c8107020a0d64218828d0dad052e04b80071f323b8432c80710586056406e80cf003e007400186c917e63cc4027806d17de000433c8f990d5e013c35486ad0f0e1ddc34986bf0296160460b8f5100520a3402c810706b210c436bc1ed03cb02c41a7414b8d5a1ddc35f86a90f0e1a4c0278c29005201640838359086215441a94007812e000c00082c30cb2195446b81e51e0a001c1bb83cb1eb5001e001809711ae07943648bf302961b5c003414b812e235c00181e500e22fcc36486590586056400e80cf02961edc1dc8f6100da196403882c302b2033c3648bf3009e027435486ad0f0e1ddc34f86930d7e23545be8c1300f22fa402b821f0f492df60368eb891ab013c61d8b7d19311ede32c80710586056406e80cf003e2fcc5f18d0d0f6d079600082c318e63b8462f8c6b18b601b41e081e502e20ddc79f8c2a83cb07ec05e80010cf2013c04e86a90f0e1a4c46a8c2b052207942ce8eda91ab07ec05e800111aa036c4d38c0c91ab01cc000804f1f72015c62c8025005a06dc01182f518d11abe6028c54877f335465a858119b9052e32b80b104323a4204bc3cd1ebe0f3400180010586196432a814b00e22fcc0ac80dd077e025c0b88377181213f421e80291e4231345ef83611f290efe00183cd029601c45f982c30d9219640ac8fe1049e033c7bf804f0caa0efc27e843111aa32546198ca700d6041c36087630d5e2fbe1dc809c91ab0f3432c865505860efc27e843109f2000c0a5807117e63c1436481591fc2093c0678f7f11aa07ec79081a1044e231246accd51f5a30ec03683b91eb10efe00183cd029601c45f982c30cb2056400f854b0bfa181c63b414b9efe000416186590caa317c6358c5b017a07ec0a584fd088e30ac0b88fa4829700040368c5f03f602f402786550cae0ddc63883bf02951b5e6538fa718911b261618f2117dd1aee32c80710586056406e8cb5182e269c64a46818a9a07ba1cacfb31d2632d2001c0010cf2196432b877100061bfc1ca858107333a5467b439580061a041218cba80071dc4161865b0cb2195c67680031f3209143648ee100ea0e541cc8c811199000e32c86571d2a1dc446b8ced000219e4161804f0cb218242fe865511aa01c45f981590d920ac400f80cf01ba090c00184fd0862343468b8581194e312461281b3087a0a440148d1102121aec36087870ec61ad436b80f103ce104429e8e531a09345e5f98cbf186e05c45f14d0d8cb2195416184fd009e31546148cc7196205c41488029036610f476f8d170d761b043c387630d6a1b5c07881e7082214f46868e5386ca0d42001c24317e6000432a83770f6e2f8c0018ca71892198c14889c497c7196403882c302b2033c5f980010cf2013c03683c10b02325461b8291020a1b043b186af013a02dc7908bea8f6f00041bb865900e20b0c0ac80cf17e6013c6638d191dbe01ac72986c10ec61abc3db809c91ab000433c82c3009e19546398c5b18d63b8403683c100e6085c36882431f9e3f6c62c8be306ee31c40d781f9016e198c46a859d127d1ede05b87b69dc300047d74ced816202ac3b88001058619641e583771dc23e647988ced1dfb056400e8ee38aa207ba770c00107960ddc3b888d7017e02c405582c30cb2195c6768bf302b2007406782191d2a3a461db80010cf2013c748806b013a1ab43bb86bf1dbe16046538b7d18913b7e0278c5516fa32c2748c3b7016202ac0278689192a30dc0368291013a3cdc7a84ced817e0edc0008679009e196432b8c731d2a3bf463582170da201b462c8be3013a00ac1cf8f4500f931460b88c55189230162c08c3696fb0a4408247b79e4230123b8c6570caa09241e68fa28dc308f464a46c980e23f52340c0010586196432b8c67197601c4340468980020b0c32c865718d632fc340cf3302b10dde0b8817518a22fcc6384001817e00020a4c04f1d21000e32c86570f6d000600182c30cb218242fe865700020edc1de83b909a61a243758fb71d2a3cfc67b8ca70562312406bc2911371001e32c86571dc100060a480030cb2035c2f280010f620b6c1bb85df125607ec34040018292035c2f280030cb20ddc77180d700023e647e18069009e000c0a485e506ee2df40b6809d0d561e2437086c9000d000667682c30cb219543b880d711ae0ddc034804f1dbe035c1bb81490bca000c32c80011dc7177c52b400181ae235c034804f013a1aa43c3869306ee33b465881fb0002016c1ac836106ba345c68682f5069e10c42208c8d18a90006034804f013a1aac3c486c900060002676c3770292035c2f2800319da3e647e18b7d02da3b8a5bec6590cae1bfc65d85df1d2a2df2771c069009e027435587890dc21b247cc80d700060f2c37e82c5000f001c6634ced87961cf406b837711ae01a40278ced1dbf1bfc65085df03f63b6a676c00301ae05242f283cb1dbe32c46768cac9dbf01a475cc04f03f63b7a676c6590caa177c3318b8086ef052406b85e500060dda06bc0d7079a3eda06bc0d714a70f347af40d78586196432a83cd01ae1dc60b6816b19d9035e3b883cd00d2013c32a865701ae32840fd82310297152c7f140d78ee2166c0018069009e196432a86570466) (ReplayFast.packedGroup 6 0x6560ca8cf0872b05b403482eb032a0a8c09c80011772014c4c842e38002195c5dd85811ed10b1600084f7058a2f52151c00102722efa0cac0011dd1052603986571e1e085206bc2a3012e195c06b8073049e085410c81b7045603140d68f7f0c1217f432a80af02f2176c2eb82b10a7a0524171817d02f200045dc8bd513562ebc02981e101aa0a440ca42a3812e195c06b8073049e085410c81b70456031410bc3cd01650526009800105862efa06bc16d0c1217f432a8657029202b405785db0a7a035c6538cbf02f205f41588c49042e344a06bc6570caa052405780ad0bae176c050817902fa0a8c17180d68547025c15180d685c700e4161c56500c505260008149179a04e4673420582720baa0a4c09702920b8c04b81491efe05b4034805305860e540d983bf040a1b9c39f86b10cf30ee47aa43bf8272332a1cacf7f196a03041ca439986ea25321cac3b91de90b0e0298f7f02da0e540d982c3077201a466c80c11f810e561618cc28547196c11383b105463004161c48b02720bac7de42a3873e25320a4cf7f02da01a40008bb917762efc02980c1077206cc7e04097800218242fe86550c0e025c0a48c671762316c1518c731f7e1304331817902760ac46158c6f08960a4421989e48547096461741498292082600082da8293025c30485fd054605246538209056231241488d150caa2714331817d1a2508267ec8149812e05f40a4419d8b0228320a4c6090bfa082415882a3012e02b40538657033a08641ca80010cb219545dc8baf17b213dc5ea8291029106760ce8399058506766638c95186e0a440ce42c38cb2195c4df89b90b023f42151cf53012d085e14880d5047a014c32c8655036626e44e281e709960b0c36c420982f2025e0008657012e01cc121821904120e545d84209812e195c0398243043200041048395178d082603482a3012e195c039824304321b4410b816d04120e5606580131dfd08260008bcd00022f641e08bb900a60822171c13919390a8e04b83cd0cae090c32a8fcf0bad08260008bb9176a2e9c11e8031073e02ec03ecfa100f9025e04b82091f5e05b40b5873d1e7e310a104c20918ce34041bb42099a021cf204bcf2d0002025c3b88faf05460b6c30485fd0562001c32c86550cae08246538c491a2a014c0d980d5052227144df86630b46344c0f383cb09fa1b6421882c38e7e1b0c08642098c1217f415880070cb2195c17183bf041229543578581052232c2104c2e30cb219541ca84fd08620b0c6588c330412014406a87890d7a041a161c65705221abc1618c3e877f0f2c1ccc3950dfa3ef416282e919e10e562458fd3052232b2171c6590caa195c3d989b9137e122c357858101aa32c468c83cb036613f4218810d0d821d8c372820485b72f1c09c8ce085870ba450642a38ee23ebc30485fd012e0ac400386590caa32ec65f8c95186e331c14883c1033a0f2c27e8431191a196432a83cb09f200045dd80cb0cb602ec5f580390546399c1d642a3807201bc065819b0119067632c865519863f140a4c66313dd035e30485fd0562000432c8bb9175e2f1c27b80d6812f025c3b881270002196432b8bcd17b2160452a8f3f09ed025e00081271775001e0038239046e3282003c6e11975000e1248fa88003000c78480070002025c001400780060b0c00383951e423c4c14d800100060e543d882c3000e01c41288f050caa0b74170819d01660f3c15182db187605cc66c400780060004161865504a20b841518f9905b63cbc3db8ee08003195c32c8e9500060b0c32c8657029201c40ac801d1e4a052416180070006000433c86bb077e3c84789829a8293001c16d80930132000c00082c3009e195432b8c5b18be07ec0a48073049a086417081ad1331052600082db0126026400182c30caa195c7708c5d04aa0b8414681490bba0f342eb4097812e1ec216dcfcd017e000c16d82c30caa094416e8f9905c63cf4001800118ba08bc7c042e380060b6c161865504a20b74027865905c601c47828159019e067405983b707320274035806d0d110e6600182c30caa0944170828d009e1ab43bb86bf020a000c161865504a20b8414c80011ee90e56784800285c7000c16d82c30caa094417082990002318a16dc0030c1217f416d839517e61b247c68f6305c60ab21cac0bd000600047c042db80060b6c116839517e63d3a1cac0030586195411682dd0002316c1188f6718bd0b6e1cc8003072a0ef416d4395872a1aee0018bf304aa3d3a1ccc39500060e6412686bb00d601b465f46bb800219e40038003072a0e641268255077e0b6c027809d0d521e1c34986bb0b021f9c653439997e63d3c0014395800e000462f8c6b18b60ee40fd800118d601b477840078006000416186090bfa195412382dd05c20b8c7b982ac8007196432b8007073200040038f7718ce196403882c302b2033c00e80030d9219e403686d719423e6465d83950b021bfc12987a50dd605cc67e87b7879e3d7a375c04f0dd602723d2c3b71ebd1bae02786ad0eee1afc7b681048daf01b4000800718ce196403882c302b2037461080030d923ca466789a70d2a1e243508f2117ea0e7c03d40078cb2195c74a80068297177c1f2409787923d7a003c0010cf2025c0038f991dc22fcc6288097000e3e64770865900e20b0c0ac80dd019e)) (q (ReplayFast.packedGroup 6 0x18425f4c4b917c7185c32f4bdf80de059a1bfc1f906fd2f6625d865e97ab18ec33642ff86020bfc30842c380d608e410341df85220b0c77c81de97a316fc3364bbf848e03345df4bcd87e212325e5c1af1f723b240ef4bc7805e3d3403c4bc387960d5a5dfc2e704e52eee31c84dd0ce12ee6013835d07422ed602c8bb19f2601ea5d7c5c90cd92eae2d98594840b09241024ba784763d0a5bec18905ad29860b68144937f06244df49ef88d20fdc37d49c58b6a02ca150c2a5054218424dfc2551cf126e628b8596934f0f2c1a74999812e051a4c8c3a100f5235e25c842891ab009c02b47e7804207523edc54b06ad1ede74181d48f673be40f347b180420cda3d2c1b3045e0b1434986df04151e3e309865e8f17104407847738ee60b5a3c4c66b05b11e1e172817b05ad1d7e013875e83af3a0c0eb477f8d2e016a3bbc3cd0eeb0bd41a8477384aa19b23b8c6390cd91dbe17a836506711db6335825505bd0abe03c82af0d451a9617a833885f71a9410542f985f60be4308476782ca197a3b2c2d705b209543b1c6390ec31374336475f84161b8c157c69700ad0a9e1538603055d01f6033807c8eb33a04225475785fa3a2a2d2c0bf0b491d4e0338f948dab019c36a474f8cb239f202dc04f00b5015e027805680bb013c02e4059809e016202fc04f00bd0516034814483bf014c0ef414780d2051a03cc06700f10dee036837a83c7014c0f141e780a6079a0f0c05303c10436028810c820f0144083410980a20422085c05102150416028810486f301b41bc437d80da0df203dc06700f5082e035820a82b319540ac47498efe1d5a394c77f0e511be63bf86f88e271e2c389400d8eee003235cc7770d711d1e3c38ee68cef1e1c33b47418f0e1d82386c7870e191cfe3a487468e571d2439547238e921c8a39ec76d0ebd1cbe3b687588e5b1db43a7467f8f1e19fa38dc78f0ea51c0e38187668e171c0c3a047078e061cba37fc7030e351bf6381870a8dd71cfc3b246e78ec61cb233dc7890cf51b963c487068be31dd42f846e18ee617c233fc76f0be1003633f800c8cf719ec00646778cee00321bfc05306fd1b6606a80511e4d1b5e3198ebe8da301cc751439180ea0e42047c06f011d0e4e03a8392872f01d41cb45938cae164a10cc073043108460398210842701cc109421580e60852366c0731cb519d632a86748ce71954339466f8caa19ba336c6550cd919c632a86708853185c21444a38cb2128a2cbc6570b2d129632c84a4894f196425344a18cb21282046c06f0119022e037808a812301bc048453b8c2a14ea217c617085d10ae30b842a884f185c213442d8c2e10b22cac6570b29166632b85988b23195c2c846538c26194a0a9c07102a50546038815082af01c40ab44a98cb212a2364c37302850636039818c86ef05b41bb46c785fa39fa360c03d1cd11afe0008bd88d6300045ea46af80022f42356c00117991aae0008bca8d5300045df46a180022eea344c00117711a060008bb48cf300045d344f780022ec2171c001178d0b6e2918022858b02f44d342c382da014c1488f90854713e427d83ff094d05662d9867282ab3e1c36641439e12001a04bc7870d8d001e1628ce7000e0b146704007812e2fcc1628177028618242fe82ab02aa001c7cc865900e2056400e81ed04a60b8a003c097028618242fe8bf3058a0aac0aa800705d605dc790865b05460ec416142c5800e025c0008139179a2f1c03681771e0a056c7908bf300022efc5d78f35174e2eac119805102e200bc03c86a10f121aac33c4007800e091404b80710cb205dc77e4007812e01c432c817702b20074003818d8cae3e22003c09717e618242fe82b10002001c16d865900e205dc0ac80cf1e0a0334790814302aa2fcc27b819905461a040c6865b07620b1465f8d1518922fec0358171020a0ef405d8f3a8d0301c4124821685870b0c7de42a3854630fa2ebc001178513de17481391f7a000432d8bb9179a2ebc14883750762271a171ccb90b0233c2162cfbd0d5e0dd44e38291192a160465842c386ea271a151c291193908162f18276833b072472c418d80a2014c619409d813a3f7c3544097812e338415180978bae025c0c682050272049c161819d19e10b0e12986090bfa0aac2a681f2840b06341618204831b0b0c04b8f990cb20b140c682e314090e660da834285c700043db84f6831b025c1a1801303190b160008bbf179a2f642f282e2831b3e6416280c500de000432c8253068606d4112808b12a6063473c84f68687094c34042c580022f3432d86590cae089c4ad895307620e62161c0970d12175c162813919e20b0c0cec19d19cd0b0e04b86891f32175c16286090bfa1ac416182290072049c0668139055609140f9806300de06441a188cc8587033412286090bfa09dc13982c305d2004c3568a60858b09140008657179a2f64162858102fa1f6c7ed46b182721ac2161c2e9019a091430485fd024e0aac16181f28d131a2404b46bb82f202ca358c6090bfa25dc356c12705551a2612286550cae153478645d7812e00047cc8bbb027232e21dfc1b503a90e5608880ea812f025c631800102722ec2104c0731cb9025e04b82088547000409c8bc6832b093c2ed40d7807a018a04bc0d7012e17941ca81950546177c50742a38546332a0cec6570339) (ReplayFast.packedGroup 6 0x1c341bd800b041501e630686030c1e04f4094828d02f60b94225876d0796361c3b0812f0a7e0a5403b86b70f0e009c05b840d0dee01e406c8bc7073e0ee43af805906c237b46ef823b0b02091c13c807b05be177434f86610e8216aa5e3c0271bd20d843a9475f8d2a3d3436ac0b70da9036605b80271bae37541b0839f176901e605b80270c1a180c307828d08961db43c380791bae376c6ea8361077a177c1cf80591dee0f9203cc28d0c1e180c225876d079609f415e807904a20b5a03cc22f016e009c03c8da91b4a07ec06c4079816e009c03c8dce8def1834301860f027a04a40bd82e508961db41e58761025e14fc03b86b70f0e37146e48dbf0b020b5c12882471b7a1d7c6e0440d852a02dc013807702f6180c307813d0252112c6c3828d05ca14fc097840d0dee0e7c3f48251048e2ec402b805906c237e40fd8df28fd30b94097860f027a180c094844b02f614fc1e582df016613740d58167097a1fa237bc40d016e009c306817b05ca1db41e587610a7e01dc35b87871bfe37f41b080590d361a1416b8df5047602dc12882471be237dc0fd8e6280f33e4c03c46b782f61ada206c17b07961d84172876d0c1a10c40b580d5020e1af478a814709121e1c01380b701aa05ac0838e8d0d32016435e806706c22f1c6db8daf1b7608ec178c0bf077239a214ac28d02f60b94307813d0c0604a422583cb1b0e1d841788295025e04e429f86f702f610323c5c0350f151e962c085aa8ec301cc12680b28def10c406a816b00d205ec3b682d7045a094412386f70ec11e1e2c98e948ec3347c6ce80bf1cf11bde0838e8d0d321bdc69080c11cf11bde05f8d8500520b1402c83611b350bc6172860f027a180c094844b1b0e04bc09c82f08d6f13540d584b102cd0bc6146817b0a7e1db42fd860905ae0b641288247049a139c35b82f10cbd17c61af84110be2016235bcd911b26360c68e8d971b1e36543d2453f81ce3b5427382d8852b0a340bd82e502520a5429f8d8d0cef091c16b45f18d6e03c229fc1290c06183c09e817b08960b946c3840d85e217ec179c6090cbd0bc6282816503550a56146817b05ca180c0948d87025e0bcc6c0840d0ec206aa06cc0570d2a01ac0d9805300ae1a4c78d8f410a7a18ac29f82950dee3f1c06c867b05da0bc41a883651b4d0bce14681290c1e04f4301844b1b0e1e1c1268251045a05ec172876d02720af416c876109ce06ac17980e71da90bce13e840d1a36362c1798d88881b17ec304876685e700a402781fb058a06cc34986950dbe3c6c7798f410c560a54347820b00d615f42898e95081a16046e485f101a60bcc33b440d9b8a37a42f880d3081a03c26e7c2c500b20d846e74d8785ca05ec14680a305ad36166c28d871b0601ac117816b01aa39e61de8e689b2b15f42c08e951b2939a60288fba8d9703440a2c16b028a1b2c0834e638bbe097a72ec04b00451d8616b82d904aa1d8272dc51f1bf718fc3084de584d602041134dc7845e06c41054dc3816202940f7801300c534661e5835499ab0f1466a47918302093416b427b818e023a13ac27b014609d237dc62f0f22346437d819910b134663c88d15833234460d3884c8df71e4437d8cf78332205a37dc791057218c467886350c6618bc0cc8849098e344417582bd1eca33dc3cb88470e7e11fc28184550df6210a688c82d04da099442a880503e616840ee8e251c4e0f3c73147918c5e284c3c88d0d140d1e464208633140618c467886190be617f42638d150cca1e447b887331a22197a68bc3db13fd34563198a03098e18642ff85f30bfa166c2d18a0d0b22197c1b984bb0962280450283ef089e3934689c7350e5210d2688c4bb097a12c450089ff140a0fbc2278413073a3932686c19b1081341625b865e8df7180437d856f108a34061ed88548e871d0c2814cfd8a1e14b267bc44f098e3d94281873f0f2d33c64288199141533b6259865e99cf12cc2134ce187fe128a66ec0dd02a133661fc842699ab0bf41a8433d8cb2197a199c333002a0cf2667c045074e0bdc19a4ccb8cae197a663c4c50a05330e25683f9085132fe7b8874d0a5617ac20943a386220e8a65dc4cb092932e61f78f71082532d630a865e99630fe42164cad8c820aaa653c32519430fdc2154c9987ee10a264ac32b0a7532363208119055516262cf85889903145c2c84c77895e0e2c2504c738c820464236844a892313142484c718f06192a637c24d05b931ae3bd864a98d303fc2164c678a3614640114c6388ba104c18383b498bf0fe42504c5d80da01ac2c44c5b84ce3f2a0cfc5c10165063e0cf818f0165316613685e498ab01b40358c4c98a31df43ae4c4d8a22162a249c3f10925265e0378996989300440e74c43895e129a61fc2f506c60d3a61dc045011930de6488fdd05ee39ba619c04703a930be619816b185d30ce6198dc302e637ea619c17102da05d46e34c2f82de05b46f24c2b9e3e1a7a614c61503a9309628e859089cb00e4046417f89ca0ffc25040e382fe038c0a84c218c7219ba60bc0cb182700fc7334c0d82e20a44082475f817a07ec11b81b30ebd30261ff84ab09aa1282602c0dd02ee056c0a84991817600cc4c84c0182a23c0c07484a086e300f41b8806297eb00ac02d42db8a4a0b6a5f7c01f01be03841ab85578aa6155c30845278a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x16843324fef8a223e327f6c1f70a850186030804c9fd7115c2308ad48e630fc46fb861b0e613fa620186109fcb32fc3bd4fe3898a1ada5e3cbc71add3f8600a81d48e631cc43244fdf879217927edc6370ae53f66135822a9faf316c1154fd58b3e1be27e9c4c70a053f461878e9a9f9f12bc19e4fcb864614ea7e4c59f13513f1602583b49f8314447e34fbf865e3ef60e6853a9f771df47634fb782ee02ca7d9c32f07693ec622d845d10f93ebe12182789f5b06f412582189f5318bc3384fa788b611742278ae69cf305dc0d542c3857633a214ac43f052905b60b682c28e230bbc388423d87fe39e20efc23d03bd2fbe1e68bee9ef303347bc44398c3e10e26fec4af1bf93a4630b8e909a3f091c68f414581aa051265dc3f319752ee605d8bb89f4b08e436e4753804e1d4a6dbc4b31b6d0de61dc83789dfb12f47984185830a3bf277fc0cb1dfd1d3e000874e935f01a432b865900da26ba7b3c65902ae007c32b8f03015e3f740c0800681d3060c07445498a923d9a76ec0391db93e8e15c8d388d9b092c3664fa1879e3e6612780b29f2b0f2c21e8c3e9f2703ec216475d8eba3e463be86489f1b07242964f8988d2109a7c3c2cd1de13e0612281f29eff007400881d49ef30ba40d54f77836a07c27bac60f05593dce1e781890cd613e20f3c1b303cd3db62738ce09ed3011c080443988a60fbc21c48f9896610a2314c6290c3e18945ce449d86220c3c47c42af804e0aba074c0e90939139606184e49d6f0fe42514cdd8306337203ec0bb077a01f25eac61105f21d2629080228df3186c75b437985de0e741bc46678a963c02157c0b7055d174e16e8bd505ad17462e880b10ba517b62d086670f261be43a482930bda150a7b3c5ff0bee18143058ebd1ecb09140f74f63808a022a75cc61d0a1e3ae43244f3f9e7e19227b0c4b908593d7e30a84b51d1d3ade75b86649ebb073c29d4f4f8c9a0fc47a74f5b99860cd27acc17302093cee0b88f3a98e310d43958c709eaf19041584f558c1610b27a9c4d10e161b12343c68707cd1a36346864c9ea3187c3254f4f8d1a104a7a0c6af0cbd2f2e11b8f408d9307e45e546b78d6e3b1a356c6c90d593d163238f3f8cfe1de279ec57b0af2145429d4f3b847a3e9279bc4b919313cd630d86649e670e2c2c84f3181120ed2692c16b1a493cbe74e864c9e5b12b432f4f2b87de3ad2790c27f1e413ca60fb81f91ad13c9e377825e9e4b0af41584f218a1e33f43158eee9e3b1b941894f198962197a706c1fb03f2383278ac64105fd3c3e0d7823f03c11dfe3bf87189e1b005400d80211e0b393c215471187720e741bc83130e131c243884f01879a0d4277ec2511fd13be61d38ef585ee0e42778c63b0cdd127624e8ed4821b05ac06a810c9dd301440b98f789dcf0c143084ee1893e39820f3c23703cd05fe257838302fd3b7e1e4858d060a0e4a6e7c4671b36048c6e74ebf83de00640594eb98ef61d342954ea38b723a4e31b866c9d230fdc745c6410c213a062f6828a9cff0c3c73ec5110a5539e608c864114e2394a731c63b059a19c2729c3ff19aa128271ec30d0a5538b60bd87609bff0c3c65f4dfd87160eca6fcc517041a164a6fbc4c5091937d62ce85130b0937ce04482269be30c6419480229bdb385c71085811c4d37a60cc879a9bcf03b41454ddb88fe194a237c46f1a81375625a8d949b9f0fdc26e86390895372639184129b8b0dd47264dc1897a0ec26c8c4ab1b2136f6037800f00e600640ea82289b7701bc03982269b6f11dc2134da980de01cc13682269b4f1ebc037807305d2089a6d2c06f00e212ec07d81669b3b18843244d9b8966119c64c4d97878216b62d686eb1ef1365603a806f0761364e288852c9b2301d403884d90949363e05480a700ea195417080069b1b0dd42464d8b80ea01c425683f9094d36260078019039d361e037800f00e600647478d85985208a26c1c0a9013e09e26c0c2291a93003c00c81d48d1f1a3c3244bab87fe139c254478580ea01cc5d5468f8d1e1e12247c4c5091d351e1ff84a6976b009c5da4d458f3606643df4d418c66194a69fc5b30bc934e631984750ca534c612581bd03dd1dae122876a922b011404748fb922a240c18688fa9a5b179c2f584349a53070c0e286108e87393422b84c30e661d0a693c2f51ca5349606a8e689a470e4c7ee84af19c134860c081509a3f033468ec17b0165346e0668c5182fa02ca5e3c35d1c791fa61e683548f0f090c3c3478d9c5a090c71b478784361db60db82108def05ec12386cb85ce0b5a35bc78d0ef116ae2888e588aa7395c324453f880211141808610881b31442c342fb8bc21a2c3c042df879a19b214ac43d060219b42a9835080f3009c1cf807a80ef0d841ae8de680171834301860f05ca05ec1468139027a04bc094844b0796361c3b6853f0ec20a5403b86b70f0e01e40058d471a4a350c6a4802f047616041cf87e904a2091c6a08d45036602e417d807a801704e409e812f0252183c301844b1b0e0a340bd82e50eda14fc14a80770d6e18341e587610f0e01e4005843102f60f2c3b0828d05ca1db416f86cb1a590b7e14686cb02d603540338d271a6208ec1e08e69017219dc694400b82f60f2c3b08d391a4634fc699802f00150366123827280170f042c0823b01760e7c03d869f0dbe) (ReplayFast.packedGroup 6 0x273c22e89d09203240449983d712190cf62ae833ca1b318fc86386109c1b00a402c4d639ac6352c7068e00a1af118450b50d581e60502869c0a301420b7248acebb0bc90cf676e833d008a2454063808f074e1ab4864c4bd1969333e3208fe89327165c2db8210922b0cf430a8993199e0bdc1d38915014a3f9c5ec50c7850243224c9c5e5067a264c30a90c695772aec32f50c7808a3aec04784bd21a602c405782dd218d434e0228ebb011e12f42ed8255218f001c32f4ebb814602942ed499b87fe42aa4c9c533067a185432b8c810b2e16dc72f82110042011475d498d9336264c261898c9ac7431c6b1433d8a720cf2398c7310b25432614180229d8b094c0f74abb9d8a001a19ec0890c2a432455d8ccf05ee12ec19e8396a1a31ab432f50cf898e2d32866ce231c2a07e46b74abb9576089476e861521971ab43b34abb843a01140448abb0bc9432602280891576335464050c783fa07dc6a850c595d2430e1eb8b12a1672c14856c3d716492aee55d90ad0bc60892856c615049e065410c80af0792008463780071d772f6419a4b418c82100c1418610964f059c0c58ed495bb13043c94adb9682430c56e4abba15a1cc410685b521652a7e3208eba950b046415342af9ade0abc6d149dd964e277222dcadb150a2a7c22d8aba95b72b6c22f845d14fd2d065828b4108b62e52861c45f08ba2bfa860c45f1431358e70c8e0d1ac542fe14282f8a17b02246e050bb87de28fa85cc0df01c218424f1c61b13c542de09e8428a16b05f427d50b380e63fee0cb8ffaa15b152c85650b18262059a857c4bd076542b6398820d079a1762855c4b1094142a650389fd07ae27fa851c6571cbd1cc6398855d0b8e428a853c17b05b9428e32b86150cbe428c852c0cd04f11cc628b85970792185432b87310bb2178c32f90a382ca089a398cc370c2a195c2db82491e32145c2cb8df306e6185432b87310ada42865038a8395060f6c1ef8a7695072a0c51747318cbe12ec3988a10971324cc0ee8b888e63281c5028a010e62284a84fc40709452d8e30e8b62959b0f7c8338acc986f18544c347938f263cd24c3c6571a090e0673b8c37070239ea4b9c97308be114c4ba4973930e11644b9509d8a2238f22c5c20306e6162a84dc2f506a542662888584a11f0f2484744378c4a10da84bc6210aa50bee2cf82fb1d65278e312862713c53c9625d84288e93115c59446cf8482034c36746698c7a184428fc51f0e9110de3928e5107e6132c21b866902063c9284ac04b03ad424e06085df046a3b6a7a2c6211e89395e3238e571b2542462e68574a11f01d4059508d88d632625a5c4c5098e2d2a845c0fb08fe10a22c3c5110b0d1ace2d186b2a113144c315859d0a8707742a150879d520f3c7d4508586423e42391c7230a611df622583cb09f11d7630e875d1be91cde39a87370efa1cf432485e70b0d420e058824f184213d433950818802403a83fc3c7192141f62008610a0f7131c7f84b1f8b3a2c7a83cc3db15070f5c5415077808a059a83ac59f0c4e1992836c3c707253fae1858e9a801b06c400686e30db93ece0db906c9f4f0acc6464f5782323d5a6fdc01300420cd259ac6150a2a37ea599c3750e61123e1f8848e881b10343244b2d897a02147d94add966a118456e45ed8c4e17b2593c9f308b62742149c27f0c420a4a56dca9708c229e24ecc9d908be273a22acadb1f4e3fac22a4adb964e2cb456d4b27964e2ccc22c8ad6965b114c22f8ae095b72bf42288b5888ab2cb422a8ada93eb186c310861d13e93d7601080150a323d72839c243018e09da838c3cf1ce541be1fb900e97bf01c45ef42f180da0bc2836c2430425278630f862113c141ae05884f4a0d3167c79a506787b60f5c5784f91897603ec23e842e8ed33e443b4506585f63b1a831c3f708d6109a830c3cd069d1be626384570df1417e2658664a0bb3a0c0e74bd58c6e2f5282dc2f7072d27de30d862113ed4166020808aa013131480445218c7e148430850578392234282ac4cb098a2d627c9c4bb1f25414e2658b50a0a3395c323504f8c7a1842826c47d0851412e25683f92093012c023842ca08f32441cb83c918b20c12822c511033a23c2821c3070aa7154c73e4dc9861e39fc3a8cdc90ea141060e488c4a07f116c1878412a07b012c19c46238b46188c3324f4584fe3d1281dc311197d409e18890270e42104a81cc4b50a1540de0e488d2a06b1c6c3bc50338a1e187472c503184fe18ac33f502d8e561894816502f88be117443b502d87de131c21a502b8c7e0ab2814c62f0cd9409e3968e7ca04b187432450238b361792773c3031dcd4086229845d16a10c1601080150609407e28985a30b090c1618282f71eb9407629d856b0669406e021808ca0330acc17550178392201a80ac2fd078a0e4a809c453112940461f88f3ea01f195431c8610a01b18844f2500b803e3f72804c4c7168931a625c832d18d1401e1218218a00b007400f821901623f727fbc0ad015e3fda801c3f10112318a800c27f05153ffe1918efc9ffb10040114c6388ba318c3264ffb831602ca631c4bd0ef63dc46314f3f8a26187479f47238e461d427fcc3c9049e3fde10c80211fb93eee7f887939f761e4a57dc45d08be2bea2f7c5ef08293fd63bd86488b13162430d875c9fe71dec3264ff18c46)) (q (ReplayFast.packedGroup 6 0x469630a8617234a231a7d8c6150c2615ca457c6131f6222bc22f88769653185430b891103922ca28d3c615007a07540db81d11dba1b0411351a5839226228d1c6150c2e2cbc0e48912a3430a248194eef9dde14aa66dc23f0462336a8cfc1af233b08c40f0507799ca197430a861705ee3bd419d849f20ed466e1b28bc8a33305c4876519786ca338a8cac0bf222d226e309889aa32713bc5e851918c2a185c352518f8be617e408b817d089546361998bc8a31714742c945438c56150a206c5130b3a10328c4c2590b0d2f6630b8bd8a30f10f43635185997e31aa3d8c0130f61460e2e18f86a3030d7471b517f89720cac2134ccf999e008a868c3cf21a145f631c84f10ce10c0e1ff83028ecf18543b3517b844a440a619c1b518653cb630b86591e5945e62628f348e1311e4217431585de0dec3848314818700e406151778392230a8bad0e505ee001a8b9c125193131ce1fb8c72a2e3186c2a9516f9cfe117c828516d9b3612cc2338049084d36361f98d8ca2d704640a051098a3a44228b4c4bb08593e261fb8f88a2cf16c461251658ba217541e78670a2c7093c10c5161a19e19c28afc4b9085d45760158058853b07cc0f7829d1d79456e00d833681ab035408351599d0630ca5f1c4b317c5455e1e38ef4a2ab34a4368425d8dde09728a9c6450af513de7b384f6804f009c02c515186e6128285fc011217d453e0c18150a17f007c19b50938042007c85f46fd877a424a125c6fd0d4d06f60de824b03d945361e282fd06ad15262a4876b0a75452e17b906ca2930f0c2d751478716310a251c4ab09b2128a59ccb3908f22e1a8a2c25303e5135e26b850aa28702f4793805aa2830ee41f2513f8c7219b4273913d878e0e4289dc60f0c06112a89cc59f1e6a41d44f951379fbe16d42c84ecf871e128239ec59f0c36144c7678ec68b0f1444396873d0b0e14b289ac04b21ad44ce273899aa2631d347b885310512105a897c17702a1052e060814a9e0f05ec783415f82be054a896cebd03e11e9e039806f04461e9a895c5511a4d08560b9843321d9071610a8211038a16422f8c0290be144a60b58106a24f145c2c951258b66164a75bc4ad1d6d448e23f8e6ca24302f402d511f86e6164288ec58f0725413625d80fb20991da63b485e08b0f161c0e382030449446e2d98c80997332e43bd4f559eaa14ea857c089215d422e25d908aa233195465a4ff98b1e3fe2885c4ab2215427e258909e99b312b466c4d9780da365a341c0510d05445e1ae802d00b134960348d24a22b09ac13280b2a2031d3429845cf8c6e173c33750e380920cd286dc1a9219d23e623c88f8833f16fc0cf50d18492346a867c2d1059e02ca854c11908e6050283ec22b0452099410c4fd980fe3f6282ad0ff04ed407608e8fe99eba112a7c5c11d0559333e8638cce8187030c04749dd8152008a4e6c60d0bfe0aaa2fac9cd13b90cf619e85f509763fa4883833d1f1641f40e585f51b4a07348714f8ba20e17d419e84bb063e185429c822b0cbe43f460b8659072e1ab27a0c1771da91cc682a90cf16e917d619e85f5097a0ed4883833d0bea14e425e8615045641f413790fd065e018c887801d0cbe19642eb812f164d17d60cd833d220e42a47c585f50396185424384550e62407411386c11e8140763c390da8beb441c19e90a91f16072c0cc85f521b61cc685490fc8beb185410d86c10e62434432f91010bae0f1c2fa4f8ba0fa08a403986150a6640747c5865ea22714e45e34e158a364072157cc171ade385415781f91c4544463c385e4a153066425b90a8a1b7436c113507d845208ac29d82670a36145c10c4b638c8241f21cac0f3072918a63148b62a21f08a41158267043144362db90ff0bc9442e26a8ce085370a6c35451098b62164a7f4c32b076918f631e8fe8a1af01d486b51058cb24412883c199129144168638e8aa2071aa414d8006a203185432f86591fce324418e83b4a13f053c84f4e8b87fe3a2a151c2a309490c161828392a1e702c487950ff848609242c950fd8cae32d287dc243042143e60cc845aa1ef434c06c50f58bc63202879c0a504e543c628b85e30b25312600e8c48a1af0bdc0114a1da1ae287422f8a34a1af117486b50ef872e146417b853aa03b004c010901ca1db034408350eb84da08aa874c24d0431439e2c0820a867b066419e4efb8042007432c8ed51df602bc872cfe7000d0c0e18183908e63145c39850e3897603ec870ce4f08592766303865e939b276423089cca1bf046454f8cad21bb09440f750cb84aa176a855c65919693d761e58350939f0ac415d433d867a264e30a8f18867b264c19e855d097a33541d649939eba010c4c989cf0aba023c851c0c712293d7619e853b02ca181465a49939eba273c19e86150a2e14ec02189932146023c05283909327145c6408597036e264a7aec9cf067a3d7255dc38f1901273e4e785170a362aec041808900de432c8558022a197273c29a80891576273c28b83970a363b7430a90dd2196089286ec21d21b7086412785e4a15712c485549cf867a14ec10f87311576157430a89cf1e33196478c50ab880e053c855906d094d273e1108089072e273a855c4b12156128c1c9814f1d092aee28c833d0a7608842ae861502ca0bf455d85e4829b053425149cf8bca059455d49cd939a) (ReplayFast.packedGroup 6 0x43e30a826f18b633ec0378d8081d703ac09780eb1dfe09b413786151efe31f4015810f002e316c1db85dd01e604c40d58ce903bf13fc8d3410f815e03ac06d80dd18c218547bf8c7d1dfe005c00e82671a3e30f42f985fb0556337c0f68c9b03f206bc0ef40eb83c617ec2fc810f02ee03aa0f1c6c9025618547bf8eff0d92005c62d80bf003e00442ee81e306d20edc30a86170672320c1ae91170d3a1bfc1f2839d078a32120f1c5fb0bf203ac13680cf0c2a3bfc364801718b602fc00f80110c2e0da419c86150c26178c2bb8c3103c61a4c7dc91170aa2328a0f1c6130c2a15dc29e865d0be61c340f183c507960d342a883ad194a2f446558ca3073a0de41ae8acb09962b4a0f1cf1b1e3e07e460681e31e1e2f2c1468cff0f223312618c53d18a6311488b85510d2630c478d81f91e1d1b267658eff00aa18547bf80cf04da322401582c3051a04440a08c4b0132041474686990d9202fc02c46c99dfe007c00886150c2e0d6419c835d1a0d02661468099012605c43648cf9053232a2161c61305853b2e00b85f30bf211348d2918f02263b2c62d51a59dfe09bc133826d0bba113430a8f7f002e19748d284ff0a16346c1db91a9181e00ac8d351a98052469e05f836107d23bdc02c51a58c26185c22a83590c2a3dfc2fd85f9234a03ac0948c7d2346306a8d2ce7902ba1d4c5ed8be523472cdc0844eff80223bfc8d24b378c2a184c59b91a308a62e140e48932966f18543098617089e115c59b51a584da099c8cd8111175a005c00e85f30bf646942b281ef05620ab468f813d025e2f3c5d483cb021210cc5e951a5a336185430985770222005c32e85f30bf6184c30b855105620ab468f813d069a0f2c5e7850b08a9466e30982bb178146667c283e49b0b008400a8d84a32f01148c851578cba185430b833300960ec417b8338a29f0ed45fb90150daa0e7c68147a584761e9224cc18309323c0a894c0e702a143e615b82a6a0ef032c828c03f00c50e961d2849722ad3f5e1fb904e8ffb02a404f806f00e609e411347f980ea01cc2cb47f58fea114c22e87fc8feb1fd422b87f89f7b0fbc22984149de70c947c44cf380de01cc11442a38cb202ac053807500e20a8a666c2390d0533262118338993f0ffc2544c6599aa0ec2620c021003e0a1261cc22919f608aa61ac61f17892f7e00f84051886453c2504bc5a0a239f2594c07300ea26e2584c3311f792c1e1148ad7818e02324e7c4e70ee1240e30a91a8915f185430b876f19a1226e30a86130af51ebe039806f044e1eba3d9cda90f5d1e260688173020d0b1630a85f70be6184c2238345068245842b980b31d4a443417590cb0bc9097600c8073001e01bc6c287ae82131134076825d115e04241b58140821322bc12e91af089a03b41628109231e0d044e742c5915e0b141a091af0f121ecc0cc889508ba226a3d9c7890c262aa48d7845d15411e2630b8a328d6f02f402c42c5858a042609c88af0f66097430b86b7005202fc02c86931e3e0d945198613082203bc622810923320a3456b8cf28d6f22bc1b286171792104451942c5827222bc12e844d0c2a17cc30985f9231e112c1a283650ae61794162919b175a104401a80d10d6e2f148cc86bd1de603c235bc4c10cba184c30b82bd04aa19ac4cb8ba5076a0e8458386b716110b163098615115e113412e85f90be60d142b985dd0bca0d94225918f0f6600a405f80590d261b7c78f8789058a0a345ef829904aa265c594865d076a185c6188c4517ba07ec20883a112052f7e2f985fb0562094c69881ef1d7e00740d6819702a22f7c8cc8fa518692f7e6208c6501a244a2162c613057645141728bdf05891e2661c80d123320424666828d05ca1e225efc6930d363c7c3429199186230e405f81fb0462098a162cccd193e02f40fd82c504623c9a457c7b3235e185c5ef88af10e52f7e30b861321f1273e32e8f79019a2f7c4e74ad785ca0aea4e7c5f30bf6184c68f82e9119a273a3d9c25d06b2184c8d78617089a11548c785f30bf2112c1e58ad706b60d843d94b2981a204220f1c1af03f2078a3d9c617235e184c30a85770a96154429e8139175a2edc5eb8bc901a208fc594876f0576012c1468bb3021206bc3d94b298272184c30b82b305ca17d41488bc495af113407686150c2605040648edd234e018c2bd8c7d001e00fc67184111fae469212ec129024e46d483b81a30252049c5e0802902f2185430b80bf00b21a643738ad70822118c2808ceb088e0f2c3fa8b29016631f412e81d095af04a483b8199235e185c8d88447232e33ac457850115ad0976116826505d6332412880bd193601640fd825ca0ef185c8d79077023204a48d88411152946c630b8613232e115283bc12902f246bc30a86130c2e41dc09084551efe31f45948411232d41de0948127178200a407691b3236a02fc8dc91b120ed46e60948127178217c40698c6102ba46de3a98bf0a36b0d845e0507799c602fc02c869d0dfe46d42ee83e9076e41da8dac6150c26465c2bd507787d20fac1dd83b9073641dc67551b1825246c28d9c129024e2f040148179235e06ac05a836100b21a6437391b30822465c45751b38252049c5e0836108c646c6280844719d52cde59b81c9123546be0cd91ad834e21028d5c8b5039220523f3c04b0fce0ce28d4c22103a1))) (q (q (ReplayFast.packedGroup 6 0x448217cc23b21cd0bb6694821885bb0f341ab429d8dfe1b1211cc0cd0d75077e12a8667079a006c05941c186d615446e18350837f0be472e416d86ca199a0a2c19f0bc902560bd8094821b2acc22e8a98820b10fc21d8610813b143c2a24095820a15648a6825303e6047c32083cd19aa02541cd8e61060613a4538409b99060e845f24095828a029c08282fd0ab2453412981f3023e0d0c0098299051a06b42188a53012a060c21e8443053a330467c8c6d18963e947be810c812b0514053810505fa15648a6825303e6047c1a180130532190414681b5037e06b41e6917d0bb616342be843119aa0d640b48a530bba05dc09c809b0c2210ec09785e302da070404a8e0b1bae0bb40854095809e01ac04a810b1bc637ac6ef80bf077608cc04e41c19aea357c6bf8d3b1ad203041dd80d103bd05b66d78d2f1b7236d46d88dab01820eec027816c813717e453840958d7a1b147a486ff0416025404d83e4828b11340be8105079a15648a6825303e607041818cd50736047c1a1828d036a06b48be85db0afa10c41ac85dd0bc644ac1b5817702d20cec0a2823902163a341768699017e445c7044239809e02fc6e98dbf1bb237441198069077602720a2c14505da042c05f915d0d261b7c1058dc7047237720a2c145017e082c16e86e286770dfc1e8833b028a082a1e8c6e30dd23ce437f810b1a6a34f4060850107d50dfe6ad8d331aae350c6b080c104660eec692433b8416371c11c8d6485db3a3434c80bf22b90b7634b8f3900b2042c0168dca8533431c65641c1823e0556320844a829b12c40a64145828a38141198e06828b08bc11c8e0e821f02fc3bf81ec820b094c2ac83cd01d60d0c8be81c10b2e176a02ac055021e0514097813d02522ea45e78bad021210cc0828bd2828b01545e0810f84da043c0a2813b058505161368613021e0aec0938c3d025a306c084843319d604160be8104821f04e4087813b19d1043e0968c1b0212049c2f985fb187a0aac219817b19d604161e5810e81d70f341a1855900420d5a04cc01506a10156136861300aa0aec14683d1043a01bc34f80eb0be617ec13782670bba04bc09e8129020a13fc0c9819b028a055415888cd076e46a4625809919f2034405f8cc103bf01ac66641558be63c1c68f84e117a1051660a8c07028a44bc605414583620a3436c86bd0d863d247758fa503bd041602a861304da04a409e812f05760a341e8821d0d3e04146138c15180e2cdc0d8815502ba051460541df983e0a641bf8c1082ab3de40b4817b0216307c35e8f491f49041602a861304da04a409e82bb051a0f4410e869f0056013c8d18cc1189601ac0d880d10132041435e8f490cf605547bc817b1f4a33e20aac2ed043a330430a85f70c2e099c041808906763e946838cf905de3c1c68791252029015630b80eb07a21ce410e806f0d3e09bc133826d196e06c460d805502ba066c0c58c612346034c674812b03be337c7d2815514c1077e61e8c61196e17cc2fd85dd05ae0b7414682ad0cc21b6446686c3033e0edc5e886eb19de0f1c3d28ce480ab0f44037869f005609bc133826d0bba015409586bb02f233a41db81df0355015630b80eb07a21ce410e8cb700de1a7c137826d0bba30f402a8141036201ac02780bf09ae06ac0b4817d02f633ac66f83bb04723c2c7d244d7809e13fc2838ceb07762b4c349871509ae0e6c1f34ad399d605cc0358747047208ec66f8cef079a347a39cc1631861135e30a861722ba445c1ac833319c50f4634f802b038e03ac137826d04520f4405f80590d263c7c39c8bf1027a04bc5ed8bfd02122cdc0cd861305760a3409484d717ba1b645f0473987a21d4a26bc0731a4205dc73c81530cba17cc2fd8613057604f409482b109ae23321e8c6130c2a0d642bb85e30d3e02fc1b08ad307a2184c30a85771f72154464d813d19510f461b0835d06b2185430b86930d2a1ce47a686d507360f5c1e8839f0666340c68383c51cc21b1c8c3810f091210c4684816909a12b4e29e8c030aa22f9c0fc8fb91d923c3a34fc6150c26314c34f8bf706b20d742f18ad30aed2fde05f8c530d3e086c6c286151a92099c2ee875317f232f45fb91170d3a1bfc1f283b70776346c5ff4cbd8d3e32ae30a861700961dba5fcc6150c2e0e6c5fc804b06752fe61cd8bf7073a2fe42f185f70b2640525dac0b717691a7e6298be50d3e02dc5da83a119060d9434f8c5317ca02dc30a86170bba0ccc2f1839b191e1b541de91988d3f314c5f280b700ce08a4027865d0c2a184c30b826f06b215dc2f18c8f06ba0ef464183330aa20e6c1d88c750daa0f1411f869f19f605a43a34c538442314c1ac835d232e320a629c0bf0442087430a86170bba314c04180890bc61dbc6558c8298a702fc110821d18f201ac037804f01d6185c13385dd1862303c0148c530026021c0228c8319560f348688343132e322c63a805902d20eec11b8ed0995731e42fb8593191e40541de8c8505de3032629c0bf0442087463c806b009e197430a861704de099c2ee808d0736178c3b78c8f075a0ef411d83c5013a05a44cb4c3180820402606c39d03da160438b870f06f52b4e1ac865d0bee086c8ab8593076a32f4685823b229e154480a869f1946340c36f81b321cd2b2e02481008d9332140f6c39d2281078e34a8f4d1321) (ReplayFast.packedGroup 6 0x27de363834f079602c4055906104fa183c2048a931d423d8451f8307218e08644fb8ac5155211344f1858314c5278e4f1862d13f527de2268abd13ee192c3bc8725154a0fcc21a84c309962e3a55ec44d157a2a8c5e289e320192af6226861f07e6160c7a8877b0ef23f1c39285111a5a132c59c458387e6130c21a87270e663f1c726857f0b0638ba549c44d157a2a4c575844d218a186c2628f7a95d7187c1f984c318e12a4e5758a9316420f5c5804aeb95ce0f5c5884a93898642cc312867515252af6363834f0796317c2268abd171a2d645fb87431636189433a4abd889a2af45c78b550996186c1f98c70957b2a84226861f07e62af458e8adf899631c255ec61f089a19d42658abc8ceb0fcc33a48fd95fa2b8457f8af9159e186c1f984cb0ceb344c6c646279b72189c236847d069e1b1c1e58c5f06a6418423f844d0cea2bd456f8af30c3e2bac8b38aef0aba2bb472b81c911f92bae62f8b4515e23f5457746758c4e11b423e834f0156277c36383cb18be0d4c830847f08f2113433a8aeb16862dd46128c5f0c1e2dc4585855d1faa2dca585cb6d186a0c1c7b08dbe95d711b423e86c7069e0f2c23f86270e6211b462f8b49089a3dea398cc5f14b119d65a78b8316ee19d41ef8b808ceb1134307916716fe11ec2168307186a15745bc462788da11f41a780ab0d8e0f2c62f835320c211fc23c86030c4e1cc433a8b4515d6113458a8b4b16162c641eb8b7696172bac5858b4d0aba36c25a6c55d1b7d2c2e26383d716152d2630f861b169d2d163068590962b0f7c1ec8b148e6311b423e834f0156277c83086c70c1a164415e846d08fa1b1c8308353069e02ac1e5862718be11fc23c844d0c1e36e45a48b4d1b6a10b423d8731168a15747e48b4a968b2bac5a28dbf2012131c1868b0a9b7f2db41868b149b6b0c1c1988b44969b02bc05880ab218e0b825a2cb491b6236d45a78b4d168a186c5e24db988da11f41a783cb06a6418474949df81ea03f4011462798be11fc2368479089a180c3078ea1184a36bc7b08a3f060e431c3368b491b6236d45a789df169a2d143138bc49b6b131c5bc8c35170536c65b68bf7168630d45b84daf8972108c1d64dab88a240b223dc4bb08f52f7e30b8fd6870f0e1c5ef414b877a052a6b0c0ad1ac10c9e23e83268f7313fc3dc4d85843a41ca14dcf130535009e05b80269b0309b41124ca788d2329a314c6450c51317e2568c5e9117058c44548c182b623026bfc639232535961fb916c9ac30b3c8414d5f8cb23a2a314c61b0c511486140852095d72b7c57a84c715d5356e7a990ec9aaf1b1c1d84d438b22165c1e68f989a7b031461d4d39808e3ac206ac16b01a934d602282f7074e0cda2d6c6011ee905d60ba86630b5934ce1b78efc9a5f0c4422e91849a4b3f943264d2188d6092a68ece9d1ea1342632a8bd89a0712ec7c44cff859a0baa67dc3f920990c9e07e8327085533e62308e9d1d652eee1f98eb497471b1c1d64b9f97761a7c3b14b9b832606940cf866d0ce6179431d867683af412c0eb4b9997322e6c2d18b9e9733167c2d08b98973b2e745d1859d174130062578387063a0eca5d7c0e7225d13b660084a489d713ac05984ed22c113ae2758bae829b13a40a64ce58b863092072c0e5050933362b5833c9993165c2c8824f0bb1331625c8426840f01ac1034cbd8092332265bc3f91b36119c26a8c0905ee048c3ac4c6d8a2a413a630cc4105fd314e15582ad04a20f925b2c50f17a923ee47d867084970fdc64c842700920bd419b423d895e08f2019c0330626092c03d4b3d96ca11b459e4c51856e34e2613c4571ea12d1e0e88fab03a9084e28b871507a237f40db8043043e084a484d0cf22fa067a47fc63709c2173433648fb85d643443374157878e2d1a0a8c15102ae060c250449d893a242447d849d061623fa24ec49d11f5307e2d98f86982b18dc33847738ee619c2605c0d30be12ffe04f80a703552e560708ffc918303740ab488b818a21fe020808c8e8711fc5ca447b917a12cc23d88c10972222c25688a506ea22c45ff887f08d21d0c44e4bff896612e444583d7116111ee25c888b096622c423d83d710fd2c5e2d98c20959b2b348338b1697f3165c11483c91df12fde3988b9497e3149438a4be58e9a1bcc740852c938b16cc33747058c921c1410045b78b6e27125eac3110a5528fe1968f6093d319541fb8c99084e03f407a834b218e2f523dcc9e90f72187c3b18a3e97c3011c01e81408f731ee44f4c61b14b51ee64f487b9149d2d1e17b8fdc8f7317343108b4717762f843dc90db13912f8626e8e6314092d1e30f8a3e93d3187c30e862113d22dbc5a384dd1cc62aba5eec075078e31425a5cb7316962e025edc6010c1e0aaa5e9cec50b252b4e13682ea952b019c1178eda94c30c1c5e24a5387ee45fa4bbc46d19312336190915e8f4b0c1c77e477f831213ea38ac38b0b2d084e04580a31d3e084a36cc60d0bfe0aa234fc2551a3919ee1d3905a82bf03740af455b875e3a5425783b48ab317442ec83c90b2d141e0da81be89af115c22e8a9480bb00b41ae805c84bf08bc12f410f805a0d7408743eb837a25dc11443e59d7a07ba04cc0631b8602621e8c5170a750c062a58d270cce15c4180853a82db0bd40b6437f8aaa156c3084357877a09047a1433b83f6)) (q (ReplayFast.packedGroup 6 0x1b1c6124bf7844e3a0c5774bb785fe3a22575c45715d52e8631c84e70ce12e765ba8842973318ec15988fa972745943374b8f834a02ca5c6ce4f08512e1e83582d6970b139c7294b83814639aa5c0c4ef01650ff625d8cc308520ff45934aa585ce2a925bfcb7f073e0e746cf4b7f9c760e846d044e389c619c25bbc67120e219ba5bac19913f92dce849833696e30e2c6724909844a08a406382788f2335fc4844751818e02422c6c2710bc912a680a84a882b316cc26c8b4f0b1a0564300863b224a1e442514203840609646f945e78bd62f52295c3111a5e179c2f487510a552dae81d8c6a96cf07247904b6384da34fa5aec21922c609343374b5ba2ce15da1d8c3b10116005473d4b59811208a25abc68b231217825aad03b1fe52d462028ecf0045163625584d90c1617fc250858d169f1364336438589ce112a1c1c5c31d250c6e18d8cc484df022459e826704de12f40b38b19217a0e141c1910f003a3d025a6c0cd1f5d12361ce848c969707dc5db4b49897e197a5a2c4ad19611da630e859d0ed12d0e22b8d1c967b02241154b3983fa3552598c24d05d928565988a1507b6287a598c3d707be28ba592c4bb085d2c7616a917c921324248678c20937f26fc5ee85908dab0e7c36a489f8076018a44ac89f112a132c4584b1b8b0238ca58cc0711f6d0c0e1e283030d8d2c565c88afb16610dfe214865b06fd2c4658883e69627167c59246278c3e189a588cf8500f52c3e23b8b0d896610ba585cb63199d2c164ef842a960319643088405880e1014011491f88a6117448f4aff877a177c1f44af9807a0752125c56304952bde28b875919912bd67b48acb0a752bce15b86351bb52bc61d58c3a881b18742064aef80860752576cb2b17222da42278b3e95d306cc11b820a95cf1494107859283830f2488e409986d607042a880210132028c0f74ae580e63e82571c43301a92b8617581a30d3d14be28781c90a5d2b7e8298b86959b148c29289de958b3d7473a4abd87fe112a554c4d91d252a9633790d10ce112665cc8b9c81d303a466e849908512a4e0c183c71dae007c7f343b187623d8c1d64a638c76136433848cd88fa2332125c56f0ad218cc1fb846b20c61b5c8b9824b06363fa2530c46b14a5292e0c18f0293f70fdc23689fa948718e417a84a706a127ee2138c7313ef0bd47ae49e587ee25dc23689df05ea109a06bc0c901ad278e7788ec51ead2786007915a91fb071c29d48d586460f423cbc3c907211dbe11880c1232a07ec7934101803e005408047598b8e30920f5c1eb15090a66054811908e235946cd872b025e0bd486382988e8b012c29c876e8e873a5c56542998c823c8c14c4731816e2352395c3f719cd1c9e2a38d26844709e411146e18c1a314a2c1c3ff0b0519d6510845d144d160e2c184a08c5b135481c459987fe139c7b6863901c6112a2c1c3ff19c2038c3ac418187fe139c7b686390ce2403c0c0912885db180c2fd86090c1e0bb2253c4ef05bd05460a884a68aff11e4236847d0d8e0d3c1e5857f0502183483081c30b32160c33a862d14ca113423c846d08fa1b1c1a783cb18be15fc140860d20c2070c2cc85830cea18b452089e11d661de43928a4f086b0fcc26584348c5b0d4c363834f0796317c226862d1d4215743708a1907ae288a370caeb159918b6363834f0796317c830862d15d6295452d84c71faa28144a98c5914ad18b6313862d148d19d6301866c8c5b183c5218bc5060e3e4c424458388da11f4363834f0796317c30690610afe070c2cc8353050211fc226827d0cea1b843168b0115ce160c4e8462d88da11f4363906106a60d3c1e5857f03860a043068c5f0b3219d4226847f0dc209f44f1872707ae2c444ea85838c5a160a393c3d716411b8623f87308ceb11fc236847d08f22dd45c68b5915fa27cc1f9862d0cea2e14750855d1c8e2e4233ac47908fa11fc57e827d0c1e1444370872d0a5638f41838b1b1b5e3d822bfc46d08fa1b1c830860d0b2215fa313c6210c3627922bfcdb90c4e11b423e834f0156277c1e580b120c21b1c23f8479089a09f44fb86750e861d1430f83f30afe298c57f88fd09963a8421a8af71f821c9a2bfc62708f211f4236847f069e02ac4ef8db913ee19d43a2861f089a1d0c1e580b120c209f44fd862708f211f4236847f069e02ac4ef8db913ee19d43a283f30c3e11343a183530d8e09f430784090afe11ec21683070e562ce42888eee8e573a842ae8b1d07b22e4a2bfc3f30c3e132c21a87270e561ccc7e387971e6a15fc7254745889a1d0c1a986c70c1e1d145ad8ae10c36292c5a88ea10aba2c341ec8b5694972f14183830d1ec22c323a2c34f0156183c3a286210c36279457490c7147e430a3a2c35320c21b1c226860f0e8a131423d8ae9085a0c1c1ef8b6b0aba2f145b047458e8a2ba41eb89e316251d163a28a4b1faa2b92525cc5912e91d1630783df07ae1d1462c897d13c718245f44745961e3a847b08a6116b91d0e3a18b5515c62d9c2628cf88e87187c1f98aeb15be2e3a33ac44d081219d459e8b8d17420fcc2618625086a1ca43a28cc68ceb1b1c1a783cb18be113413e8a4b07e6278c5fb87430c4a19d421a8b1b0e4e3a847e08b8493c70d3c05583cb149602c4830844d14c6183c31289e3160a431c51f90ac94c709f44fdc2190b05) (ReplayFast.packedGroup 6 0x316c59e81c70c4219243bd874d1b26282226fc5130b46150a1cbc1930c7213743b9400d801a0e5c42f885d09be21942c2885b08be1d941ec886a8ecb188432387810e5e157440345858ac215ac31086490f021cbc4b144df90be188465843f5953a2ac44308ac2801b066c0064397801a0a3c63883071d5e425c4328325063e32dc1cb810d97c6137c3b28006801b043442e800d089a0a3c310864510c6118422e885b10be185c1fb83270ed2219465383250ac23b643ce80ed01ea219c15d85130c921dec379875b07ea0dd42c28df5203e166c43786390cda44b483f8e2103ba15ac47b4769821a1884324877b0e9a405c6c9410d801a0a3c757864508b61884086864913261584757864508b61de4476845d0ed22ad2476c7810e5e3abc478410d8c42043432485110ef61d34822845d17aa2a2a430c51307e240c23f5c3d713f90c262398576801b0c2442e800d10b60f5c431400d8612188432387810e5e00342b0856b12c51e762568ef28ed3144c81883f115550c2631086470ef63dc43bc800d051e0c2413f8993140a0fc4467867f0a26282c2b089fd061627fa1fac7eb2002319c47e43099d5e2802006c28f0c420034184886510be2dac42e430994121884323877b0e9a23b2006c28f1d5e188442e864710ca1dec5e2874d060e1da46ee8621178a0c2472b80370c8e1dec3ad85110f3a21847a2837507ea315484c8c4d04760032519c60322c62cc43374459942e11645194a799ada35c42c08d58855f0abc29c8efc855f022459e8efd07d60aba4ecc4bd0ad6375a4b7cedd182e08aa4b4c4bb1b7e375a403c807181a219a147c28f10811da642d876910c9258e403886b2112219a26bc2891b250a3e0cd89d909ae1884323877b1ee22a241478a97154229fc7f58a8b1d320c1c77e8968851f2a2454189d90c8a29e414784bd1bae258c0448c6307de29ec1ef8aa692c725bc1ef8962851f276426b8a89150629e450186210c8e1de439287810e5e1dec7b883ef15023fac1478a8f0aba2a42540ce070aba09fc79f8a8094f3191453c8a9b150e12f46eb83df15392a6e1eb8a7895132a0c4ec8a0114060fbc2b0827f1e7e282a478c56b153a23c42b0908915352a0e503862113b22a0c26b89490c8e1dec3ad843901122a6455183ef18c52a0e4ec84d714121884323877b0e9a364c1448a010c8e1dec7b88b6b1f7a2a224ecc62113b239247fa8f91060e33ec3a687331cfa2b024ecc4bb01f6188432286470ef61ccc5418cc3164a0c1c5e28ac113b2375c19590a093b31884323877b0e6603ec5418cc3164a0c1c5e28ac113b22aca560d0851b7e2a345598aa31b8a2ab2541c47d097619144ec8a7f150638146eb8ac09c0b12ec1958f3112d12b0655c83d915152a0e7028ab293b312ec30b86451a122b0419e8a83065627647c94ac19a12188432387830e7e38145518fd315812a461ef8a909c0f41e453b4e058c4214442a983071f260fb47a24df9897a3ffc6eb4b4d967a2d345ac4c9f8452401c1154c0d8a2607742a24b8b9f0245142f24b8183f62e2a477cefd21ae42f2476ce7d060e144431088ed1a0606744788b6b11dd23b6288819d11de42744764769a13a2172253c4f117010a3e1f78621051d10e672b8511178a10360e383070b150a3e2898f3f0a8a0a3c21c4203881a080c3b44295894e0a5257fc515193d14ae22e852a9487030457f49a19486426a21ac6250869129e31c84a6870f12bc1c3403b807626820c6c22b031a08a201dc0111ece196c32c803900762c9a4f4c61713d12fe65fc8592952b0ee460640b981722a52180c3cd0601368677691548b172d642c590ae911b368422e8457111937ae71b85df1c8930867638c5f0f012c56187830d144113be3228b1484f7308427790ce8443088413d4de3803e0e4a6efc9f108ba276a6c6c46919412e2e118914295bf402456f4b3b9b1a36023a4d0210e910f0e59d845d171505d61e181749bbb11f466c4dd99b1a08926ebd1190679374e062822689bf137c635431b88da0fdc25c831b1ba3277c4bb4dcb85d606447524b8f818e21fa48fcd31123d13865c784e10a15278e306851b13c5367e2018d9e8b830b4c2e08ef0965f0c7c597464ba03e13048a845ef8c961dec7b886f30bde0a2a283cf571682141a6dac1a71031247e6da81ee9227247c4894b2f8a2a0cc45974b1588c22c5247cce4f13be23e214dc29b000d36e67c48469095a36e42254dc78c2a195c28b8b409b87062427c4bd39a622f4a6dfc3251f2136e60c4877c9b6b09141124db183de3b146fc411585660b2c08a82a69b5f28cc22b8a3489af135c5508453152d3686809888e9b3f190480e4d8da036089a6b2c64107ee344a697c0d7028134b63b582ea94a711b45294c9f8a322b125edc0a5015e06aa271c63b05aa138a5b6c4ab0cbd0f965ed83e495bf2b7c5b6414d87fe05324cdc99b01c6327a68ec0a1014a13e2689c6170c22196c2144cf98c2e19641fc861085371ab414d4b2f8c2e393c86c47498e922cba489c91108ae244a577c22515de089a395cd6508ce0cdc39541d787f2075a673ce63079e3e1a34fc1a50d3d2e3e0c98b8e97330b345cc41d78c2e19640eb4ce1859602ca667c0ed22d132c6188855298d712cc6354c7188ce1caa635c4670a15317e2cf8b56986b17142e380b2984b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c642d98c590421202669e90ea86eb0dd48d6856b109a210c1eb88448ebb117c209437590aa2074404880d107620c430a8a0d106a0dd4417875d107120be2b083d9105d2036404883107b620da404d1ad0c4219243c0872f103a20344048881110e4224442856110e1203659c83db10192ce631086490f021cbc40e8b39211222a42b083d907b621da454c3db11512ce61ed88aa903b0f441b2882d103a222642a884d07b6211243dc3df109920761e8881d060e1854506887b108e117c421487b8c4219243bd8f71108e233c425481b9036117c40f481d903a0c94444853b0c16146428d8327167221ea444c81d0ad646b469d882290f711f4582481d903a210443d90eb11121134456cd3d1116080a444c841103a21ec6c081bd21d63b74402826d1a8521ee43d88ad111221c61ef8870915b21ec8d6888090f722b41eb83db10f522b68d68877235a0f644564d438cca04f46b14d2d8b66449a40ec81b103a0f5c6964d3b90520f6c40e4d2da35a208a67dc5d71969339632285789993206c2308822998b0f3c6404b118322068c58d475f81762c42398c75f0e612e5611f807c951f16cc54782f719012a3e2d98a8f19012a760c981a50b6d1e961b6848684230f4428b8dfb1d2e2e542e58a9d04221e92484cd3103d2242265bc54b1cc23202658c58310fe028c10c4c63848e09e2626cc17122a4142048c0911d761d4261ccd311ac5303622f88ce97bf43ec8784bc582e6356a5cad127190208440588ef4823718ec08d4b79841e2fe25b6c6650f4d2d5e2578e8e844701cc037809f0152088a59cc0730b052c864cb8e7696372ca457e411b85aa046c1584ae98cca200a369c6d315d1165666a8f010b292c4e2368ca0960f0c7479e45279d06149a57ec5cb0b9202ca57dc3db14552b661ed8a2c8443010c1104ad19cc233924ddc6551a522d722e7c2cf0b9d26d64dd83db1369099e13385e4870718dc2e18ce5070619bc1e382d109e91d963b2857a958715843b24ac19b3a40d48444ab191d2238e4718aab87b62372227c3ef089e409a499c3f121751d463a885e49227244c4998925089e246a54bc5b30a2e449c886876d1c2a0842325c3ff201d188e3258622938b16cc54b89c489c312042704aa78b2e16442e5876c8413378c89741d9841207643374aa185ae2e4a54ec0150026172c2e482110722165a54cc023172a036c225440d881a289254bcb7d0cd92a46851808a89db0f242764a8fa27a0e4433980af0ba52a266c58a8895170f3c664431587be0c52520cdaf08a611745204a8985b633e2541ccd50eee1642540cb13164129fe1e784fc94fb12e466547598a3a1d643b68596868f0d1c6644a7b814602942ec4583960e089226ac4d50b051bb62cb86ed0b2112a621e84a890cf391c4334a0d8cb22db21c7ca0d1ae9054600f84ad071e054253cc54d0b251ffe1c384af0546008a3fdcf8f16f11fd63fa87fb1002113c3ff46038c06183c538479593ea19222cec65b0cb2195c00391750b39179e2f38dec8c5b1e543164a5394a60d841ad8d6694a746046b44a0d86ba39024fec5470209276628b8d4292e333547808c8092c73bd466448fd8cae14745ef48f7a1d245ea478c01f067123b647683d707be242a476c93107b2241a469caff0a7501de03b8d3a90cf2c0c56883db15f9219682d80071e2626c480d48618a3614ea42dc6c70fd23202403c9711a591e961e890d713711e561b0835b1aa51da646888cb11921be446945598ab2164a3b2c6c70a963202377c0cd20a91bb612782108ccb19947948d4f03f63842332ce1b1672380a131c23104c518b66aa835d1c51179e2f381fb14f1179e7158b1b1c69098e05e81fb04c61bbc02b45a39c7237841488e248b3b0ed4648459984363eca2c2cd5d1afa16046bb45539a321fa4814454387ae2c8a28fc0b10dd9144e12485d489df2bec2778ad88873319c8638e90881b288c2618a26881718ec5a743f59cb6147c86c43b1829e008a1c2ca8b06222a5a0abc1571ea9003600689b2855f121c711428f87fe18e41c242038a76182c215400d801a28320cbc5e7226105fe2298b6a82af0734870410d895e1662006c9491082066c00684bd02ae42ac0bf828f001a04340ab83b10c8a294c101856108b60aec157417f8c420a3c006810d02ae0ec4324877b1ee2022425e844d08e642c40c5819702fe0fd42058aab0f4a233a205d00307be29f21facab920062ac20bfc08902fe053c61c8b2d039623ba1d8ca531401055e006828f021a055c310886510d619242a98781060e2d5c2ce88670702217c8b7834510b50e0623683f71989055e147800d0c420e040ab43978a22154c2068d9284071884324877907ea080c557900315690e0631086490ef61d6c13f8a090a22154c21c840b1f8d055e75790451531053623884b50c5a40e40d283b1070104364a4810d001a19144ec8840821b0a3c00686211b7a05340868471072e40e40c984c109b6316c2f2859b10ca21bc33285870f290436086828f001a0534310886310ca217c22e90171cad0436147800d029a11b41fb89ef0972109c18385430a2604340ab90388a271884289454389720fdc213830713de188465b851390c6219442d8461178905363108eaf03360534324877b0a262acc55690031531144e3a687a51cf905360a68dbd02fe) (ReplayFast.packedGroup 6 0x1342b081a703e208440f4888d05662a147608f648423013408a81f1042215846738f870ad60acc28982ea842301342b081a703e201342b5811503d2096410886290c8e1e043458853109a21541ed85e105f62c7a108c2b3150a04647608fa7139a07bc141853b015237c20f4d01903e101360cc82bf009a04540f8864505e609b41358f3d187641440d381e904210c16198831f08710afe0cc82bf009a113417988ad04550bce02681a719910afe0cc82bf009a07c4322822b09ca11340d384550422046446942bf8332206c026c199009907a679e826b20a207a42bc404d809a04540f882bf0a2a205c135853b1876414417981e9845201cc28a853b0c7e1854584831f218e41f467c90ef0d5a07a469442f3902e0afc28a853b009a09ac61d822904ca04546fd8218857f0134322881704da15e2152c5490db1061617a8334809b06640268515102e08ac69e853a809b0614322804d12d215e20c2c11503e219140c282b30af2089456982038bea21848744185830a069c1794185857e07c467f804d022a06140f882bf04050a8627d83cf0bc9080e17581a3054a0c141508c4d025a080a150d103196a0a8429d88610c16146486e8b6d16090a8630a841d0a6610941508140860b1854095813b220632d420c841f18a6183429d42a58bfa17fc1528cb50a761094609841f028108e61fb846d0c8204643be41859fbe0c12048d0ef000d01360cc811503e219140268225056615e470a90e915a5013632285790c8a07c408a82bf1c2a069c11c848719fe02441b786150a76182c302860d0bfe1464629811105d60614093812316da0134011436f822a19140f882bf034e08e424385330e860c1c30a8629189a191c0a0877b1ee20bac3578185054219941f68413118d08e60d3811503e219142bc82b304710bce42a884d07be252a11cce150c2a064486f860f0c1a0a0c894853b15ea08e425f82f321bd08e608c811b189a12a40a0411b89ce398a08ac3d1022a0c7c59481f10662145c32b8615023643640f4c41d0cbd046e1e88115064a145c54141158332069c32b86151692046c1e8864503e2069c08a8c17042215842b581e88423113422a8743056645aa08dc11b034e084208dc1f1034e045408d844d07a207a42b0874305661b420f4c51716521854322857906520c64882888c82372ca40c883dc822b145c1e88b2903e204542b083290632431c0f482391fb2264c5bc8df117a60dbc7c3811b15f90dbe0f483d10a2e04542b585610472264c32b8329165207c418c90c70c2a2de458581a7060e18a4323877b1ee219d211cc3d1022a0ca40f881e90b06158469881a706de0db42b58ab1056643320f4c199022a15ac28b86ef07a204541b7856106da145c0f4801d17a62ba20f4c1f107a20454594836f0ac20db42b58df1173207a2108c4bf21f907a628b81f11006199436681e90ab104560cc81f10c8a045410883d112de0afc0d385171652195c30a87d304d630ec1148b4904d61d0c32285790ec208e43d288098aa22a1211cc645047215e23b0c2cb10121d8211cd0ff0282064411c8809986a0e342c847d38bea0f42368c51707a22ca40c881a3182630d40a08591157604641c6834e822b04542ae82bf0a2e1bbc1e88dfb05d61b440b69126822b0f446fd8517165207c4322857917a62f7c08a83dd83461f4a108c21107b91f4e2db85e48beb34f411545ed9f0e138c0d48afc87bb20241e84375859a18ec47d42bf856607c61ba864503e20afc4b4819b07b90afe0f885ed057e0f764da89c0857f17b41ba82bf001a18543228e151e320f7441a8d808bdb0dd441b82bf83e20dd432283d10a2e0c1c15f883907ba2fe410685ed0fa620741b285f4903b221432647d393b6377c7a789ea87bb25040f8c3750c8a07c440e83dd12d22ac21eec83906ea1f4c00683dd103a07c44718615105e3a3c474816521d520be3228ccd123224e449f890b12562ccc49847d387a20dd41ee8517103a07c4322883917f208342f68ab08ceb221443845ed87a208445478ccc87bb07c446142bf986e0dd20f8c62106ea0afc2f6800d103a20e40f886751fb243bc32487790dea0f7233acdbf12aa115c2308eaf12e907c641c881d06ea17b400682bf03e2188432387790dea20c47ec90ef07bb0f745ec45ed86ea0afc277c65717b10afe15f8375099b066400643dd8c0a001c29d82bd18260a4c2eb89ab1f061aa215fc839105e0dd40f8864516520f4428b8b79186e22040cc82bb07ba0afc56883650af10f7622684ef165637c41b7811321a90afe31086490ef21bd472883d10a2e2ca413f8675143a29041ed85611be210c452787d314ca258c52f80cf076e07747f885ed052e133415f83dd1cd12206310864710720dd40f88c3707a20c1c44088858ef63dc444283db144a233c5104885949e233c51a48818c42191c3bd8f71060e21c652b88cf147520e64c98374906f0684006482f905e07c4418482f905e0dd40f88c37106325344aa83db12b907c61ba864512d20dd43228e151062066c0f8800d1b02264c41acccd1ac208620f8c55d1c2a07c41e885170ad608444b78ccd0576358c4c990ff151d20c630a83751e321574418827f12b2254c808894e90630dd4322895b152e3332417c1a7001920760cd8374901b066c24342118cae2f6430a8ccd0ad6)) (q (ReplayFast.packedGroup 6 0x36d46798c5b0166093c48c4a8b8bc6142c25b90390ad635240e8856512320f3454e8193034a067c0ca4a7980d62e9a4ced0571339299600a859d0bae19547e68ee5000d167632a8edd00c602944d6859c94bf1914583804c91f3185447c42b5856a0dd2527ca4f15a50ff623f83fd108129766d28bfe949f068c15d4a33929228b60e681cb004528a60688f5881cb06e40724a1d8c223a0c073913493db031480d496ba08225aa47ac1c911e927ae275800c925b2dec4f681dd12591fee3fd8adf16c1231e2218e888edb0e2c85788c68ccb26e4332876c93d3185472a4445888a110c74142f38ef61de43998e5105e527962a587e893b70ee41ce85a493b33abc79b8c3a8ff72b7c3fd427982f605f47d440ad815a028413c49cd841a08a2063cc9f044a031c63149ab8162321a4bac6771d5123c600888f092c734643f4866c929b163c2ed46b18cc61ac249fcc6f1ede089a2e2c5c5224d24e649884bb01f6055a2d5c4c50b55106632090c70832008a498c51b039614ea495c60b1612393a48ccdd31bb1242e76e83ae92133a0c45c478f8cb212bc3c748fb867e277a45fc641117d23e632a8e5e91c712cc23c88f91c9e0c7c21348d389662792463c51707a20e2c55345598a2e15623b5c3f90cb2185c825905c8d9b06d45e946358a3a1b3453c432f863a0cbc8634521836a1daa1f2c3f70a422792165c6350c260f94153411f8596047c15348bf85063e2a27acce709ea398a1f7c3ef08a2372245ec997044d219e2918ac48a87219c5c88543160522e66948582916f31dc1c588aa847308e41a1cf87059a3b041a18a84906b195c41a48b19dba018c01f83b4915b27bc25c89fa8ed73b143b585e48ceb068c33a4893861e0c345434879815a02bc2ed408589d6224c43c836f001a195c29488ad01122cf40428b46915b015472f4085897a02147e2487986de066c43c48ab951616421c4c389004521e61b786450a5222b4455836f1126191427582bb0a5202241cd857b10f20d646998da3176a35ba456d0850af522ae27588a99402228e22e8a06912713ac4a441118962427c0884891a0163b52443c3cb079a19ca440c7611a7121e61b68efc8ec300847f044eb83320dba1c1c1d108a50dbe420836f105a1884288819d10090dbe43c836f0706185c25c8e8f117a1d841c1c81710a60e0c310882c8707069c443836f0c921dec7b884eb109a211c22e884b11023ab45ce91a110a20d141c144eb8ef61d3427583070a620724402488790f22162275c4af07163f3c6fe8d870be617dc0408597041a13aa3b0c76106dd21e640b8ec70f0221e462f841f10a921e64298891110e21e41b78ec70ef239443bd87331a22212c8bc88550b42214428e82f307e60fc442489ef108d22464428887902e36a462c8191034616da179d17905e637da43cc87906dd221629491529103212c252884690f33f3c2fc85f7103520ee1fc881b9e6631dc2cd8adc86df14a41b745ab898e224a252c30f18190dbe4228841105e071c416862106de3964288885286df20bc0e3887906de129441690330c4219243bd8be5220203b4183830d168a2e746c685ab10360e0c45488b690372d8c0e845ab916222e42b2881a894b20bc0e385ab0c4210743248e590ef614445f284a5220116ae0e3883f1b9e20cc30f841d0b5620ea1b7c82d0c420dbc32448798c3620bc0e388811d8e39643bd85eb0a221d343798733107614c48008197060e0c34076889110f22d1458788a311560e746fb4881905e071c8198ec70ef61d342988311061a211c20e8b9d10a21594680884c90e316cc3b142bf857e327a41cc61f02fd105e1888416906b147486c482f88a6210240ec1910471206e1ed88be82a30fe40a84803965227623e9c1c314651e9600f8d9e8ecf185c83747618c2e29f23a1c6590cae3a540a146ef87ee36e2370cdd517350dfe30b837e82eb09040ba46d988da27a2368c2ef152919d61368b3a822304445a8466581622bda2facc59102d161e52e8a2907b6299a289cbcf19ae07f464444538332069c44481a708a62134402884507ae072442190330aca2142254cd9314591296183830d01da2c3c43c41978e9a065a1b7c77b0e9a211c4028f8d06220dba22cc1c92201114e026884e883b185c20e4439868a15ca20fc26d2046161a20ec65719d90e561eb8b9c832f0c440cb436f8bd644c217dc3110a6109460f9825105d5080e6208ee6822301c403a84a4809b01341b785150a7615840888203097603ec4b78bd90c0e42dc2eb41858b863092088c04d0a2a0dbc29d8561022237ec64f8045030907c622c8453218104460268111196d05864c988408223264c10140839d5e2062030c54b0ec50136101836f010601340f882fb00c20d9404140618a76088c1ee8605196a14ec28d85ff0c1a182c1e8806118ce04441ca82b102c243a411442fb8ad6020e672808305f6080c1b7865517b238543b3910e88330474629408383e20bec32283d10af2145c31d86550b66164433683a51969018604180f900c10f76484891e86df01344a442fb84061914666857885e7166c88f42bf808232c2152c9df168908461fb846d1609080e0268840822b02c4761404d83320134173811483d3182c30286e0822b013408a881704060892026c04d03d20c942b081f105660bac152853a83d3) (ReplayFast.packedGroup 6 0xe6c121918b07250016062812d1aa201c406e8def000a387c64d8c9d055e46541de86931c4e3c7c5f7843101a901c60028e1f01be388c028807106b20d7c189407180e2326c64e80c91c4a141432f40c9980a37bc06f8e2300e213fc2198ae30d8a3a34383869908c6102410c8726800b00142128131019e2b2a002c727000a366417a80df026201c4064839b073e38841e28e6106ca13541a740c981be388c1b08bb4800b037c711813100a2416443f83a7073638841dc80db1aa202fc1b080c90e321c5c34b870f22ba016402f8e01000a3d2c10f837b02da179a06dc04900a2399a067c2f501be388c02880cf01b603746e68def02d603846cc8365088a041c36286ff01920ce68288d50819304c4028887f01be388c03884ff017e0d8406440e185ea0d9406d8dcd01ba37bc0b580cf01be388c22281071d1a1a640968d5106c2009a06fc13100e2326c64e80e106f20ce470f804908460bd456586a521c6037c25a8d5718ca145431e433986f204d46a882af07760ee471291871c4103860388051026221fc25a80e108ee119c2118ba281c301c4028813110fe12d409a8d5101c2387c1d682af07763894240918681c304c402082f506c62b2c19c80dd01c237ba1bcc48100e10abe098807109fe0abc8ca8ef70b4906ae6098d5081930e6c1d380c907c5056e6a883610882388a098c19b00e102de01380b7176102e61b28e1e80e302e470f836500e102e605c8e25077604c4711850102463734219815b02e637bc460848909a204b439d8d5102c71a5c8ca415b817238940988e23024637345718e8d0d32465439340b9825a02e2080cc2b01a902e6028815b0262048c6e68e231aa2058c8ca83cb0d263c7c38680b91bde035421883791cda1fd408081ab17850abe028839b074221fc6cc416382c60aba038c13100e10abe5dc8d9880e301c470f8e2313fa35441af815b055e116c0cc8873205e21f2157c0711c3e014473682af1a82227c1bcc4f3091235448ca86930e1a0de471083c721690abe7128d41055d0c4e44f8d50855f388c0388e1f025a048c6a88dcd06be10cc50c4219804e1ce46cc40718092056c64d8c9d0d4a0bd419a839b00e237bc1898acb003a037c06d8dcd0432145431e90b90c621154157421985ea33541a983511eba1ddc4b88e21086202c41db8e2501aa122c35e870f06fa08646f640e181b637340b580e101be0bd464d8c9d0a663a24743875721720edc1e583531c423894218843f0916035471186c50a021c2c268407182b60124352807101ba319c57a831382b6012417a83351936327472f415b88fa388c189896f02b603ec43b4445886210cc1a783cb1c49056e37282f5084a28746a880bf08fa388c18981231b9a25bc64d8c9d0a0238941e5834f0862056c6f780d51d1a1a64013915d1b32380403784451ba11b9650e8d5108fa388c18981231b9a25bc2048e1f19b246543498f1f1102173c21886e49103465434e86ff0d321b9c23189db0862220250ec31313fb014444f496f80a20d6c1b08e1f1aa201240314727825a3542372c0d5118237ba0adc15b19b90c4e23e8e2306260d9470f8cd906d635448ca869d0dfe173c4ed8e21229a39842a5839b1c4e0ef42d245cf8a0238941e58e72862711f44f78359081201441b583651aa2387c66c8d03005a4654730887f0d2a38845bf86e5062506ae0be90b50166173c0d5447d88fa11b439348818d8e3882393c4231c3e102409a86c71aa238841ae802d05df46541ce82ef1e3a1a52189c2ef06251bf66a488808d5335440278e1900ce05b43a28e271ac61bf2340c12b1b9900ce1d0803281732304244849f06f23882028c051017103261dc8e2080a303246a880510ea5176664d8c9d0cbd10ee1b4843f08762eda062c1231b9901460288e2306c21aa2028c0a500a2152c06485d880a3029464d8c9d0d0225bc70f8d2705ea30fc393853d13fa153c220843b1b9a032402880cd1c31014602880b9818a3662028ce270bbe08d412c8e2502e601441de80b5014a326c64e80671dd205d43758e1d0b5215f45988e171bda02e46918a1d1ac525be1ae86a981923542340cf951c3e0d7433dc13b1aa117666a8835d1a4e387a27bc62f20522df433744079e220baa0a7c14f080e451a228c4511e550c7601889e882df176458d85d48063196c33d80310a72087c1da40318cae19ec7d683b10cb218141cd853b06460c744b784f70d021a2402986a9045619e435680311ff21d3c35f816f17291aa632b8fad0d12087435481f7154e199c35f4aa78b36177c2f288e88cf7181432c8657154e08a429d82250cf6050a553c6590cae196c29c88919d2a0eb21d8c4bd0c2a332c0cc8089097a062c5968efd1b82365418e889102ce2b140e58a2d029e0ec480280b11be62a9c8524ac584de2d32448c891154f15a46fc48919dfa0c7425e8d9501e606645168b4c8763224460083b0953b3fdc76b4a97a1fe3762384c4b30e111f4e3c885b30b1907667d685c10fa6339c7318b5d03b20ac40c381b7132e43aa312c6250b3e417a54ac1a52072142c25b8a95151620bc54b89e50cce008400a854b079a2e7c0cac5e3039e246454e8194952f006c3334a958a1612dc54a81a710d92a5654589e50cce350431984010252112a547c5e304552a2e0c9850b096e40e454581a5079a))) (q (q (ReplayFast.packedGroup 6 0x13c0048e2100da38340288e1d048205d42ee83d91b0a01f46cc4051815e02c41738bbf214a0874751893e807f00146d680391aa2013c0048e2100da01440b68e27078202fc02b803f1f2a11047128dcd01be03440b986bd1e720bc41ab8a791e9a08b411a8e1d1c2e38641738273043a1b546cc403f80e2015c01f80091c4205b471383c105ea00e46a88e2306c201e47128501159e00cc75780da80f300e402b800500f101c602b803f0072354405f80091c4205b471383c1000a36b4014839b00e2388c1b080590d3a1bfc1f185011c4a01e6223814080e300e46a880bf001238841e080051b5a013c03680511f2a11047128dcd01be03440b98f3905e20d5c53c822d046a387470b8e1905ce38b413990bd17b5015e01f816d1c4e0bd401c8d510012388464d8c9d21360d3c50c854f0a8e0f2c1b08e251c46038401785630abe11fc352812b008a37346cc817305e21aa412089ab05ce387201fc03900ae00fc0048e77000a366c01f84b5008a1a9464e8cb4807f13fc01c8d51017e0024710816d1c4e0f040028dad005200fc1e58e2500f217748d38e2300f601c4738829d01bd01ee01c8d51001238840b68e27078200146d6802909fe01e42ee91a71c460bd423c80da80f300fc0b68e27000a01c40b682f51b3611bc3b1834d0e8a0ccc4b8804d093101c601c805780e211e4067403f82da389c17a80091c4200141a78d271812366c237876301b61d14199804d196e15745408b22807301e41b580051b5a387c0048e21073a04ec711841106b600e44858ac88073387c0048e210276388c1ad80051b5a00d4208871109120e74650915f161a173c5674033801238840028dad005202fc06280591c3e1a7437f83e307360e7c69e8d98804f0f3c33590ca8013002401380c8805f00146d680d10d01009e0138e1f001200bc34991950cf500be0048f1f087a037c7124027801203740138d98801300140048d99005e00e401f8e1f074e0d9c019403f805e015c6f7803f1c4a00146d680d31c461e2c35a8f1f042a0402017c03f1c4a0dcc017403f80f6002401f8d9880f70f1c0028dad00ae37bc06980091b32388c028807b1c3e023404780c3002a35443c58c0b07221ad404984891331023603d8e1f00123664028808d002a00e4021906d1aa238042be8bdd045a083470b81b10416058c371408d80f6387c1e380051b5a015c6f780d3001236647118051011a1e2c35a809702ca02dc6488489028e024c0b585f11b9a049c6a840b79936332a03dcc9b074a332c8a540578012366402b8e25093e05745254057801236640ae80091b320dcc0178e230a0213040028dad09ca0e9c1d48e1f22be1044285888e807f0ea42ec402f9aa202fc7118e2100ea00146d68d510052013c02883610a020eec02c86930d321a7478f87410dce1bfc10a83e31b9a0e6c01f802f1c3e10442318431202a39848a6857d198614f42a581791c4e02cc1169149099e01c43fb8746807f0f14710402f9c4614046a88361077600146d6802900b21a7437f83e307361a6437391a70bba3bd4661836500f5002602b8d51000a36b400480d11b9a1d4c1b0812b1c450026004803f005d01ee1cd8a1f00660ccc36383db009610c4026846480af01e4004403385ee3d6c730402f806600240028dad005e388c710839f00ae354403cc0511825015e1b080b68067002405d80051b5a00bc09d8d51006638841cf8079016e1a8c1ac86970d723ce417a8f9500ae03c4712816d0812037c038874506a6121c70090290abe07243fd878f066500ce0138009800a36b40288e1f17723544004835b1c460dc41448e008013387c5dc8d51000a36b403d89910d461ae405d84110f160024019403f807e01443a981aa8203049c6e64027804e0d8c36340e185ea121c20d857f0c21037e0028dad086211043c48dcc81bb01441d38c3b02ca1762013c36d086200146d6803f230e11047128dcd02e643b47468699004e19ea03dc13b1c4500fe1ac8051007e037419c403f86b20144712803f20a201ea01fc35905ee0f1436380e11cc2122424d8431000a36b402883bb007e37345e283e101be36640ae8c3a807f0d64002844102b6326401f833481c30d643638431078a01441d38d9901760eec06f8dcd20a2056a06fc067000a36b402880d102e639a41168b1880f7354406e83590d8e10c40028dad005237bc06f839b074e056c6cc80bb1b9a040403d40df99aa0bdc3638e6122163adc19a83330096157c026855d0a8503761ac918706c2388a038c05100e2304c03882f506ca1b1c71080db069e0edc6a880051b5a00a427f8c9b193a037c3af80dd1b31037e038874505ea0d943638e2101b64184713909b069e23fc05780511936327406e80df0666200c026855f1501037e25a8d5681bb0bd40228e550669036e1cd839f066a01146cc40cf85ea0d941a783b70d8e38846a880bf000a36b401484ff00a2388c1b080590d3a1bfc1f1839b073e066c61d8d9880e301c470f84ff0cf6031471080c986d21b1a062d1951dee276a038c0051b5a01c46e680d11c3e388c0628d51017e17c2062c36b00e2373470f8e2306b600146d684110d8e2b547108433073a38945648505075901c60938e1f1c460d6c27f80511aa2465434e86ff13b6388403a82fd078a453435d854b1c4e0ef452185a51c32) (ReplayFast.packedGroup 6 0x4d609a816e82ef030c86f416f917e007c008801d002e190454c83cb225504d6141801d002e007c201801108e632f409a86150bae030c20c40a98c2a0cbc29b8b0a813f027c2ae803d1afe0d4401080151342146429d81cf00a22c7462d81770bca34fc8b1822700fe210204fc09f01520b347c38da9040a4062054c0a9018f19548648840815300f43df85691b52362402688010fe20f5c3f6403d81521efc01e40a9807a02ac05480a7013e3e1c2b0856b02dd00f631d8179007a0f442b58561018e0b347c38b9304a60acc54240c782f200f42b58561018e252429d860d07ba3d5a063c34102f200f42b0856b07a20b4c16a85d50ba60f4431d8615088626ec4a48931018d00f601e82cd05a60d047fd8840807b00f428a89e2807b06d401e804704f60acc854427b839a2522139c3b1108106d619f86550c2a2d048638023036a3d5a0bcc63b0caa185418c8329218e09cc0bc85370a0d05e62b6832302f20ca418c90c71f4e09ce32a86150a662d0418c82cd0ada28cc1918179809a2842004c1790c72458400485cb094d099e60d8c1d0cbd06a62188895098e06a20dec1bd1f020892104c2b9041109565ea85eb082d09460a7874311ee4392120c3f7194227dc225408b844a022a11dc51d0a9639842c842358c561c6c2a2422183ba18ac2878f8d0e961c6c04e421d8cce316201dc6890076167210cc35b06c235ea10ac5590f0e3b4c17542098df6194a0fac1b1034e07620f4ca6521c9076668681b1948206c40cc884d08ae21220d8c1b101f621020d8ce49129211340ec88cd03620134192856b039607343fe8f0483b3280c22684570c3e218c55b9043164906c65598457154506ae4c685ab112906a626188a4833f067c059866f048e17920d2c54b134e40a20cac5e31d52091c27b41938a2e164c2ac8a7b152d05ee0378c31063621fa0bcc0a50156172400441779afe2c742e080b282eb12e4125416b896e32d20a8c0fd01ea05448638a8882cb05b481441638f0a1f4a0aec6591539056e28e8866826317fc09841598c3e45ba0abcf471e2e19647a0860917e617f4155813905c6007c87280b1014a05dc003908f0d7e2a4c358414f85fa0f147f38756829b1964432414784aa099a0a1c7650af1050663886ee826317dc0f4412d9262055a093c26d21d6360476e8c38820f2e244f941018a722bc487540f19eee07d46c040e1940e066442640cf8972033a06fcf8104a103762d0906481b7136406d8c1511fe2aa46c8869e81b7036c531840b09b2138c6c884ab033613b434f40db81b6037406f80dd01b636442df869e81bf05ec0d3815909b212ac5a786010942128c16b80b10dc2066c10440dd89b212ac33885f31d1d036e06e84d901b63ea42b940db81ba364426c84ab01be095428584e101b5037e25584d92052037428584810ae1037625590aa81b7120c2b840d3992a0132064c3cb05bd03160e8882e817715a46664043818a185406485690ad602ec25a865f1ebe375c01880428177034c05d84b71081034e05d85090a0a2a5425b85f4817703242b580d7018a02ec0d081a9203632d432c9047053502ee064855d0ad2031405d85e501a6072c8b19119122a33346ec40d38c2a3a3c2b48ccd103102ee064856b01ae14e42ae80c50bba13fc2cc85e30a92088465a865902863c247e186ab05c61a8433c868920fe0e84269837700d602ec0298686819f00c465a40c98ad2069c0cd80c9019e142c01c886c819f04ec284813d19f5032606781a7032606940cd855d018a034c0648ae521a221b40628615009a08940a68a0d14fd034e06781a70bca034c02680db063a43ca06dc0c50336064c06d8615141a13f206dc4db1baa316c0a640d3834e066c43640cf8aba033c26e856b1a31033e0d3819b0dc2013406786710cda2f443d1869e819f15742ff86390a7615ac84d40c9815202ac2ed40c58c2a031425a8cca818b031428490fc818b031487e8505152a1792062c56b018a1b1c87a40c58a2e031429d80c92222449a064c56b10e215a419e855d018a145c29d8b2912e2008400a85b510e20652062c5170aba15ac54140c38c2a31b2021c5390aba0ed40218a90817340dc4cf40b793ae0f6c4fc409787622152049c8d50099023e3b68212811b0fc4179407d8cae185c31c876721722e64142407b87f2053c41d8c6905b501e60ee800480e336f45cc4057834606440cf8c5880a309b41668ce71cc618ec2e08c1f02fa076445e403f808a1a9201cc4b5096e20ba017ccb9184d002613d8770800b00bc05c803f1c4600bc1ac80051b5a00e46a880290012388420882ee807f0da4017c02f1c3e00e46a8803386ba2e72017c0051b5a00e46a8802905ea00fc218834f20c202c41db83cb1c4e38940178e2306c2140401991a70bba177c0cc90a51c3100be17a803f08620d3c830909b005e04ac1e58e250072354405f8e27076e14f402780091c4201b46e6817300ae014470c85df046a05d46cb86831c3a1984146851e80af05cc01c8d51017e389c02780091c4201b40028dad1c2e37b453c823b0d2e3ba47cd8e0d0dd61c3c8a485a909960f641be4051879638946e681730072354405f8e27015e02c402780091c4201b40028dad00a21a4c34b8f1f06ae28a470e828d0d9501461e58e251b9a05cc01c8d51017e14f40028dad0052)) (q (ReplayFast.packedGroup 6 0x1f920bbc16500da01ac2c4416582ca1ef20aec06d00ce01ac32c89af02ee2fac0ae8bfa82ef3d1c4d7416582ca1f8c0b7c48304110576802815c82cb059407087e30f9e082423f84851f4605bc39a87290e3e1f243e587c107e2130c81f84510faa157c3eb416f80d201b42498e4d0fe505963f1861302ab3c643cc415186de054425d8617199627aa0a8c151010a13ac322845b02aa059454d8a8682cb0214275852b14ee224c692415582a213ac322845b010a0e146928a3482a305540a8808509d627fc2758839140105564f584ef06dd05462758a03029b02142758345029a01f40a883851d722ad20a8c14d00fa054429584eb14010546275808513fd0536275808512ca13ac1a2814d010a0dbc4bf89951d720c1c1888d03146905364b6836f09d63ae429583071a06259a08ec2b3068500661648ce0802f0d2c2bc400998c20d42001c00909de000a004c8410006005c0d18008802f003c00c40038caa01f402083f70c2e005c235820917d204742788135097618e44dd8151029a157c55080a31bb2000c4ba414d8c7219542ba814d0cee152c33741518caa06542b4814d97ee089209acbe900fa32d4690411d88d639b431c83f702ca112c0928ca0802f04740208eaf002e003208eceaf10ad005e31c865500fa01041fb861717d226ec09a8229044e3a0c00b80fd01ea1bf46f4811c802f185c31c865507ee3a0c589804b16e614dc3b38285002e2a9209ac46d0caa2fa409a826b171e276458941358caa2fa448c411d8c2e008c1428c67210102a669a8228814f3eac115409987720fa203ec9ef07ee3abc19380a91b1a01f46dd833f042224c404c89ed168d0266445822a80fb0d1419f83f7064e27bc7578ad708d202a46c68ddd00fa398407a804107d60264104826d023a029c09a8b7f0f3d04d641789eb145a213a053c04114da029c3d580790f75047604c826d08d208241a2833f0152369c053c5731262084204cc3f7064e27bc7578ad7015201041f583451b1a377403e8e6101ea026430b800d023a18cc2b686fd014d047615d8a6d16fe243403c89d480fb02a46ee89ef01ee01f42b58dbd067e084207bc021026901f60548d8d07ee0c9c08e8019159a3abc4f7804101ee15841e8807d03260834097821481ef11a408e82090871006600c8b2901ed02a675780a9108104d6292814c8153026430b865f0346064475789ef1a7a02a418b832507ee0c9c256815119e604d20a8c1d5037605361078136826b27341a080b281533abc23489ef015220bc08e820910ad047675788408153026419283f7064e185c3db86331d5e0104192885713d6213a04cc46913de01041fb86570bfa181430486590cb6344c7c4905b000e26c475780a910fe026411540a98cae196482d814d01330d9c3564073a0920752020c099007a01cc63983cb008202a41a5811d0caa19648728dc31fce06243958299164104761a5864107ee185c7418d491efe06fc10840a998e60f2c30b89fb06a2196c78a404198e60f2c2368099007a01cc020864107ee185c4f78345067e149c302874321ca04d4689409981320d940544099813211b475780730c820fdc30b8ca1084e03f432d8cf30b060bfc69489de8153026463983cb08da00f403983f70f6242fc4f082f513be008c7ae837f008a3d5c68f822a813311b408c80730c820fdc4f7838111ae0cb4054813301320ab2054ccf3007a01cc1fb842302aa0bd426083cb1eba0cdc05486550cb21d0c872874f044a09346e18189164102a61fb861701520fd2053c11d057d00f603981511d2200f408c846d15fd00f60b7807302a23a4428d83f70c82329c19284691b6e00f43ce81250efa029c47d416f80e60544748851b07ee05da0a8c46d0cb61814018865900e601041fb8d65084e416c0038743026b222c789411d802622e207fc0bb108101ce140807311a603fc039860917d201045ec8b8317b631cc1768d1b123103fe03982b306ea3cb440e40738c12029c6c5807314ba2f646dd8f79047103de0ea8cf280e718245f14041808203dc141828100e601d417e802280e7047430b8073084a332a039c04101ee0a04141860d0b2e01cc0118591023a195c32083f70c2e31c41a581191d5e31cc0a88f7301fe04d46d882a702b70acc42041358c821bf207fc0f70c1a165c039804105020a0c011833f18a2190408e8eaf02a231cc1a58c710b2203fc4558d1d02f62a3a07fc5b30601012603a838880830474024804101fe12e41da40ff823a03fc09a846b028308244204135823a011c07f8134823b3cb407b811d0c1a0fdc51f8e610b2205b407b811d002a003c1408210826f164c3cb8596823b03dc1408283023a33cc01182f5162504d64178856823b03dc30687f9162603dc14082830cae0c140ea40f781ee195c7488119162611b41b2815a81ef190432b8e9101ee148c28b85250cae0fdc30b86fd19e6277a07bc6571d22145c29288fd0c820474054813702b603dc09a8641059a050207bc0f7108104de30b8421199504d61588c33123d02a600f8011002e007432089df026a0d9474b88f1015205e4099813702de2a620bcc4030506007463f81768153004400b801d015200c46244135803a005c00f89df002219040e38135026604dc54c836502df0f2c2018283003e004400e88f10f4a46446e382511669) (ReplayFast.packedGroup 6 0x316411086150cb23cb405981471d5609b46d482150b6a2b82110c2e501672b4c15986590c2a3aac4c9867515a609b46d482b9149e08840c88517226e083405942218cb218544c9865f149e040462c89310cb21854755899322c619d210ad0e90e0237ec43040579b52015a0f3c6d303cd0816021809f0ad615740f8c63b12c5076e6c582a483a7342440b416382c615748a6911a82c734b40218639162e027c1268163138900062b0800103e215840e981db000201843c183b10106252c4a7895111f225846d581ef834203820edc1d303b606644ff41db80c21dec0e980010ac2145431f8f7103de15740ed41ef83de182430a83db1a0a03820f7c1ef00c21dec0268f7116ea18547f5830b0f9a254420981bd03962c0449941ef87b2285a0edca3b14923fac50f41d380021584030877b1ee2076c422884710860c2c0e941db800215840308783102e00c44208847108621243cd89e901c236ac5cc885883a7211c4218e9b109100060f7881703de1e6c2b08001097212cc070855d1429000628a80d3039607bc0e3863f00c21dec379892b03a6195c32a86090cb2000403081f50f021c74402820103b601843bc8849109610dc42c41ef897619142b081ef1bae0ec428a80d3040a14e449c41d38a2a185431f8b2f03a61842102c7c30f8e0f643f041ef83de158428a80d30d8e1d620f7c55d00c21454069863f0ef239443b5895312a2256c4ae86251a1225820e9c60f04fa379c21641bb85662522041c27312910186041864d00c207d4324861f0376460c50141bb80c2192430e861f1489020e3248ec70c3e2934030c0610106373c7638eaf10b1020e030804112aa06ec0418061008219347638461068a25e20ddc08300c20104324861d1d8e2692041c11d00c2010404140618c9a01840dd88a8836b1174500406183a601840da41d38376192430e8a0a837f118451a41bd839a3efc02641b5836a06ee0d3864d0c9218747638645023a2b6c1a283c2836b3b1c50941b18c2e3a0c84a81d3085501960328682833b0194734419780ca1bc20cac3cf0cd61dfa0c9ca1501c106264ee81ee800f0454003417b88760d3a0bbcf770379059649883d121d105762b980690ae9024632b80310121033623f8208801335fc32a8008814f029c52b8a5b014e03345ce856f14b1033650280cd033221d2066ca57140a15ac0cc80cd09d6014441040cd83322282053ca5b12a6029c50280cd0fa229445cc84ea819b0334070884b07620f6c51240cd819a05743e88a510bda13aa0aec0cd186e212a066ca55019a446425b884a819b1ee45288511033a2382053ca5b14b2286c0348a1b11e612142b68e6d0ace2ab415b8aaf0442272203dc51719aa25c41a387e880f3163c1d7406d814e2be2035c63b01b617cc5ab80cd096201ac036807b0c6e037c588807881bf2ac4416885315822142036c06b00d90336035862f0c6e44642b9407b8c7613ac533899310a901e632a86731902125c32f406b80d637a417481a303220512035c07900d618dc31d80df000a446431d84b1105a12c431b807b03ba214203dc4b1100901e603586370c76037c002862f0be6195403c81990cbe12bc03d8ad300d901ee0e8845314da077440940798c7618bc4e184eb137901ae0d3806b05d637a40c88887222901ae03582eb098219cc12480cd1bd209dc2df8dca80d718dc31d80df05d618bc035815d11a218dc31d862f01be00140ae82eb00d601e403d81dd128d057617586370c76037c035807916860bac31b863b01be01ac03c807b02ba00140ee894482bb0bac31b863b01be01ac03c8b43119501ee31b862f14da2654575898e80f3037c4c58005119207744a1406b819a2b4c132807b02ba01b431b861900f22d4c0358f7b0ce62c440fa40798c7626dc03c88de82bb18ec03d863702ba2d0c4f3892900f22dba0aec07b15d603820aacfcb009901ee3178265019a18ec6f488870d7639cc2d189c280db18bc7ed406b89822f7473983cf190206c47bd4069890a0822033c4c90b4e1e4a032c16500ca19240b286210f6a1ef403d81650c3617a4033806900da01ac3f287cf0fb23e1c731859b09821cdc24a407b82ca18743eb861b23061f92033c16500ce01ec31087b480cf05740b280650f7a019c0aa415d82ca019476387e480cf460c0334155823607d4326407b80ca19240b24067a04a1f5a032c7bd0ef601940aa87df00f63cb43ea87c902ca13ac3ad8c550fb2307c38987991e3217e42fb80670fca206c3e2406780da019c1d1407b8ef601ec3bd815d0faa1d6c62a87d882bb1dec399806900da195c5ec815d183e2f8c3e787e5092203820aec16509d61e8203dc73300d201b403d41558ef61ccc0ae861500d201b43ef87e50086038424881550f9d05763cc873300d201b4684899300f71f2424987ce80cb1ef4032816509d61f543d6879902ba05ea032c7bd0f5a1e643bd81770eb631540b2873300ca01a403687d903123424757841d0fca1f2c0708cbb07b61f3c03d87c483130594399806900da1f2424987cf0962064c07083db08ba06243e2419380da01a439984930f9e05944c380db0bf217dc3f2881b032e1f120c4ccbf01120e2c18383b282bb195c0ae41778ef605dc3ea87d90f5a195c3cc817b8c2a0ec468287c502f30f6c07041778eb605dc62e859b1f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x32ba015cfb101b2041c47480e7005614f48cf8f1b0d26039419d40e78bbe039a083c107023a2ecc0fd8c74823b07f45a5410780aa2ef463d81f9192d039e2a58c8e81b3185430985510ae5032e1ac857a816b184c30b81a715d9026e0fe912080c7015435b8c7a806f04745e480371765015602a80d90c2a184c2f1857a80ab036430a86130aee041c06c80b50c2a184c30b857b00aa07446128063176626744b9813c80c718540e880d9016a184c06590771dba018c0738015026e0d3c04d90f30706267209ecbcf027a2f02083c0b501b21b1c32e86150c26185c2bd857700aa459c0e881071aae0ccc09b809b133a114c4b5413781b22e7405a86150c26185c4bd89851302260c0ac897c823b00b40158c82820f036430a86130af6178c06c8b9d06ba0d8406c80b50cba184c30b86c7232e0eb4683880d0ea1036609b8107048e0914309813f023a0aec02a90a501b2284209fc5f30bf60b1a09bc2e906d62f041748359026e31f448191b6826f069c17480b5026e0da467441378c2a184c30b8913166e07243a48b5e820f3a9c02a90a4816b02d408c85fb020e02d4099c2e905ce32b2073c65d116102d6073810705d202d42b28b9d0bc6041c12e861500aa0744309861718fa33bc4ce84eb1312117c67481070c2a01540e88c7d04e21e4405c843d19d6198c1738cde820f041c08e805501cd047630982bb0c2a07444b58c7c820f17ec0838247048a3d5a083c0e700aa3a9a073c0b5068a226a05ac6150c2602d42b940d98bee17cc2fd824701b102d605a86150c260dac2bb40d9a1fe0aa400640b58c2a184c2bb861500aa03640e880b504ba09a4073861308e6069c08e899d18ea3224083850119160d0468d411d80aa13ac30a895681b302d407380550c2a184c0e882bb2336001463e81f9118902d607380550bba197430a85fb0c26185c54f8f5703a20acc12380d91f2e43cc05a85770bc60d64693833f076a43dc078913f133a07146428c83191e1b4463c40e7848a01540f981bb0bf62efc64640e586b2226a061c6570aba013429a80750c2a2e7473086c705fa0c0c2a7855101863a0c08e90d90046039485c80e7221634bc21e8111109a0f7c42a411d80222a141424101840a0322078c0f101b5028e0518bcc81e303c4080804301bd03c608080df076200bc07880e11a2e283a080c0df01e200bc080411b88be06fa080ca0111460402086c0e11412280429589fe820328045048b551a4a0c1c77e89fe81e3066c06d40df805e252206dc02f10810326017800c816705e44ff40a387aa0c52047c8ed11b500be0d3802f05ce00bc0478cf72232028c026822504560eac0b240a787be210a051c0a3005e33dc04781cb05a20b3c05380a3005e33dc6dd808f0a2e0b3c0d18b11137e19b2053d0e9044e03244cb402f814633dc017867103322ddc00184c1014e213422e8846814f3cbc42640a3811e33dc01886370c8a15e4017866106b2029c31c8199109a2bac42440939f3a04da047c19900d6047403581a7005e064427a40718cde1634867402f805e33dc038802f09d60664427406b89d6213a017c0b301b61914017806b090e15ac06d899301e22222035c02f0c2a046c23989cf17420b44047806b095e23e45c285150301023e8998bab22520a54325406b8c72185432a820307920e4c0e085c30b2900be30a802f0236273c14784e7133601ac0268edf01ca192a035c8f9021900be047802f0ac215ac88c86151e32036c257806b059a037c42a406b895e185478c806b0cde2e4c051824f0492376440b402f8c2a3c6405980db0c2a2d5c017408f8c8a058c047804d01262dc42bc408f82c6191404781850af103fe0008578805f223442280e1108e2124421830b005d023e30a8f190a72023c2b58855108a036c1ed884c81e318545ab40b3895a446204fc1a9112a16ac44e405382e60672021c057006203c4006804301c202cc04f81d900a615ac2ae816100c21de439287eb144a10345158bbb144503c62b480311421033e4f285e480af015c0598d2d043634fa059c03101fd0246030879480af015c029c3b100a5015e2b585690aba02cc048805703e20cf2048c0b30086027c04840b38ad200c415d855d171601342b585690aba010c00281071202001453681dd13a20f5c4ea40918176015e4178569006221b2029c8410063014c13685e5006236a41598ae080a709b41e685e4806331642ae80310166015c30a824f028e014c29c80cf199632d443c867d0121033e0298057017615a408089ad149d014e2b5814704da015c018855d00ee093c05d80b31b52010c30a893100a604fc0998edd21d605241d781cd0cbe3c1425f40538ad615a4078826d00ae00c42ae824f1a62010c07085dd0c2a1fa433380cf14ca0b846308169087e18b45298053018208c41e98196828f015c018824f1da62b4a085cedd21d503c62b580570176210a067cda9149e064410b4077849e3f7c4a6403180ae09b405d89191b0215ac29c8057017615a42ae80f104da089c76e804301c202cc6d485dd0c2a00c40678de50cbe17941d489b910f23b340a38153145a1fa41e681df0862176c1168c61089230bc569813d108618b45298215071e01dc148810b0d861a141f08260842b118456d8219098a24b20a3c56b003e0872059c56b1326185432c8eab0cea) (ReplayFast.packedGroup 6 0xd64025802b0bba01542f280bf0aca0da41b2801b067e007c6838cd7005a0094644805d0136043c34d8d0f0d0a02d412f80271cf633045d08076804b015466b802b00be15941ac85dd0a422e04654401f803610c402f805500560d942f2804b0c2a185c0848063003e00940168037168e308c0e88f7f00ea3da200fc063003610c4084805f00aa00ac1b28565017e179402586150c2e01643498f1f003e07447bf852100b602647b48075008e2d1a03ac075011201fc730901509d216da04cc02b0bba015460c876f1821007e031805f00360cfc01580550bca166c2b2804b09821854309801f016a009c73d8ba100ee026205ac02b00aa17942cd804b0982185430985b30b1e0266112899d012b1e4c05c401f80c6006c218810900be0d9400f804b0cba303c61680d518ae3b840c1849f02be0ed202cc05f06b20162031c01b086200ac02a85e500be0d942b280bf00960f2c1ac86150bee184c30b8099073234c41298095006e165c11287190bb61a5c078899d00c5026602f80bf06b2026438c869700b2032c01b409580be015401583650aca179402583cb06b2177430a85f70c26185c1cc8d3104a6165c04a82251d7e3aec078899d0d92320a04cc05f005602fc1ac85dd0132032c02d80b500be0d6401585dd00aa07b4669405b80be0d6401585dd00aa016a065c65d075a042402a8615004a00b45a3888b184502d65c081ed1949026601b81070132032c072802b0bba098c652409980be0d6402a80370056177402dccd11702328a00dc05f00aa00ac1b283690aca02fc2f2801f00960f2c1ac86150c26185c05a80eb229a006c3b08037020e016c34e86ff019e244c02a80bf00be0d6401b810700b61a7437f802b0bca177427f809901b1039602f8359017e041c02d869d0dfe00ac2ee81ec81b3311c6528f3b0d3e33d2067c05f06b200ac2ee8d0703da343a00fc04b079600ac02a8187088e179405a80eb0036007c09080cf032a04fa067c69f027d017e02f8b9d06c2017c5ce802b00aa17941ad816d1791017e02f80cf179d017e02586150c2e0f2c01980cf1a0e0ccc8cb82f50eea0e6c5fe903d00be1cc2067c04b0056015421e80ce80bf1544083404b81b2015401585e500be039407381191a8a045c0258103173a11cc161812903460b12081c0550056179402f80e501ce012c1ae816d0882341a073c5f30bf229c45ce816d06ba3112072c05f0096039407383691895039e095804b025233a206cc05f00960362072c02b00aa033a06ccbad02562f3a065c02b0bba01545de810f19a5017e081802b00aa179430a85f30c2617e402f8a710a9615da02fc0550056179430a805f0ec202d61e687da80bf012c01580550bca02d402f80cb0c2623aa065c0550bca166c08180cb01b2185c07886290c8e1e0439780e5122e143c2a040e580aa185430b80f10206032c31485e50b36184c2bb80d902fe039c41780e500aa185c07886290c8e1dec7b885e50b36197430987691d32089418380770759039e30b80f100aa17942cd861301ce1da459e89070df2243a073c0550bca03962408a8a81b318543098617126a03c449b86f9101e066c49740cb80aa17942cd86150c2616c42dc85bb0aca16f42a68b9d01961ea449a89370df224bc0c7880e8197184c30b80cb12360fbc49d40cb8be617ec30b89eb05620af44d4891d02b224f205ac02b00aa179430a86130c2e02d42d885b90aca15345ce8107124224944888923124e0c3c8b840b58c26012c02a86150c2e02d44908925122203c43148b6b1016241459e88c8816b0154015805f0bc9017602a8512809700ac02a85e50cba17cc30986170bf21134285804b0206112c489805d00bf03ac083405d889a17cc2fc804b0206112c30b865d0a16184c015805508aa159430a85e50ec20b72025c055009602fc0608bbc809701741b0805f00961c6434b8e0d016a04bc0948c06816b197461e812304cd017e627812919d501765d681291781012e28083bb0056177430a861707d20f9c1ac836106b60e6c8c6402b81b2015430a86131f6214f4025805d00562ef46598c97017e017c5e5402b80ba012c7d880d90056039405a405f9e361a4c065805e81cb02fc0728b9d00aa18540e88aef035a14f402f86931e3646740738c92816b0174474811d1f6101760258fb101b218542fb8613020e017409b857b0a960d141b48bd70b262f3c2ef81f5016a2b1a09bc0550c2a074457781ad0c2607ec649857b01cf0d6411786150c26185c6558ca3232a1a4c34e86df0dfe082c2be854b068a0da46578ca90bbe052c52181f5167e2e5c2278b6880bb012c02a861501b2041c0e88aef035a004c3098bbd1966325c05f857b115e00b41ac823700b21a4c36f86dc8097015409b81b71f3e30a4025805d177a2fb45dc8cd080bb017409b81b71852012c7cf80d901ce07ec5f38bb91945039e09b8f9f036e30a402586151f62184c5d28bc913220e84353857b0dfe0d640a580e680bb04dc7cf81b71852012c7d888e9027a04742ef805d0a96342a02ec05d0d2a3d344c8854b180504f602a8bbd17da33440f1805c826f01540158c7b01b2325c0d78bbd017e184c0838fb10a7a18542bd835917ea1a4c78d81e10a96336a015c0d9020e23a47d8802b023b177c073c54b17ad00ae7d880d9020e23a401585df0a96)) (q (ReplayFast.packedGroup 6 0xacc00c80cf00c21e04345877b080e096408385e1023a20442cf8814823b1164183855a820f033c04280610ef61d3447481c91b2622ea009c019010a004c6d4826d0bca068c15981910b6e101a009c013020d043e18390172201004e067802101e20214030877b0e6614a425a84af0092040c8808307075e0dcc42f8bcd0026027a083c08500c21dec1da83072202040e80b80cf810a01843bd874d003212f404480cf02ce040c0e38d93020e0052084c3072201041e0ab8a72820712f40448167002a3bec0c640cf80420214030877b1ee214a4076819b0332004c5018fbd140103160e488e681573524111409b841e2fc202ac3df1739006600c895b129214a41c180ab102d00664a484eb00c21dec3a691771b25004e0878013019e041c08181190c82015406281a30322026c00c811d05ce048481585ad175e44ec1a2877d09822f741e58b9d188638b46ec810882431544009411d81363b047718a8481370b240f54019827603140d1810f0026040c08c811d0bae0064815855501350066173829f069a00646a48d630f4d047600988090205043e081805502b5004e00980c580aa2102009c0c50206046402a82b30346043c0098281153e04cc69883bf0117022c115410f82060acc062811900aa1914087811d06122f8208ec2b3105e021c48f822b05ce2a12087c1030566043c08bc28321bd043e0c88103021e041c08c864100aa1914011840103aa20bc3ff83090ef9043e6de80c5820e040c02a80c5021e130411e804910461314415410f819e040c03087830e7e015440f882308ba140a084c11b1e5e208a062c0550189033e08381030232190402a846d008231cc1fb817d0efa362c06781d7115a20ba083c1030c82015432a802f01e211b402083f71b9e06c45ff882f09721b64456410380aa0dbc42740ab897a02aa02ac199020601540cd814d1411040e0cc8eaf020a06d4081410583360382081ceaf0332280450481991d5e03c4030877b1e5e130408c86411bfe2e742398abd0092131450940f586162e72067c659095a033a075d08b1031039e241819b0281039616080bd032d006e2ef8fec8013006c00440d98036242206bc01b18c1035600d814e81a7006c46340cf80360f92065c01b106902e600d8986816b006c74340ab8036332a04dc01b0209026600d9158812b006c6d040838036397a03fc01b1abd01ee00d910480ef006c6824075803634a2023c01b0a7d008600d8a7d0642377425c8890801b015400685d70d221672006c05f01ae0032008c0d700bd003602f8055173a444c02a804701060154023800d00b6003c07880110476398403d8c808023006c322805500b6017c023800d0042145c03a801100ee0a140824021803600840db81b90af217140bd407580aa011c006805b00c611c421e811110d6218c1ed885c808f069c02d8027973a03841ef801783322152007c05f01ae0154007832b07021b1c750400f80be015429c800e802b006c32f400f80ea017c02a800f004e205a007c05b0c8a003c006807708da336411d8578801f0154017800f002a299465a801b095a0124532864500b615e431386490ef21c94728877b0de60fec03a805f038e050c74381f504fa0a2c0768f0d013e11ec21a8833112e41d444c4015801e016c3228016801f016c007805f00aa19145ce801507ee2c4c23680f5084e196c023801b1b12073c2bc81b90cd1011e66c8e61145a01bc6d38bc716fe11843f74015803619140178055001e01d402f8047002a072c03f8353069e02ac096892b1e0a196c2bf8e8680ff03d4742834e808f006c32c83f903b63a0c0dc8e870c85005602d80550c4e19243bc8e51173a01fc42c400f80ea017c02d8055173a004c007801506620734825804704221c2403b802f0c4e216432487791ca201fe0318645035620a441383df227101de02a8063001901d627784cc80c72b0c42d405f80c60154026805f0762016c5ce883712aa01ae1ef895c80c7018c0248055009a0f44183851701a6017c1d88b9d129e117c3468c0c80c7015428b80d301e20f44183804d00be0ec402d8b9d07161c5437681c300c60fb41ff86270c921dec4a78f710eb9018e00d8f330cae155c45b405f80aa2e7402f804d102e0c7443d405f80b6215202ec0a71099016e02a804300aa191402d80f100b9016e02a805b0c8a074c02ec33d102d016e021805580aa016c00d815106de261c006405b9412015602a84eb12ad01565ce80550332016c27588a707ae220a02dc199005e13ac45a8b9d00ba01540cc805b00be3cb4024405f88c23acc3bc8e5109d60f7c8bc859b18b222ca02ec055033213ac453405b89d6229c08d802f09d622d475987830e7e0164663804880b3006c7e74055834201aa025c38d198901265028199109500de1ec8b9c805b0c3c5ce402b95ce0122013c1cd03962f8c6c788e2804b15845ce401b804e006c02a85e51135006e01281390035009e1b5801a804b006c09d8ce9003605b41b58ce3003f0d6c5ce401b80be012c260802b00aa18543098617003615942f2859b003e0e646988bb3044a26740788094803f00ac02a805f0bca159402585f702fa007c33580270ff216dc0d190d2803f04fc025817d0036017c1b48bcf00560f2c02a85f323360bac3d781a7025e068c5d4819f021210c4150401b80be) (ReplayFast.packedGroup 6 0x764b08959104e1cf4414401b800646bc00d8859109a00bc040801b10aa214c39e88510ac2029a00dc0430566000c8d7802f0036046c0fa8b9d0ac2007401a84b1054601e41d8804d067e28b201ac02f235e006c01a8b2d009a073403c4035805e46bc00d811b173a01fc0fa833f006901fe08d8b9d0a3605540e5807981c211744a74035803607d401791af02362e742b0801d0006010c0c48e85023e13e408c86410c060ab200ec01d022d006e00191af010201843c0872f0ef63dc4017801900fe01240448085129e006c4b088cf006a01843bd8f71119e0fc43bc8e510e66004c07080791bee13141ce9069014502162e88049076203840428078811300bc2b08b9d009246bc04d8081235e000c03cc0e114ea01e451d407f800646bc040802f01121454000856100fe064c25891af00060a8c017864507620cbc79e8b2d00dd026e1ef80e0811302244ae896112b21cf44ad408989620a8c03087791ca21dec3ad83b1009a072c0e680e1080a02245378a750c4629aa044c5d1010b0214043c3db1461021604285a10b3e29a2042c3df1c7e0da45ce401b9ee2253c20a85eb0bd225844ae895901ba006c2f74081808600bc01880030176205a03cc45d00c21de4728877b0e663dc41468ead1fc645e4367848e808701e40178043129101e68d7802f1292283c42083b1016501ce001885880df14d432285791b12268c03d800080b712b432c8cb5005f00bc02cc013109d00be0cc805a8007036c0828003020201ba001c0f101be000c01780c900de0164507802f1a2d01be017805b8026282200cc01311ca201402d806f01e21914039833d003223a2039c0190ad623a200ccaab003101be02d80190c8a23744b483db11d1016e1d888c280b3008432280fe807315ac02d401991b207bc402401380de2104017805900c201bc01c801907f2012430583ed0026107442682f310b1004e02c80610ef61d34009806f105e071c091406f8032181c5ec8038803301640098073105e00e407d807900de00e40098073105e0064030877b0e9a45a41838e7d11e901e60398013105e13bc01c4073803201843bd874d0072071c29883071f262102037c0610ef61d3429883070072364c00c8be5199e21a200cc0610ef61d3401c801308a6071c298830700f201843bd874d0026114c0e38d9310a60064009803908a601bc030877b0e9a071c2988307061a2e740178db70102021429685eb0e6601042948073095a012404f848c810b377407b4081838e01e68b480ed17c901be03c819900dd01ce039845280df004c4224039807201661b789eb0172054201cc0610ef61d347b8805900de00e403cc01313fd00e602c80610ef63dc43a6803900df095414482fa8073004c229801300c21dec3a68039038e12a201cc059002601843bd80390332211201cc6570e9a14ac17d80e1038e00e400a405980b2004c5104059908e01645008a3b03420f6c51a405980b2280403780610ef61d3403c81c71b26016417d80131ed601dc42e4079802620bc0cd806f80260164294810c80b3004c22980590332211a02cc1c7002601843bd8059173a4404188874d0aca33f4515405980c21dec0098453038e2c54880401380b2004c5ce808500c21dec03780790102291c75780c514720c3c880408180f201644294079810a01843bd875b0a2200643a68d93038e39f4183858b00262e7473f806f108e0104424406f810a01843bd8f7100262e747e8806f00b21d3403c80ed09ae28e40628109168901e604280610ef63dc40098b9d1fa2187c03780590eb61d3400c8be5018a0e5c796884680df0214030877b00f203b45f281c9003201bc02088df010201e4076808500c21dec2888be500921de430f83f3010d020604280610ef601e40768be5039201644734079810a01843bd80590e9a02040e480790102072403780591ec2239c28881c9010a006402088df07da021403087790c3e021e143867e8103006404280610ef6016403780810e9a048a040c4b90112020459383b5003a0c1c64f81c72201020604484b90e9a03b45f283b5060e39f40624079860e39f4473406f810a01843bd8f7100262e7402484a500b21d6c3a6801901e228e451e861b072e211a02cc0130c8a14a42bd8019010a0164030877b038e4404183806f043e086c03c85e480df0064042805900c21dec0e39101060e3bf43a6910919fa214202cc06f00b200645a68059108101be02c801910822d64137820f01e603e447740598cae004c00c85290c8a0164875801507522d6a02cc8850027033c01080f1010a0064009806f010e016404081030716026c2028387188631dc06580e31156210415981308207016409680cf1081020602c80190026020403780cf020e040c420410784da2102081c5e5032216da02cc0590206016408380cf010a01843bd874d0241040e0818107819e021403087810032107c4294059810a033c030877b0e9a041c02c8fef10a50166067802101e20214030877b0e9a006429488111b2630848d540138026047402c8107019e0084078810f003104866c98868821f21bc610886880b3047402c808500c21dec0678121021e39ba096c1a70241048e6c98852823b069c009811d00b204860248021019e021403080f10ef61d344028859108e21347c6850d0119047601080f1010a))) (q (q (ReplayFast.packedGroup 6 0x1a4104802b027600cc6a5402f802e049a015c001002e057403481d10ec2087200bc017000200d42b3819900b9008e3918e98802f00042b180168043066442a800100d2015468a4019819a0002009c55f0001003e2b38000801312ec0a08000800f03343188ddb0cb6195430380090ace194421386c7000e3ed2004ceaf001e0fdc235820900123c94009807d1031004e36b80130c6611ac00c4013801211ac79b8021194242fc3d8908d0cb60fdc00982850169002601e846b0412004c0208023001212cc635813509b60b640f44009804603f41fb908b004218cc0098009049605d46de865b084a036406b8210801311ac1fb908b0c6600e422580e907ee18cc2358039089608240108023008602ac1a589df069a03f4020908b007a004c16c90e5013201d4023802f001200ac0549062808f0284056808a801300bc0158008807311ac01c4043807a00842ba4041825e448a01ec46b04120fdc03e80ea8043157c1fb856d0c6611ac010906312ee0c7c7f48039824a3502011c46b04120fdc075402187ee422c530856d0c6611ac104865b00420cc418f8539084a0904089881919e6036401140218ada11ac31986d70cb60fdc0098b13024a0084225401395e601040094035834205bc007403186c22e72017c48909f100ae2568048804f011c06940258ace0692004c4fb1a8e13e2001c0010ad200946de8009056a000a004c0091a121954041856f173a009c4498a010036000c0158e9b18a2280a015c7210e5a282c5b289fe804f15a45044025800625243d982b48013000c00480250ade004a012c63b0036258c00d820518a215da004c00300a22102001c0010c5e006c2b780090005008606b8f5c803304bc09482408007008400c80010c5e000c5bb8279170e1dca010c0010f66008405280af210e1bdc0a24021800218bc3d982090ca201c42f18ae0803300042b7801b000218bc00c8552803b11fc00040198caa273c06b8f0080030064000401b8036158c00c401b8ac60002001c0e70caa006403b8002802300c4008810a80330664007400180022842009c00112bd003e0008856800721b4000c001000613bc0094001805e004c001800f0002004c00e802f0762288400c83db14750066017801d000200c4500400f986e0382000c02f002600741d8801b001e00640708001010d006600980b90005003e0178013000630dc01780130036000405d8a7480030004030801d005e004c1d8804d01c2072c0018517037a2ca400d808d0092062c08884c100961e4c27d859b157601ea000c02f002600740018021186e00c4012801d005e000400d89f500260ec402681c70032024434787810e3a29ac53a87dd01c2270403381dd0526003c100823301c900960108001003627d400c8649005e004c00e83b1009a071c01287050006009c3c0871d03fe096c05e87790dea39443bd86f3186e03844da829304fe400414b83db01de05c4518806720f60672013c01d005e00c40098003186e0ec4000807f01c100960008019003a00bc0098003186e0ec40128179145500960ee89b48043000c00e802f0a2e000400983b1009a1b3432282bb000a006401081dd136500860008a0a803b441c009401b802603c427780028027016440b800300ae46b4444800300b2145c00080130ad6008419180f10426012400d809101c2216404684c5146e3eec51d401b80b20c7440b401380b2205c00080030c8a015c2bc40119dba1b04036400f83ba1b6c812400d8a3a083487f85c704ad00060098001001e000c00680010cae020c02c400d8002004c4ab80010026000c00680010026161a007ca090342213a006c5b118b22822000c55d0006003400085610c7e0044026800f039a006c82583ff01e219942a59127012a06ec061401b802232dc001400f80220134001800d0ac2157428e801b001e01bc049401b809a2ca40008dc7069628b2008c003001a00046e3851d002206f42a5802b19010046001800d000218fc0088635153e2a1430780950a96449a008c1bb0019003e4d18a5e801b19142b08b9d001e004408d801b0576003200dc0110ac215740134011834e1584008800f173a117c50040118c8a0aec2b08b9d007214e400d8011178d006e001856108e2018a001c02f000615748d7801b005e000c00e8001007a03842b0806b1739000e00d805b005e006c012864512d2012400e802f003600948d7806101c21de4728800300860ec45758034808725848bc86b312b500d601a803d106100d65228a49149a1cf45234025804a3cb400d402580e6012400e80610f061cfc00d91af005e205c01e81f5198e038200ec01b008646bc017800f00420074018819911110076017801b001e36fc0018025005e006c007856b00390096017801b0ac2003a00dd1af01c200bc00d8025005e006c2b0802f008600d40188097173a0f5c51740398ac2017a01ac035003646bc01780e1004b0f7c0124035805e006c2ae895c8037006c4ac801b007200bc1d88850803700e4001801b008600bc00c807900620ec442a803510a501e604887810e5e02044ad40398006006c8d7802f003200e403c408192c2137c4a0407981c2020403c807e810302044e0407980f22b62040c0910f021cbc03f808115b229ba040c07909be29d203fcafb14d501e639e8ac1016d00d639e8ac1107d) (ReplayFast.packedGroup 5 0x177c47481f71a9a009c695801f1ae6002c00c8004803f000c00781390026000419980070a9635f41de8129009a34da005c00f0002006c005801e804f04bc001401f800600a44e9839513e2066c41e400b8006003c09c801300020ccc003854b1afa0ef4021801f0ec204a41a7812f1a6e10c40058d2b01a2014c0138d7a805f00940078030804b000c0038043001e04e400980010666154400d854b1af238a4017802503f638da017c0030036003c09c800100260ccc2a58007008639142a88e29047e35e405f804f077a14f412c80471cca01dc0388d1f0f1a003472081b3202a390c17c85810dd2079c1038703058216ba003c00f00260004003401f8d5e007c35540018006003c09c80130086000401786070c121abc00f80d50d5600fc14d402f8106005a000c00117d100b60228072804b0ccc474849d1bd5008e0148002803317341e5806080070104017802d235e00640018192803300b403a8041003200940118c3f0081009601180411f2a00b4001909100c1008e011802d007a0b541698041003201b40128349132e00b402080190d8e46bc00183af032500f60208019005a279402e402d8082016c01e804b00d61544016404b807a008c020812b00961544031404b80f600f4020802f00d2004c00c801b011e1544016824703ca1d846b1403d80820064020812b008200bc03485d706aa008c058800500dd00b6011804102560192011c059001e008c02c801b002e017c03d803d006e289a011c04100460074008402380b2008400780410032014400d844d00260154025802d0392008a02cc041005e01a402080590bae035c00c835280f701a42eb808280d304ec020405f80b6010602f804080cb01a4153404d82e203441488064800f004401680f500990006003800080f315a40004005800a045203bc0051b050096012800080eb00140634073800200141fe4071800a26aa037c2cb000101b62a9800080d700145c14069800a429a033c0051291018e87c800080c340a4000405f8df6000202ecea90001016e241800080b3193c0004057800a271a028c005140501360028a8c8097001455f4049800a272a023c00504e9010e32880008083194c000403d800a2ae201cc005136500d60028a0880670014507402f890a0002015c56d000100a615b80008043001446c401988ea000200bc00510810046500800580020ae40cc8805000200142b48020800b00040028069002e06640ae802b005e2092002c00100d2005c0cc80190392057401985dd006a07447bf87e7002209b47b48db31ad6201c718802904c6001201ac001039201a401980171f46426c70940338002)) (q (ReplayFast.packedGroup 3 0x8c010802b00ce005c1d88007006e015a003c079076200ac29e828d03ba05dc002c03b02d6064a001c003002200140118038800b008428781dd000a14bc11a874a800b2d9c0ee81c90c56103c5f287550139000600085748007007401380090852181c00a4001800604bc001800f0026000400387b113c2010c0028009005a2e32003c00300860014004812f085d00160018001001e04e4009801b0a7a0ccc2a58551000e009400580050032011c732807700e2347c121800d202a00c46b98d5d0b0a079c14881291a6d00660188d66801700c46a940058006001c007813900260004199801b0a9608c40178d7d0182) (q (ReplayFast.packedGroup 1 0x6c0194003800633c2000c0030002003c67840018bba0002001c005000600d2002c067002e008429e807900560ec4003802302ee01240ee8004800f) (ReplayFast.packedGroup 0 0x10026000a000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29084 : (runProg 6 (evenMask 217) (s29084,get4 s29084 0) p29084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h64 h76 h80 h84 h90 h93 h99 h104 h116 h118 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s29084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5511 u29 29) u32 32) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2123 121),Z6092,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),(R Z7491 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,(R Z5005 u14 14),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5593 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),Z6368,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3322⟩,⟨⟨(R Z491 u90 90),(R Z5136 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5703,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u40 Z2459 40),Z6600,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R Z5262 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,Z5836,Z1898,Z1898⟩,⟨Z2735,Z6884,Z2735,Z2735⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4929 u14 14) u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5532 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2175,Z6136,Z2175,Z2175⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5030 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,(R Z5618 u32 32),Z1379,Z1379⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,Z3373⟩,⟨⟨(R Z545 u67 67),(R Z5159 u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6730,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨(R u80 Z800 80),(R Z5304 u22 22),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u40 Z1937 40),Z5871,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2830,(R Z6995 u28 28),Z2830,Z2830⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z5552 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2224 99),Z6198,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u121 Z3060 121),Z7772,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5056 u14 14),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1572,(R Z5642 u32 32),Z1572,Z1572⟩,⟨Z2401,Z6478,Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u99 Z1796 99),Z5788,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6766,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3757⟩,⟨⟨(R u65 Z853 65),(R (R Z5428 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z7177,Z2860,Z2860⟩,(R (R Z4375 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4983 u14 14) u32 32),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5568 u29 29) u93 93),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2259,(R Z6254 u28 28),Z2259,Z2259⟩,Z3211⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u93 93),Z5673,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2435,(R Z6536 u28 28),Z2435,Z2435⟩,Z3519⟩,⟨⟨Z687,(R (R (R Z5234 u22 22) u29 29) u93 93),Z687,Z687⟩,⟨(R u40 Z1836 40),Z5806,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 Z2695 116),Z6826,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3818⟩,⟨⟨Z940,Z5474,Z940,Z940⟩,⟨(R u40 Z2048 40),Z6038,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7254 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4412 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4910 u14 14) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5515 u29 29) u32 32) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2136,Z6104,Z2136,Z2136⟩,⟨(R u121 Z2960 121),Z7504,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R Z5009 u14 14),Z293,Z293⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5599 u32 32),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,Z3333⟩,⟨⟨(R Z517 u12 12),(R Z5142 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1718,Z5716,Z1718,Z1718⟩,⟨(R u80 Z2493 80),Z6618,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3635⟩,⟨⟨(R u71 Z751 71),(R Z5271 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,Z5845,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z6904,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4934 u14 14) u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5536 u29 29) u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2185,Z6168,Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z7608,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5037 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R Z5623 u32 32),Z1389,Z1389⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5165 u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1754,Z5755,Z1754,Z1754⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,Z3719⟩,⟨⟨(R u80 Z804 80),(R Z5308 u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨Z2848,Z7052,Z2848,Z2848⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z5556 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 Z2235 99),Z6212,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5064 u22 22) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1584,Z5653,Z1584,Z1584⟩,⟨Z2409,(R Z6494 u28 28),Z2409,Z2409⟩,Z3443⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u99 Z1803 99),Z5792,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u116 Z2643 116),Z6778,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3763⟩,⟨⟨(R u26 Z879 26),(R Z5435 u32 32),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2019 71),Z5998,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2865,Z7187,Z2865,Z2865⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4987 u14 14) u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,(R (R Z5577 u29 29) u93 93),Z1217,Z1217⟩,⟨Z2270,Z6264,Z2270,Z2270⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1649 80),Z5679,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2440,(R Z6554 u28 28),Z2440,Z2440⟩,Z3525⟩,⟨⟨Z705,(R (R Z5240 u22 22) u32 32),Z705,Z705⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5814,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 Z2703 116),Z6835,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3828⟩,⟨⟨Z954,Z5483,Z954,Z954⟩,⟨(R u40 Z2055 40),Z6052,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2940 57),Z7279,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4428 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4917 u14 14) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5519 u29 29) u32 32) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z7518,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z297,(R Z5017 u14 14),Z297,Z297⟩,⟨Z1358,(R Z5605 u32 32),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6400,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R u76 Z522 76),(R Z5148 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1729,Z5723,Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5289 u22 22),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1919,Z5850,Z1919,Z1919⟩,⟨(R Z2766 u118 118),Z6920,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4955 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R Z5541 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z7689 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5041 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z5629 u32 32),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5175 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1758,Z5771,Z1758,Z1758⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6747,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R Z5312 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5968,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2852,Z7124,Z2852,Z2852⟩,(R Z4240 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5560 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,(R u116 Z3117 116)⟩,⟨⟨(R u1 Z389 1),(R (R Z5071 u22 22) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,Z5661,Z1589,Z1589⟩,⟨Z2423,Z6502,Z2423,Z2423⟩,Z3498⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5226 u22 22) u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5796,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6808 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3782⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5452,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z2031 40),Z6016,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2872,Z7227,Z2872,Z2872⟩,(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4991 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,(R (R Z5582 u29 29) u93 93),Z1228,Z1228⟩,⟨(R u76 Z2275 76),Z6284,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5117 u32 32) u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u1 Z1668 1),Z5684,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2446,(R Z6568 u28 28),Z2446,Z2446⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R (R Z5245 u22 22) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1864 116),Z5819,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2713 116),(R Z6847 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3835⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5491,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7326,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u93 93),(R (R Z5523 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2163,Z6126,Z2163,Z2163⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),(R Z5026 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R Z5611 u32 32),Z1372,Z1372⟩,⟨Z2325,Z6408,Z2325,Z2325⟩,Z3355⟩,⟨⟨(R u76 Z529 76),(R Z5154 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1741,Z5731,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5296 u22 22),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨Z2771,(R Z6961 u28 28),Z2771,Z2771⟩,(R (R (R Z4067 u14 14) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4961 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R (R Z5547 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u35 35),Z6190,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u121 Z3056 121),(R Z7738 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5050 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z5635 u32 32),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2391 126),(R Z6456 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3415⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5187 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1762,Z5778,Z1762,Z1762⟩,⟨(R u116 Z2602 116),Z6758,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3750⟩,⟨⟨(R u65 Z845 65),(R (R Z5423 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5980,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2856,Z7167,Z2856,Z2856⟩,Z4340⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4978 u14 14) u29 29) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1182,(R (R Z5564 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1601 u93 93),Z5669,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,Z6524,Z2430,Z2430⟩,Z3505⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5230 u22 22) u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u99 Z2658 99),(R Z6819 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3789⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5466,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z2042 40),Z6028,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2876,Z7235,Z2876,Z2876⟩,(R (R Z4407 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4998 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1233 u84 84),(R Z5588 u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2281 76),Z6354,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3318⟩,⟨⟨(R u76 Z477 76),(R Z5127 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1694 65),Z5689,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z6586,Z2451,Z2451⟩,Z3575⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5257 u22 22),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1893,Z5827,Z1893,Z1893⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6859,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3858⟩,⟨⟨Z973,Z5507,Z973,Z973⟩,⟨(R u121 Z2115 121),Z6078,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7349,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R (R Z5512 u29 29) u32 32) u93 93),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z6098,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7497,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R Z5006 u14 14),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5595 u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z6370,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3324⟩,⟨⟨Z493,(R Z5138 u84 84),Z493,Z493⟩,⟨(R u65 Z1703 65),Z5705,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6606,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R Z5264 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,Z5837,Z1899,Z1899⟩,⟨Z2738,Z6885,Z2738,Z2738⟩,Z3863⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4930 u14 14) u22 22),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1123 u94 94),(R (R Z5533 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨(R u57 Z3029 57),(R Z7593 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5032 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5619 u32 32),Z1384,Z1384⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5161 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1750,Z5750,Z1750,Z1750⟩,⟨(R u121 Z2550 121),Z6731,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5305 u22 22),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5872,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,(R Z6997 u28 28),Z2836,Z2836⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4967 u14 14) u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R (R Z5553 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2226 99),Z6200,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3069,Z7804,Z3069,Z3069⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5644 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,Z3428⟩,⟨⟨Z599,(R Z5213 u22 22),Z599,Z599⟩,⟨(R u99 Z1797 99),Z5789,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2635 u52 52),Z6767,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3759⟩,⟨⟨(R u65 Z854 65),(R (R Z5429 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z7179,Z2862,Z2862⟩,(R (R Z4376 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4984 u14 14) u32 32),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1207 u32 32),(R (R Z5570 u29 29) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u12 12),(R Z6256 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3231⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,Z5676,Z1637,Z1637⟩,⟨Z2437,(R Z6538 u28 28),Z2437,Z2437⟩,Z3521⟩,⟨⟨(R u80 Z689 80),(R (R Z5235 u22 22) u32 32),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 Z1846 99),Z5810,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2697 116),(R Z6829 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3823⟩,⟨⟨Z941,Z5479,Z941,Z941⟩,⟨(R u40 Z2052 40),Z6040,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u116 Z2911 116),Z7261,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4912 u14 14) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5516 u29 29) u32 32) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2138,Z6106,Z2138,Z2138⟩,⟨(R u121 Z2961 121),Z7508,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z5011 u14 14),Z294,Z294⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5601 u32 32),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,Z3335⟩,⟨⟨(R Z518 u12 12),(R Z5145 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1723,Z5717,Z1723,Z1723⟩,⟨(R (R Z2501 u104 104) u128 128),Z6626,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3641⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5280 u22 22),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1905,Z5846,Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z6905,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4936 u14 14) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5537 u29 29) u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2186,Z6172,Z2186,Z2186⟩,⟨(R u57 Z3033 57),(R Z7633 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5038 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z5625 u32 32),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6438,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5169 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6740,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u80 Z808 80),(R Z5309 u22 22),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1968,Z5960,Z1968,Z1968⟩,⟨Z2849,Z7064,Z2849,Z2849⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4971 u14 14) u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R (R Z5557 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2238,Z6218,Z2238,Z2238⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z5066 u22 22) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,Z5654,Z1585,Z1585⟩,⟨Z2413,(R Z6496 u28 28),Z2413,Z2413⟩,Z3445⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5223 u22 22) u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u99 Z1805 99),Z5793,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6796 u28 28),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3775⟩,⟨⟨Z897,(R Z5440 u32 32),Z897,Z897⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6000,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2866,Z7207,Z2866,Z2866⟩,(R (R Z4387 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4988 u14 14) u32 32),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5578 u29 29) u93 93),Z1222,Z1222⟩,⟨Z2271,Z6272,Z2271,Z2271⟩,Z3257⟩,⟨⟨Z436,(R (R (R Z5113 u29 29) u84 84) u93 93),Z436,Z436⟩,⟨(R (R Z1654 u94 94) u128 128),Z5680,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2441,(R Z6558 u28 28),Z2441,Z2441⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R (R Z5241 u22 22) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5815,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2704 116),(R Z6840 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3829⟩,⟨⟨Z961,Z5485,Z961,Z961⟩,⟨(R u40 Z2056 40),Z6056,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u57 Z2945 57),Z7287,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4440 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4919 u14 14) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,(R (R (R Z5520 u29 29) u32 32) u93 93),Z1072,Z1072⟩,⟨(R (R Z2157 u46 46) u58 58),Z6120,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5021 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R Z5606 u32 32),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6402,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R u76 Z523 76),(R Z5150 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1734,Z5724,Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5291 u22 22),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1920,Z5851,Z1920,Z1920⟩,⟨(R Z2767 u118 118),Z6921,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4957 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R (R Z5542 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6184,Z2196,Z2196⟩,⟨(R u121 Z3047 121),(R Z7691 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5044 u14 14),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u76 Z1426 76),(R Z5632 u32 32),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2386 126),Z6450,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u76 Z586 76),(R Z5176 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1759,Z5772,Z1759,Z1759⟩,⟨(R u116 Z2589 116),Z6752,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3735⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5418 u29 29) u32 32) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),Z5974,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2853,(R Z7129 u28 28),Z2853,Z2853⟩,(R (R Z4313 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4975 u14 14) u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5561 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6230,Z2245,Z2245⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5072 u22 22) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1597,Z5662,Z1597,Z1597⟩,⟨Z2425,Z6510,Z2425,Z2425⟩,Z3500⟩,⟨⟨Z647,(R (R (R Z5227 u22 22) u29 29) u93 93),Z647,Z647⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5797,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6810,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3784⟩,⟨⟨(R Z913 u84 84),Z5461,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z2035 40),Z6018,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2873,Z7229,Z2873,Z2873⟩,(R (R Z4395 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4992 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5583 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2277 76),Z6292,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u76 Z467 76),(R (R Z5119 u32 32) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1677 1),Z5685,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2448,Z6570,Z2448,Z2448⟩,Z3564⟩,⟨⟨(R u7 Z723 7),(R Z5248 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6848,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3839⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5492,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),(R Z6064 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z7328,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4925 u14 14) u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5524 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2164,(R Z6130 u28 28),Z2164,Z2164⟩,⟨(R u57 Z3019 57),Z7584,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5027 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,(R Z5612 u32 32),Z1373,Z1373⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,Z3357⟩,⟨⟨Z531,(R Z5155 u84 84),Z531,Z531⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5297 u22 22),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨Z2825,Z6967,Z2825,Z2825⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4962 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R (R Z5548 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2217 99),Z6192,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z3057 121),(R Z7742 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5051 u14 14),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5636 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6460,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5188 u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1763,Z5782,Z1763,Z1763⟩,⟨(R Z2611 u118 118),Z6760,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3753⟩,⟨⟨(R u65 Z847 65),(R (R Z5424 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5984,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2857,Z7169,Z2857,Z2857⟩,Z4364⟩⟩,⟨⟨⟨Z164,(R (R Z4979 u14 14) u32 32),Z164,Z164⟩,⟨Z1189,(R (R Z5565 u29 29) u93 93),Z1189,Z1189⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1602 u93 93),Z5670,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2432,Z6530,Z2432,Z2432⟩,Z3512⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5231 u22 22) u29 29) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u40 Z1829 40),Z5801,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u99 Z2659 99),Z6820,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3803⟩,⟨⟨Z917,Z5470,Z917,Z917⟩,⟨(R u40 Z2044 40),Z6030,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2877,Z7237,Z2877,Z2877⟩,(R (R Z4408 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4999 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1234 u84 84),(R Z5589 u32 32),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2282,Z6358,Z2282,Z2282⟩,Z3319⟩,⟨⟨(R u76 Z479 76),(R Z5128 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1695 65),Z5690,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2452,Z6588,Z2452,Z2452⟩,Z3579⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5258 u22 22),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1894,Z5830,Z1894,Z1894⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6860,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3859⟩,⟨⟨Z976,Z5508,Z976,Z976⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z7367,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5513 u29 29) u32 32) u93 93),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z7501,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z291,(R Z5007 u14 14),Z291,Z291⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5596 u32 32),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2288 76),Z6378,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3326⟩,⟨⟨(R Z514 u12 12),(R Z5139 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),Z5707,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),Z6608,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R Z5266 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,Z5841,Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z6889,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨Z35,(R (R Z4931 u14 14) u22 22),Z35,Z35⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5534 u29 29) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2180,Z6148,Z2180,Z2180⟩,⟨(R u57 Z3030 57),(R Z7594 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5035 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,(R Z5621 u32 32),Z1386,Z1386⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,Z3378⟩,⟨⟨(R u76 Z575 76),(R Z5163 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1752,Z5752,Z1752,Z1752⟩,⟨(R u121 Z2551 121),Z6732,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5306 u22 22),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1955,Z5954,Z1955,Z1955⟩,⟨Z2839,Z7040,Z2839,Z2839⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5554 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 Z2232 99),Z6202,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3071,Z7814,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1578 u32 32),(R Z5648 u32 32),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2404,Z6490,Z2404,Z2404⟩,Z3430⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5215 u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u99 Z1799 99),Z5790,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6768,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3760⟩,⟨⟨(R u65 Z856 65),(R (R Z5430 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5994,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2863,Z7182,Z2863,Z2863⟩,(R (R Z4379 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4985 u14 14) u32 32),Z194,Z194⟩,⟨Z1210,(R (R Z5571 u29 29) u93 93),Z1210,Z1210⟩,⟨(R Z2267 u12 12),Z6258,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1638 80),Z5677,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2438,(R Z6546 u28 28),Z2438,Z2438⟩,Z3522⟩,⟨⟨(R u80 Z693 80),(R (R Z5236 u22 22) u32 32),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5812,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2698 116),Z6830,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3824⟩,⟨⟨Z942,Z5480,Z942,Z942⟩,⟨(R u40 Z2053 40),Z6046,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7262,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4914 u14 14) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R (R (R Z5517 u29 29) u32 32) u93 93),Z1053,Z1053⟩,⟨Z2140,Z6108,Z2140,Z2140⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R Z5012 u14 14),Z295,Z295⟩,⟨Z1341,(R Z5602 u32 32),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6392,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z519,(R Z5146 u84 84),Z519,Z519⟩,⟨Z1724,Z5718,Z1724,Z1724⟩,⟨Z2507,Z6628,Z2507,Z2507⟩,Z3661⟩,⟨⟨(R u80 Z787 80),(R Z5284 u22 22),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1911,Z5848,Z1911,Z1911⟩,⟨Z2757,Z6906,Z2757,Z2757⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5538 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z7663,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5039 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z5626 u32 32),Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5170 u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1756,Z5759,Z1756,Z1756⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6742,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z811,(R Z5310 u22 22),Z811,Z811⟩,⟨(R (R Z1971 u104 104) u118 118),Z5962,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2850,(R Z7097 u28 28),Z2850,Z2850⟩,(R (R (R Z4199 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4972 u14 14) u29 29) u93 93),Z87,Z87⟩,⟨(R u71 Z1169 71),(R (R Z5558 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5068 u22 22) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1586,Z5655,Z1586,Z1586⟩,⟨Z2417,Z6498,Z2417,Z2417⟩,Z3446⟩,⟨⟨Z629,(R (R (R Z5224 u22 22) u29 29) u93 93),Z629,Z629⟩,⟨(R u99 Z1808 99),Z5794,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2646 116),Z6798,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3776⟩,⟨⟨Z909,Z5444,Z909,Z909⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6008,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2868,(R Z7217 u28 28),Z2868,Z2868⟩,(R (R Z4388 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4989 u14 14) u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R (R Z5579 u29 29) u93 93),Z1223,Z1223⟩,⟨(R u76 Z2272 76),Z6278,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3258 u128 128)⟩,⟨⟨Z440,(R (R Z5115 u32 32) u84 84),Z440,Z440⟩,⟨Z1659,Z5681,Z1659,Z1659⟩,⟨Z2443,(R Z6560 u28 28),Z2443,Z2443⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R (R Z5242 u22 22) u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1858 116),Z5817,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2706 116),(R Z6842 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3830⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5486,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7289,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4920 u14 14) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1073 u93 93),(R (R Z5521 u29 29) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6122,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7527 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5022 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1364 u28 28),(R Z5608 u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),Z6404,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3352⟩,⟨⟨(R u76 Z525 76),(R Z5151 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1735,Z5725,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R u80 Z794 80),(R Z5293 u22 22),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1921,Z5852,Z1921,Z1921⟩,⟨(R Z2769 u118 118),Z6926,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4958 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5544 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u35 35),Z6186,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z3048 121),(R Z7696 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R Z5046 u14 14),Z334,Z334⟩,⟨Z1427,(R Z5633 u32 32),Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3412⟩,⟨⟨(R u76 Z587 76),(R Z5181 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1760,Z5773,Z1760,Z1760⟩,⟨(R u116 Z2590 116),Z6753,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3737⟩,⟨⟨(R u65 Z840 65),(R (R Z5420 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5976,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2854,Z7141,Z2854,Z2854⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4976 u14 14) u29 29) u93 93),Z141,Z141⟩,⟨(R u71 Z1175 71),(R (R Z5562 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1598,Z5663,Z1598,Z1598⟩,⟨Z2428,Z6512,Z2428,Z2428⟩,Z3501⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5228 u22 22) u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5798,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6814,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3786⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5462,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z2038 40),Z6020,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2874,Z7232,Z2874,Z2874⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4994 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),(R (R Z5585 u29 29) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2278 76),Z6350,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3263⟩,⟨⟨(R u76 Z470 76),(R (R Z5123 u32 32) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5686,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z6578,Z2449,Z2449⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R Z5249 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6852,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3841⟩,⟨⟨(R Z969 u67 67),Z5502,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2102 57),Z6068,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2950 121),Z7337,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4926 u14 14) u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5525 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2167,(R Z6132 u28 28),Z2167,Z2167⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5028 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,(R Z5614 u32 32),Z1376,Z1376⟩,⟨Z2334,(R Z6412 u28 28),Z2334,Z2334⟩,Z3359⟩,⟨⟨Z535,(R Z5156 u84 84),Z535,Z535⟩,⟨Z1744,Z5737,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3708⟩,⟨⟨(R u80 Z798 80),(R Z5301 u22 22),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u40 Z1925 40),Z5868,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2826,Z6991,Z2826,Z2826⟩,(R (R Z4069 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4963 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5550 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2220 99),(R Z6194 u28 28),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z3058 121),(R Z7744 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5053 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z5637 u32 32),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6462,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5189 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1764,Z5784,Z1764,Z1764⟩,⟨Z2613,Z6761,Z2613,Z2613⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R (R Z5425 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5986,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2858,Z7175,Z2858,Z2858⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4980 u14 14) u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5566 u29 29) u93 93),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u93 93),Z5671,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2433,Z6532,Z2433,Z2433⟩,Z3515⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u40 Z1831 40),Z5804,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2693 116),Z6821,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3805⟩,⟨⟨Z926,Z5471,Z926,Z926⟩,⟨(R u40 Z2046 40),Z6034,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2878,Z7239,Z2878,Z2878⟩,(R (R Z4409 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5000 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1235,(R Z5590 u32 32),Z1235,Z1235⟩,⟨(R u76 Z2283 76),(R Z6362 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3320⟩,⟨⟨(R u76 Z481 76),(R Z5130 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5691,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2453,Z6592,Z2453,Z2453⟩,Z3609⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5259 u22 22),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1895,Z5832,Z1895,Z1895⟩,⟨Z2719,Z6862,Z2719,Z2719⟩,Z3860⟩,⟨⟨Z982,(R (R (R Z5509 u29 29) u32 32) u93 93),Z982,Z982⟩,⟨(R u121 Z2119 121),Z6086,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z7384,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5514 u29 29) u32 32) u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),Z7503,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R Z5008 u14 14),Z292,Z292⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5598 u32 32),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2289,Z6380,Z2289,Z2289⟩,Z3328⟩,⟨⟨(R Z515 u12 12),(R Z5141 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z6614,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R Z5268 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,Z5842,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z6900,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4933 u14 14) u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5535 u29 29) u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2183,Z6154,Z2183,Z2183⟩,⟨(R u57 Z3031 57),(R Z7596 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5036 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z5622 u32 32),Z1388,Z1388⟩,⟨Z2346,Z6428,Z2346,Z2346⟩,Z3380⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5164 u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1753,Z5754,Z1753,Z1753⟩,⟨Z2556,Z6736,Z2556,Z2556⟩,Z3718⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5307 u22 22),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨Z2842,Z7045,Z2842,Z2842⟩,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R (R Z5555 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2233 99),Z6210,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z5063 u22 22) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1579 u29 29),(R Z5650 u32 32),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2407,Z6492,Z2407,Z2407⟩,Z3441⟩,⟨⟨(R Z621 u14 14),(R Z5220 u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u99 Z1802 99),Z5791,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6773,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3762⟩,⟨⟨Z864,(R Z5432 u32 32),Z864,Z864⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z7185,Z2864,Z2864⟩,(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4986 u14 14) u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,(R (R Z5574 u29 29) u93 93),Z1212,Z1212⟩,⟨Z2269,Z6260,Z2269,Z2269⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1640 80),Z5678,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2439,(R Z6548 u28 28),Z2439,Z2439⟩,Z3524⟩,⟨⟨(R Z703 u94 94),(R (R Z5237 u22 22) u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1848 99),Z5813,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2700 116),Z6831,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3825⟩,⟨⟨Z943,Z5481,Z943,Z943⟩,⟨(R u40 Z2054 40),Z6050,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4420 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4915 u14 14) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R (R (R Z5518 u29 29) u32 32) u93 93),Z1056,Z1056⟩,⟨Z2145,Z6114,Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z7513,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R Z5014 u14 14),Z296,Z296⟩,⟨Z1355,(R Z5603 u32 32),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),Z6398,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3339⟩,⟨⟨(R u76 Z520 76),(R Z5147 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1726,Z5722,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6658,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u80 Z788 80),(R Z5287 u22 22),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1914,Z5849,Z1914,Z1914⟩,⟨Z2761,Z6919,Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4954 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R Z5539 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z6180,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z7686,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5040 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,(R Z5627 u32 32),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z6446,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3386⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5172 u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1757,Z5768,Z1757,Z1757⟩,⟨(R (R Z2584 u52 52) u58 58),Z6744,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3732⟩,⟨⟨(R u1 Z814 1),(R Z5311 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5964,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2851,Z7114,Z2851,Z2851⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5559 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6222,Z2243,Z2243⟩,(R u116 Z3105 116)⟩,⟨⟨Z387,(R (R Z5069 u22 22) u84 84),Z387,Z387⟩,⟨Z1588,Z5656,Z1588,Z1588⟩,⟨Z2420,Z6500,Z2420,Z2420⟩,Z3447⟩,⟨⟨Z632,(R (R (R Z5225 u22 22) u29 29) u93 93),Z632,Z632⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5795,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6802,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5447,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2869,Z7223,Z2869,Z2869⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4990 u14 14) u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R (R Z5581 u29 29) u93 93),Z1224,Z1224⟩,⟨Z2274,Z6280,Z2274,Z2274⟩,(R Z3259 u128 128)⟩,⟨⟨(R u26 Z450 26),(R (R Z5116 u32 32) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1666 1),Z5683,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,(R Z6566 u28 28),Z2444,Z2444⟩,Z3547⟩,⟨⟨(R u7 Z720 7),(R (R Z5244 u22 22) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1860 116),Z5818,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2709 116),(R Z6844 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3833⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5487,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u93 93),(R (R Z5522 u29 29) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6124,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5025 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R Z5610 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,Z6406,Z2323,Z2323⟩,Z3353⟩,⟨⟨(R u76 Z526 76),(R Z5152 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1740,Z5729,Z1740,Z1740⟩,⟨(R u121 Z2538 121),Z6700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5295 u22 22),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1922,Z5860,Z1922,Z1922⟩,⟨(R Z2770 u118 118),Z6931,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4959 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R (R Z5546 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6188,Z2212,Z2212⟩,⟨(R u121 Z3055 121),Z7708,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5048 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1430 76),(R Z5634 u32 32),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2390 126),(R Z6454 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨(R u76 Z588 76),(R Z5182 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨Z2596,Z6756,Z2596,Z2596⟩,Z3738⟩,⟨⟨(R u65 Z843 65),(R (R Z5422 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2855,Z7159,Z2855,Z2855⟩,(R Z4319 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4977 u14 14) u29 29) u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1177,(R (R Z5563 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2248,Z6238,Z2248,Z2248⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z404 1),(R Z5091 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1600 u93 93),Z5665,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,Z6518,Z2429,Z2429⟩,Z3503⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5229 u22 22) u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5799,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z6818,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3787⟩,⟨⟨(R Z915 u90 90),Z5463,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z2041 40),Z6026,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2875,Z7234,Z2875,Z2875⟩,(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4995 u14 14),Z247,Z247⟩,⟨(R Z1231 u84 84),(R Z5587 u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2279,Z6352,Z2279,Z2279⟩,Z3317⟩,⟨⟨Z473,(R (R Z5124 u32 32) u84 84),Z473,Z473⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2450,Z6580,Z2450,Z2450⟩,Z3574⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5256 u22 22),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1888,Z5822,Z1888,Z1888⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6857,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3854⟩,⟨⟨Z971,Z5505,Z971,Z971⟩,⟨(R u121 Z2112 121),Z6070,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z7347,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4927 u14 14) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5529 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2173,Z6134,Z2173,Z2173⟩,⟨(R u57 Z3021 57),(R Z7589 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5029 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R Z5615 u32 32),Z1378,Z1378⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,Z3372⟩,⟨⟨Z538,(R Z5158 u84 84),Z538,Z538⟩,⟨Z1746,Z5746,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u80 Z799 80),(R Z5302 u22 22),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u40 Z1928 40),Z5869,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2827,(R Z6993 u28 28),Z2827,Z2827⟩,(R Z4080 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4965 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R (R Z5551 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2223 99),(R Z6196 u28 28),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u121 Z3059 121),(R Z7765 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5055 u14 14),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1571,(R Z5640 u32 32),Z1571,Z1571⟩,⟨Z2396,Z6472,Z2396,Z2396⟩,Z3425⟩,⟨⟨(R u76 Z592 76),(R Z5191 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u99 Z1793 99),Z5786,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2626,Z6763,Z2626,Z2626⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R (R Z5427 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,Z7176,Z2859,Z2859⟩,(R (R (R Z4372 u29 29) u32 32) u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4981 u14 14) u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1205 u22 22),(R (R Z5567 u29 29) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2256,Z6252,Z2256,Z2256⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1604,Z5672,Z1604,Z1604⟩,⟨Z2434,(R Z6534 u28 28),Z2434,Z2434⟩,Z3517⟩,⟨⟨Z683,(R (R (R Z5233 u22 22) u29 29) u93 93),Z683,Z683⟩,⟨Z1833,Z5805,Z1833,Z1833⟩,⟨(R u116 Z2694 116),Z6825,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩,⟨⟨Z938,Z5473,Z938,Z938⟩,⟨(R u40 Z2047 40),Z6036,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2888 40),Z7244,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨Z287,(R Z5001 u14 14),Z287,Z287⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5591 u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u76 Z2284 76),(R Z6364 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3321⟩,⟨⟨Z484,(R Z5132 u84 84),Z484,Z484⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5692,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,Z3610⟩,⟨⟨(R u71 Z742 71),(R Z5261 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨Z2731,Z6878,Z2731,Z2731⟩,Z3861⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5510 u29 29) u32 32) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2121 121),Z6090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7387,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29084 ok29084)
