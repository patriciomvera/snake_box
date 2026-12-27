import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s35931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 7305658332095684329492) (lf 57349)) (node (lf 15235080355) (lf 1117002668079775816) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 1008906378532192310) (lf 119311039013063) (lf 119311039013063)) (node (lf 6913040483) (lf 9150639026026098540640) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3342681) (lf 882806693040783396) (lf 614411)) (node (lf 1062946280693907620) (lf 1080983764853276683) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 123152013983802) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535279146) (lf 1130522264866586662) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161191059) (lf 774704900767711243) (lf 999917876880851032) (lf 14161191059)) (node (lf 105015777091735) (lf 864776897073512476) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 109957874286664) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919390896) (lf 7231799291609604079624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 1053942377691824182) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 900814488574951468) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675210) (lf 1080992560946430028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711431637323710524) (lf 7674737322161552801800) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335431) (lf 3424567) (lf 104465953898518) (lf 1335431)) (node (lf 1035923583015338118) (lf 131950724382796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 981884781036519478) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927751) (lf 1130517864806744072) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907479523466) (lf 3490145) (lf 909831589474156582) (lf 774704907479523466)) (node (lf 16040452267) (lf 1117015860944044043) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 7896107289032050409536) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194667) (lf 1130525564072607792) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286293) (lf 1008892084880637963) (lf 8191291225207982391364) (lf 1286293)) (node (lf 1581241) (lf 1035913683047907356) (lf 1581241) (lf 1581241)) (node (lf 66526426882121) (lf 8486466154184659615816) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 6125057697579801018376) (lf 2023651) (lf 2023651))) (node (node (lf 10478164998020038557708) (lf 123154631229498) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 109964384813188) (lf 954857685714108460) (lf 109964384813188) (lf 109964384813188)) (node (lf 15101305051) (lf 8855446078252865290324) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 6493947545257412608012) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 6494019610548032061466) (lf 4630618117)) (node (lf 58826892337187) (lf 1053958868151468043) (lf 58826892337187) (lf 58826892337187)) (node (lf 59928820162635) (lf 954868679756480570) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108012517094375590) (lf 1130500273559961622) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 3342703) (lf 1071961176328224810) (lf 1433739)) (node (lf 132504104607917) (lf 1117019160485757030) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 8265096213702441074752) (lf 14430134467) (lf 14430134467)) (node (lf 7584211047) (lf 1130514570432561222) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429708439) (lf 864785690750451723) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 9150566931048665137180) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 1080973869248708680) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671579287) (lf 963875879145439243) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 1035922479141126188) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025195735) (lf 8486511197877514797142) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3457357) (lf 936853186433122330) (lf 319495)) (node (lf 59926672416811) (lf 1035945571368353878) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 6711509050) (lf 7449747535) (lf 7449747535)) (node (lf 8121000009) (lf 1130517866014703642) (lf 8121000009) (lf 8121000009))) (node (node (lf 9731940489) (lf 3219847) (lf 111063426596938) (lf 9731940489)) (node (lf 12416606373) (lf 8633850931400998748188) (lf 12416606373) (lf 12416606373)) (node (lf 972894631594852500) (lf 8855419045659984740416) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1076488969238724782) (lf 6493884492663606050824) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1777813) (lf 864791188308672523) (lf 1777813) (lf 1777813)) (node (lf 12953575609) (lf 864785690750566444) (lf 12953575609) (lf 12953575609)) (node (lf 52232909905947) (lf 1035945568885194828) (lf 52232909905947) (lf 52232909905947)) (node (lf 8121147481) (lf 999900281473581064) (lf 8121147481) (lf 8121147481))) (node (node (lf 15101075613) (lf 109956263641099) (lf 15101075613) (lf 15101075613)) (node (lf 5973286983) (lf 7896071254737473241142) (lf 5973286983) (lf 5973286983)) (node (lf 1585320401457348696) (lf 1035947767908565082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 936853185493598220) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 972878684514615316) (lf 155659)) (node (lf 1351717) (lf 117657073008716) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8043735279319965663286) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772475619) (lf 1117019159478976612) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3473755) (lf 828759099599880230) (lf 1663115)) (node (lf 1433647) (lf 1117012563684425818) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 126450683117626) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900334283) (lf 138001461362730) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 7748434236364146507923) (lf 85765799510027) (lf 936857586895552582) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 7822320292945868685340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1117002666804346952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 7969669054559328321544) (lf 974965) (lf 974965))) (node (node (lf 711654513434574986) (lf 1116992772475125814) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 8633977040986658373676) (lf 15235375299) (lf 15235375299)) (node (lf 9224371956382669815962) (lf 963886875201421396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105581) (lf 7969903241739952013320) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597579) (lf 3440955) (lf 999900282413105174) (lf 1597579)) (node (lf 3288653861) (lf 963886877550231636) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65428391780423) (lf 1130494775330652172) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647185) (lf 3424613) (lf 8191237165519779430438) (lf 647185)) (node (lf 8781505959783715651750) (lf 128649974808587) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 8486403099391829803072) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194661) (lf 138002266783818) (lf 7584194661) (lf 7584194661))) (node (node (lf 1745045) (lf 1035913683047514123) (lf 8781650089261079969866) (lf 1745045)) (node (lf 33539064487979) (lf 8265096193911231774748) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 7305649318299359805448) (lf 2056403) (lf 2056403))) (node (node (lf 86322065875085) (lf 126453166161978) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 963864884968865836) (lf 1630279) (lf 1630279)) (node (lf 15101304989) (lf 1117009263874310228) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 7674539165976971395084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7969759136447480545306) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1117009263874179083) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 1035933474257109050) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121016421) (lf 1130525562327777302) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695879) (lf 3391859) (lf 104465954111536) (lf 1695879)) (node (lf 1080969475564880044) (lf 1080992562758418538) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8043744303020015894674) (lf 8855392024062220468288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110620845065368920025317422) (lf 1130517869235929162) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026205551422750854) (lf 963864887586111532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 1053928081826021404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904298930389) (lf 9150620998433449492552) (lf 136904298930389) (lf 136904298930389)) (node (lf 974903) (lf 8191120055436793167880) (lf 974903) (lf 974903))) (node (node (lf 14966579351) (lf 1008911876090232843) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8634112148975479734316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 122610245099727) (lf 1053959967663226966) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 8781415867995595816972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3244369) (lf 8191264180520473935898) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1080981567642140758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 136347495530554) (lf 6375989319) (lf 6375989319)) (node (lf 991345) (lf 138001461313572) (lf 991345) (lf 991345))) (node (node (lf 1187977) (lf 3441021) (lf 130854635896942) (lf 1187977)) (node (lf 12349489316) (lf 819740900799725596) (lf 12349489316) (lf 12349489316)) (node (lf 52232775721031) (lf 8634085138372831739968) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584210993) (lf 7305541231908302716936) (lf 7584210993) (lf 7584210993))) (node (node (lf 1515657) (lf 100064886882358) (lf 1515657) (lf 1515657)) (node (lf 17248559281) (lf 1008900880973905964) (lf 17248559281) (lf 17248559281)) (node (lf 12765570287955625000986) (lf 1080983764853276748) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140754200477912) (lf 909831587460890632) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 15101075601) (lf 963880280480464968) (lf 15101075601) (lf 15101075601)) (node (lf 5436416069) (lf 9150449851752004452406) (lf 5436416069) (lf 5436416069)) (node (lf 123710025179345) (lf 8855473103149164445786) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 7674728317161321299980) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 123154631229516) (lf 94569074278532) (lf 94569074278532)) (node (lf 7969930299079227113608) (lf 9150539923744552026166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772442787) (lf 9150639029324633423974) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3211615) (lf 882806693175001126) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1035951068658057312) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 1053968763756265530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411765419) (lf 1130525563669954602) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1243039678052057092) (lf 85771235721244) (lf 1071967774740168778) (lf 1243039678052057092)) (node (lf 9076653869361651826838) (lf 8486403079600620503068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 954873078876897352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 6272586614173472079880) (lf 974947) (lf 974947))) (node (node (lf 981871590588432522) (lf 109955995090955) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 1008900880974053420) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869901) (lf 8265123246295321624660) (lf 6241869901) (lf 6241869901)) (node (lf 7986864223) (lf 8781650052977196253192) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7969876227838769135638) (lf 7158066364012550996100)) (node (lf 401447) (lf 1008922873824018516) (lf 401447) (lf 401447)) (node (lf 1053962173398212802) (lf 1053942375477182518) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 127008828350631) (lf 138001058463756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 3391851) (lf 828759099868315690) (lf 647199)) (node (lf 7583703085) (lf 131950724382820) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 954868679756578880) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 138001864179780) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295408773) (lf 1080949681804935196) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272303001626) (lf 8265105201110486532124) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12691900407449987481672) (lf 9150566955237920948296) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 131950724382778) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 981879283478380588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690034775) (lf 9150639019429028773972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8191147086930162090010) (lf 11074117765)) (node (lf 783720904639398026) (lf 981902375839809622) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947140) (lf 981894675969933370) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584145481) (lf 1130500273828397082) (lf 7584145481) (lf 7584145481))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 1071957878195994672) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 1117024657037197323) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400632900) (lf 963875880085143616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 1130534361910591562) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14563860629) (lf 94567328940076) (lf 14563860629) (lf 14563860629)) (node (lf 864796144030826654) (lf 9150638988642703196188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885013) (lf 1008922871206674508) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100797085) (lf 1035933474257109003) (lf 15100797085) (lf 15100797085)) (node (lf 1646665) (lf 9150666019036560490540) (lf 1646665) (lf 1646665)) (node (lf 1008928926708973726) (lf 9150621006130030886998) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260685) (lf 104465953816588) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 6272640672762163413028) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 1008926169741606923) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1008923970718318650) (lf 14027448519) (lf 14027448519)) (node (lf 61030211084331) (lf 1130500274633703462) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1712273) (lf 3359103) (lf 936857586492899398) (lf 1712273)) (node (lf 12349374612) (lf 981870486714007580) (lf 12349374612) (lf 12349374612)) (node (lf 52232641372183) (lf 1080969471202197568) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 828743704423596040) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972878684649324680) (lf 981884780365135883) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 7379562415175108132908) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350219) (lf 1053965465221333068) (lf 122610379350219) (lf 122610379350219)) (node (lf 140754200232120) (lf 1071961174046523400) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 2886000675) (lf 109960223293512) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 8043681236124437119030) (lf 4899512329) (lf 4899512329)) (node (lf 17248821471) (lf 9150666044325327929434) (lf 17248821471) (lf 17248821471)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 855775198732140566) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 126453166161996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 8486466144289054965814) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7315693637) (lf 1130494775062216712) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3342687) (lf 972878685722574886) (lf 95118293049477)) (node (lf 12819243183) (lf 1080987064931844192) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 1117021358502264890) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023324234301610) (lf 1130511270421233712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312403) (lf 963856087935844363) (lf 7969885260326791331908) (lf 10537312403)) (node (lf 16711622839) (lf 954848888547278876) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 9150539933640156676168) (lf 48934106603593) (lf 48934106603593)) (node (lf 811059) (lf 7305604282303086018568) (lf 811059) (lf 811059))) (node (node (lf 33537050976269) (lf 116557561364538) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853827) (lf 1080958476085723180) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321693) (lf 9150566961834990714964) (lf 6510321693) (lf 6510321693)) (node (lf 25636487262) (lf 855765302456254476) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 855775199000576026) (lf 2483101701)) (node (lf 303113) (lf 116554944118795) (lf 303113) (lf 303113)) (node (lf 1053962173196812426) (lf 9150639002936354357302) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 135805189808295) (lf 1130517865075179532) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3539307) (lf 972878685991010346) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 1053968763756265483) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698586323) (lf 1053947873035124800) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 138003206357080) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238822162438) (lf 819749693805658123) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575931) (lf 8265123215508996046876) (lf 4362575931) (lf 4362575931)) (node (lf 14564384981) (lf 8855446071655795523656) (lf 14564384981) (lf 14564384981)) (node (lf 958549) (lf 7969741112153366380552) (lf 958549) (lf 958549))) (node (node (lf 1302683) (lf 105558217064459) (lf 1302683) (lf 1302683)) (node (lf 118211393167559) (lf 1008900881242652716) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 8634058128869695373398) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 7453232280287582666764) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 936849887898239002) (lf 13221798021)) (node (lf 1053937981793255562) (lf 117656804687958) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1080973869248479290) (lf 1695823) (lf 1695823)) (node (lf 843849) (lf 1130512368456482842) (lf 843849) (lf 843849))) (node (node (lf 5435957261) (lf 3449251) (lf 7969885249331675054128) (lf 5435957261)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 119311307415701) (lf 8265123235300205346880) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796814) (lf 5460866824533992112136) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416376969) (lf 1080958476085461003) (lf 12416376969) (lf 12416376969)) (node (lf 21475369020) (lf 7379517379178834346028) (lf 21475369020) (lf 21475369020)) (node (lf 16711885001) (lf 1080980466318344268) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286289) (lf 1080969471201902603) (lf 1286289) (lf 1286289)) (node (lf 40136939708425) (lf 100062269489206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843297) (lf 1008926170010091610) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 972878683977744396) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138699) (lf 3424599) (lf 7453232293481722200100) (lf 1138699)) (node (lf 97318390243469) (lf 1035947767908483083) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 119853479051322) (lf 14966972619) (lf 14966972619)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 3473791) (lf 936859785516154954) (lf 1812111379)) (node (lf 1396180759362289686) (lf 7822284264148849655836) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610110881991) (lf 9150666030031676768320) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057660081) (lf 5682272789415183171592) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029725442067) (lf 1008906381418037302) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 8265006130714777223212) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 128649974808652) (lf 122610245066955) (lf 122610245066955)) (node (lf 958525) (lf 7969876220142187741192) (lf 958525) (lf 958525))) (node (node (lf 12013838499) (lf 1035937874786959432) (lf 12013838499) (lf 12013838499)) (node (lf 5973286921) (lf 8633977046484216512566) (lf 5973286921) (lf 5973286921)) (node (lf 15101272273) (lf 1117015860944076896) (lf 15101272273) (lf 15101272273)) (node (lf 3244315) (lf 6124994653782087483412) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 7453232284685629177876) (lf 90117)) (node (lf 12013887651) (lf 116553870311435) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 100062269636662) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181475939) (lf 9150666047623862812768) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3359067) (lf 882809991575666724) (lf 1155211)) (node (lf 1062946280693907596) (lf 1080983766665396314) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 1035951066443415610) (lf 1712209) (lf 1712209)) (node (lf 13355929156955920744490) (lf 1130525563401519142) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10403111059) (lf 774704907143184412) (lf 1071975470918910040) (lf 10403111059)) (node (lf 101717107859607) (lf 8633941003393546321948) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1035937872303718472) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818464107209818288) (lf 7305586267904576503816) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85232590957989897410068490) (lf 1080963973643681803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 7822320301741961707564) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956933029675162) (lf 1117021358502264908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 7969885227341442498568) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3522871) (lf 891813891356016662) (lf 1597575)) (node (lf 1035927981061849222) (lf 136348502523980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8486484158687564480566) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927719) (lf 1130488178260787212) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907278172292) (lf 3514795) (lf 972881984257458214) (lf 774704907278172292)) (node (lf 12819226791) (lf 1117015862219309152) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670280) (lf 8043681241621995257920) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7315742821) (lf 1130534360165761072) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295474325) (lf 1008892087766876188) (lf 7969930297422576746566) (lf 14295474325)) (node (lf 16711688377) (lf 1080949679992700956) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 8634040106774604464200) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635))) (node (node (lf 10537361557) (lf 6711361547) (lf 10537361557) (lf 10537361557)) (node (lf 954873085387358340) (lf 8634031084182186917932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 17248952513) (lf 828747003226963980) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 828755800259641370) (lf 2483200005)) (node (lf 58827831877675) (lf 1053958870366240852) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 981890277923356730) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 138001058545686) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 3457393) (lf 8191264189316566958122) (lf 1695883)) (node (lf 132503030833297) (lf 1117019159478976523) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 954868680830386240) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 1130517868967493702) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429905047) (lf 94563100622859) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 1008892085149630492) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 1117002666804543560) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 7305676339897124077576) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095707) (lf 963875882702389312) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 1053936877919043628) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025195679) (lf 8855446079352376918102) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211529) (lf 7305676342096147333132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3490125) (lf 972881983452151834) (lf 581639)) (node (lf 24741897609229) (lf 1053959967663112203) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 126450682921018) (lf 5302214727) (lf 5302214727)) (node (lf 991333) (lf 999883787524096026) (lf 991333) (lf 991333))) (node (node (lf 1187981) (lf 3375485) (lf 114361961480272) (lf 1187981)) (node (lf 12416606357) (lf 9150359765465805717532) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 9150566950839874437184) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974385) (lf 828739306377019400) (lf 1974385) (lf 1974385))) (node (node (lf 12416360585) (lf 864791193341919286) (lf 12416360585) (lf 12416360585)) (node (lf 12953575601) (lf 900814488306401324) (lf 12953575601) (lf 12953575601)) (node (lf 52232909840411) (lf 1117010363385823308) (lf 52232909840411) (lf 52232909840411)) (node (lf 1693419988264583256) (lf 1071957875511640072) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1581201) (lf 109960491532360) (lf 1581201) (lf 1581201)) (node (lf 48933166964745) (lf 8043645207327418089526) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457348688) (lf 1053962166686482522) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 972881982512627724) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 882809990501924884) (lf 548875)) (node (lf 6778363941) (lf 119852807847947) (lf 6778363941) (lf 6778363941)) (node (lf 119310502109321) (lf 8265096208204882935862) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007363) (lf 1080992560946430052) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3490139) (lf 7453277330577507614758) (lf 1155085)) (node (lf 3288719403) (lf 123154362826848) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 128649974808634) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900137643) (lf 1130512369530224682) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1220629) (lf 85771235573788) (lf 972886383914582086) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8043681221830785957916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 7896161336625625464904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958563) (lf 8191029983444245594120) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 105557411708939) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 9150485875051465343020) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 8486466160781729382484) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 8191264170624869285896) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1071957876451164182) (lf 1335443)) (node (lf 2617548809) (lf 963886877818667092) (lf 2617548809) (lf 2617548809)) (node (lf 129206509461699) (lf 1008906378800791606) (lf 129206509461699) (lf 129206509461699)) (node (lf 61029808136231) (lf 1130496974353940492) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 90119) (lf 3457381) (lf 7969885243834116915238) (lf 90119)) (node (lf 1450033) (lf 128652189450340) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 8633977051981774651456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194637) (lf 138002669437008) (lf 7584194637) (lf 7584194637))) (node (node (lf 10537312389) (lf 1053928081825431563) (lf 8781650092559614853200) (lf 10537312389)) (node (lf 33539064422427) (lf 954848889621086236) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438565960) (lf 981894676641169480) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371))) (node (node (lf 10537312397) (lf 128649974464523) (lf 10537312397) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 8486466138791496826924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 8191048000041778364428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8191120065332397817882) (lf 11074084997)) (node (lf 129204361732267) (lf 1117009265149542484) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 1116998268757737530) (lf 44535388872717) (lf 44535388872717)) (node (lf 6913040457) (lf 1130494776270176282) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433759) (lf 3424627) (lf 882806693846089776) (lf 1433759)) (node (lf 1080961229026328720) (lf 1117021358502264843) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 1130522267282505802) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237141) (lf 981879286095626284) (lf 1237141) (lf 1237141)) (node (lf 105565935550638) (lf 1080949679992897564) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101272277) (lf 9150639012831959007304) (lf 15101272277) (lf 15101272277)) (node (lf 7986798679) (lf 828759097586614280) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 1008911878976176192) (lf 14966841503) (lf 14966841503)) (node (lf 8486466154191170060422) (lf 9150620983040286703660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122610245099679) (lf 1080981565830103126) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 855780695619272716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3342673) (lf 8191291202118238208026) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1117010364392734806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 963886874261880890) (lf 7449731143) (lf 7449731143)) (node (lf 925769) (lf 1130512369127571492) (lf 925769) (lf 925769))) (node (node (lf 11879456905) (lf 3473789) (lf 891820490707484740) (lf 11879456905)) (node (lf 12349489300) (lf 864776894657544220) (lf 12349489300) (lf 12349489300)) (node (lf 52232775720983) (lf 9150593972437638709312) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856716849) (lf 7674476113383164837896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1777801) (lf 954863185889493046) (lf 1777801) (lf 1777801)) (node (lf 1153027620231119024) (lf 94564711350316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287955624935450) (lf 1117012562409111628) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 140754200477880) (lf 936853185225162760) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1008911880251736208) (lf 963880280748900424) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120437257) (lf 900819986133090358) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321433) (lf 9150621008329054142554) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 7969876222341210996748) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 7969885233938512265236) (lf 1106053)) (node (lf 1368103) (lf 6711509003) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 8043744286519220420662) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1053968771877191842) (lf 9150666050922397696102) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 891813892429758502) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1035951066443415563) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1080990361923141690) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 129207851638955) (lf 1130534359763107882) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1243039678521843716) (lf 954848888546885643) (lf 972891881472720976) (lf 1243039678521843716)) (node (lf 9076653868811560468630) (lf 8633977032190565351452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8486457146985404858440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 828747002958528520) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 5100748811) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 94564711497772) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869853) (lf 981901273710936148) (lf 6241869853) (lf 6241869853)) (node (lf 210014640652382) (lf 6051198665889813790732) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7674755344256643710998) (lf 1089541)) (node (lf 319497) (lf 1008922871206674443) (lf 319497) (lf 319497)) (node (lf 981897982089117834) (lf 1080963973644058678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805726941383) (lf 138001461116940) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3441003) (lf 104465954062378) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 136348502524004) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 981890277923455040) (lf 6107603027) (lf 6107603027)) (node (lf 7315497005) (lf 138001998397510) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1116978478555529244) (lf 1237015) (lf 1237015)) (node (lf 1414163272302936090) (lf 963856088875843612) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 123709622509781) (lf 1008916274405441608) (lf 123709622509781) (lf 123709622509781)) (node (lf 1126035161941164210) (lf 7305658325498614562824) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2080595991) (lf 136348502523962) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 8486484153190006341676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338139) (lf 9150666041026793046100) (lf 6510338139) (lf 6510338139)) (node (lf 3260675) (lf 855775198061051916) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 104465953931290) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1008923973335646294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1008916274136809530) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 925799) (lf 138001058578458) (lf 925799) (lf 925799))) (node (node (lf 1187857) (lf 3375481) (lf 972881984928546864) (lf 1187857)) (node (lf 1466419) (lf 1117024658312331376) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8486466149786613104704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 999913474338046032) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237129) (lf 1035922479140667403) (lf 1237129) (lf 1237129)) (node (lf 105015575691422) (lf 9150666010240467468316) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904298930377) (lf 116554944118860) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130775) (lf 7969786148149640167432) (lf 16712130775) (lf 16712130775))) (node (node (lf 1581215) (lf 1035933476740448320) (lf 1581215) (lf 1581215)) (node (lf 44535120453701) (lf 864791188308705334) (lf 44535120453701) (lf 44535120453701)) (node (lf 1008928926708908190) (lf 8855491115348650704982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 882806691430170636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490004101) (lf 3490133) (lf 6494001601647080685604) (lf 13490004101)) (node (lf 97318390292621) (lf 1008926172627337306) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 117654455763002) (lf 14966989007) (lf 14966989007)) (node (lf 59930565173291) (lf 101166210785318) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14027202705) (lf 3383707) (lf 972886383511928902) (lf 14027202705)) (node (lf 1499191) (lf 85768618328092) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1116998268758032448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107217) (lf 7231790284410349322248) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 981884783653765174) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 864785691555921964) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350171) (lf 1080987063388209228) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056427) (lf 7305793433487435923464) (lf 2056427) (lf 2056427))) (node (node (lf 3422904355) (lf 109957874253835) (lf 3422904355) (lf 3422904355)) (node (lf 5973352521) (lf 8265042165009354391606) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961617) (lf 1035951066443448416) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 8781559983183671934988) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 7231871356900223533078) (lf 1597573)) (node (lf 127005875298467) (lf 128649974611979) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8634040096878999814198) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 138001058430984) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 999900283486847014) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1080987063388209163) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353737) (lf 1117024657037197370) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224435015574619766954) (lf 1130512369932877872) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 117108525670547) (lf 963856091493089308) (lf 7969903274725300846660) (lf 117108525670547)) (node (lf 12953526455) (lf 981870486714155036) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 8043744296414825070664) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 7453178234893030866952) (lf 679987) (lf 679987))) (node (node (lf 10478164998020038606868) (lf 117657073008698) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111478853765) (lf 1116987273641558060) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241820749) (lf 1008922871475208276) (lf 6241820749) (lf 6241820749)) (node (lf 17249018097) (lf 855766401967898636) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7231871359099246788634) (lf 4630585349)) (node (lf 401417) (lf 116557561495636) (lf 401417) (lf 401417)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108016365720846534) (lf 138001461182484) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 3162479) (lf 999900283755282474) (lf 1433745)) (node (lf 106114751783085) (lf 1053968765970890854) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1116998268757835840) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 138003609010270) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 819749699509993516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 981870487385358364) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 9150593976835685220424) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 8191102041038283653128) (lf 2023543) (lf 2023543))) (node (node (lf 1302679) (lf 105562445021248) (lf 1302679) (lf 1302679)) (node (lf 127007486189767) (lf 8634085127377715462188) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087583) (lf 8855419057754612645974) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 7674593209172499939340) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 972878684917268506) (lf 7231862348606289805445)) (node (lf 1417261) (lf 117657073123414) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1117002666804314170) (lf 5436465227) (lf 5436465227)) (node (lf 8121098341) (lf 909811794976522266) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288473609) (lf 3506553) (lf 7969930285327948841008) (lf 3288473609)) (node (lf 1466515) (lf 8043555121041219354652) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 981890278594658368) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 5534653800828964536328) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563860617) (lf 1116987273641295883) (lf 14563860617) (lf 14563860617)) (node (lf 175926223011888) (lf 8043600165833586163756) (lf 175926223011888) (lf 175926223011888)) (node (lf 9150593986187843240136) (lf 1117009263874179148) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577650871) (lf 909828288926007304) (lf 16577650871) (lf 16577650871))) (node (node (lf 1581213) (lf 1080969473014235200) (lf 1581213) (lf 1581213)) (node (lf 48933703852103) (lf 1116992771199549494) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332690051161) (lf 8486511200076538052698) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260687) (lf 882809989965053964) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106507) (lf 3490135) (lf 828755800930730020) (lf 106507)) (node (lf 130304007577765) (lf 1035947770391609434) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1035947767908483130) (lf 16040714443) (lf 16040714443)) (node (lf 58830516477995) (lf 1130512369261789222) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812127763) (lf 3506559) (lf 972888582535184458) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 7896071240443822080028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 954873077803089992) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419117745) (lf 6272568599774962565128) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738724379) (lf 100062269456395) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 864785693166534700) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 131948912345164) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 8191237149027105013768) (lf 893021) (lf 893021))) (node (node (lf 15235063971) (lf 1053952271081603083) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 9150485880549023481910) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248821457) (lf 8855473106447699329120) (lf 17248821457) (lf 17248821457)) (node (lf 3277083) (lf 855768601528057876) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 104465953882132) (lf 155653)) (node (lf 15235113123) (lf 116557561364556) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 1035927976699068470) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778806339) (lf 1053968763756265572) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3391835) (lf 828755801064947750) (lf 1269899)) (node (lf 1062944631225090188) (lf 1117012563415990362) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1080987063388209210) (lf 53331750395977) (lf 53331750395977)) (node (lf 13355938164155175485482) (lf 1130500274902138922) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013756563) (lf 819740897712504843) (lf 1071978769453793374) (lf 12013756563)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1053952271081635912) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731607728) (lf 7453160220494521352200) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194837147) (lf 1116992772206690358) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 8265042159511796252716) (lf 15235342531) (lf 15235342531)) (node (lf 9224371956933029609626) (lf 1117024657037197388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056429) (lf 8191246156226359771144) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204363) (lf 3359035) (lf 909828289865531414) (lf 1204363)) (node (lf 1035927981531652230) (lf 136347495530507) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8634058111277509328950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 1130493675819008012) (lf 6912794663) (lf 6912794663))) (node (node (lf 139275) (lf 3375461) (lf 7674728331454972461094) (lf 139275)) (node (lf 16040452263) (lf 126450683117579) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 8265042170506912530496) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315742797) (lf 16845881528) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220741) (lf 85768618082315) (lf 8191291228506517274698) (lf 1220741)) (node (lf 2039993) (lf 1116978477548535836) (lf 2039993) (lf 2039993)) (node (lf 66526963769429) (lf 8855401035659521736776) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 828752500516749320) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 9328951354) (lf 10537361549) (lf 10537361549)) (node (lf 116561454579844) (lf 9150539918246993887276) (lf 116561454579844) (lf 116561454579844)) (node (lf 14832853149) (lf 1035944469373681748) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 855768600991186956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 855777398023864346) (lf 4630683653)) (node (lf 58827831894059) (lf 1080980468130512980) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1008911876090232890) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 138001461198870) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3482023) (lf 8191291210914331230250) (lf 1302663)) (node (lf 132504104607889) (lf 1117019160754192486) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 8486457142587358347328) (lf 14698569923) (lf 14698569923)) (node (lf 7449960551) (lf 1130525565549002822) (lf 7449960551) (lf 7449960551))) (node (node (lf 118209782145171) (lf 94567328743468) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 9150593952646429409308) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711885015) (lf 8634112164368642523208) (lf 16711885015) (lf 16711885015)) (node (lf 974951) (lf 7453250292487068925960) (lf 974951) (lf 974951))) (node (node (lf 14966579355) (lf 981890277923356683) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 1080958476085919788) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3178833) (lf 1071961175254482970) (lf 1122439)) (node (lf 59926403964941) (lf 1053959969877868630) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 128649974612026) (lf 6375989323) (lf 6375989323)) (node (lf 827465) (lf 1130534358689366042) (lf 827465) (lf 827465))) (node (node (lf 11879456909) (lf 3391869) (lf 118760007991384) (lf 11879456909)) (node (lf 12013838485) (lf 7379517370382741323804) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573102740) (lf 1008911876358930496) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7584211053) (lf 855760904141242376) (lf 7584211053) (lf 7584211053))) (node (node (lf 14563844233) (lf 900819990092513334) (lf 14563844233) (lf 14563844233)) (node (lf 17248559295) (lf 94563100737580) (lf 17248559295) (lf 17248559295)) (node (lf 50033349713947) (lf 1008926169741606988) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956299993) (lf 882809989696618504) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1843345) (lf 954873081225707592) (lf 1843345) (lf 1843345)) (node (lf 4899528713) (lf 8265006136212335362102) (lf 4899528713) (lf 4899528713)) (node (lf 1585320401323098192) (lf 1080983764853358682) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227925) (lf 999903580276899852) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 909831588266197012) (lf 548883)) (node (lf 11611185315) (lf 119856096297036) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013001) (lf 954863183272247350) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007331) (lf 1117021358502264932) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3539291) (lf 7969786164642314584102) (lf 42334217805837)) (node (lf 7449485359) (lf 123152013983755) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 131948912345146) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411962059) (lf 1130514568553513002) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1243008891726479364) (lf 864776894657298443) (lf 999907981678854214) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 8265042150715703230492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8043735289215570313288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 8781325793804024987656) (lf 958547) (lf 958547))) (node (node (lf 981871590655615114) (lf 105562444922938) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 954857684640301100) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321755) (lf 8855401042256591503444) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 7969930263337716285448) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597587) (lf 3506491) (lf 999903580947988502) (lf 1597587)) (node (lf 319525) (lf 981901273039798283) (lf 319525) (lf 319525)) (node (lf 129207314800843) (lf 9150593966940080570422) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143526599) (lf 1130500272888872972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3506533) (lf 7969930279830390702118) (lf 253963)) (node (lf 4362477615) (lf 131950455947364) (lf 4362477615) (lf 4362477615)) (node (lf 1080987069898621072) (lf 8855337980866691924032) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584194605) (lf 138003608961118) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670533) (lf 1053928084040663068) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 9150539909450900865052) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495457864) (lf 8486484168583169130568) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 14832345229) (lf 128652189450298) (lf 14832345229) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 9150548925446248644652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1008927827197329564) (lf 9150621005030519259220) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8781415875692177211418) (lf 13221568645)) (node (lf 129204227498147) (lf 981902375571374166) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132727140365) (lf 109956263641146) (lf 51132727140365) (lf 51132727140365)) (node (lf 843877) (lf 765696606900404250) (lf 843877) (lf 843877))) (node (node (lf 1695903) (lf 3506547) (lf 909828291610361904) (lf 1695903)) (node (lf 8855301943827497320592) (lf 1117021359777448042) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 46734814781461) (lf 8043744292016778559552) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090831) (lf 999910175803162698) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659209) (lf 1008900880973791243) (lf 10134659209) (lf 10134659209)) (node (lf 105565935550622) (lf 1116978477548732444) (lf 105565935550622) (lf 105565935550622)) (node (lf 136903762026697) (lf 9150666034429723279432) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798647) (lf 7231916385199915925512) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302685) (lf 105559827677195) (lf 1302685) (lf 1302685)) (node (lf 8486466157489772093574) (lf 8855491092258906521644) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1008928926708973774) (lf 1117010363385938006) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195149) (lf 7674638245168773726220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8781587012478017601562) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 1117010363385823243) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449862223) (lf 1008922871206674490) (lf 7449862223) (lf 7449862223)) (node (lf 991305) (lf 1130514568150859812) (lf 991305) (lf 991305))) (node (node (lf 14026940553) (lf 3506557) (lf 936856486981271620) (lf 14026940553)) (node (lf 101167016476820) (lf 900805692213379100) (lf 101167016476820) (lf 101167016476820)) (node (lf 48934106488855) (lf 1035933474257403968) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 7969624018563054534664) (lf 7584194641) (lf 7584194641))) (node (node (lf 1777849) (lf 963870384875814966) (lf 1777849) (lf 1777849)) (node (lf 1597507) (lf 1035922479140782124) (lf 1597507) (lf 1597507)) (node (lf 12765561280206010400794) (lf 123152013983820) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315055288) (lf 972881982244192264) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1335331) (lf 1008916276754251848) (lf 1335331) (lf 1335331)) (node (lf 5973286981) (lf 7822320307239519846454) (lf 5973286981) (lf 5973286981)) (node (lf 141302345490641) (lf 8855491117547673960538) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211543) (lf 7453376395475658784780) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 6125012669280108625942) (lf 1138821)) (node (lf 3691307043) (lf 9328951372) (lf 3691307043) (lf 3691307043)) (node (lf 972888033719779464) (lf 8265105215404137693238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693667) (lf 9150666053121420951658) (lf 7315693667) (lf 7315693667))) (node (node (lf 81000834017453136196747268) (lf 3277151) (lf 909828290939273254) (lf 81000834017453136196747268)) (node (lf 11879702699) (lf 1035951068926492768) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1117019159478976570) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224444023324234498250) (lf 138001058758704) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1220755) (lf 954848892238331932) (lf 999917877283504216) (lf 1220755)) (node (lf 12953526455) (lf 8855337961075482624028) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 8634031099575349706824) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 855768600722751496) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 9328754746) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1035922479140929580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 8486484175180238897236) (lf 6510321749) (lf 6510321749)) (node (lf 25636552814) (lf 6124985642184786214924) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 872488965) (lf 3408193) (lf 6272640667264605274138) (lf 872488965)) (node (lf 3288637449) (lf 1008922874092453972) (lf 3288637449) (lf 3288637449)) (node (lf 1053955576127045770) (lf 1116992771199893558) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805726941351) (lf 1130512367516958732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3457387) (lf 909828291207708714) (lf 1187979)) (node (lf 4362477585) (lf 136347495727115) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 1008911876090331200) (lf 6107619411) (lf 6107619411)) (node (lf 16175177963) (lf 138002266832970) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256632915856606773254) (lf 1116978477548142603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584825526706189451290) (lf 8486466129995403804700) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441764553) (lf 8486511190180933402696) (lf 119311441764553) (lf 119311441764553)) (node (lf 991349) (lf 7453232278088559411208) (lf 991349) (lf 991349))) (node (node (lf 6375596059) (lf 136347495383051) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 8855419034664868462636) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338135) (lf 981902373222563926) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 882806692369694746) (lf 11074183301)) (node (lf 1053937981860438154) (lf 1008923970718318603) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939107644646129676) (lf 109957874253882) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121016393) (lf 138001461231642) (lf 8121016393) (lf 8121016393))) (node (node (lf 1140957193) (lf 3408249) (lf 7674728336952530599984) (lf 1140957193)) (node (lf 3959873587) (lf 774704901707366428) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 8855401031261475225664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131407411994831) (lf 1130525566756962392) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1515671) (lf 1035922481624170540) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 819749694074175532) (lf 1581121) (lf 1581121)) (node (lf 15101272265) (lf 1035944469373550668) (lf 15101272265) (lf 15101272265)) (node (lf 16712130743) (lf 104465953783816) (lf 16712130743) (lf 16712130743))) (node (node (lf 1843359) (lf 1053947873035026443) (lf 1843359) (lf 1843359)) (node (lf 48933166964805) (lf 900819985864540214) (lf 48933166964805) (lf 48933166964805)) (node (lf 1008928926440472734) (lf 9150639020528540401750) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162383) (lf 909828289194442764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490069641) (lf 3359063) (lf 828753601907441700) (lf 13490069641)) (node (lf 95119232770189) (lf 119853479051275) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1035945568885194810) (lf 16040730831) (lf 16040730831)) (node (lf 59930564976683) (lf 138001058676774) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1204243) (lf 3408255) (lf 999907981276201030) (lf 1204243)) (node (lf 30239992635415) (lf 1116978477548388380) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 9150620994035402981440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363537) (lf 7305577260705321746440) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 32437673631771) (lf 1008906381149601846) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570650179) (lf 7822284272944942678060) (lf 5570650179) (lf 5570650179)) (node (lf 121510733439179) (lf 1117015860944044108) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056411) (lf 7453367386077380771848) (lf 2056411) (lf 2056411))) (node (node (lf 11208532131) (lf 1035937874518523976) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 900819987743703094) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101305041) (lf 1053965465221365856) (lf 15101305041) (lf 15101305041)) (node (lf 3162395) (lf 8781587004781436207116) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 7453232285785140805654) (lf 1138823)) (node (lf 127005875364007) (lf 128652189450316) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9150548930943806783542) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892455) (lf 138001461084168) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3408225) (lf 1071957877524906022) (lf 702640716170477700)) (node (lf 11745452199) (lf 1080987065200279648) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 900825483691229248) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224444022773874507946) (lf 1130514568956166192) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14295408787) (lf 981870486713761803) (lf 8191264203610218119236) (lf 14295408787)) (node (lf 136902151184567) (lf 1008892084881031196) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 13651122103079349665842) (lf 7969687068957837836296) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10478164998020038606860) (lf 119852807700491) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 116561655931074) (lf 8043735273822407524396) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241820701) (lf 8486511196778003169364) (lf 6241820701) (lf 6241820701)) (node (lf 17249018081) (lf 6125012663782550487052) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 7305658335394219212826) (lf 1409392645)) (node (lf 1400875) (lf 1035944471588290644) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 900825483422728250) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720846502) (lf 1130494776001740822) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 3285391) (lf 909831589742592042) (lf 1695889)) (node (lf 132503030849709) (lf 1080990361923141643) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929895) (lf 130854635348078) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12282159251) (lf 94561892663307) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 8486484144393913319452) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930391) (lf 1035937872303915080) (lf 136904298930391) (lf 136904298930391)) (node (lf 991351) (lf 828755799051681800) (lf 991351) (lf 991351))) (node (node (lf 1564831) (lf 954868679756480523) (lf 1564831) (lf 1564831)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 9150566962934502342742) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3260747) (lf 999900282681540634) (lf 73735)) (node (lf 26941055131685) (lf 1035945571099918422) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 116553870311482) (lf 5436465223) (lf 5436465223)) (node (lf 7584129097) (lf 1130514567479771162) (lf 7584129097) (lf 7584129097))) (node (node (lf 5435957257) (lf 3539321) (lf 107764891713604) (lf 5435957257)) (node (lf 12282388643) (lf 774704904525938716) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 8486484164185122619456) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913600174) (lf 6124949611188743929864) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220745) (lf 1116987274916986924) (lf 1220745) (lf 1220745)) (node (lf 175926223011888) (lf 819749696892747820) (lf 175926223011888) (lf 175926223011888)) (node (lf 1794139) (lf 981902372551442508) (lf 1794139) (lf 1794139)) (node (lf 1117028512710705334) (lf 936849886690279432) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843357) (lf 1116998268757737483) (lf 1843357) (lf 1843357)) (node (lf 5436416071) (lf 7379562420672666271798) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018385) (lf 8855446081551400173658) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 891817189219811340) (lf 3293455) (lf 3293455)))) (node (node (node (lf 221195) (lf 3178841) (lf 828759099465662500) (lf 221195)) (node (lf 130304007577741) (lf 1053962166686400523) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1053962166686400570) (lf 14966972615) (lf 14966972615)) (node (lf 13355938164705535475786) (lf 1130514568285077542) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10403094675) (lf 3539327) (lf 972891881070067792) (lf 10403094675)) (node (lf 105015777091763) (lf 8043645193033766928412) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 981894675969966152) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011731837136) (lf 6493929528659879837704) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 50031738740763) (lf 100064887078966) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 8633941012189639344172) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 136347495727180) (lf 122610245001371) (lf 122610245001371)) (node (lf 892989) (lf 8781532959386884407304) (lf 892989) (lf 892989))) (node (node (lf 11476983971) (lf 1080973871060746312) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 954863182198439990) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005191888) (lf 9150621011627589025888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375389) (lf 6272640663966070390804) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 936849887495585812) (lf 548869)) (node (lf 8338730055520019054755) (lf 117653516156939) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013061) (lf 1116992771199696950) (lf 119311039013061) (lf 119311039013061)) (node (lf 7181492323) (lf 1080990361923141732) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3440987) (lf 855777398829170726) (lf 1400971)) (node (lf 1062946280693858444) (lf 1117012562409111563) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 1117015860944044090) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407546245347) (lf 138001058709546) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161240211) (lf 819740903416971292) (lf 972885284402954308) (lf 14161240211)) (node (lf 105015642742935) (lf 900805692481929244) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1080973869248512072) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153054011597390000) (lf 7674521149379438624776) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407060603027) (lf 1116992771199516683) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 900814490185564204) (lf 14161633475) (lf 14161633475)) (node (lf 9224362949183415074970) (lf 8265105231896812109908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056413) (lf 8781541966586139164680) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1335435) (lf 3391803) (lf 936849887629803542) (lf 1335435)) (node (lf 8486322024707295297670) (lf 136348770959436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 8855419040162426601526) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61029808365607) (lf 747674511809495052) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253969) (lf 3391845) (lf 7969876236634862157862) (lf 253969)) (node (lf 16040583343) (lf 126453166162020) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 900825485301841984) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315742765) (lf 138001998348358) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295408773) (lf 85771235917852) (lf 8781587038866296668234) (lf 14295408773)) (node (lf 16711688377) (lf 8043735265026314502172) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 9150548940839411433544) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 855774098280972296) (lf 2056419) (lf 2056419))) (node (node (lf 14832345243) (lf 126450682773515) (lf 14832345243) (lf 14832345243)) (node (lf 116561655931012) (lf 8043744281021662281772) (lf 116561655931012) (lf 116561655931012)) (node (lf 15101305045) (lf 1080980466318475348) (lf 15101305045) (lf 15101305045)) (node (lf 1157561459784024256) (lf 7453178237092054122508) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7674611231267590848538) (lf 9463472261)) (node (lf 58827831861283) (lf 1117009264881107028) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132458688525) (lf 105559827677242) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584145509) (lf 1130514567211335702) (lf 7584145509) (lf 7584145509))) (node (node (lf 1433735) (lf 3359091) (lf 8781650071668893925418) (lf 1433735)) (node (lf 864788446912544912) (lf 1080992560946429963) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 8634031095177303195712) (lf 14698569875) (lf 14698569875)) (node (lf 7449960527) (lf 1130534361642156102) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782210711) (lf 954857688331354156) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 1035913683048103964) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622493385) (lf 8855473093253559795784) (lf 123709622493385) (lf 123709622493385)) (node (lf 974935) (lf 7674611221371986198536) (lf 974935) (lf 974935))) (node (node (lf 12819095703) (lf 981890281211904064) (lf 12819095703) (lf 12819095703)) (node (lf 7896134315035445444742) (lf 1116987273641754668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025162911) (lf 1035945568885309526) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3211601) (lf 7674755346455666966554) (lf 1237127)) (node (lf 26941055082509) (lf 1080981565829988363) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 131948912148538) (lf 7449731147) (lf 7449731147)) (node (lf 8121098313) (lf 1130494776941264932) (lf 8121098313) (lf 8121098313))) (node (node (lf 14026940557) (lf 3416479) (lf 122058542874718) (lf 14026940557)) (node (lf 12416491669) (lf 8043600157037493141532) (lf 12416491669) (lf 12416491669)) (node (lf 1761367) (lf 8486511185782886891584) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 7231754255613330292744) (lf 7584211025) (lf 7584211025))) (node (node (lf 14564139157) (lf 900819990360948790) (lf 14564139157) (lf 14564139157)) (node (lf 12953526449) (lf 954857684640153644) (lf 12953526449) (lf 12953526449)) (node (lf 12765570287955625001034) (lf 119853479051340) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956054201) (lf 891817188951375880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1843393) (lf 954873077803057163) (lf 1843393) (lf 1843393)) (node (lf 48933703852101) (lf 864791190724673590) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025212113) (lf 1117012562409193562) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277077) (lf 1071961174314958860) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 972881983049498644) (lf 548899)) (node (lf 11611185285) (lf 123151745384459) (lf 11611185285) (lf 11611185285)) (node (lf 972891882211819716) (lf 8486457137089800208438) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15772442819) (lf 1117024657037197412) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3162463) (lf 104465954029606) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 123154631262304) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 136347495727162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411962027) (lf 1130517867088445482) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182981046450943836164) (lf 864776899690758172) (lf 972888582937837642) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 900805694092541980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 8265096218100487585864) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 6125012661583527231496) (lf 958515) (lf 958515))) (node (node (lf 981870491076804746) (lf 109960223064122) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55530505183301) (lf 981879282807177260) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869909) (lf 9150548947436481200212) (lf 6241869909) (lf 6241869909)) (node (lf 140754267504860) (lf 8191327221019652587528) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1597603) (lf 3522875) (lf 7453367393773962166294) (lf 1597603)) (node (lf 3288653833) (lf 981901276328181844) (lf 3288653833) (lf 3288653833)) (node (lf 129207314768067) (lf 1035927976699265078) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526567) (lf 101164465954828) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3359083) (lf 8191291208715307974694) (lf 385035)) (node (lf 4362477613) (lf 131948912345099) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 138004682702958) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295474325) (lf 1080949679992307723) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001642) (lf 8043744272225569259548) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12691900407449987498056) (lf 8855419050058031251528) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1859763) (lf 855775197792616456) (lf 1859763) (lf 1859763))) (node (node (lf 990878240020267148) (lf 131948912001035) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 8265123224305089069100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826911) (lf 8855491114249139077204) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 6494001588452941152268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7674638252865355120666) (lf 10000375941)) (node (lf 129204361715875) (lf 981902372551442443) (lf 129204361715875) (lf 129204361715875)) (node (lf 59928551661581) (lf 954873077803057210) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121098343) (lf 1130496975293464602) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 3539315) (lf 936849889374634032) (lf 1695919)) (node (lf 1080969475564880016) (lf 1117024658043895920) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 8265105220901695832128) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 1130525565817438282) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416376981) (lf 1008900883859898412) (lf 12416376981) (lf 12416376981)) (node (lf 105565935485086) (lf 9150620974244193681436) (lf 105565935485086) (lf 105565935485086)) (node (lf 14564368585) (lf 981901273039798348) (lf 14564368585) (lf 14564368585)) (node (lf 7986667575) (lf 7453277314084833198088) (lf 7986667575) (lf 7986667575))) (node (node (lf 12953313437) (lf 105562445217856) (lf 12953313437) (lf 12953313437)) (node (lf 8486466157489704943750) (lf 9150638997438796218412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8265145767599913156766) (lf 8855473100950141190230) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244301) (lf 8781442889593360089100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3391829) (lf 8781650062872800903194) (lf 4899086345)) (node (lf 90673421238059478307602444) (lf 1117010364661170262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 1117009263874179130) (lf 14027448523) (lf 14027448523)) (node (lf 1925227) (lf 1130496976098770982) (lf 1925227) (lf 1925227))) (node (node (lf 1450129) (lf 3539325) (lf 972885284000301124) (lf 1450129)) (node (lf 11946721428) (lf 963856087936090140) (lf 11946721428) (lf 11946721428)) (node (lf 52232641470487) (lf 1053947873035321408) (lf 52232641470487) (lf 52232641470487)) (node (lf 7583965233) (lf 5534689829625983565832) (lf 7583965233) (lf 7583965233))) (node (node (lf 14564139145) (lf 963870385144250422) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 1116987273641410604) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287405265141786) (lf 1035951066443415628) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905708208312) (lf 999903580008464392) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2885984291) (lf 1008916274136809483) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 7896107283534492270646) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321425) (lf 9150639022727563657306) (lf 15101321425) (lf 15101321425)) (node (lf 3227927) (lf 7674755338759085572108) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 828753600967917590) (lf 1204357)) (node (lf 6912663591) (lf 126450682920971) (lf 6912663591) (lf 6912663591)) (node (lf 972891882211819656) (lf 963870382527004726) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 6778806341) (lf 16845881461) (lf 6778806341) (lf 6778806341))) (node (node (lf 95118293082253) (lf 3318163) (lf 936849888703545382) (lf 95118293082253)) (node (lf 11879702695) (lf 1053965465221333003) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595529) (lf 1080992560946430010) (lf 132505178595529) (lf 132505178595529)) (node (lf 9224444023324234498218) (lf 138001461411888) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 7674737355146901635140) (lf 14295408787)) (node (lf 1515703) (lf 9150485866255372320796) (lf 1515703) (lf 1515703)) (node (lf 53332287348821) (lf 8855392028460266979400) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 7231817306008113594376) (lf 811091) (lf 811091))) (node (node (lf 33537051025421) (lf 116553870163979) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115941660810297348) (lf 1053936877918847020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321741) (lf 8855419056655101018196) (lf 6510321741) (lf 6510321741)) (node (lf 25636552798) (lf 828743704692031500) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 828753601236353050) (lf 1409359877)) (node (lf 401445) (lf 116557293060180) (lf 401445) (lf 401445)) (node (lf 1053962173398212746) (lf 9150620988537844842550) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407143297191) (lf 1130514566540247052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3506539) (lf 936849888971980842) (lf 1187975)) (node (lf 7583834161) (lf 136348770959460) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 105559827775552) (lf 14430150867) (lf 14430150867)) (node (lf 15906726061) (lf 138002669486160) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777031044682629126) (lf 1116978478823964700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 9150548916650155622428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043093) (lf 8634085142770878251080) (lf 136903762043093) (lf 136903762043093)) (node (lf 958565) (lf 7674593206973476683784) (lf 958565) (lf 958565))) (node (node (lf 6375596055) (lf 136348770959418) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 9150566939844758159404) (lf 127007083520195) (lf 127007083520195)) (node (lf 6376087639) (lf 8486484176279750525014) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 7305658327697637818380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 909828290133966874) (lf 13221666949)) (node (lf 1053936882281627786) (lf 1008923973604081750) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 1035937872303685690) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 991335) (lf 1130511268944838682) (lf 991335) (lf 991335))) (node (node (lf 3288473613) (lf 3424633) (lf 7969876242132420296752) (lf 3288473613)) (node (lf 1499315) (lf 7084324429206577840156) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400518164) (lf 9150548936441364922432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994799) (lf 1130534363252768862) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1777815) (lf 1053936880133685292) (lf 1777815) (lf 1777815)) (node (lf 175926223011888) (lf 7084369473998944649260) (lf 175926223011888) (lf 175926223011888)) (node (lf 16711950553) (lf 1053958868151468108) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 882806691161735176) (lf 16577781975) (lf 16577781975))) (node (node (lf 15101075615) (lf 1053947875249963072) (lf 15101075615) (lf 15101075615)) (node (lf 4899528773) (lf 981884780365168694) (lf 4899528773) (lf 4899528773)) (node (lf 1004422578034032798) (lf 9150666042126304673878) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211535) (lf 936849886958714892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900799099506311300) (lf 3408215) (lf 7305658340891777351716) (lf 900799099506311300)) (node (lf 130303739125901) (lf 119856096378970) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1117010363385823290) (lf 13893198023) (lf 13893198023)) (node (lf 61030076801099) (lf 138001461329958) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 3441023) (lf 1071965575314260038) (lf 1543675923)) (node (lf 1396180759362289702) (lf 7379562406379015110684) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 119311441748167) (lf 9150639008433912496192) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 7969660047360073564168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 32437539397651) (lf 1008906378532012043) (lf 32437539397651) (lf 32437539397651)) (node (lf 6644392003) (lf 8043645201829859950636) (lf 6644392003) (lf 6644392003)) (node (lf 121510733373595) (lf 126450683117644) (lf 121510733373595) (lf 121510733373595)) (node (lf 958573) (lf 7674728314962298044424) (lf 958573) (lf 958573))) (node (node (lf 11476967587) (lf 1035937872303685643) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 8486403093894271664182) (lf 5436416009) (lf 5436416009)) (node (lf 141302345441489) (lf 1080987063388242016) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195163) (lf 8781623033578455236620) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 7674593214670058078230) (lf 1204359)) (node (lf 819750800901554310) (lf 131948912148491) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 8265123229802647207990) (lf 50032947060803) (lf 50032947060803)) (node (lf 6913024039) (lf 1130512367248523272) (lf 6913024039) (lf 6913024039))) (node (node (lf 774698310208405636) (lf 3440993) (lf 891817190964641830) (lf 774698310208405636)) (node (lf 12819226795) (lf 1117015861950873696) (lf 12819226795) (lf 12819226795)) (node (lf 132505178546321) (lf 7822320312737077985344) (lf 132505178546321) (lf 132505178546321)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 981870490002604060) (lf 7969930296323065118788) (lf 10537312389)) (node (lf 16711622839) (lf 85768618475548) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 963880278131654728) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 8781343808202534502408) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 119856096297018) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954873085387358340) (lf 8265096202707324796972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6241755165) (lf 8634085149367948017748) (lf 6241755165) (lf 6241755165)) (node (lf 17249018049) (lf 6272586616372495335436) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7453232287984164061210) (lf 2483134469)) (node (lf 32438613270563) (lf 1035944469373550603) (lf 32438613270563) (lf 32438613270563)) (node (lf 51132727140427) (lf 105558217064506) (lf 51132727140427) (lf 51132727140427)) (node (lf 1071983720075411622) (lf 1130496975025029142) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 3309935) (lf 936853187506864170) (lf 1302667)) (node (lf 132504104607919) (lf 1080990363735162982) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 8043735284817523802176) (lf 14698602707) (lf 14698602707)) (node (lf 7584211051) (lf 138004682752110) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429642899) (lf 94567328596012) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 8855419025868775440412) (lf 4362575917) (lf 4362575917)) (node (lf 15101272279) (lf 1053952271081832520) (lf 15101272279) (lf 15101272279)) (node (lf 8121147495) (lf 855777396815904776) (lf 8121147495) (lf 8121147495))) (node (node (lf 1826975) (lf 954868683447631936) (lf 1826975) (lf 1826975)) (node (lf 118211393151171) (lf 9150593961442522431532) (lf 118211393151171) (lf 118211393151171)) (node (lf 105784551419033653416149022) (lf 1008923970986836054) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 855777397084340236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3375437) (lf 909831588668850202) (lf 188423)) (node (lf 26941055131661) (lf 1035945568885194763) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 123151745384506) (lf 6376005711) (lf 6376005711)) (node (lf 925797) (lf 936833392740794394) (lf 925797) (lf 925797))) (node (node (lf 5436219409) (lf 3187075) (lf 108864403341382) (lf 5436219409)) (node (lf 12282388627) (lf 8486276978811053899804) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217428) (lf 8634058116775067467840) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1080995317645164718) (lf 6272523563778688778248) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1515669) (lf 100059450884107) (lf 1515669) (lf 1515669)) (node (lf 106115691389105) (lf 9150404810258172526636) (lf 106115691389105) (lf 106115691389105)) (node (lf 51133398212635) (lf 117654455763020) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 972878683709308936) (lf 2039929) (lf 2039929))) (node (node (lf 15100780689) (lf 1116998270033264704) (lf 15100780689) (lf 15100780689)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 9150593986731289870426) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 909831587729326092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 352267) (lf 3277145) (lf 855780697229885476) (lf 352267)) (node (lf 130303739076749) (lf 1053962168901124186) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1117012562409111610) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164705535475754) (lf 1130517866820010022) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 12013707411) (lf 105562444922887) (lf 999913478834339920) (lf 12013707411)) (node (lf 105015777091751) (lf 8265006121918684200988) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1008916274136842312) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837104) (lf 855766401699463176) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85231410240267290920763402) (lf 1035927979182309430) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 9150449846254446313516) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 1117019159478976588) (lf 120410684874907) (lf 120410684874907)) (node (lf 761917) (lf 7453376393276635529224) (lf 761917) (lf 761917))) (node (node (lf 12013854883) (lf 1117002667811340360) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 981884780365316150) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859683) (lf 8855491120846208843872) (lf 1859683) (lf 1859683)) (node (lf 3473693) (lf 828753600833699860) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p35931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38f492e805f1d5e498c14680b30fb21ec43f7836106960bcc09a52638eea1dcc233846b1cfa466473d526180be02cc40d813a9c33036c0b48e18a4bb03d407d925ca4bf23cc412525da422392a92dc0cd06a549663ba877324af022421b525589d636e2929c72b0e3e06f4909830f06a5494673e862b1d81455647087cc918f1c743c09155118d493e9258796a49b1cd48ee924b8f024554478524980a2026a923c8e1101938c623e8e30a48b1dcc35f8c90a487011c02481aea41711bc905524188ce11ac760523f8f6248ee3ec80b2a46702cc1d687d924332344427520b81061dd43b98436a4030dcc27883b29c631dd471851fda3d60a7c721c02b04b12ef61798bbd069538c628285d6977b0d8474a48198cf20dcc2b184288f6f021490042b98f6e488490591fd05723a1a3d5c0f501f6484472742b9a4663abc3db91fd24420a8c0de834f06a60bcc1838e311c8601a490c81b301f6017c06b825f06aa0a4403f923b177a034422c80b30faa1f643d587b110321fbc15c813b0dd63aac23984711d5a13c47534bbd8f0a1e0c3ba80bd01e207a43818eab0ba61bac7568bb50b662ef291dc7730112255c33c8ea8a4331cac729921903460baa919d1fd1d2948be044922d88de03428fec2a324251ede1518069245e07d491981bd0f6d1ed63da80b29c4323443f7481b8fde23443ec47b58f6a1f6a3dbc2a301c648bc0fa8051010648b40348eaf069e0d4c0688355060e48948fe825b247a088491f8e9508b201a4393871f0c7611c41dd80771c86017c11d828d2476388405986eb0fba0ae43db881aa47f390c0d98e52a47b01f403f8e4ea477037c06d8e20a3fb1cac8fe82eaa46339440d98e40a3fb020c0d591fc8fd7237c3f5522fa45e0a8c034872b2462087a91cc0b323ff47fc3e0523789e204ea91ac2a300d248ce17f821e8ff722f43fd522f8e5648bc918c2ff05d148be00c87850546020c916828123e6027a916c77303fa0962915c3fb07411fc61af82ff06951ed63da87f1026948a60d98134a44f0a8c1875225834a4862911c8e10fed48863c2877305060a1c043829f03ee096290fc8df1095487647087d6a43706f414c8363069d48663ba9217810a06328fbc72b0e3e019c034830f23ed485605c82c6a42706f41b0834ea423070c8f5520f91c21f8a757d20f06423aba907c34b062e3aba905c773010e482a403c7b7100d483647388b0a4031dd4900520b853e0952904c301240f0d841a552058f9e1ec43f2810ca4070214900c103032147fe46f87d4a3fb013c04d51fb8eea1dcc234846523f33b1c8cc8ed0a3ef03140638352a3eb14fc28651f3817202ec1a951f180d20a8c8f7c1f5043d47b618c876a918701a415181f504411eee3dd88c2a2cb01348b251eb8eea47a60428190869b11f42eb434b869a032c1a551e78ee60a9c3708823819a0d3a3dec7bd1045479629b876c840307fc1008732a3c720cc1ac51e182860c3a8efc17b0335477639e8796a34f469c41251db81e207aa8ecc2d705d546e63c085e3237223928ebc75506321db28eac7550f3e0c743b651d390760d628e8c79b0ed1473e8c280308f7f1efc41951cd856e2f128e5c1f700a208428e4c4b70a6e46ca8e3c7490f2d471625b91b4a3870d6417c91c190662076479881ca37f033c2ea51bd864a0baa8ddc5df10de46e6473889ca36f12dc29c91b58b5646ce09184dea3630c8409482eaa35f1cd43b151ad8ea615143cf83230ed9232e465871c90e3236443851ab80aa08428d4c88b114620b2441c8f31105469e47988d2a34b03bc16347b98f72208417c51a389e621b443ac8f310e9468616282bf01a1467e14f8250913f15243ce8768895b235c46c889e8947128c05e84aca33b1d2417b519b8e72146425884d08beb0e042fa5199811211dc1c0843aa32f356c3318d52a327464c7c683dd1f0546563ce8770a3270fcc1f08f80a32302e405e85d2800b01ac1e48757078d00060038005000211741ed84ed075604dc8c7c851231b22f43f8518b837e174a8c4c0c3019200c28c3c78111522364474518583f207ec399450b8eae142c03584770791460e0358477078d46063a985cca2ff1204068517d8e421cb4286517b88e645e60df85cea2ef1e7c3b851758ea21dba447c8df111d45ce05b80c503d545c62a98770a2df11cc255516d819607aa8b5c84b11be21928b4c115041a00c22fdc29b0dbd17d604484770865144628887230a1517b62fd85f50f1d179e2f685e70f1d459e286850b0eae17428afc08906f6457a2e8c47100d60fec1bc83c88b9b174406685cca2cb0194076840900ed458e0df85ef08e6174a8b0c06508e2100c1e4515f88de10ca8aec78106ae23944738834a2b7164421086a522b3159c8abc7811106455647988e2a2a70a8412a515183fa0942453c8e7114d453e3c08815118a23aa8a6c7310e4607040e1830ca29716e42b784670f2545262c884210ad912762c68568892b125424e80d0a28f1e548a2c8d3228723cc47851418f3a0c7c89fc5570ed944f639687230c8218ec152821e9b1b36346d0851b1b85363628f85251b1944ee39a87430ec544e625d84bd006144de16a913586720cba899c58d0b6212d42b351318d56165c2284ccf999e147c2908ca4999f32842948ccea25f335c675851d195d44b6243848b1ae9) (ReplayFast.packedGroup 6 0x10da007c773019603340dc800f01b6035406e81831ca2388c730920b24fe49720c1c1bd037e3aec76280cb019a4b0400780db01ba060c748880d24b206fc0de81bb0eea1c7c3b987291c8a3afc75a86791d1e143492a8eb89d1f06f4066800f01ba060c75b8e8f1d653b1696081bd1d9d3a463b986dd25723a6c37b8ec29d1f02e42008e498bf212920c1c1bf037a06ec00780dd01aa4b049528183101a3a2440cc7290e3e0ea428987750ee63aec7228ebf1d6e38cc278920b256236e2406c1bf037a003c06e80d50fef3aec75b8e330ac64b1a0d8ce911c563a3c2b1920b1d19060e0de800f01ba036c06680cb0ee61b7475b86f71d2d003e96081b9019a032c3ba87731032003c72c919925724972007c819259e06e496092a5247a06c406680cb00ba39240dd81bd037e3b5c76280b30fae23843fb880d10b23acc95c92d50ee61dd475991991d123afc72280fb03060cf41968e171d763ad433c92df084e003c1ba83770b3e1e449708248a5ab060407d8e44a4d3466493452cd8fe23a1a724c819037a06fc72b4e479c92158c7234ed79d9e0a4475992b91d7d3b3e9528e889d8b033406587750ee64b348fd8ec51dae3b3a966c7730dba4ae437b8ec508be3b0a8fcc7750ee647e272bc7750ee63acc75d91990ac63ad240cc1b925824a9491e81b100ba4b3496d88191cca393c72b829101654ac633c8eb49033206496683a925824a943ba871f0ee61ca40de81bf25aa3a2475f92b11c8a144c2788eb50cf2158c6dc52cb9d120a4475f4819a5b64b340dc92c1254a48f40d8805d0266071c9658e891d7e0a4405987d711c2216495888191d694ac60dc92c1254a48f496d81b100ba4b3475f8e89052202cc06680cb018a02fc3ba877308764ac41bd8eb09caf4b6c96692c10372033406580c5017e1dd43b9925d08764ac41bd8e56a5c31acc463525da5824a940dc818d24ba399296fc67908514ac63ec88d1109e0db4017805d07b24ac41d652dd85e6087a96dd2cd08d64b667578ebea59b4b3c06680cb017e1dd43b986dd0dee4b34231845d086e3b2296bc4e701f604da966d2cf258206e49668e550fe2394a966c0cd0ee6032c370861d036201741f292d5037a06ec72280fb25994b560df81bd1d754b4e3f88eaca5a31ec443452cfa58206e40d880cd019601743b9823b1ca23a5c0e381cb0572390475086e1257203ec30e8e9b07ca11a4966c4f1026e463c1d852b98ee64ae2920d2591d813b3e8cc8ece9d8f490476384631da14b2e75d81c91c894b263ea80b2a58f482c75a52bda57a3a22962c2331ced4b0611992c1038e39da961cebf052639da959c62b25654b0696082331c794b0611992c09193239c464871ca58304cc06592531ced4afe27385d90b994af61458e96a5770c5c1864ed7819a032c3b9846308ce3b1476b92b98c6e1b8295bc05d00760fc403852b58cf23a22959c3d907594ac630e8220a3f711b48fd47f99c421fe290ec011016648743d6527d860249f2957c29b0dc14a7e0fb929e908b2344422485590622152956c0830ee609cc12a52ab8fae02ca954c29b0df94a9e3f1810ca54b021c94252a3a50e0d72950c0e5058d4a7e3b9808704e2095a91ac1f524694a7602e80d5011e01c494dc7b10f9d4a6607d8134a52f163425a85b10ad120960348824a52b070c944c299069d1d8e19f82af06b9063694480850ec61dd439581b9031a068c949c31705d54a4619c8356a50b1dcc942528f91ea209e4738826a51b21ac41887d2a517039413c82c6a5131d8c18b8e52a493020c072827924914a1e9398836a50b07f414e8258a5070a5c10f52818f02235447388e4a3ff02cc8ff8070a4ff1bdc36e51ef877a144a412c29723dd12b625685e08ec71d8c412527d86be0d2a3b1c7730ec60c9460dcc990cc6322a3b1c76318360d2c7528773064a49ee67b866319dd498e395926286c30d84738527786420ba28fec8f5110b239c4424c1b8642209639591fd1d491d8e1aa8339069649c40998ea50ec60b541988825105220bc47988d9107e20cc41088fd11ae0c9460d51f5856e0d5a60dd1c70ee61dd46f7871f0e5216bc2db85b31baa47d470048d78e860bdc11883568ec71dcc3ba8c2506aa0d2c93881331c2e0ce438f872924ee30e439e8359106e20f446c883f11ae23f43b191dd0a2a16bc2db850d183549e6710880ea4ef0d5493ac34b064a3a928f1d265104a23cc8f1527391b2235a3eec7dd016549c672a87b71c8949be43d88a311f521be473886ea4db048417551fd85d647f472947bf86ae1efc412526b8e8e16d43cb52699d6a119c75f51eb810a1dcc8f5526783860d4a8f5c25704aa00ac06591ea8f6f07043db4e3b810a1dd401a80371c6638ec07e81a9031d499616a833091e323cc47891dc8fc71f8c47087c2a4c747f4175525d9c9e19e472e52378eea1e0c3c2877322c61204908c7070db9482623a80d09d1712042e947ab80be3a4474587ab036e48da903c1c706020d4a8fec0fd2421386612480b3243a2032405c8df10152f3618b92068f8b234440247b191a21f121b0d20905721ec470c8eaf0f0a1e0c3ba87731c7a0d840d881b3036e392c7419213010a47ac9129163019e0a7c01692211c521c0c73f8e6f0876097c3758e7d0cf22f323d8c77300f201f403f8e4b1cde070c8fe43618572)) (q (ReplayFast.packedGroup 6 0xae41178e7e883f003c067818308e600e475b834f06be3aaa01cc18309024b6423c847308b216bc03e805d0f061e143b983df00720a4420f87030fee0ae475a8e171d2e157c33c86eb192e05f419580b30faa1f6446f88d110ca213c2488ead088218a492747f78306120423987830f0a107c38192d900720a4423c847d08b201f402e87270e3e1dcc3228ecf0cf21fc4059817d19261b0464b47f18fb2234442787d511be21941ef805d0eea0dcc75683ab0c56139c73885cd0dd639b220fc18308f21fdc20f8eb50fe23aa220fc8050306120496c803908fa1dcc33c841f0e4e1c7c31d4805830611e492a845900fa060c24092d900720a4402e817d01661f64468884f0faa237c43283df0eea0dcc72347f7830600e423c80cf001e1fdc4028eb5069e0d7c75448058306120438f847d0e4e191496c80cf001e1dcc33c8c910c5638fa3fbc18309024b6401c829108f21164067807d001e01740be80b30fb223444278805250a07c43158ead0432497475a40398306120401c87f7254a0ae474447f78306120423987830f0a00e438192d908f211f422c87270e3e19143e687f702fa324c714c62b086e39c2649d24519251fde63187f71d9d31961178e7c98c70a341498e708f9b3a141178e6e807300e495292cd1d1100e60c1848125b211e423e80cf0186003c393871f0c8a00e463187cd18ca06c490d8e8898cb486c71947cd88861f32631c7731d1a494475a8255248a0d3c1608c928f9b1dcc63286c518c500e60c18459019e01f4007817d02f6395c3e6803903623a241a7835f1d0d00e60c1848125b211e422c8e2b007238a272bc18309024b6423c84591d1a39f401cc29300711f3601a8373088602443e787cd11a2238442788671cad3ac6034829701a13a863ba91631d3d399e393871f0ee6399a74cc2a524213a0e1f5848e9d030a9495c4e7987c60f7c76585e91d9139b62ec8492916322c44738e6b91ea1e4a733c29b1019395e02e877507be0eac95f848e9c8f3ab41d584e70b9a176436084929c4b003c02e87751cf638c423e8e3d25ae175a3fbc07d00ba02cc3ec88d1109e003c3ba83730fee39c471280cf0bae174c27383ab07c60f7c71ace810bd239fa712c0870ee609640fb82351ccd1fde1b9805d01661f64468884f001e1dd43158ead0766139c2eb847302f308bc74f4039810e01f402e80b30306003c3b98295253e06c412a825904b600840f681790f5600e476047ab88fa0d8607780d080731f5c47087ad0faa237c3e5807d00ba39ac71a803906c105e603e805d01661f5c47087ad0faa237c3e587ab007208ac73e8e2906e605e23d5c7d711c21eb43ea88df0f9601f402e8e6d1c4a0dcc01a817982f2023a21bc7830f0a1dcc24186eb0e061b1464b441f8c4232420d8c2952559060e0c181b11d76107c74192d30571107e0d8841f045e3a8220fc00f05323a641a743619da2023c20f817982f200420d8c18306c206c406a80dd0f561fda0d8c1b10306391c1b092d9052202248fd81b500fa01743ba877301661f64468884f1cf20ae472b9207086e3ada73cc18323f601f40da81b11c8e0d8496c829100ba02cc3ec88d1109e003c14b8ebf25623adc3f88eaa86c3391c761836101b6035406e87f70532482a1b0c1831c8e3b0c96c80890eea1dcc067843b06f60db4144919923f606d403e805d01661f64468884f1d620a649608e790c560d82758c18325b2017472b8e7725663ac2761ce471d86036c06a80dd0fee486c9054ec38362060c96c82910ee61dd4723919923f606d403e805d01661f644688ec3247e4b021b0c3611ce948fe402884f01121dd43b99207247e10de2378436a58339ec1178e9a9d87060c8fd807d036a06c496c829100ba02cc3ec88d1100a213c3b987751c8e46640078ebf1d864ac63b987752332003c90392999d660d3c753c35f1d4d3b0e91f8ec2a50b003c71fce771c7e0d3a92ec2f306a53afe04487750ee63afa91fc291001e017473f8eb703e218ac1a982f304313afe23780f31d7e10ea903c05d07be02243ba87730b6e0eac1b684388363060c0d892a51d121eae90d82b8836306c43d5829f052a3b1673b8e93845e3a5a3d5c1b10f56391a71fc35f1ce91eae3ba877301123b120d8c7730eea391c8cc818323f606d403e805d1d2639bc74482931c7e06c491f87aa9c7f391c04487750ee649723d5c7ef001e0d4c17987ab1c7e481c743525d819e10da905ce2d24163a7a0d8c089001e1dcc06980db01aa03740d88259004203442378e9f255a38e2768c03501253b1612c802f0871391e2b18e471d6a0a8c14c8ece9c8f060c2b18ed11d8a3a3414891fb036a01f402e8e470166036c74e9255a4363ad2723c563036a003c02e87d911a21fbc75a8353069e0bcc92a8e471cf93b162b18ec49d9f3b3c73e4ec58ee6021c7625255845e3aa41af8e9ca47b11ec92c4ead88b601741b983df07593a661af8eac9c8f0c1c94c8e469cf30174234923f1cf138b606d80d51c5939e602e884f075a0f6473c822f1d313b3e1178e9c9d8b4a1412c8e7d03ee08ac736418383063b141538eba9d8b3aec9098eac9d7f008c06841838eea1dcc0c185631d6a0a9c9098ea89d1f11d4393871f0ee60a9c1a986e1060e1902711c0870ee60a8412c802f0eea11ec21d480d8c821b820c1c08908f6) (q (ReplayFast.packedGroup 6 0x11e41818eb71d760f7c0db91fe80df01bc14a8e8881a700e400787750536034c1818e551d6e02140c8801f06c200e49388e551c76017422c847b090211fc75a8ebb1d660dcc0be43038072003c06a80dd1c724894730417d87be13c403883ab02f3487c3e040d388ea107a037c039001e1dd43b98e551d12021472181908073003c0be80d301b6037401c806f1c5a3a7c0418467054e11d490987d480df486c01cc17d01b63a5c03e803902fa02a40bc843725b2037400792c5052e01a41bb843f01aa3adc75f8eb50606216c468884f0abe20641b98ebb00ba01bc1d5815709d23ae20bcc17d01b63a5c0be80d502f110de0be80db086e11d420f8e96886f05f406e8eb682fb08ec0be8437179a3a52233c2b9046639c2220c7830f0a1dcc74c44379d2e05f601c800f0eea1dcc155862900d20a5c0be8459086e1b0c74892d908ce110407980d10d8e29fa361c43708b20a5c1d4846308823afc20f8ec688834964764443788b21174230845b23f23a04920417d82fa10dc90d8c910f5510de90d843702fa18a414b8069055600e4007843f1d220dde75b92d901e63afc1bb80d0887f3adc2388eb2886f486c0be8629052e4a9401c807d001e017421b843f083e3ada21bc17d0c520a5c952803900fa003c02e8437087f4b2c05987d711c221647448eb725b23afc1818eb4886f11d475b417da43605f21bbc4371d690dd67408eb282fb05f4314829700d200e4007877501de034404180891c663ad42218a0c82fb486c0be430386e64b7a0bec30302fa1eac23e8eb282fb0c0c31492a50d864b2c01c807d00ba1dd43b980b30fae238442c8e171d123acc96c919908fa3ad475d867902fa31f4213837506ee0cb41958791087e110446343038d8618a401c807d001e01741ef87df03661eac96c8e4508f23ad41b9817d10b6234442783028fbf18a495286c3259600e403e805d01661f7c3eb88e110b23aec96c84791d6a0dcc0be47df87be1b0c314803900fa003c02e80b30fb2234442792d90fbe0c0e1818ea48fbf16bc1d487750e3e1dcc39485131c8a13c46dc86c507610c0e14b806906064a0c112802b0c3a052427383b08f5706d475d46c39d4a02f4314829700d20d9c16786d1044207d411c8e688c53486c96244378eea1dcc04392b514fd107e3b9829b24fd0a4e42681b191c221620c1c2c301a105f696f84231d12110c0d88e3282f338cc0d88e88800f01740034039830600e406d80dd0abe486c7504039830600e40bc8437054648dc15c4179852632440c1403985261dd40c1803922c605e473f403982fa1dd40c1800f0072175c395871f05320d3c1a9835f23c105f620f86bb02fa1dd43b98eb324d218a220fc293030600e496c8c91086e107c3ba9162886f060c2af829382fa00e414986c325b211843d582b91d2e0a3421b47ab85260a5c90d803902fa0a4c36192d908c23b5c21b46c38906003c3c187850ee60a9474086dd1d660d3c7538706852705f43ba8183001e00e42eb84e705264b6423086292436318c9608e310d861eac0d9822f1c791eae230807d00ba02cc3ec88d10fde08bc71246c380fa05cc9188e4101f62ef49304629a58610de0be81830eea003c01c85d709ce01f402e8eb31c62391407d81b3086302cc40d81368527060c01c829309063b1420fc7830f0a1dcc153921085271dd400785d70ee6399c14d806b23321eac3708083077a486c7198eb508860fdc4f1417d830600e4149843102fa107c15c855e800f01c400383aa883f0ea43ba8183001e174c2eb871f0f061e143b98729054a1b7438385e90a1e3a3c11d8e9682fb10c41498039030601f402e8775086e4b64235841f18c6213c46887d9016605f48b1871f07521c9c32287830f0a39fc381862b1925157e3ba855e886f10c41d4803903061dd421b82a70abf458c75b44378e4e1c7c3b9880c88630a4c3ba8183001e00e42e985d90bae139c03e805d08ba0f7c21892a50abe4b6415c8e891d2e0a44375849310d221ac4688831109e1f7c1d880b302fa10da2afc2a50abd10c61ef845d05261dd40c1800f0072174c2ec85d709ce01f402e86c325b2318c314817d01661fc421846298e3e0ea439386451c5218a2361c3df00ba157c1538ec48527060c648803924b2495402e803903061dd400785d709ce174c2ec8293052e0f7c2af92d908ba01f43b983730756212c42788df11a221943ec8493091e108436180b302fa26b40778eb08abf11743b986dd0dc21b8c30e855e8527060c1498c918eea458c90d8eb6883f11ac1d48775001e175c27385d300ba107c1b68373100a494473c83b0900b1dd43b987f7811210ea3ead1f701a1107e2358775001e175c27385d300ba0eac1d983e30c5638d2149c3a90072399c96c82930c56486c73b429380ba00e40c18775001e175c27385d30bb20ea473392d907be107c218846b0e3e1c9c322807d052618a623592450abf0ec48b58492886311ac1d487750ee61f64468884f07560ec41b6843124a1107e1ef83a90072399c96c846b0e3e1c9c32287750306003c2e985d90bae139c03e805d06e60eac425884f11be234443287d90926107c149c17d01660a241499284883f1b8c3608c928073060c23e848100723acc20f8e9b057208bc73d441f801e033c0c1847d253200e60c1848108e600e475b841f1d3e) (ReplayFast.packedGroup 6 0xda61b4878e9d3306b43c785ed0df60b3c74bc0cf09513a5623883c891c309f404f431191c208cc1884e93853203bc1b182c69d2312cc2b34e79853238723ecc0e51cf10c4618887d91e893a3e16b82e89d1b019c0e380d09d1300d41f5844b1cff01c43ebd29b01210c46188823311c10dfe8e08356862323841bf83111cfe1f5c78d4e878d3624b273fce7f017203ac14c834f06be3d6a73fce871cfe3c1493e8f5a9d0f054c73f8169204939fe0de836305320a3c0f8834905e621643f682c7248e096c124444180ce1102476c047013923861bf88ed1cfe3ee447090a091e71bec37c878e91c340fc79a88e101aa06f41b180ef053200d4163825b011e1f3c710834911e64252742c29124753a0e06784a49d0303bc25284a70df217b2470c19511c2400a73fc8ed1e6a0dfc072823920f239e60288e789cfb013c04e4e7b8d720a12037c299039601ba73cc279013d39860e58e609ce31b7c36e8e6f8c121a6a736c36f0755390636680d086ff39041bf90cc9cd30df41d14e678b361e02712c4811c493986153917e9caf18243204e558d6a1a6a729c47d078d39462af81809c8f03e40864e4588960242721c6251fd939060b4837f211608cc7a74e3f88e20f1a71ec137231a004271dc471094938e605d80b9069d38d692f88e29c670de41cf4e31805e0e82716c1370fd61f82714c4cf021d389615386de9c3f04dc3fc818086ff08c41bf4e1d837a0d22196c32d118d386e0d580e30139385e23883ce9b731adc1404c97907a1e02649c47f01a1324635488ba98fb461c30d4c6581c6027a631c7e102192f36902808e977b039c04f48f385e60c0442c901c91df1e0441e835886ff42540b4823b1e690df61bf837d0e6509fe028827f013d23b60b4909491d71e6c3b848e791d222842ef48e581e212923edc86311d10c463ed8f6886130c24392831091c3057c84a450b8a16143246fc12522d1236606e8e8291a3119490048cb80f64a72462cccf225d034e03580d2918301ec768407180ba01c230dc7370c3505fe03e817e812701ec049409580f60252124c07f0491060603e8180875f018c1d743ad80c60eb2047c07b011d109604084248757018c1d543b380c60eca1d8c0630761086603082188277017c09d413780be04da09cc05f0271108e0408422884f0204213409180f6024245fc4892261135e39c84d689ab1ce426a44d38e72134a214c0810851134639c84d0917b2364465487991b221e2410c8d9104122a646c88a89177239c472481391ce204a3d7c8d10f5d1f9646887e49147237c96447a991be1ea242bc8df117520fe46f8856907b20fc41e482f907e20ba40bc83f102d200e41f88029143228c450488b9146222a43dc8a310f521ce451887290c7228c43148019146200245ac8c51169218646288609157231445548af91e622ba418c831118122664188898910320c4440486b906221aa424c8311091225e44b88be912b22f444a487f917a21fa3d6c8e10f59210e47088428f0323bc3c048e991da1e02472c8e50f01238e4718780919f23ac3c048cd91d21e0238ec8cf0e391ece466871c80231ecc00847af8f5e00423d6c7ad00211ea63d4801090b303ec02f9228909f01a4941484b8b56472240dc75323c92066043919e8867022421940a38106028a04fc083013d087e034821e886b022421a4439811210e234bc7730d2d089e0348226844701a4111422180d20882112c06904490966043825884a3021c1284253810e094a12ac08704a92056043915084af021c12b45838eea160a34dc7730d3516163ba85848b0f1dd42c345818eea16021e4c06b079105260338148813b020c04e409b8106026a050c08301411a663b986988d3b1dcc34e46958ee61a5203bc06500ed062e042818a831302140c4418f810a063a2c4c7750b110f2e03583ca879b01ac1e643c780d60f1a406c75123a11fd61c09182801f003c70f47f18c1e00c23f7c8c510291f9e2a087df8ea61da23edc16921c11f660b490b48faf05a482b47d58bde45ea3e6c2e720050f3e03583ce8f6f06fc2eb47ab8ba6175425f85868f231adc14146c78f160daa361d21b032118a63e5855f91be1fd20c8cea5001e0642233c00f1c3511060dd80d0887f07d4108443b8282143a21bcdc7083f198c6e84377877a143a1bac3dd24650d860439152832305a470e418d85421b8209ac065009601da059c7db0165034e079847101a101be079847301a100e670e800f80de486c00780d3031a01ba007c06f01a6003c151835305fe498c01c40d380de003c3ba8773026a022406987b7032200b421d80cf24a50c0e45e87e6831b48f415c403980de04d400782a306a60bfc01c8e52826b00e40c6862900de034c09a829f054e0c0c75787cd0cf2319209ac7b724a601ba069c629007239441178e4a80df00e400787750ee639540428191005a01bc21c8eb480df00e49388e550eea0214007819101ea007c015806f01a6063404083611cee4a9474492bd0cf24b641528375026a06dc75d848122c6110209ac05d026a02ca1bac45908c60dd209ac05d0fb223443f792dd02690d860378e9286073a7474286791d4505f624d870681a7003c9128e2c80df00e40c6800f00ba1dd43b980d31caa49c496c8085032238ec016806f00fe0a4433c8eb5233210ec759845908de)))) (q (q (ReplayFast.packedGroup 6 0x1d0c16a91c29343009405f8157029246dc4ca80c10112020c04281db029605541a481af0f16162c9818a271496277c39c83391fa243841ac8449192d265697d890b0242009405f92fb1216055c0a491b7133205540ee89a1010602140d7878d0f1616944ca899f21f60baa981c7530ed943ee04480870e4a1cbc3b6869b136e26b4292842121f54c0645e88f6a3f747ec466529da53a134297dc0bf004a05240aa92fb25fe4bf697e89b6a5ff1d4c2a2879f0ed94bf633189a4a5f702fc060834925f3020c042814b20b7414c7e8819520094026804905b032a3f6297bc29d03fa088297ac0ef25e607d44278759052e0b1c1b182d705d6052c18652f3852e4bb2978c053013d4bbe353824311c6497c19742058f06080e10182050e654bb60fa8220a5d717ac2ea52e981e612a2973c0fb086140ee81f844520754b9609282f0a5c71d143ca52e181de4b7e0de80d0a5bb03bc96dc1bf01a14b6687783eb21f909c614a827125af07dc12852d58eae182c31e48f191e2234a964c067259146ce2d48533096e46ca969c6030c354a0689d833f25014b3e19f82b322b94b368fe8568a59710cc34e52c980d61442963c035258b110c04852c38ac6108a418c83110214b0614c82c6a57f22844744e29808a38a2959c087053e0342958c5a5035d1f8e1f784cf00e21f8c0875299820a47a2218c05f08611fe60d9817f0ff204da941c059006149a630587590e65499e05e80bb0db9097614581ef04ba0922931c46b0c420eb2930c1c102060522919c47725650b4644588fb111222d435f867d0e221e4a13ec27d01ca027a164c2d101760b22860c2430d7e4302918d13b228a1e5a900c4b10a2e134a8fcc77f158545fe2ab9194958712c456151538bc23c6e45088fa9587145c93584d3157b21c447b4ab9864a49b2552c79f06461dc2549c5a70f1d29e62d38ed0947f169c26e4a178eaa27463cd876a92a712fc2c1492981fa0622457c6bf0f290e9e4578953100227441d3892900fa01ec0ce49f78e4a46f24a9c9532506285a4a9c9d1115e23a4416895293a30e9c9184953915e01f403f870f23f122be90083a7874e274445b88af1e362af2457c9d1116e0e9c34f8aa50e6e27dc54988af14f2020403f86811572454c35b88e912a60cfc95849d1874e1a7c4fb8a930b5227444578a7900fa020403d886311163b2c51f926109ba285c1c5859108a90e9e4fb8a930b5249a4561879d13a20e9a4fbcaa5115e29e42c6808100fa481c444886113ee28fc03d8a1714bf1abc93149f7810201f44578a790b1a481c444886113a216ac097808100f613941c58aa5142e1abc22a49d1915e29e49348ac313a2155c54949d18a2a49a4561807d010216342d99207110e22144388879113a177c2a885590a8a28fc4fb8a5f0966466c3a383d309e522be09088ae934f12e426e48afa4d22b0c45789a71526165451f855124e1269e45792691586274491948af8b4a1dd49348ac3115e2af43cd878f0d3e1ae478d8953154a22d48bf8737119d22be2d28775115e269c3c748af8d3e22bc94c926715254a66457869f24d22b0c040807b13a228fc50b845507262a924e8c54924e122be34f808100fe217c43088af0d022ae455286b70e6e4a644a949a7a4d22b0c03e807f0f3a1e7c54989d1142e1aac801885f24be269c95ec33906654ae635a878ea56b11bc07384a8a5670e041e452b183c22742956c79b0f1d135e94e84d6a53f015c1d043a78f1e1c7c3b4439d873a006c1d3529d90e623a294cd17f119d4a1e3ce878ea50b0c943b652838d5e2a9293fc8fb0f2d49f62c685e0a4e3168c25c84dea4d3198c552500d8d464032933d003142d498e1c98454a4c301f404084af097212dc53c8a5f24bb16dc2b746818d421a0292cc4b909c5495619082f0a4a31aec3c9524782861d6c28952458eb60c32920c4b709c148fe46788b50d0548f625b84dea46f0b5c1765233947e166c50b52319252167c50b52298eb6050c1865201a40224a2340c6bf0d0148963d0878ea42722bc42f521190de16d444e85dea4171d6c0a185390a19481e2d9856aa4030cf44d351ff91b646ba8fdc87109a547e619a89a6a3ef1cf48d751e5853e0d3a8e4c7a30f1d470693984d30e2646ba8cfc489230f1aac2294fcd8b323f328c1c4b90b01060e15e81829d97163c76541dfa50e0d620e8c1df03a203428bfc33b134d45ee104916b825e0bba78dc69f1e3545a6159826aa2a7164450b51518fde20aa898c2c10e0d44be445856ca117200c3c050258a9a474280ec1f704a5400e040807b20054036040807f1dad400e24484529f9b01f403d834103393d3e94b88871e6b49cc8d74f1b810201fc35a8aa515723b5e30186829da31e943c74ecf85aa0cda765c4b30ad93b2614f92669d8f020c07180d09d8b0de41fe83c69d87014c04e4ec1a2aa213275fc0dd01aa036c7e6413b80be13c4468918f02753aee30486949d7300ec1ec83ad02f201c275bd05f201a06547ef4eb59fe618ac7f64eb38b9212fc2c04eaf8382040c0c44ead8c121b72754c10503113a9e8bb919503d53a9625f85a10b821602751c0fd0372068c0c44ea184220b641754e5386f2141472947f183961752319c6110fe118b631686330e653a7e04181ae9d3b16ac3c74e9b870a0e0c3994e1b809e386a74cc1ad1d32) (ReplayFast.packedGroup 6 0x22400a8087004e1a6c983c72f25f30844174500f8112021c97c8915123e24b4259869b0bfe231a2b2c2d50676020c04293070e861cd406080890106021c01380850d3617fc30482270622403c359808d118e3e8c2b293259506196c53b500fa01e281446384b31419248e1908923263b28440468a35010600a400a8a8f074a0e4c7e947b38f6621cc2684a438b3647024b3c93b12ce0c845218015004e04a410882f0a61b243c49652f98d62249a521c1db25f2290a860c0c3018202fc04480870f121e8c1a98e7112621a64860892ca5f324542ca85250e860cec39a92f91221290e0ed890692cf24ec19d87350b32259c52191c312d61e044c0880312e605ec2cc896992d202340ce4a4392ce16642ec893b06761cd4190931d0d621e0445d882f11aa290c89d851f14564c34517932382f64992986c089010a12fc887858894870984190893b12ce290c39a859906764c7435888e322861e0441782d50e860cc40bd8981261a49ac528530d9302176406180bf0112021c29c85d322fa4c32990c69b0d3a1ad436f4a438e6a166419d931d0d621e0441782d50326290c4c0931f1d6e0cc298fc2d5121d290e4878a42a63b020c0428a3b130229dc0bd8a15011a3e8a983ceb7260e3e8a804c6b3201d259e2cc893b06761cd41908089010e14944b38743235e235446988bb22861a7c35386b11556258c34c49678a4a166439a8083010a470c4be88bb20b6235408591af20121d04330896f0a86259a986c69d12c71aec3ca494f811a25a24a2c33b0e6a236c474913b238524ee190893b261a25124a3c5430a1925164a3894f12061d0c4a3833d0b3a4c7c39a8945263222ec46a8962a0ab02240418029002a02147d19057088a110c82a905909360e7a4b1c59d067a1d0c98e91af02f6146c4b18948a63f1cd429291af11aa22ec98dd3191289253e3a181e1129e4c7c259931b0b4a252a98fc5250b2a022404191af11aa236c43788a109a217944a2844b087a3f52986c93b0642020c042898112964c7c990930d018202fc042817b06a6414a990c98112960b5439a85ab1206251419e817b26324a6e94d8780a63f164c2c6890303c2253a986d30d12054c7639a9304a637022404284af0966161c4a55305a60a1e0298cc6af12a14c5e2cf859314194c56041808705821eea989c78d05054c460418085261f16ac986c12f035d4c2e3ab8376a613169c299923ca60f023450e52fb8cae198c55352f98d66470679a88cc93af030c05f8089010a275c2ea8584a0c7030405f835303213ade75b892ca0b7165439a852511d2233443991c0a01f1ac450a4c978842159a4c0c089010a168c4c0499588421a0a4c0c4b90b0d09864ca80c1017e26041308353192d3f4609982f8992f009405f814902aa4bfc97c8936932b09844c08995004a02fc0a480c10692403c0aa8fd1126e0cf416a80bf016a022482d882f066205ec64b8a88a0b7021447e905b151205ec829505b8112021425f85890b5e471a7e8c0bf016a15147e8500f804a02fc0a480b5131215140aa8fd1a6061e740f547bb8d720a0a17dc8b51055098617d8981132a09843dd89070e860b5439a8fd10cd224c27e8c58b0f1a02240438fd112060cec487892d0d32249c35d86b11ff7492c3ca4fd18f1a020c04382c10505243e19d92ee8f7702fc0608353121d1bc646787bb0de13ade0bd8a7e92c702244a58ea5129d243e0a581550106021482d48ff91fe1aa43518ac891ff2aac3508ab084c30bec4c0899504c2241c4b1833d0b161cd4477897d0d5e25a2130c2fb0b161e3439a8981132a04cc041808705aa1d0c47f890f06720be440f8821104e22ec41b913706ae0aac1308283120523fe05f8981132a00940a480b501124bec47f8c979d4a07aa17dc157017e00940a489d7130203040a582fb123e23fc1a98c969d0f1d0c9844c97817e00940a489d7247a020c64b81e7145e403c0ca8fe2992f021483181e7145d23fe4ca89730266325c4e345bb904e207a17dc0bf004a05240a5923d1302265406080851fa20d2417d890702f6055482942fba60e04cc743817b0b260cf43a182d50112020c03c8087010a3adc1988ffb208a3e94414882d007a20844458c9705f626fc47f8153051e12cc2938f150ad2035403884650b7648e2743c74305aa1cd40448087122a243c259858f06720be440f8827119222ec89b85ff0d3e19cc74353078e860b5409993089fa3079c7e847b98f7223da982c82f24c93f4605f80250292052c91e8981132a04cc041808502aa4c1c9828fd120114bee3a182d502f60cf409992faa60f241c49189150a4a1d0c16a9308a60b02fc0128149247a04cc3a182d5260e4c14491530785aa4c1c3a189150a4a4c2617c91af0f7a2372983c74305aa4c1619e817b25f70cc43dc8828a53720bc19851c38d6225f2887c5af249943ee2d9856893af022404289cb897e161a4d0c035118301c494d88c09303265401280bf029204cc041808502ae05544d089d721f626043c589caa1f702fc06081db069128be517852514e526060ed898093af020c042878d1397052c0d74981811206448db808702420bac3c781dd0e5e169434d8981192e272c4dd89c721f6275a64bc339192d2606044896b12f225a44b989810a4a43ee210910e9fa325ac2928978939726fc29289ca992f)) (q (ReplayFast.packedGroup 6 0x3bca875d3631eb140461ee935c84cf0fc4808409384ce024a808c3e526de057c03590eb02ce40429b9c5bf11321fca9b8c243226d4dbe1e8934ea6db1cc43928512a6b74d6c7ac83ef21d54d6e1f183d51ead43663a091aea0270fe486c415f80d601940af90131dea0f8477b501382be0f9403583f92025057e1e8806b00ca057c9ad8f591ebe0f549a78f56a6b701ac9ad536b87be43f29b4c3f521e14d9e1f2806b00ca464a9b2c6b90f1d4d8e1eb8f56a6c30fdc1fc9122a6bf49c42eb535d87ae3dda321c72d0e42143a31fc6430e4218fa9adc3f907ca43ca9acc3d921d94d5e39e8792a6ab05b47c1535389ce17529a8c57d0ba54d3e011801307414d3629c839e85270a4c211534b8192008c9a1534986e6108a973c1b325cd4d1e0118013073d4d162d1878ea6871ad421a5341a6723d6299fc5950bc14cf62c6924ea6730f7c1f590ea9d833b04048431d8eaa0c744aa50f589621342814c75506324cc275cc36f1d712a4606480c500d6019c2ea933d0ba525d64ba821715213ab63208ead0c8525b61929339267e019c035851100d2440487a9029213613b43b787510eaa297410b896ca67f0324062806b00ce17542e98753267b12fc287533ba1ea18ac8825339864a4ce406280c90a8a1754063933b06a2439a99dc9550e4a05848de5339818e0314034806706121d544aa834ea66f471c99ac357266720f447e507d8b4a1e3a115c22f045641f2998c06900ce0b5c18740078f8e21441ef8006a65f1a44349863a840f1cb439882068c5303640da81950ac63914314931ca65b0dbc1ea83aa908b116c21e8423072a211442d532ba3120f22994c47f07914c9e304869ca63f0dec219531d81f206540c0457b8af647a2100c201043d1f7602f81b70fb90e261c48732a61f15f42fa4219851e0862382c05707420e9426c84168e031c043c48704a61b038403b468d88f61a341c48434a5ff233c45a867ca53722d444451c382e60cc2860c75b0e65385e20a8e170831420625d83a0a0ab0c5c8ec500f897217bc2fc85831d4649c27f4c1bd25650b4635085b305a21c5c38988b1916219f2168c5b30d420b4445f44cd8e2e133430d4ac38b2a2b0a75bc3431d6d3f4e43188ac9d6f1acc04688cf10c2115a737c2db023a0bba45fc58d0b66159a3edc5970fb622fa532c6b1067e082c157826e94a3152c9384a098112021c73749fd9e5a42441ec909293d7421484a86792139266e3298ac492d325a41329315064227ac55f86570cb22b4c4cd89fc93d719a44b483210cd6194c56289f9133715648bb496984ca4c544cd8751136219a44b4499b84ca4c541908955133626c656986631561266e334832112aa25a632f8ab692af1d444aac79f0ed5251613293151237246c4d8492d8f3e15443b6491b8cbe2692132c26525fa0994190879f03ce1dac06180c10ea61d4449d8a1d2302266c4d48969135a1b84362910484cb0c8448d87a504ca24b42ab876d143a255c33780c3018202fc3a889550dc20d4c36290e8925b0c843d281e1018202fc04389eb14a224b4121894493d70c843d28565018602fc04289eb0aba05ec2ab876d143a175c82e8a09048616dc5324a09810e021482149eb86421e944f582431412294689f8a1d8186030404480870e421d449904a098112021453f85a10b0e1c8c89f49eb818202fc043894586a642ca132c91b03c20994190895d126e020c0428a27011a25144f58a88928b2adc51380c1017e020c01480151302292c1d2835307263f6a48dc26512360c844a2898115122574041808514124c3c49b4a09944e020c042808d13d705ec7d1496b8b2a1ce498f494f915220a24a4c2671f79251619082651236289c525895d005200540138ab7074a08441c9820b2101246e0ed8a1d129e0c843cf89451302206c4a4891a928b253c190894525fe246a4a2ca1d129e0c844a292ff1293030c05f808514a2173c4b549458642020c0148015235a24ec4a48a2b128a27ac504808d071a0e7c7e94a1d929e0c8406180b5010600a400a85af143a26048d6893b140a252452b891b145625141cf84a5141227ac046838d090a3fa250ec94f06423adc97f8a1c9d6f4bfc5284a1d8b66295a502c089010a16942c249798ea21daa4a7c4e70642030c06080bf129e173c1a9896921cd25be1b9921c92d705ec82e49698b6a16dc5394967804e087a4a7c4e70f3e0c8449d876a928b1e7c2ac876c9277030c05f8089010a1c8c2ea8588920f1cc417545658a7a4c0a132c3210112021439a893b0676259c0ed82652386241c4bc856512d616744a789730b423a942c2858712de16bc25787230e5a1d0428d894511c621ec8a184f30f260ea431086bb0c7625fa4a7c96b0b3a470c19d873502f61e0440189688acb26044b9817b010602144a78fa284cb418c190893b12ce076c2b28981140a28741328a7914e5099639a8083010e02142c9817b05aa0cec8218fa304ca4a6a50ec93b03b6281416a833b0e6a1a7c50e859302f64a6a50ec9670aca26040f38a72940b198c49349238b3e28122b2c93b12ce0c840ed85651246079c98e4923a0c6430448a891105aa1cd42cd930d124e1e3c35a865b1261159649d856505aa1cd42c5890e8acb24ec4b3832103b6248c2d0858b0f1a0b543a1833b0e6a403c2b29327143a3adc82a53278642) (q (ReplayFast.packedGroup 6 0x3542a08c59b0b2a167458e540f80a20272a06cb2d0b3e356aa05c2ab0501502600d809ca80f1a943518d7ca80b11bc23d8702a80711bc21a54019bf2145c6e653ff8eae18ea9fec38108ee10d29fdc40f009a105a9fcc73d0e8a38229fbc747249d4bfe30186a325fd3f3e7fa86ef1f9d4fd63ab8644a7e705ec58753f18e8e16dc92753ef9e36177a9f6c0cd06a14fae2da8db4a7d31cf479a53e782be27fa92ec74124b91fde015802d04b2033c3fb53d3819603349e953e5853e4f8e0e1834ea7c31b146f053df8e5a18ea9eec4c100614a8e95191ae9daf1a8c76b53db82864e5a9ecc7490f294f5e0e680d0a7ab1d5c28453a3a3523b2a456c873115948fe91f870b0e1a1a0c94d856ca47f238c91f888327454f4e12c802f0fed4f462618030a79f146c8e053cd914217929e5c04b050d4f263a286c10f254f1e3a985410a114f163a8863a9a17147c2948d0a917f12cc45f53c389861cca9e0c66316014efe2db8dc0a77b450c8e353bba5b23d7a9dcc6a319c94ede47891ae8d0b181c3628684a67f16d428b926b1e364cfa0efc1df22754ed636092e2a76706e406853b185824dd29d7c059050d226e92f889aa75b1aa43c053ab8a4614946a153a985421c024f2c15f13c94e9e39b92e0a73707f414e8258a72b100431f536f8a46149428b8d26a6a306e40f552eba51e1e52970c6a30c0648fa969c73d23814a9615086dca4bb147c8e04eb78b3e3ada918c7492461477e0229394800f0374003484586e2211209dc1b702750d9e07783669c171a8c7054093867a477a01fc03f012540461f2901085a31afc168500f8b4e403a722c0d91c89481e14c92e0a40306fc97547f981f61fe28ccc4b524b945c62c69206a0071aac801417d8f4205f2744c0d91d11234603188d0919700d446550eb88b64dba740c1c526a139960e28e809cbb4c24875493b8ea624ea72cc6a325a524b6193892c9c9f165490048e181ce2382725c79d22e1388e03e87730eea020472e91991cb201fc72792a51c96388c73287270e3e4e6a9d2c775242e070c0c85253818e019c03492530321041e0e281068acb1e742b253198d664c629d0c12120a94c36023930c902b0a7440a42778d1609dc9d0809f0032006c12980cf08694e8e38b856ca74302ec05e8253273f00bc21a539d854203429cdc62b0c8a0e9a762c47d09f23b124f9c5470bf9279e2a9854913e60e4c4f35399902609aa9cbc5430a210a5e14b8224a72b133c088436786ce07aa9c9c1f504454e463978640a71f1cc418743af86de0eba9c6c0e701414e2e24081cb0ba508660f8821895f70ce419e8afaa713196c3278c889c170e4c9694d81a712360435586a91af136069c48e0b0d5e36029c4c6a10d4a1a8c6bd53878b4e137a9c2c75b0eb20f2a9c1c65d0ca2199c70453618cd2194c6a45193a6c2464a9c0c0eb059d4d861f293608af719ac3348d4289ff36b41c98d7e869b13fc1a64107820e15ea476c0e111d94dfe0fb8210a6fb12e42c1537b838a24a28efc59323bd4de63068030a6ef0de471f53758f461c0a9b7c371087a108a9b3c1070afe47a29a8c47926a14d8e3cd935f864a1daa9a7c2c70d720b3a818c5a920271e849b246db838e0d4236cc6d9019e1b6a518c07d01f606cc90e4a2980360f1a133c2671462147c51442678a4a146c529415fa026057c13383d126be0f8c03383d9269e40c29afc06700ca0f847845355834a02729a3c1370fda483c08852c98b1e12cc26852bf8f2645148d751ffa57e17920afc15f202705b48094e818afa062a0afce8102bd43ae033806b0a22032406292710ba5057e0af83e104cd057e133815f26cd245e06380c506a1057e1e880c9016e057c1338917094942ae1ae85e5114220ea48bc0f7018a02dc032801f002617642f792c91f1e06dc23484f11c921fcc0ee8899122e16fc2ae818b1e3a065404e8eeca02743ac740c3e504cd17de03381708be717dc2f9878e9c9306dc278813684cf404c133806b1d020f4406480b707ee3924878501382be019c7408065021605c2740c26700d63a040b6901302da099c1fc806b00d208bc8554f29a2be3bd6938839e9de70acc19f835c9dd30fc41fb91169d0301ac032800f07a203240b68e8126c138b6279887b23fd099e035806502be3d64133806b00ca38b49aa43138eb60c4a716c06500d60f4401180131c5a132c267839f1ee538b6032806b0216031400f8ef31c5a3ba477a8f191e0706940c54ef580ca01ac0858ef31c5a3ba405b8013013a019403580671e0603dc0d981370fda483c9118e2d1dd203240c9810f030201140218f731e524c7c7bf85631f0a02dc13f806500d6003c06480c5035a1e3c2f885d29c5b019403580671e0603dc77a8f19036638b49a34ef5818a007c8f44ef38a2a01ac0339271145214442d785c112da28c42948a4684cf057c032806b00ce3c0c1e884e71de63e041338f8309d60f9c7c28ef51ee54d1e01e8195021d3bd608580c9018a4d7c9a3426784ce152c77a4629808a18a277acef307a2008c009839f26c53bce133806500d6019c78185ef0bf23e142758f8284cf01940358f5900ce3c0c9aa84eb0a3a14844b68a9e82bf01ac032815f26de099c9ba8ef302ce3bd29bac26721d74dbc035806521d54d8e035806526bb40447b983e91f013bce03283d702ce) (ReplayFast.packedGroup 6 0x542aa9ec053177954ee5c58bbf0a462e92a8cc4bf2a2108a61149518aa730b7c018553788e61292a9ac6e10e0154ce1528220aa63479c0c851478e7a451a95fc73d257d54be2cb84850bc954b62da8dbcaa570ce43cb928f066554a673782ef05b200c2a93cc990d8a325211ac485196508a611a82291e59549609782f0aa4716ac89c80310236137a912c5a9244954860d781cd23d10c4e9c585d30b9a072418951e18eb64782a8fc12105e15476923855aaa370ce49758332a907520c608547da8fa32bc665852319d551f6a3e85270a4a3292a8cd08904563d2aa8bc1ad0f1d545641088f6aa2716a494340ff81fe040439954e98e7a53a29ebc1bf0ba907660ec93d6aa0b06f41a75361aa0a42241198f4a9a8f4d846a386571a9954462d28580aa1f4ab42d28432aa1b0b548cec2172339540e2429502aa17019c062834f061154262439186aa0f131c2c15505846208ec7964a438e6a146c5214cfd891634bc67e5503871a148c88f5501898a10d2a7fc0130046019403594fd874a1052a7dcc9f0a4232f2a7cc7570c7953de39184dc8823057420854f586f20f2aa79c6030cf9192e3258e12a9e3126c20b54ef8842358aa76c58f0b362ffa207c3a5081d53ae3ac863ca9bb0e4ca6e5211a422238aa74c7470e923072a73d3330f2953963a894e38f3a154c3b454e1817a175aa6fd4df0b1e16446ad54df9b32166c6b554dd87223422a6dc4b3096a363aa6ccd9b0b3635b2a6bc5ab09bd5356a4e8ce4a9a7147c6c4525d8e6a4972a68c515227545262c89148a99f1d5c39993798c164de2a66d461006149be02c83a1005e084227ad26f09e9532e38d8568a76f1cf49db53e9a4d64fa447b548d867e52327a7c51f1e9d532629a923c98c71ea463154c7877a103aa62c8131069530e2609268a3fb16542d990fb23fa471a6bcc7371af122b61c983911a0d22564568e0a816702cc44a85bea9830ef431f5175863245d2966c747096a16dc9668796a3a315648e854bf8b5e493a8f6c79b0eaa47b2a20c33f288152f63a9854123a152ee2a0876ea9730e2c30d54b78246154426f54b58c0619faa59ccdb067e2ec294dd29b0cf9324e0358c92a82b00bc2644d799af2233243ac87511c52e5ea0a8b96a963082c5bb54af9d360f3a88dc10b0a2a134a7f5c38d223e446c2218feaa95b0a9410054ab817a1752a54c12105dd451e8a391ae9e9f1d047a754a7819a1292a52c4810b9d528e06684a8a9430adc5b8549fa286258a378c2b3067e1bc2463c89d11ea231aa4ec32124d9526e2608732a933483c426549786324762908c8830ad1466e2919211233546ee1c684850a4646ec96448c78e8e16d446354958ab22a929e4c5b52791524e6328053035d524618f876ea91f166c6b9548d855e4cdaa45c1f50c8139ae45d8e6aa91311e421a5487877a1aec9ff54358eae50d2a42c3bd27fd4f3e3a093cea86b0ef43204d4fa86a353a5d1d4850d661a945d154859aae1a9c5c64c6598ca06ba6c8c019005e0e7a6a7cd910b2e16346a74d919aa216446c850fb896643ea5ddcbbb0d4a1a9c5c84bbb9ae21acc5dd4c0f8e861cfc6075483985a148c5fd547f8296459aa3eccc10a52327a9b7cc0b0a4e2fca6c3c4790ba9342e6c3936f1a1651f26c3cd87290651fa6c3cd871b46148468754838a36149c68e5481878e18faa3fcd3b0a323712a3ecd8f0a3a34628e0c735238151ee2109470a25316cc362842122513a7e0428e9ea8f346bc3a1874117c151de14a8252a293238c4419148a8eb0dec21a42d188420b42a33c5ab28cd34be24484851a5d51cea3986a50d4e2e6aa39cbcf0d66360a9f7c5b50a3e4fbc9ab5471890a4492a37c5ab0246153c2725335a66a1e52a36c47f078d519e2a89466a8d71afc33e87110f2951a62ac917490f313cc43c8886a8cf048c2724b498d761bfa570cb490d622b829f5c5b327d551962cb858d1acd518ea3185910b1a35d2a31cddf0b2e35aaa30c7590c1a1ccaa2fc5b70b663712a2ed45d1bbe164c5a2545d8b1a16645a0545b890a177aa2cd1b71a3d515e1f983ed07c2445aa2ac5b71b7d514e25691aea53f168c25c84dd24e20dec94f545199d61664582544f8eae1ccaa26c6a30d4e2b728e9c80123a5512ea258b250b2e2d12a25c59f0b3235d2a24c54f09bd176e0ef85db288f0d6499991c6a88b51142cb8599163d51166b6859f1685510e2d184b900b201542715441855e45729d8c6b9276150fe37e934f0e014f7e9ef8508a87b1ac445d543b896236f2a10c89710a5231e3c994210bbd185e30b88c6a8731abc1c9929ca86f1b143a28792a86b163c2cd85951ac950ce2ac877084c7166c19f8262a8631c04a17c63f0c1a213aa16c5b50f2550ae2cd88cea5534aa438352afa55e1c1aa14c5251619509e3ac830e8fbf15143ef529d8e724a72a12c75b0286251aa11c757077a14227e9c4551fa6186aa10c4830d761bf2a0fc05101455076241941b85561c02970c6bb27b1098e1c986a50e7223a446692e110c622a422a82631c150e261c38388a833146c2928dbea82b1a8ca0a5413819e02f4a0940f381e60b1aa0bc49b0df935e64548e0a972f35e435886af172d35e65e186b31af1505635386a51725504e1639404a823453c1364b29811a23a4431845496335044a098b190b2e2ca2a09c5990b3e))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c8f8821f03fe0ba2b39c4f90fe959c6151820081ff03fc018566fa6f61602acdc33b2b3543d61d490f49c63006471840a3809e028ab36c2d905d1435e1f590d6aa8f551c01852dd89024b72b35c3a50a8e0e829a2c775268913d6258874724d616d428b84f4abff16acaff55b3808e56ca905c4b7241559a698485a70a66468e02b84dca1eb43d425891a2accf0b541975665896a325ab31c6092b2959862d584e2acbf1b2c75d565d810e0a84904565ba1be189484756598542096247cc6a111f222d433e946b0e16492a47cc8f9119e1c243ca565788e20f323dfc7bf226d595607885fcaca71ce42ce88baaca31b7472b86deac9b5934b27c6570cc619a4703564dac9a383c3298e08ac9b193432f8e12ac971994707496792ce0342b24c035011d591e07d8136ac8b03ec0c0424f8dae093c34b564384060942b20cf850ac63dfab1fc479263d58f62ae818aac77080c40c5639a53e161ab1bc4ed0a554dde1fd9376ac6b0dcc23183acac6700d4038563181720334253547588de51d2b17c6b917160234684562b802e58aab16c07f00fa3e7ab15c02d074158a642487d2ac4f2c342d98b0a853b07f414e821eac4b37cc6d285251c11588e23b8381079d588621f961f85ae0c5402a82eaac3b18841d99421a8421b22b0dc7890501586635c8280ac2f116c24855c58f3a5712a5dc75329754fa628f93e8ac2754fcb098030ac2b169c24d87a113e52e565ca960cac270454175560fa6664f625cad613172a1d443b5879b2c1e2e62b09c3252c192e565ca86570cb2194c5cd8b8117320c94a19c79b28655836b068b9aac230c644e8560f8cbe2e4aad1c31705ae568cab1560d8cc62e4ab05c1290a9e1382980d3010f2d58263ba85a52559581e23c8432ac0b0d041ac56038e621c9428648918b7e06049118890ac03182431e55ffa2721372a02d4050d9a1a52afec42f0b0157ee18a91d8abf30cf445d55f7862a3a3aafac0592ae9558e18b9562abe7227447a85df0dce1e4a2b4d1a90ad14cc628d933123ed57c60369360a24f119422f846d224d1ee63a487b9238d57be34f94070d2a57b670686af1b0548b60dc808501e248b2af5c1b9031157a60db84eb2add579e234932cabcb1174276932cabc7118c1b983aa9cff0fbc2228e7eabc3040c73247e3806e1f8aaefc3650f1d57761b783d5099e0e52952c6912549576e073846f013a006c219537d8b464df2aecc851231a04daaebd3332ab9470e16a91c2aba343a431590de93d3057c4f4529782f64a5aa24c5ab02465122a29c54f24e140a635d92be949b25d42da85b314992a7e0af8a8b8b6a27a2529c5950a4a514a4f6d09309e2426a4bad5d1153e40a454595d1153e4d8caeb8a8b2ba22a7c0af89ed297a294c4b680c7018a01ac03480670ea20d444ba909f09e24062aebd5d1153e057ca4a89ecabab0b5417b55d38d721e8c16086fea663235443790f495331d649984a8b9532197c54555d18cc62a2aae7c4e704ce291c28b8a9e800f117400355c58ea65712acac6b52b2953ce35194f2a96f16aca5b54b58d4652d201fc0d7007d400e2cb9002ab331684acc55078b4a541a4d3c5a3134d45063aa91408f6b017c3da4e9981ce3a6201dc3eb007601c2973c07d25cd573602591cea87b1cdca1e55cb8bbe3c6e78d8796ab930ef42a18416ab8f164446655c58a7a1da2ae1c057073d57060a482db05d548260789208ab7f152c9c352dd85364b722f0c5990bc14abe95786fcab7b16cc8e355bb8196033436e55b9810a02242c355b7828a0c3a8cdc5952335551ea9c9546ab6b1c8c3928108ab67038404f55ab8b4a56aaad8cca90d8a32aaad7c75b0a1d18d631a8732ab5b072c1a755abaa22161c75981c501a1520e3ac8640a6df4dbca41525d8b2e4972ad4c4b9097a47a2ad3c1bd23c954b636586d304b1517ea2f952d1bbd526e3ad949aab4b0a1414382bd04b1239e2da88e6ab4707d48f055a185ae49a2acfc9e502be14944f6559d8d9e55fc381559b848609a2a7dd4fb0a36149c65055998b82254aacbc12314a156563658696ab271c543cb4cb98d661a9c65c53c38eae4f0aac8d5911b46165c6ad55918b2a166c6ba405b823e016a4a4d0b1129241eaabac0892ae9563e4e585852b1b11cc2ea558b8b2a1792ac4c5950b2e32c2ac3c121035d561631f94f90fe9541e0c39506ab070a5412a50c1897e4302a40d4f9290156063d58584aaf7033cabd557f852a0a6c34b557d852a0942a53c0b9294d48560659214a58338e4960557b817a0b1a722c0411c8955e60fb8256aaef070c8f454ef9b7a53bc6ea557586f600c2ab9c3212a3d55c610b8d9caadf03dc09b556d85820a1aab5c72b293955a614f8258aacf0e1c219536fa6de14a4aa74867892604349078866aacb1cb42c354e1817253822b0c82711921584198526d8e5e49b2ab1c14323c2491415182209b0f361c2c35561854e1b82aafc23b1ed9557619c8358aab70ce4932555985ae4302aabc33b24c9555674a93290e0150eea6d943b1b31554e0c28582aaa3501492b554f97da2fcc2928bfaaa9b1d64a9c8732aa9700dc03855498d6609ba115c3792a7d08a61148f25045641d2aa3c75b2785551634d86cf04a1550e08c8030aa832e142928b82aa7f0b6416d8030a5a71cd4969553985ba54e2a85c069018e) (ReplayFast.packedGroup 6 0x27441458301156e2a243328a012cd62a8c2d98f608517278c06180c1017e02240438085051616142c4878d0e461cb431d864106a639c47c2834e8517278c1ba828b13021dd400780c3018202fc05a8089010e02143d585d50f1a1e2c3ab8a09075a0bfc2548e71202218fc5008f870ed50eb606080bf010e0d4c1a7831d262a2adc5258a27159a26dc4ae839304863d021bac089010a16842c387230e5a18ec3208f87052659ac3d0876b060f2adc3328a008527030c0608089010e39c43c4876b1e850a2e4c08029002a0e9210cc61d001e02240418029002a08641458edb1e0a0c042ae898105260e94780429386e6118c1eb844505260eb2180c28b001e030c05f8029002a174c2eb8ee50eae0c041ba853b0bd20e8c8088a00860312dc299850e8517278c06180bf00520a2c3ab850109f60c042e98ee515120c1c1ba84dd247a458c382437594962adc0078029002a0e945138415072628041f08f78860f1e342d38a091e322b32180c0c3016a02240418029002a02144c089cb2b321e2c1d28769082a292c5518a27140212942918fea8517030c05f8089004a02140a485d50bae0c1c2d09565290508664f18089010e021410c8f111e8a3bec7a4856306e9086614589e3018202fc10c835301120c047ad421993c60dd400780c3018202fc0128219084210a40a4875906020c1c31f94832ca218244e88acc8853201c1bac0c1017e0d4c06180c1011202143ac8301060e18fca4196510e5a16244e88a888433003c1b9846313c6187405f802506ea10a4211885b24321f141d983ad09ce0f5c0a482f3060e0864798442986e6118c30e80bf004a021440381490852202442a83ad07ae3c5c2b18f7a900f0dcc231861d018202fc04284e7100e0eca1bac00f06e6118c4f1861d018202fc04283750ff60f441d6880790a6201c21483528ff700a400a83a088530bcc18382191e1e158c79d437586e6118c05f8029004a0054211885b24321f141d983ad09ce0f441f0814907460bcc183898104323ce42a88a88851718740078089010600a400a80851df23b6c7858f050ac611a40da837306ea0a441458f0d1dfa10a4211885b10ba48643fd83b3075a4c7427483d107ae3bbc7848f0109b20e8a214cf0b01123c140428ef90ac6020c76d8029002a110c2228f071e021bdc77f83a11e662a221bac0891e0a0dcc0428ef9036a11a42b180831db6187403c83751e0e3c542148423088a3bfcb5e8f009e2b06d4234885b10ba48643fd83b3263a13a477781611e113bfe3a880891e0a020c76d80c3016a00a400a84451e020e841d294e5204a12a24f1c00f2c824c1c13089e286eb018c06c83749dcb030c05f85d32b8a175a4f1c61d011202147b48f1513c63bfc4688f6e93c702247b480831dca1d440148015278a1e74a72889f0ed20e8c2f489e2a78b02247b480831dca030c0148191017e02d400a80850f56174c2ea878b13021f9c25283a513c73dac808844313c523460d980fb09e2576446853078ea2030c06080b50112020c00a8087004e0c7418c876b0f121e6c73882cf278a0a0c98356419eaa0c5c55b80c3018202fc00e80b51312259c32f863f15a61aecb4f89df27b23cbc47e89b7046220f49484f85802a57dc98a843e9eff1e241414f439e862ada09dc0fb02763d227a1c65f15a53cce044808505fe161278cca4b156e02240148015144e0e941c984211ee90bfe06180b5005200542d0898109520e94209400f9e66003c7ac82ff0f1a28247a18acc85ff0bfcadc8a89010a3c647c28f7f1ecd0bfe06080bf0e461cb432082ff1ecd3e1e06080bf05ff0bfc1a94f7f818202fc4db834f02f6078449b4f43810e3d0c0448f7f0cf23e1c55b80c301823e14738966b144e5af4500838f1ee5003e0428f19010e3d0c0448f7f001e030c06080bf0ea20c943b587890f161e743cd8a091ce21eac7c396410b0a5ad2799d6b12d7e1934b5980c1004e08847998217063225f2b5fc64d156d5af60148015144e0e9421096bb93022a22b35c029002a126c20b966b08253e1655b80c3017e00a400a8aa31f0a174c4c08a27074a292c1c98f729f0b021478c80891f0a59042da8a892d7329bcb5bc4bf0b115ace0428f19010e3d0c0448f7f001e030c06080bf2d661dac3c4878b0f3a1e6c73887ab0b0a3e1c34c96412d6b19e453f56b3818603040138a1d0eaa1b841138f870c463ccab58c0c3017e2b14b5883250ede46543a98a950baa29842da8f84ad632a9c332855913f15abe39282e8a97312bc38b94b92cc15ab635c92acad571a942cf88ba95f333042cc8af8ad5316642ca8b2aad4f0a14072809ca9cf539caae56a58686166445d56a38bfa1e3437e56a18a7617042fe569fa62a0992b4ec0f7036e04dab4dc57d22f104e607b8138ad33487c43e5421a8420ec20bcc1792bc55a5e073969588de129ab49c5d909515a4690f884081c310540708ec29d830364af184431d8100ee06e803aad1f1aa43558d5e84cf099c535568d9b524eac6fc56898a4e5a22b45cd3327563442b44c5291b355a1e369863cad0b4b7437e56838da64822b40c6d30dfd038607380e1082d577602295dc878b0f1428853298a26143429a9328acff1d2419e8ffaacfb1adcb3dc6090d2d502e19c913706ae08f4a055679812e0a1ab3bc33922b959d620d8eba83ff)) (q (ReplayFast.packedGroup 6 0x2b14a1b88f511765a941a0895d05a2277a194caa31496165439c83a9018602fc51386a50ee2175427c87bb077a2b143a286070d8a50dc47a920d119222ec33f8329136d1eee5138a4b154602d4014801514020e7c71d95028ee3165439c8089010a162450284bf126e29bc4db85170e8e0cf443a84f286572b345518a4b0e72030c05f8089010a2a242e985b30966289c2109069136e0224043915b08420cac8614311801e030c0148025002a009c188932b079e1b7619294ba8623003c06180290ea214041e38545062114062ac83ad8ea20c46192876e8517003c0618029051657141e394e5079d0a2e2808311075a25740f389df067e289c14580872cc62b3435289b704861b745448421018202fc0448087069e42f236ec089010a26042d095990b0a292c53785af0e724fda145c59b0b220a2a1d6c311144e021c2809663159a1e8498a86b90dba0eb43b4c7750de316843c743ad93be2a242c88421075a26da36ec3110d721e8437e849b060d111e35b8a088623079c06080bf069e0c421d6c3390d762adc39b92fe8623003c280831113be26dc19c8acd15a60c0406180c10112020c04286dd0d7e3af48888fe720ca0eb447a88bb088e289a1d6c6bf010a22bc3cc87470ac629bcacc8a888623277c5698301018202fc05a80890106021c042866f14120eb455b86b70d7618dc39b895d059a289c188834f05663f2c22184470de11c168d4856c8ceb05ec82b4501ad7e2b121d6c089010e4c9a1bac7250e5e18ea180c6a9156d091e35692ce82eb020c04387ba803b0f94774400f801e05d4123801d06021d5406080b50106021cb088319059e3dfc3b54301803a005401382d706324be200ec325003a02fc06180b50182259c1238089004a02141ba83ad0ed61d4c50e83010292175c37082332136405c84a90372126427431088d0875b030405a879b059e57c21bac75113a20dd2123c31d12d10916119823b047241ca0bac9b702ea091498a8f42848b091c0078233075a2b340ba8245002a10fcafb4247801e08cc1d68acd02ea09140438f43262a257412183152109091602e80c3018202fc00e80b50112020c043808512ce098419090951f6240dc8499085202e035401a846306e6091c1228a3082eb0eb4566800f0466017406180c1017e007405a8089010601e4043808502ea259c4db82610692421c81c8fb32142406484f8247048a035401a81b301f6118c4b74175a74205d2214c0c1017e0d3a0bac9b7126e0eb4566800f047208ec11981750182009c10f83ad159a003c11d806d156e1cdc332865f0d462804569966b154610a47c289de8853166419e915c875b021c55b864d0cbe2b14b318ad282eb24dc00783ad085214040ba8083010e021481a8fad20e206541738ffc8a030224041808520f23ee481f81950f9910a604180851f6e40f483b819505ce40020bac675001e0eb4041808507ca05d47d78f9d1c4e05ec7d98a8906be26044ef8a4b0b3a59da0bac37308c6091c121824500ba01e406a803502ea230404480852d7a40ea0bac17502ee48721d6c05d0112020c03c8087010a42547d890372126421406a803502ea05dc2318373048a091c90e42ff933e090c53f42d1a62a52544cd8ad2843316648ff400f801e08641688ab70c9a2b1406180c1017e007405a89670c7e197c35d82ff15a50e8e392939085ff26243a489b72d3e539c4ef42d1816a0054168879b00ee1564192877085a3418c06180c1017e007405a801500ee259c2ac83a31dca0b4419282fe85a33b9405a801500ee156406180c10112021ca7183752ca21da43c4869905a10e8e06180bf0112021418094e30ed21e2cac0430181120214391893b0b42161a17fc0890e4602142c48a1d0ea24654168c6d905a1086600782190eaa02d400a80770ab25242168c2ff05a228543238a2085a302241688a9d159244a454142d18c8e2a3c55582d114ed0bfe55f8a95157629ec1688a1884330864007428bad76292a10ccab7002a021c013864d0cbe2b1456987592cc62b3410c828b13be4c5418d89b704222574105824320f50a2e06080bf06aa0d3a10cd055062e0b5c0a6830c82770844afb400f843204ec0078aa7158a47b432f8abe801f086409d800f0c4a193406080bf004e2adc18e834f04423cba10cc13b001e0a2c1808625158a0e8c17f8abb018202fc1a9821885ff18944bf8749154e1cdc04480870d321a7434f87890f1a1cb43b587692b72286417f8a7b064226a42db859113a60ce492743a392fe1d2406080c30d761b7cb4f89d329ce26a2180c0c1004e089c05f83531e5d0bfe3128aa7011200a400a808714c21f9c29b89f907460f5c32e8f411eea3df4147846306e619e4b0e428b8e4203040138227017e0d4c10c828b0527030c0608089010e4c82145cabb0c4a3cba10cc0c10186021c33786e104323cfc33c8f70843302247b4413b818202fc4f1813b0eb20d4a09dc28b0602086409989e30c3a003c06080bf01120bfc149863b0e5a1824289835305e60eb409d8f8b09e229a432f8a5a8277021409d86791f22234478f413b810e021409d8f10875b2aac32f8ac885270bfc1ba89e31f0e0a4a1bac0c301823ab217fc28b0602086409989e3001e030405f82ff0e5a144c1a996110c1202245448acd14de13c47c58421144d0bfe32089e31f0e) (q (ReplayFast.packedGroup 6 0x15f421946318c6218e439946358c5e18d24e3c55d0be9270e3ac821b0c7926fe435848e93770f4c73649b78c9e14ba3dfc3390f7d26b630486910c7926a63c68706934b033405c8405145201da4d0c7f310aa0ec24cfc47f079d266e07784409333116c1b88424931b019407580d09313064c0c4497f86fa4a0a4bec0df0dde124a418c291049220c4364497387fe0bfa4b7c1691f2d259e7cb8f951f2648d47cc495d92ba3de41ef911e92bb0f4c1ec8f8c92a312dc994494b99ca1494661494996ea2de42928b7e928f54e4922493b828205c2498c1470eb61432493c5a52aa5248e65f8cb12cca32f248fc36f24c5246e27f8e089223006404e490b80b20e92481c0d51341230621e961690a703741fa8493100f4b4403847e7a51a12423edc3410b3242aa10cc34104311f363a887bb8d9658023c9c00d075519ce3398233045a3c92339d07504723cb214bc297053a598a32dc65b1dc208c476e465b846608ec7d74573838a15cc90b42458ce6091432d8673048a3c8a339c237047208b4795465b84623c82195c6b52afe1b3c37f431186820ce457643078d5e2e02180cabd25910bfe0268076858f0fa489142938ae258fa145c8352ab9065e33c879482771a948a440b5896e513a007c197001d005639a915c801f0a2c05a855d001e1cd40418087010a0cacb318aab002a273c09d897d0e860a4c2c595870fcd0a4e4d282d506724bbc4a88175055645741ab87bf266e19cc2b08834827726942ae831705ae4e8449387e702f60a4a00ac015004e04ea149c0c1017e0d3c91492cd14b50a2e145800e816b02d44c0800f0cc629da05ac083010e0a4c05a86b9060e05d4142879306560aac10496630602248c16388070672267c48585a505fd0c062c587db05ff048474f42c7810e0cacb31800f0e6a23344549677133226b470589a4816b02d4060865b001e0c443dd8301058e0bfa3ddc73502424e840ee891112e61eec4a58a2f2502271a17fc65b0622003c04480850fb61f34460890305fe214c48f490381120214429894a918302144e389bf1376566449d89c285ff1f343ed8311001e022404282ff10a71684887858485ff283404682fe8f8b0c5c91b42ff933e0a4c3ed800f0e6a233c3f788e324be020c043885305fe44dc136897304121f123e6c65b017e02d40f547c5862e252232dc9692bee00542f0c02704210a4e007829326490c06403890b0676240a149c015004e23043e28301027725a4149813a8603166c19587cd001e1cd404480850602233445d889d1236196c29289470b4a17842d78589095e12fc94e8f3507261d0452d45e18bc2177c2448930928f166c04480850b0a161c2d784af0bbe4a7424483931561246e19587cd001e1cd404480850b42161439e94be86030c0419c891a8cb7196c007493f87f618ea49dc7411485248e35786a51555245604480871ca924460418085256123fe47f851b0a4a295a47fca2b0a3e28d232dca9d0cb62a3a468c4b10a36134a460c00f148a196c51d4875a276469c89b485dabf625a2183c00f262a0c1a429c0872cc60caa404c7a11525201e1a08343067a2634149893e8fcf4c5c48f859112211f6e3ed859d12451f6e48a859b12211f3634f8a0911fd1f160078a210cb628523ddc7bb1422163450647bb8b22165c5394793801e198c50a47718106021c73d44f78a8e4e1a195d2fb001d0c46804931a860f198c4e74301801e273c32d89da8527003c98a828b832e19a455841978cc6003e14583111546030c05f80890106021414989811512163451383010b5624dc27b8acd0d4a10840078a6f0b9e16c48998ecd1fe241a4445819711d1003e0078307062213dc566832b07f60a4c33ec4b72c1513de14983070a9e0c043c689810516003c06180bf011200a40438a090d36174c1e7920b04c245f2195c293060e153c18883010b5624dc3c5878d144e0a2c5518981151216340448083010a1a94210832b09ee0e2c55b87370c061dc433e86bb0dfa2b4c24487db20ce065c7f747718d4a020c04388b3116e22a44318e5908aa0824046828512b913de4c08a891546030c05f80890106490453785cf0b624474892844b1fe10cae0948292860f0c4418343018526003c0618029002a0c041e384b70a720e8426e430185160c44149898115122a8c2d983110526003c145832b144e1dc455189811512163406180bf0ba613dc569830109123b4c8dc44f793022a2427b8ab68ee326040418025025226dca90833d126d13de35787370112021c45d88e311ea220c27b8acd2cc61ad456286990e8a494227bd665286e29bc1de8ac4865702d471d83fb080204a427242d188421a9494d856685270a2c1888aa31496165439c800f018602fc0448087010a0b443b98ab7052616bc3d585d30f1a16945048699126e289c56286bb0d5e1d143c989b72bf223d2149c0c30052009400a802706520cac14987210c124cac1e7894702860982149caa306522a242d98ab71496030c05a8029002a021c149959515a612a451383a509120e4c890432b8052009439684c9052613dc1de87ba86530224043808513ae16243c6872d0d350b46188828b15460224042832b05a216bc2da96b885a30c44566800f05160cac4eb8a270d4a169449b8aa31496165439c8089010a0ca425784b10b1229bc27c87bb077a) (ReplayFast.packedGroup 6 0x430c6ae8dc48cef12d42d884f310ee221446491330cee19ec8634dc99a4619846e44ded8e8212d42d88e2c9abb53bc6938d6328be51c243dc5b1096a1d1c279887b24fd33f6a2f8d750e8e199e25a866690f334ec68e8d3719fe1cf425a85b70ccf21e489143cb8a72153c1e387f508fa430c2a883cb1a56198c69843cb8a72153c1e387f508fa430c2a8854b079619b46ef43cb8a72153c3fa83c708fa154471f946d22c60f2c33390bd19fa430c28a853923ee234c46d914311423c2c9358d5c99fb430c0678def19fa35ac2428ded224933f689584851ad5199e3fa83c708fa430c067946d1c7e453c3338def1be2122c35f912a8ccf1fd41e3847d019e51b471f90c319fa449489586671bdb19e412c90c48ccf199c6f651638a72153c1e387f508fa430c2a8854b1a3619b4a2f514f8e5e1c94395873122931a5435b96430d39049e08b812700613dd60788f7486ef1d5c1bb51318e8e50b2894c6a72b35448e2c89664a2431ad4a02511d88c64d22694c4011a51266621e89989f0f153c7c34ee98f463ba272ac31f1ca93bfe0328efe937711744dd4b298eae2ca288bc2752395276e04489da849f1834127511181aa58ca887c2c12c3143ee23d92a4a1b313a4af350cb8d7255b2861c5a3230543060d18edca17b1ad4b2f50ab80f658b2850c4b72cd107060e09202a13f039c761508b8f0a1e0c36186fea10f0194ae6507b8e724f3a3d9c7390f6541e635a9544a0ef1ae4ad25073a686543a189c481062535e63578d78a0e31a84a354fd38d5e3f4a834c5952375419619c8330a0c71dd4860503f8d6a567281ec597233d40ee2c790fa85bb0b74a304d2988e23caa68dcd1b0b6a34a281cd3732add40d62ee90e2a03b1a5434d847f273940660718ec2a0230fec71d500981c64d52800c055239d3ff60d996469fe3097cb244fef83864aca7c0c2a10d2240727b9c4010bea0e041e395991c75247e1eb891e94ff1c8c9c7495d94fe25741f183db07aa3dda53fca7f1ee60fbc1f38f809ee7445c1fa8f7294ff29fc88c4feba68243c27e5c12d02364de253bc3792455206e0948a768a6f165c35788ba829f14dc0a7881a9f6f16d4ae54faf8d723a727ccc82105ed3e5e2da8f709f2b16d492744ad895a43627c9c1330a253e463a08a529f1712e4a244f87824e0e6c2704f858e7247ea7c1c74725224ccc3cb44dd873213727bfc59302f648427bec757077a4f7a7bdc3bd0eae12dc2844f7588ea2872792cf25147d3dc68e393332c0929fe53f912295071e8c5414f6f8eae143a7b4c6a30d622df27a5c3172c2604948ec4f49ab5610b406889278b96249a7a2c343011a167c8a7826e9e871cdc39c8d109e7f182430682589e6b1accb524f338d361a5415086de9e5f5a143834e1980fe3862795c5f911c93c96a3f85fc9e471e6c7874f2186323a3a0a7c4b7247a137402b83a106f2053c2874f1f85aa232278cd5a32bed3c5e02083952c520242388c5ff0e22258c34b4f159baa14e46d84a5b94b647da788c31f1e1f15149814d178a3e4362268c51709a122b64568d17071e3562786c59b249d3c2e2cb945a9e131e8c738471d8c021d2c38e4aeba3ba23d4413888529960cc256acaeb15ae0ce456a4aeb867e0cec5754f0786860cf45b7422b80d608aa26bc73909ad063e0c4818f038a1602782ce9b078d3c0607180a09dff03a47f440a9909a1f0c1d580a900e1044e26781129dfb03e43f14efb88ca4b0a77cc05500a206ba080c10127b919fe33f82fb065d3bbe16b95a129993ba635c9344939759bc4e54ee5867a422c0494ee181fa062a76ec0fd031d3b6e3d08e709db354fc0c8873286ef150c1bb4d2f8d661abc5d84cfd99fa34bc6b44d478d36195623d931e8c97351c9c1864b0cc21954703464ba706383c9c1864a9da73d2c86783eb21953b36015801704213af619e91c09d5b4f846f14e7b8d6a597cb3185f5265d39c63b992b89cab15643aa876e9c831e8c35c91309c4f1b3c7204e1faa7e0bba6edd61f2bed0bb616b8317024a0bb265fc20f02560bba65ec2d7062e48a2569c1430a7e2b2410d8c9315a613041e1850e99270c5c7474ad3862e2c2c5694b298c160f0c31d4b0b80aa012c0b84ad38062045482a4ac985ae0c5c8f04abf85ae57dc18a836b25ea0c2a55dc34106722bc2558c59d16152aae044847925b52a9e3c4836a953b0e4c8834a959b6e16d46ed4a938e461cc41864a8faa661a5a541c2c106d529fe4ae83eb1f0529ee35c84a6941b01a45064a778a7248f2539c3430d662ca2534c3430d6602342cf9410945f28bc39287230b5604bc175816d09bd29863308c8094af1f940874a2f945e1d5c39287230cc6295c2d28d9b190250648fb93b711aa16bc413858302e6499419c94d494af295c33187571b363764a0c85b7276d296e46e883d2ab9295e3ab86631b7d291617c84eb238d290e07d8e1e9477090c16a833b065d28d635d941b06ad28c628d84d0945f1d643318c2a945716ac26f84072cc1134625883930b361342514c33f28792886107813105dd287615392de94332ef400d9402942b1b6436f847b0d3528462f589ce941b07d44bf4a0186f20f1a4fcc4732401278e14e8825050925be14d8c9292cf25bc76c82330472259a4edc47b053626324e9c6b7050d27461f29262939f11e4b4d463988f2)))) (q (q (ReplayFast.packedGroup 6 0x133c0228396a04713a481150ff81120e1c7a550b78eea42da878d1392c1542de39984c7898e42da867c37709824f4285bc4c500610e1e1c395a0a0b30d04477502799e2198c67c5007807a06549624fd781de0d8c1664eff897e15943a985c102aa1432755c1bf0bf9104624d84109b1b36347018dd70a2e36ca73ccdf70b6a372a712c1f1051e0922631c6b70c22093434b4bcda2fa53e25c2c4eb1ff9275e0e18ea88d3b02e406684aa8d131b1c0f18a1c8c9744ec8a293d883fb07f41e492330d321e3475945758a4e14945c240ff80ca012407f440f809a0e92194c4bf0a1907e635a86fe81371c8c39085830f1a1a5a030c17300c205a40a981f9053e0a9c15181fd0136079c194872f0e422f32194c17300c207e414f82a703fa026c0f382a30d2e1ad4194964d29d60d2a1b6d40d0b3a166c5924329a2820d2a0fec60f085e1a7204dc17300c207e407481bd03d60d9415382a3019e05740b5927102d207f43c686b5013612a419485d5260653e4b2643298eea160c4a987230e621db431e94af0c9601cc20741fd86ca0a7c1538299019e03040b5815301d201943ba95df0d2e1a642ba872f0e42184430481090eda00c403984a526ea192a0fcc16b02a605740b480e9037a01941b681eb06ca0d8c0fc8eff01a200a404489d706521e342ea8a090d361a643218e2522c21c1a0fcc42d06a607e42c385890f1a120434c86950e5e1c84307810903fa0c3a0fcc42d00ca1cb426384c514fe07f40fc878d0d3507f60fe881523121adc02393ca86db06f40f3834e81371cb4344858680c305cc04d806501d216940fc836d0112018439787210d1205a42d287752bbe06f403280e901a20a8c0a98bcd861e0d2a030c17300ca03a404d836d0b4a07e40448a1d00c21a5a1b6c5a503f206f42c3872d0d3a0a9c50e89d703c20d3a0fcc0c3085a16142c38e610e5a1a7204dc5a501d201940438eff085a16142c38e610e5a1a54030c6b7248605746324011a00e39e48138eaf20b203e403391d905e20bac13081f905b60044867924904e220947eb90b7212e00f40ca81f100c2026c5e68f5d18c60db4018805921da0dbc87881bb029213f43f190fc98c703e403e8c62979b401c8138e791d5e416403e80f923b20bc417582610022433c9248fd7032a209484b8271216e07c40308bcd00963a825e6c03d00ce096c107953f06da1ebc3e7808f01370354755401185d60bc481391d904c239e4757905900ce401c871809b041e47c4a9f909706da2f3400880db1d57054c7ae4bcd9cf2401c01e8fd7229e503a008c06104b603e403e8bcd1fae09d485b81f100220c0c117810d21fe3d725e6c0f9032a2f3204dc2eb204e438c392873105e2401c73c8eaf20b203e4755809b2c763f5c85b803d032a035c12f8bcca307038ca0750279cf2409c071940f05e1409e17890071fae00f481380f71cf2460c12d82eb05b657ac82c8195233e433c06b8bcca307460c867919fa436438a8c1d18303ee206487151839fae401c73c90b72306065482c95eb020a0baa8c1c25f01ae401c01e902701ee2f3204dce7900a2453c04d50f9a3b20d2a73cd0f91cf1458e1db8644a29f02ec05c91d906a6438a87fc19311d943e603290070326476417882eb02a6409c0b580f721fa43e47eb914f007a096c08687e10fca1fac3e795e9011e43fc05380d72ade433c27690f108fa438c0079206a1f305ac87e8153204e03dc02f80e9026a0f4416d81f90096019404181a5006241641b695b304ea42dc8b190ed2bea08ac87c90f109da578c8c78ffca2c701f402291df0fc21ea48b181f1212d39e67ae82f123b2076c8b19097045e438c73c90cea2c747c4871514f85d60bc40fc804b04213f0e03f807b1f854526083937b0ae6137a899c7250e5e18f25cdcb9b1afa1acc5e34b9b8d621abc5cd512b8d621abc5ca50698b6641a2892c7450b661e5a863c7370d5257e21bfc37f2a1916ee93285bb2a191276413888506621c6c24e50c5a35245c2049d1d301253c5623a84aa9e1703a409a4e2d846e4a4210cc48b043137d62d98aea91af20d446b4ded88f610ca57fc88d111620bc47d8afe9b934ccc8ee41458e5e1cb40a2810898cf319c3578c8c9b7f1d6c6df4dc5847a598a2b4c59d02f612cc2b4926495d705ec2c98aea9b7f143c6afca93054629fa4a3c0c12a721d6c913894687970f2c9844d5d8b3223ba67ec8e3249e497c38a906495ff564c832450b897e142a57ccaf90b3a165457f48c98ce2092243dccc50d8a331a43cd3b919d1142e28585808cf716bc09987b88cef16bc9db46678d261cca285c4bf12a63abc28544f38e4a143a17ec2fd06950f2e751959887531cbc392872b0e62080c9cd96590c79063e0c7858684b314e42a787f5078e033ca36872f0e4a1cac3989149079614e42a783c708fa033ca3685510a9614541d484f30e6a199c33d874110f621e416983a904b219da43dc3cb0a96153c29c85510cda13ca33dc5150cce19ec68e86611b7d19ee1e3847d1c7e1fd42d9867b10ef198c68f467ba8f6198c6af46679b920ea46f68d370cc237d2279c51509960ea42798f1510f63802279c7f5078e11f48618e3f0a2a0ea433d8cfd0fea38fc1e3847d0cf614543a383a90b62199c27987371af913ce2d884b505a60ea433384f310ee23243018d7c8cf7) (ReplayFast.packedGroup 6 0x440a032c6af2b8d007e39884f28027004c9f38a59003e004c010806700ca25d403484e72b9e156c68b89e511aa1654258886f09a6042c190817080d3004c4f4801f00260084035806900ce057cacf80b712ca0c6c53f8677248d02de4ba959f00420c8489d88d510de1d0c4f28595016e134c257867702be01ac03385130eae195c4fa40b793ca042c52985af159e0baa00fc013003e27a429c885c803f2964273801312ea147c0af8a8b276d004e52c897500420c842fb80130a86007cafd8a990216293405b8ac3236102de32b8a5c803f031401083210026150c00f8a5912ea03242ea816105d61c9439780c70b6a02da063c06b00d2195c3208a5c816f0084190806900ca426c1198f60803f004c2a180210642296494189750192031c06285d50b6a0d4c873401380420c842fb8a85003e162c52c80c9018a02dc03580670026245c1339397059616bc5358985148e24cc39c8a910ba61cec3ab8571158202745118217018e031403483531366438419e8fb30892493a535ca5900420c842fb891704ce01ac033939712ea14945488757236129365238ac314d5245e010832100d2019484c82331ebd007e55685f7003d09ee48b82ee804704bc8b5873109bd007e52c80c500d22a140118267003e08ec119827b06ce05b4846427b80d2019433993612132058413d401f8046296472e8a8501920314032801f02c205b417581890e6217542c18a4d1ec13b8e7788f131dc63d5c7ad86291ec109ee010925300260da413d8ea09cbb2964011826700ca00841908f5e84cf573c133402380d6019c0119396959f01ac033936c8047008c165c02100d2019c18d8a7f239d008e52c80c9018a174c25f8a85018e007c1a9818f00460b2c010925306d10b2e010806900ca0c849b040238042031c05b87892696008c165832106d5008e06480230d6e10d22b4c33d0ad12ace35b8696947b28f41774aad86420082542c1db004129660f38020947b1cc49c34a378b423b6a4ffc5a324b127c62ae8432922f1cc427145cf825e48da1a8c6b70f1d008648b8317122e057c0108351064a27fa1a8c02102be198c4f84021947a4a3448b8013004208441738325146e291c559854f24e239741a8865f159d0d465358a8524a6032406380c500d6019c35c880912ea173c2d88351221a40b251bc013004228f4108891705ce4a345568a590cc628da52cc6b924a6153c9388e5d101225d4526866314b25194256c51f09592ab63348aac947b28f406380b700d201949404a3da2e64a6c921928d00d601a4523812105de195c1d18a3ca537153c8dad1b50e6245aa556c66315594a36265891702da53fa941c5590a8629aa940c2cf048949460538070a2e745cc2aa806b00ca53c2921c325122d185e30b929ca39f01ac03385432b5d17de2a781290bed245ea85806900ca245c84782331ea946c651e8649146d241e09789072cc12a9e2ce933093e7169c4f9498f8b4e17f2496c12914a121760948e5c8cc30cec19e8ae285771a7c4c78b9684b30aec8d8873102524954190825924fe138a12cc2bb128a153c28a812923621cc43308725125a1cbc395832123b2490c92a878d0b1616ac2d18211003609644b4885d172e2a9c9698adf95be3824878c6651a912b7e32c864d1a852a9e19d833d15c6195c56f485d931e10cc23d80cf04a21a5a15dd1b1128a153c392892d0576574c2bd42bb857604a419091d923621c9449689450a9e21740e9835290bb2a0c2bd42bb825221749219255041e0c8405d82bb054e0a849288aa70506473c0ed8ec292d31cbc392872b0e621904a56837490bb04a442e494582520c848ec85f712d225122fbc0650bed2516094925523621cc427083212b7e1c9449691d9248643c44a2857aa4ff0164750526386760cf456c5251819e0a6c344498f8d2a1a6c1509642928b01641088a831c82074c47280cf06a519860f391b10e621984b058725125a49443368a608cc30c8409491d9128a46c4392892d24aa0b6c3958731248601644c783990cc24946647866518b51986190812924aa490c8ec91b10e621cac39282db128a01644c783990cc229863318c548cc32984190812923b214a49288743235e236c45086612a5e3182928c66117b1263e018815f0062421c033898f0a9e05c2530d243064246c4398812912ea47644a28725125a321c8788a6118a543c67c39613073243c2921c2d9236148de2d584e4a46b1bf437f80f30176033c25292a8a457012403b4b31967216dc59850cd8cf24332914c0852765489e1768076a43b082c40b91288af74874331857b0cda350290ed21d2c96353290ec65f0af5486e6f385b31bf10ae615c8190a23301341ff83d781d201da163c3d7058d0f7688f83dd2231453657b817b19450a961528f0a9f4f01ec0408fa68af315e423c95669dc302148a690b71dc126864d08136a42305ec96642a582ba0a9247cc6bf11f1482e23583b0a3771d6c28786430e521cc48d442a5854a46ea901c2af056e2f42900c7370e7236a28ffc6b902f947ee2a391d38b4e13928e7d13909c5472e3318cd0854b05a415251a9a936551a886d10d09e213ac885510da21a13b488a42a583ea012c03282eb05ae087c06082a5235146ee82a9392a3530dd41db953ea34f1d648b0519f824e13828b0c2d72575453e0a69054a28b)) (q (ReplayFast.packedGroup 6 0x3a1c17b85af24ca599c0998177065a026c0f881fd8c2e166468741f183e211b40db87430e6a3af468d86a31c4a20c440786011c423c7c27781368137209c19e9667047a49940b986bb1a2234cc88d965324d619c468f8d3f097e598c04d81fd0a250cb68fb88d5104e0cf4b33823d24ca05ec0b982d511a620743a182f7042648c48a3846d1d0e06dc2d791430e6a176419683cb0b42254c2c285830fea12bc391872d1e3e190430086031a8a1ad438843cb867a1d0c39a84f31a1a3af468d86150d4638942df889910210cb619e8d112236594c3ba85a10d3e3b42188d1f711aa2c3c57691470d76574c584926315b219dca1e428f8af603141318bf504b22b945f6859d0e7a2f541968ae517da45cc5ea87350a36142c5f78bf117d612cc0bd813b0c922fe45fb87571cf50316131857b06220a3c46b80c50796145446482d5161a329c57b8ca5199e166465048c986221cd462a8c3d15da314c7f78d5c87970c448fb93b72386235446988dd104e46ec41e92652c4e05ecaae8ca2818b235c188873519fe14544648b0d194e2bdc80785af15d6328c1e581290189403e2d387a10bfa327480786af2342328a586c66316192d8e25c9638961b478c8d4911a91930c4461e8c55288e23242d78b63161933fe18891f711aa234c41391c3237649940ef914c91af2fd45ea8ae517ba557439a883517d61abc2cf95f8851f098c1478cff11ae3476331968a993f50a458448d78622327c33188d6994332843578c9c99431cd43248bcd1951235e16a8d11194e146c68f8ca124ca20a4413882111ad32860b995992235327e188873518aa313c61e8aed0b3a23267f788ee851f098c1888d1d0e8632848d788d511a6209c40e914723860b5493296671d0e0bdc0f8828f240e077c3a191af11aa1cd457b8af9193e3af4a1e8615119249e47fe51c38622077c61e4ca19a3a0c448fb88d5104e470c932920703be05cc39a8af7193e05ec2ce8ca30c2a5664650520783be329a8e1c31118aa313c57696531fdf1abc6264d1d97ea2f545728bed0e7a1674196c32d1d79098e0ed82629a370ceca1e4cff8cc62fd22b8c42f0d29098e13181dd0cc615c25f9cd1b0b6616dc68e45719a664fa4a2c426384c60774331857096b316948e189528c331abc67f45719a223fbc653857103bd098e2bd8bf517aa098c0ee8bf327d246dc5f7426397ba098caa78a5a865b1abc5f5426397da2f7419c87350f4216a47388bf90d460cb43ba903116b22fac131859b08363a9430c432d8d462fb439a8bf1065a2faa8e7d1bb11c616644968d3aa377450c92f91c70b5e44e493251b18b664cf28d4d44723c616bc89cc17326f93b5e69891b7227216340ee8d3a9cdf082476b8e6f0836063a8d0c17b0b264c128cfc29d2b09142e28a936f17de1684acc85c11d4a142c75783810a2145ce5ea833d15c945b6104913d8216495288dd3f31a5513ce279911b16112f363a488bb249e207c47a85af05ee0be43ca821302661aec5e651399a624fc4693511b8b3a164c68646d58daa1b5c06842038406095a886c90f0b2e342287fc05912653d3e0bd8f4ea19f0c5c62850b78cae34f2846c1290f89314609491d8961b2bb42c98c50897712ec2cf859919fd12ee5868597160d09ee271827b097a12ec1078761841a00c2188c3110ec230f242ec0bb22d90b2e165885d1a0142062a581eaa05b16ac93884df097a548280ec01904a140061068932804716ac0978023246e4e1c02c90809fdf315419c8ca696c74a7c86147bf84861efa166c2cd187a0cfc5b14fe985c249fa7e5c1e901a1004e00992289eeb004c8dd4ee180263b827b0c013216d131e00984c69e97004c8d44f49802643fa797c013233d3c4e00990ce8d13004c344425980260962778c0132001049e0098126928f004c4a34eef8026407276cc0131f953b1e0098f489cc3004c7ba4e5d80263fba713c0131e95387e0098f2e95a7004c5694acf8026387a555c0131555040600981009583004c9bc4ab18026533a556c0131db12a7e0098eee9533004c7134a91802648ba4bfc01312fd2a2e00995f4943b004c50e4a8580265532535c0132bfd2976009968294b3004cb2e4a5380264822526c0132459291e00996129463004c96e41d980260762511c0132ae927d6009952293d3004ca9f49e5802654a24d9c0131fd1261600992068307004c0c1497580263b1a0e8c01303a125b60098e6080df004c03749658026468246fc01311bd034600980d0892b004c24a4031802600c2499c0132271245e009913c90bb1abc3548d068f67106c2c4476186720cf457b43078d620c1a33bc59d0b362c1a30cc8cd11c621c492f8619193a32bc5188ca08c331864121913717f62fac5188bee8c3334146a58a311a45185e2ce8595161918563a084b105aa185c30a86190f6518ce3a191c08bef106c85e4571a75634ca279c58f1561134e8eb911b292d0cb6301842109660e4c2cd8339253a04ec9d38761065911260159414859b0cec19c8b7085971aac3578d4081cb55fc07282cc84cf3464a6e8d4282bf004c26395fd0061032639980c7802618ca062c51524e253ea05bc393193d01ae009812b2a8500863d09416802700840098323002629640358559004246b4009896d153e25d2035c01322ee0082034c36f0729019e87990990c56) (q (ReplayFast.packedGroup 6 0x41da08ec33f16d1008e16b802302524a4a011c11d00461aec46b914680df183444c4023823a008c15c87750b9a01ba15cc2d70eb20ae410d83050c163a6c31d4305801e389a15cc2d70eb2003c31f863d1d361834713406f8ebe156c46b877512623b52011c11d09420ae403785af0d760acc36885a70f42003c95f8515004645245b194e10bae25b475581910de6179a15cc4a10b5e047446b902900df128415987a105ae04743ac800f060a08744d28a5b0c763c1415c8785032201bc37e44a185ae1d6400784a10b4e04a42a595bf0f8a139439484bd1c6225fa250c11d11ae13cc08e862f062e0acc3d082d70eb20c1410e89a50942296c437863a94b7086c528c00f1133182c713486f91323c12317c2b3001e21bc31786d106271b4c189462f85661e8408e8759060a087431749c38c1a1cb4305812709bd26a657785b715e126963d080bd093250fa4b5c66315e51286007834f01a20c34250899b0e0124c63368bf291af19b433188c99a3e146c6884899934a119a317c7a1001e21bcb5184990627075406843058c7e44cc31e87270c163c1471f80cf017a50fa0a3c34115a9047608e84f31652003c564821b1c4d0476159800f0a2a0c1444c862f0da21b4c25b82d71192051c18985a324e2418c453811d1581232625b87590a1224c431680d11c720642317c305113214541598b29001e0b5c31788c9023a2b044e18030919312dc31bc3a109c118be25b8a21114e1e343c59234860b1d640078ad2828f18dc3178f6f028e0c148318e8a914f468c26f48998ebe19b468e486f8f4203bc25089a92ca920463c6878b0dfd1ece36883bb0c7d18660e580d08b8f150c1bb93db0c8612fc31d938b19791716240829b01a10ace33182b2892b16d47c842b38ebe59343af82b30c3215ec03ac143001e0ddc1de872d27b6520c2e385c5043a034424a80752b9118663af86192c991bb63598f448c3318640f382b28c9f0cf457546198ebe15ec3348cf11b964e845a582b3001e1bb430c8de50b6e193c64646ed9696369c28d859d23ee235443788d10dcb042c82a467f855e4a4233bc5932421193e1a08aea8c331dd42aa84b914a2269c16e86178732049a30ac59d0b1e2cea159d3a105650f162da8735078917de2cb85951aa513ce35d9146878b57cc27988ba856712741598d81078a19a4646833d0b321cd4afc88350bee557467845f7abf6042c969905b0a2a25146d344f38dda1b949f744ef868e0342183c5b50a3e4afa159c4f3060e1274a2282590e6a17dc30a84ef15e62c041598adc89df0b5c27746158c9e1cd46768bc105664e22277c7730eb2182405a8733097213ba2fbc735191a33c45a58bc52aba20d479a8d7a860f127418384f3093a1d7c3d386b70ee60b5cb2783c5268a182405a84ee89e713cc24e86692d5232345a58da7178a1cf42928ebd0a671acc6bd44f389e61274183c773001e0b5cafb8ddb2bf6593c1e2820d0eb218241838f6109dd0ace35682b32ced13ce279849c8a174fa459944f38cd232346788da70a4a296a277c669191a372c7a78de489830b5c82a831711be0ba224ec6691bed0f163348b4a865b0d04b2943078202513a147c4c1156107f656c859f1701066e2bd809b1a862fec62d873703fa0a3c58b833d033634ec2cc8307062234c477491bb17161ac44714311867a56f42d9817b093a23d2183c57b0136350c5fd8c5b03fa0a3c58b819b1a76346416a832d1a62166419e87370e920c445c583071f2a238c9278d2724be16bc25f926529ba34240b987b314e50c4639b8d090d5e59fc131c6bb2ba5066e6a18c5b04c62c5c0cd8d311dd22e2c35884b90eea169c19e8ed11db658bc6a582432cce20ac3f788b51cde09b20cdc33d0b2605ec932882d1002066c9668d2683374c24085819a84c72c5c68c83111a6216843ba859d067a1e8c16a82631da24d9476d962f29ba34245c58d4b0486180cb33867f10561aec3f7886104d6507422b4311867a0b5439b874902f612cc9328829105a22f444586010c060c44765428f8af607f404d8d4317f6316c1478d3b0f460b5439b83c51a3216ac7388d4b09de34c4774910d171513be1e28d190b5639c46a586030d4604bc16a87370e921634ade85b3121e23d49808b8b114e1ae474e94b90e5645ea1e2c2d5065a34c43ba85a51ce24d946a5896b17150cb639b87492b7a16cc25988f5260222143008603117e0c466a485f71a950a3e0f081fd8136316c6a18caf03fa34ec1478b1706721cdc1318d5c851f026c0fe8d3b195e316c6a1873717f60a3c68c8263195e316c19c8bfb23523b5a147c7370b2a098c19c874923623e54471924f1a62349c92f85af16b107f604d8d4304c632bc62d83390e6e2fec0ee8b17234207f469891cf1a31098e3578d0883fb167439b9058818b16bc0bb409b818a096404d4177896e169c98485331e49026e14780c504c6026c0bb8a6103ce5a2c68581fd05aa14543a18735065a0c4440f88f505f20bdc32491c70f2a04cc10983c51a250f2e19e8df4865b0b5428a87430e6a1494196881f11ea0be417b8649238e1e5409982131a6a0f162d786bb22fa0f1496a9480865b1864afc4311abf21abc67d41f18eea1684768417783ce327a04dc28f0e860314131857b0dc647dc46a88d3104e450c40e831114c20b54918833d228e) (ReplayFast.packedGroup 6 0x8c66788d1001e403c41287b312ca06ec321902920c725ac82dc33b0cc62b72814c8d11fde18ce5cb86329fdf008c3318ae89f97198c5dc48d184b223441a1833d15cb198c5b548d1972e23446678735001e22ec46a8ae5093603fc0be87010f1a1b4436994d109361e8c7558fca81ff1cd445d88d50046003c19080ff104a1ecc7a2c1d712c903fe24d8023001e0ba4178872b0e4a1cbc16c8969076e27a407f80571e892b964688fef064207fa52ed48b122d07fe66781ff0f46008c1b591f1037a1ecc52e87010da62b9252ecccf0e8607fc01187a306d647c40de800f14ba18fc1de85c7238107fe01183210f460dac17481bd0e4a1cbc0ff968706a53fbe4688743199e008c190900f104a003c3d9896503763fba807c023001e0ba41788969076e400609289e89fdf4704321c5150b8e1d5c1de86430c81234612c88d09f23008c3318bd88e2f1c5c30d48d1972e333c6188ed91e9e0d0c74b80230e6a23446bc8a6904862f62468c3430e6a23a44398209064223427b7cc2b0a4a4b4a7a7c0230cc6300a468c02305e20ba4085896911a20ef43318c16917f008c3318c2118564d5c45f856320751b1e40886c71cc21c1a4d2d27109361e8444c85a71d5613dc98487b7069a1c8c39689a49e8b534420c4f25996e167c5804f1595d2167c6014ed98046198c5ae4ed7a7f625a4a63837d07493b5600784b7077a3e1c1bb8ebd92d204fc5584e978046198c6064c318046198c6184bc98d661a945e44e87831a39be5f682809c4f16548e04e2581c60a0a6fac5a71035372607e92709b13008c04dc75f01352c8e6b78b230b222cfa6b7c59f0b2635a26acc3e11ecd007600e935c9aab039ca074d4996f633bc51d8c469a8b2dec6778243188d347659d8591163d346e1a18b7a9a23164c6b34d0f91de2f9a686cc090b222ff267fc6fd26ee18fa293c5210a4e362267dc339067e2daa667c023197b1d7c65cc66d013532963d1836b1943074c4b24b9584360c2a5beccb9172a1a945be43c58b320f1264fc597249644c230bc6171ade166c6ce4c6b98d636842cb8d5898d71654a474bfb81763a5a5fcd2671e29263e06684812102263a547d2f7151d094e129829527512eee8fb92d311b64f345dd4bf198d6147c6364ba3977614945d14befa94e476a5f6d40f05052fae00795d31c8239845414bd5817a03340f54b63867e0d0456e49f596f60cec62346178b2a165c6aa444d8a9e49c430b89a686bf0e644fa42b3801e1132011c02305661aec1af873d0cc6195c67694e71911113635c81830e0d0ace011806f06be0acc5b1849b00421c0434f86b50d72560c15587352582198c577865719da32247028bc125220ce48ae8243106a42fc409844d04d52da639a89270cc6195c676967719112d8e011806f06be198c0c78b690eb6050c2a18b630cae33b46448dc92ab92da6331818f161a345c46e883d0cae33b4aae8c8896c716bc2d9832916c3195c6f04b598cc6063c2da8b0c9613195cb124aeb8cc617dc0c74ad58cae33b20a3cad5028e0cf41a18b6089c7162421a82e9042300bc00d82108827167c6a9435f83ce09641af82b3001e376cafb95fb16122bac1a2834709c62b9423f8e41042200bc1d2815d08252c3632b8dc695d70c6c5418aea9613008c0374af7a8aa3762578d37d08f203f21afc2b32ba62bc41a3800f004601bc27187a30dfa1c041af89651bb657dc108802f2bf6042cb1086b50f1a1a7c09082592b46249c49483a50cc62bdc32b8dc71b4a47e46f94af78e7a008c037873515ee493c2d785850b0611dc53f814d08252bde39e8735117623d4331924f0f2a2bdca2a8eac95ef4fac9274af18566574c5754aef8cae35da575c31515b357dcafd962114a7052c18449278cc6511220fc75f0c92107a0c7c6571be503c625f892680df198c33690b6804701bc1598023001e03c436981d314a503c601182b32ba601bc0c78345068e03c431f96212bed03c6007847101e203420c7c2b30046574c3ac818e80df0acc0118ad9068a0d1c57286d11c82376cafb843f00dd2b9600781e301a12b663ac8023056639040c7c2d7062a57dcb10830a81fb12e42d1818f01fa161a530c2c50e0d296e3d1800f12ca5a040684a51acc61b2c3dd95d3102927ce05c94aa934b1b4431d497f8d6a1b2c37e44e3868e0d144374023a19e008a270c4f709c2138c29a85a30b9924c6510900091af1ccc3c384de91331e844f9462f8eea12e43994075801e18f431f872d0c1a182c0938074860b1cd43ca88f511fa22ec41e835723960c1c43c41cb8cc62d0a0e4c72d1db228aa03ad39507f61382024c39b08320124272402380460acc03a862f0392072c00783050da224c2182c1c903960c141dd88990f650c1600788d7043a01ba0e4c31705ae1d6400791610616072410e830511ae1b4444c49318da6235e2ea81e583ca0342317c2b3004601d431788d70566008c03a862f09e601be3ac800f00de18f246bc30509e6226610d875914a218ea182c21b076e0c12437c497093e0342070c16301c11f163318db48bcf1e842aa85e68c5f14542e387a10936179e18986d12d45171e2e386630baf534c6cd45c78cc65062189c00f0f42126c2aa81e506265a8a03ac759077a050c03a85c6809f006402744a1809e2b0215cc05705dd013e10782ef009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fa189c497019e1ae436887b30e02087c48889e283971ae45f6910e81c3038439e80490d72333c00784a1039647fc46881830626170c2d78367199e012435c80210d7647fc155879511ea23dc47e888524e620f48fb85cb2396146c32145cb86b24a442e541cb81c2072c182c41f27d205520e5c0e1009212842e3802300921ae4667834b03960aac8a386bb03ca0a7473741e585561c0431f93950806557a0e5c60d0396079419e8341060918369f481e523962bec2e5c34112d512861908bea83cb171c9db873d235e237441e8ccf03ca0d5c3e291cb0b6a21e221dc11505dd038666780490d72008c2e580e111a2270c8fb88dd107a138caae85da81c3150c35c800f0eae0ef44b480e108760ddc068813f0da64ffc30684a081c325a439689170c82083414e82ef05d2038414248d189361e8495745cb8d720b04ae991ff1d0e1e8c2a18a5b0b9610ec2d687290f1d226649387350f021ef42ed95d504622da220fc41f16191cfe24f8a608c87248c663441399f627d20ffc1ff0825175ea0c85d683cb0d5c57c41238046470438987430e7e303c7a79439185d03ae54a85b3277d012602481dd0092079407585150b56333ca3781232892524c4d280b92b5103ae02481e501d6190c011834b199e46dc2a78f8b0b9a2d6488a464383b60122319c12f299117de2598c968bb7198c32b8c8883cb03ac02481dd03b605544e184e311a207942ed863283cb3a5c2ca864281ff17dca6c404981fe333c0f2849b0a8e1e842d38eab1132169c2a38049125a04a451e84f71d4205a41a6841683cb0d9c58480eb09c607945cb887a9613079c07f4b03968e0d0c5e0441388262caa56acb631a362c0207fc0ff01d6096427181e504b2138c5cb892710f71cd447744e38cc62b5207fc0ff09c603ac0a3873d0e6a2c645d188bb11ea1e5432b88ef19ce149443d40ff89c6051c5818b1901d6008c9698b7d01fe195c5e48c049607138c2418b19028e2eea271c4e301d6270e331875f1611138e58c80eb0f461cf4667815513861e342d693b7228e2d6435d86fd0642150c25f800f0906127c24b8ca52ac2275cae588110b5e0afc2718e8d2c05270e075815516322e5c39e8ccf235e4b4c46989c322864edc8a395bd0b5e2d645aa854316052d563318eac960712fc4a985811d5e4ff428849d793ae070c49fc92905d50556331818e81d703ac0ee80eb02aa24fc28a812f146b40b407189a5a46e4bc481649498676311249fc15501d616ac667812f29921cf44d291af11ba20f4469914311aa209c3ca8b030d7623441ab82ab127d143e1cd839913d1055607581dd146a14544a480eb199e008c2e38757077a25a46a78775097e143c399815524d928d607581dd14692b965728c010b36302a572c5970b2a2ff251ac0eb12921dfc4d28a351a9e2b948fb88d511ba209c41e835916052b963ba8ccf00461d5c1de84bf12d21ccc30593b7280616bca8c4a35929226943bf8ccf15ca451c8fb88d511ba209c41e8a351607008c18291cb27d23f2c5f28a3b19d12b9601183bd09e650c49ff494981d607744a4412b85d20bc409589e880d701ac4f482ea929326946678ae517461d7c3e288d1060a0cec4a44ae5934a2e5c3218743235e470446a88d1104e198c6a44ae18e02209431f4ad78dee50bc31d49c39db20cec7c849a583b603aa4c6c98d067e0ce45aa498d97a60cec5ab48d1867e0ce457246439db23e4419d864288771d5c1de843a81d703ac66788d1124e151c4d245db8efe176a468c0eb06cf1d7c33183668b971d5c2e5854302820ca21b3c1ff232e167c59541ff8b3a166c58f40ffa276237441e8a350c9503ae07f873501d607fc9e088ef03cb198c5b140eb999e003c075836709361e840be85550e021e3436886d31d5607921b3c0eb01fe0d9c66788d102522e5c677893f8a9e003c408870109be13944e18723127d23461b38ccf172e1f1661892d3249a1aec28a85c70b5e3df22f3c12928a50d9e1a183410cc62dea075c0ff028e179c07f921506ce03ac0ff80ff0f8a3fbc3a180230e6a051c4b5834b1176432416a881f04620bda3e2c02301fe03ac0ff82ab028e25acac1834b002a42cc581824315ad03ae0758ae101fe051c5e680230696333c4c690b311a22e5c16a873d0e6a22ec471924d25a6468440f88f5237616bc28a8a451ef61f124d2c12913492b8607f80230696051c57086bb172e30c2570c0ff2b0642cc4688147055603ac8748ae1172e1cd447188cf002a46848dd87ef1a8a52c45bb912919bd2b8639a8ae5060a45743588671191523464688f9081d703ac07f8147199e2b8424d817d0e021a7c677c6bb18631cd439e8ffa979b55e41d482e895c3008c1a5898d0c860b545cb873d0e6a470428a8bcd0b8d26365728305055e4322075c0ff01d6051c2f348d19862090c76c45e7999e126c2f385af172e4932182c663188d03ae01180ff0696560c0a392152af60aac667873d11a203ac85983050b8e4b4c8d7867111ba20f41ab8f6919dd03ae00783bd2b9203ac4c68eb10da618fa468c0ff242a333c24f81ea8c87008c6188ed91d2e1a9c3318f6e81ff0c8407f41ffa89a2b8207fc2590f46333c00781ff093603fc1b5870103d21b4450e40ff91a2418c0ff8ccf11a23fbc5cb80fe83ff23447f78643172e25ac82d81fe8c87) (ReplayFast.packedGroup 6 0x2ce2208cadf19850d362d384e5147e1e8424d961508223aac1a64adf8a36334230ac6151b26164c5954ad78b26164458e4ad3a4d22b045424a95a9da34324f1c9e30b3616546b84a738a4a562a530c08701060a1249fcea9127d02de1c780b692931bec292811d92920ce408e4a5b842e37823b8c771030659e40684a459eb63d8c33c8f3c9457166c5c84a2181ba01c2464c59718b9149e29388c8941b083456744f7a3f613dc1068a3c929325245bc49f58eea168480949e9847a599a483d525025e49fc48349e39aae165c6cf49cb86720cfc5b249a596e60cec61f431386262c6a44cc0d5113116ee19c85ba80df01bc56f498f81b2401a29ec53d1dfd25ae06a8ff0889b2604226492985323f5a493c07d1f4d248e39a9200922f1d1c52249119a8e1a5a468c75715a5053e3a9814e917f167c5394899808239fa448c1b5112121e625f8ec6909f11c47b94113808a044a38ec7370e39204625f89ca85a3164416848058f425a8a3e2c2d72ac515d62ba953a8f07201483947418b3635e22bad5410aea14a45cf46fb8df62dd419d8c408df70cfc19c8b668c971ae440446338eae1cbc31989e88c8b03f421a80cd12522bc21bec37d0c77015c1d246338786191227bc39b0732049c49984f68a77198c64640498a76508a01cc6630cd2012401c8c8d06720cf467881db169518b65a183431771172e2e58af306862daa2e5c33b067a2b722e3cba106862caa1d4c3a915e60d0462343a986720cf458040398cd200e20e6c5ab0c65055629d83a8807301241708155007201246c085cb0e8607348db830724ba171a0e6c5cb0c5a389c30641558e8600e40248ccf0e6a073431d85e71646360445d88d5004646bc0aa881b0f0e3b52321c5af28450dd639a90588073077432180490ebe1cd481383752c9a00e44968d811ade4162321cccf0aaa2514024875f03c200e4b264641958e403455745c78cc635ea183c6631b950ae625a85b71efd01ce29a8f7a807319a4024864103ce00e41ba859d0c1900e602486410ebe1cd481385c71b021e0441e82b90072198c3b18bc48073008c66783bd12d21554007803905d20bac039820d029a3c4a15ccccf077a155415c81690092333c39a8417082a120c1c58663060d0ae60118ccf077a25a42aa800f007201cc0ac81631e26083417740398046333c1de89690eae10541a5803906fa0e9410782b88b8f012439e85c7057a470226ec00f09b91906334863b9632012417087430c5a171c8e0462d8b961494306c6631b4d172e3318df68b8f01246c044dd92d20edc4f4441f9a3a167c68843a9897e1704a114201897e08021bac66316950c4e2c68b1c860f35ec5a58eb717890c1619e91a085c3008c3318c32857b198c07041558cc60552100c54328450736024964e82ab37dc28f8dca81c3369c28d8dca80eb1d043a18c168093333c007804901c201d4091c5ab025e09ec1cd83990402279203ac07501c2012435c8ccf02aa390409191ff0f42008446882c3131d048e02480e100ea1ae40aa8e41060a206c3c587070556048a0aac0e104b2008c667807509361cf439a84e3124e07342ed83390cc622646874123839a2da203acccf0092038403a8155041a083c00781231266291c1cc960a8247012403a800f199e038415e8155041e083449982e10a9e048c3c3862d02d2105a0aac023001e07244b483b702aa27a215ec6b90046003c84587010dfa0af43c581e514420724100c20d1266048a0e4c12905dd05561cd854f00e6106203ac0e10092333c00780750b560724097827b14560e6c1cc83fb0e461ca439884bd13ca283432040758092333c24f80e10d72008c0aa82bd0dee1bec189908b03ca013c04e89e300ea33fc391960a83cb1cc439282012265055624f86b91cde0a741d4804f013a0a1c106952d00ea1d5c40881550e4201d20aac63f272a18f49bb94f68247153c26f854f09ba049a070c0e100921ae4667815503ca390427185db0672073409190312a620082091caeb1386048a0f2c0490942333c24d815515d6270c27185db0672048c0e6c66315de1a9432b8e0482ab0384667802302aa125c36883bb15c20dd4a54415581c20774070804902aa0af400781d882ab01240e68ccf0d721c1c380878302a9073607081db199e126c02480e10326096c1e880230696107c10681cd057a1bdc189884f25160c1c2e393951fc6232c7b641cd80920384667849b093e107c106820f001e073406886d3060e079428a85c7077a18320f2c49f001e034436983071022422c011834b0936079431d806b076e2ca44b485ca8c770b842e583bd0a86183659494fc8b97008c007873d0baa46bc46a88270b96541c2638ac10c62160c31d8173145e4fa48e5866318e6556c60b45cba76e198c279d3eb15ed07969ca81e521a507360e680e0883f01246678023001e52a416c896920ee0edc04c89e886271d5c1de8ad6860f100c152863e81c3333c070849f00920b0c8ff80bd01720acc3c180bb0e021b840aac4f30a2a008c2e38757077a3b5a070c02300921ae466780e106261cf424b8e4109c605544e180210d76539c2ed41558092333c07080230626125c72084e30e7a46bc46e883d02aa0aac94885da82ab125c35c873d235e234c8a188d5110a47fc383870102aa1e2c35d847b060e192c20f8e971d66)) (q (ReplayFast.packedGroup 6 0x2ff66fb86af1ae5260654c86968ae34f8cad685828a67255404380c70ae200c2093c98124e214cc0934bf989023cca5f8cbf10a3614946384bed8b3631b25a4c2ab16912f96357878097a71b2c5e6c60929092e4635786b117212f26491803928e638346be8da91c1230d46798bc70d8a166c3a6833f1ff52be66978d668d8f1b1c5bf86c715f12f163a492ea9777352c68484211a612e8e19c88bb0f0220d4417940a9397272c5e34b9999ee0ce464c49cb9c1e091c679468793961a1a548ca910d310efe30883be97270d2c86e4b73991e090c5e343bf818e0efc0438954940b2814263858296cb0e744ae90dc961b548404f80b923d1272e19d833f18951b6606793ec8d0f2dbc19c8b7e8cc31dd483e44d78cc22c3470744cd919e135c94e88ab09990efe36c80c70d1e1a1c06083be934b272c4d24b298e921e547cc88f6963b5a2cb44968c95f30d0457142c7a8ae0b1a1eecaf90d5e1ac45c642c7858e0f72586c6a90d5e3612522d6a7050125764ae8a451b512be65d086b31aa52afe57c8d990b262cb2522c38d072235f24aec38f0722356a4a2d12d16c924fe2a884df11ff1e2c3b647aba9d23fea363c343067e2c12330c6ab0d5235f2314cdfd0b6a3742312d1131eda0f7c88545e18b3235922bac6b520f21a52299c42f01f90fa647f8a4b1546145c53743c1975a2efc5af874f1f6d0efe307895523121b7a1b5cd870b050d4e2168eb2858b0e4c6d942bf857e1ab435586a917250afe15f853317890afe35786b1173108be392873123dd004619080111e162ca4008422b82560834107806a8023076c0f3832108ce00420e5ca0916f105d63d186c681a719847838af4803b25144f54011802257dc06995a301a6004416b8ddb2bf657dca618ac9022a07d400780308023034c8d6832104b20044251839d0c49004606991ad0f46034c00882c1003a1d6c1b18abe803b0044160832101a609940ba8259045600741df822f05d6072c312422f82c2570c1f4819a803b09640ba801c845700441608265194100760cd839d0039072e586822a82eb0044162832101a6529c5d184a52a6e11bc12c85ad127e5ada008c32101a60044afb95fb1bb60b5c564814302c22f240ba9620802309641ce83210f460dac0f180d315e223940de8353054e1c0c0cd86b5053e072c05082a30512275c12c84e716e608bc0ab801115e613e49fe8bd31d7e178458e9127057e4b9c81b42bf9ff22f3480d901f0c524052008c78d057e1eac00842bf8d6a4ff4579422f92ba0f040b8850527fa0afc11785751dda3e347c78f891ef23c743148ef6857f0afc5224b7391ca05840cd8bbb277515d65b9857497a708bc7694bcda0660fac81740119dc600425e4c75b061e07d47ba81011d3618c4aaa4bbb87820afc1178f5d07ce3d5a1e0c3c117760fbc1fa90d497773d441f38f4c87830f047a94ba391e6128a5bec08d2a9100161bc800487d30fa41fc83ed07e63dda5b9cb7307ce3d047a6825f1dcd2de63b98609051d2dd635a8706851f4f0c147803096e73d44775825f1e8d2da607b9346816b1dcc30480b496cf06fc74540d383b6034a5accb59073a1fec718812f236a43fc26f46d18722466a1f4c6d107d20fc47c64b659a9a34242448d3a96b316ac1ce40d384b2034a5abc6cb217a467cb314b55832248848f9940e9673082c3764afb95f62d62528cb571e5917862f090ae8c4b28fc0cd45e19e760fac85443d9a6b60f622eac5d50c46189487b45d5a126188484e42bf857e3cdc1f790a4857f0fd41f38f3081a7034c1908b5481a72ce406982bf24ee17543928a5100dd0afe59c82bf022a049419080d30d6a078c0e98beb16c6178454c4b63a6fe25525acd0f326d63d7a5abd09307be425a50aca150d2d2ce63b5857a92ab1a5c34c8089018d1b4688f83f71ef1175619196af12a90f0686b90da81a70c845aa85d501a6078c19082e905b20afc09295f72d3e291c39293630e561cc4037896907823294b388a1d2265034e2ea80d3057f0c84175872526c6074c0f3855b1671034e19085d50f4601540e981e303ce05840a58ea71a162fac5ab836b25ea01bc3d1832106d60c24b4f8965057e1b4431f80d30782291c7b68d9125b2066a5abc5d5064201545f58363087e4d825aacf0b165129165228f389673476459c4a45a14e0fac8564945928a08bc5224945a162433486845d58baa251401c8e150cd6352a59cd5c102e125162ea894485730cf415c4825904a47c41b545d580721752594c15d05e12c8e74d91891e092c767dd83eb1f692c6e01b803512cd2c3602b805905e12976396872314b928fe51f83f707d23d5a584cdcd0b6e379a579cfeb15e64d647ae4afb95f63d741ed8f5895f70f8c9b443d987b243ba2eac1e70ba92be62ce858f16811756190876b1a16156c57c8afb1a4e34ec35f85b522064404add84810ba92bee57c855b1a161afc8818bf9225a43f257cc55b1a1635347018dd70b6a44044f9916f21fa2bde2428d848ed70c843b5917695e74ce41e98f5695e3033c92d476b8f3e0c840b082eb0e4a1daa56fce0d0cbe3852561c74f1f292516561855112892b0e8d6832122ee25542ab872505d6042c56f866b1a4634545618d3687b33d7c1ec90f295c312c48fc8f8495bf37fc6e98ac31b5d28fe7ae83f121d913962cb85910b3e) (q (ReplayFast.packedGroup 6 0x13561c984d485bb12e416e844c95af02345324acf8c122a1253cc23d2269283614e967c940b1cb42c149cb8d6a032c14f8980923735b43598bb890f70ac459c43a3877a0e8a411c5a514090c4e2728312900b006450643678f420d9a3d5c58d15ad1d763988ee0878b1d1c1e24093867a024a38ec33919f9191674f81d88c770b947f44629a3d6590a215c33903bd057e215815e8c0f1d1c7db4575896a0b421e1c3c30ebe57dc19084dd17d6593208cc02d02322b3a26ec01124aa49dc09284dc8a67450c3be8bfd0d56319c61991bb186656f46f2443b8ee61adc53c43c3abee0f0a05ac3bd12d202d21a6c9a7069910ae04280890b090f0e132875f24aa048404d43bb97422ee21b3c49b0b425a8202dc09900b50b8e25b85391e5d0b6e0678822857b372493889a706f6191215dc28f00621cc41e1851284cf167c22a417582e206ec0a441678daa14ca0a3c7a10ed1031e3af809b818e026c00880390cc6195c33485cb028e059c0ba81e584b207fa0bac03900221cd4969825902ea2f4c5e68c3316961aecb3f4175ac9a2d1c61796250f4639c48d085a11bc1059e0b382be828f00e42ed8bd31919026e0a3866d0cc6026c20f85e703fd051e0ba873d0072051c39a88e30cda450c04d87950d762f3443d84e282eb00e415f866d0cc6195c04d816797a62f04098c6b31aed032663086b316d5031e0ba81e5018e0324069892317360db4474887302621e043de801129d20b64397872505a649540f3810b1a8a30fc62e81672a1a59fc92782f70c521aec109916282cf30746038c1109a230b2098c36d191e31bc63b8c69072612c489e84d481fb16842c140c986da034c5cd892329d23fec35d924f0b5e0d2c06480fd02ce0db4069892317361e0441782d3073a099c09890dd1aae0b8c8058c7d066206547808fda83cb09640ba80c705a61cc40f28c31125a512a0f2cb9b29d2034c09495bf03ca1cdc61a8c8f19e646a466f41e58f02493c67f882f0b5e517c89c83308313356c0468ba482eb10ec0c49255024a031c16c8d4500221cbc26e8321007259343d185750d6a39c4217842b02ea3d142d64189818e10ec15e87310e561c9439782bb0072051c2648969076e0eec1b380390e7a1cd416d872f0e561cc49278ffb0b5e1aec89981e5053a032c34b92cb03121e342c144c996ae15ea262c6b50d96008215ec7310e561c9439782bb0072051cb2784e310f6162c76d8b18857700e426282bb057e0af4b3144c5a256195c57786b3178110ee0638cb90e62328215ec29d1359031e21d80c682c706dc81c40c785de0724063927717360db406980c929d22e6c491834b06da034c3d5924f0d7616bc07e816302cf155424d880482c70e7413390dd02ce058c15e40fd86da034c07e42bd873a066c133910707f23d92063c1c905de031c0928ac106ce49dc01c8125057a598c14e90bd0d961ad4262844905d214cc217816702c6093c31d841901e60912262c03916ae0af60a382bf0e7a470433482bc88931b2cb3190bd053a0df62fa863e82630e74133908281fb04c467440c992460d2c16489cb19f641fc8ae820b16fd031e3ae844905de031c0649277028e2f2401c836d12350326177875d0892031c09280c9098a03f2098c36d1736051c49184c881fb0ba43ae877506fa059c0b18e1700dd031e3ba81310c5e031c07e44c999160abc6a440c98ee60322224d27705de1d740e4964d024a112401c8bc909921c72224c773018e1122264d43b0c0e303a224c733099211241c485749adf02e4a514b0d98ca54840288b0c922309344884b979b9a379c70691231af9246e5cb8923119e22ac48d864d17953596187815120a92e862928ba09abb14e49204d5795c6082c5a64d4f868235726a4c92322ba33a267dd20319f2480c67d44219afa379c2108e0c84d30cfc1348d47a98a1d8a6a2c115024a00c24cfd623133e1a6269dccbb19ee10846714d37990e31bc28b8c7698cb3be46324d23a62204bc13d839b073228340184b8d8b2e16545c64d1d8cbe37c268dcda90cbe36ca3b8c6b90ee12ff65fe86ab1ad9344632b8da49a1f0ce48f14d0da80e57b267fcc0118962bd46ae8c8699f70ac45bf4c7b842e31ea677c6ab0d5232da674cccb19e633ac65d8cd70962145ca1c4cdf969a30d46f3825902f6478c6794c3198622d042c88b249863167c2c98d6a8e9b2e945d68517177d1a2619086888c0f337c30187390e9a300467482d50c0e22f44148c3099d3193464a46078e72181c78f881f2a19088e11193932cd9337e3268c36992f325c6084cc7a80236a243ac23d10e9325e64b8c1c9943143cb05474f90de4ec23a6c74d183a1d2c61b474d8e9a1d3c6e84c7d96de082c6474c0f807230e467b8c7d16a1246e1058c0f0c9a246a64bc5171859322e0a38ae316fe35745df4c7d993237bc708817b0b752d8e7668b6298033004582833d189531c66d8859d16a11c7638e8cca98bb2cb459b8e4f168931162c98ee492bb2d3c2cf8d7e84cf25741334c418e6e31f261fcdcd1b52393c6fc4c31992a2d3c6f59323186d0b161628d8496e72dcc70640fd8c8a0e2407e471d982236646c78dad1b5231bc61894db05aa20bc38e4c31982236c45d2937118dd303e30d8e590c023842522c24d148930061a0833915e91f6e24487da8c1f1a5c34c860f0865) (ReplayFast.packedGroup 6 0x12e4096835f0062057c1fe811b09c107661618012819339ec3ac844880974dfc0258271102a03240b69360819307e43cd937f0f16015400b8b0d2886248c77c817304e207dc12882a10e02120c3d087a32af2033c025805903b208f420a85e50b5e4f5c2828bd316160c5c06488e504a62524918898c8193032439d45e583f21e2c9bf8055002e2c3477c81d90036016402595790d9a10543cd9443124605cc13881f704a20a8438084830f421e8c40c823d0bca2394129894908261bec54e89a484a7094c199882f0f020f7633180fe84a70f7444d825291cb248cac88b9b0d0e1e04417833291370ccc44d8a728bcb205439d85e517a603264d680c915d62392064d12b01912396472891a935b31243248c4692372dac3248b6c91cb248ca2045e5ac4617944d6473b9246312cac88b9b28822dba2f2c73b145e2fc48d788db114229cc46485e48d9b42f4a8c8e1683b307643d081f884a72e4448d41d983ee239412981d90d9e0a5438041d983ee239412981f90f46021c8d287010d9a0762472c8e5019e4b5a0fcc1f704a209c4abc86cf03f11c6638c8a78971b1cdc2cb853718821e0447a8719105e29e653c871097171ce47864b578d720b04141910f1aaa4ec222bc6af0726382c1048e412ba6443c86584830d7608f404594b52426115a5a4c5950b6a145c8a9913096731ce4a154b2f8672233a595c34b03212c7e22d843d11b11e4e41f90ea859f1fac90f84f108d21e4c72440b9819602e41674b1d84960a1257fcf6707b63daa134c2af04d128de51b843484f716ac13d4389871210ca57bc0ef059d2b3e05d8e829527034422081bd15252a9e23a86de94d7424c234909a947b4794944828294570abc8e64a239a122c5c5c58a0d855e1bb24e9c4790ba526a61b1887483ff16cc0ff48759c4a39ba3adc75b10e9260665d859f1609251e2cf8d7c916316bc45849458b6634aa499c0111bb61d3c78c49118d6e10bc1ba815e8f57126c3d087aa91bb1ad454c86fc8a6f1cdc29b48d391fa49aa1b3c5b306ce05ec57f452985ae14a48b048c38b6a4fda266c73709990866354821890eb0b7cadb4439871210e2096c12d07365982408cdfd0b2e35fa3d5ce1f2c291d2e39b86a90e961b043d548098e8e16d487a47ab8b6a39aa2f0cb8d14562e7a272c9451c062bdc6a6431389ca0c4c3d585e08e9f050c1bb8f13043629fa370c6b5130101a6b4880688c871dcc56745db849a057a299c6b728de3e2ca24839b0e5a244449943518ee60d421c3c773070e42f2294c8c3061d149e54c874e85bb1dd416e452181960334370451b928e0ed46df44e38b3633021afc35f14d50eee3048b56871b182436a948486eb2fe434a415f8b4a541c0af436782f640ea1a6ca0d29f10a0693b900124a9091636596630f461ad413886fe83ff16d459741e98d96574a0efc5470699031e98a93b115061b340f48a1c81370f0c3318049196e2c7c04d8d6d018e008c60140c786823dc40ef85b30a4a14a46b38d530bce340204dc663009200e433486570cda35ec6bb84c51a0101260118663018e026ca228049002a1cd496988bb0a2a175c46a88f502520a048e3927109e5031e1e186630751026e0118663013607fc496841e8137198c00a8049018e0dd41228735117623d483d8ae91656026c8e3892d05aa26a2122c3751665031e1e1866300920054792802300721cd445d88d519a251e4334852109c633c42628ca681371cd4969824511c5012664986ab002a012404d80c707860d2c331807500721df40938367235e14542eb81290c8649c441984f327790d9e3be88dd107a190a04dc66300721dcc04d80c6816b21d4b31409b80ea1a7c05a91af0a2a0d9c04d80e1025228f204dc69f0efa202404d4367982e30cc28d8809181902d634f88d511a623744139143107a1e5c1b3940b191a1e8405a4367982e30cc2db89f518410a0660b8d17185509168a1881d122d049e60b93e9185502d634f877d11a623748a1883d0f2a2d241ab409b8a4e00841ac86bb2c1d01261e180390ee6005433186ab0d3e3344678804910124fa467240498786198c3558cf1002a3344580869f1986104455393e9228e0e3467286bb0042329a00ac0391672012464986630136031c00a8df52889026e33181ff018e00561e186630d6e0ea400a82ab13a60a04476829d04890126024908d0cc62ce43be83c30092026c6fa834b016a190c4199143106e20849398835104e1cf4408853323ee1e5428a86bb18c6049c22485db24ca57540bd86231bc102d63368657161e02d45a3404999260124359877d0ebe2ce433183c306ce0d2c3218837106649cc8a191f70e7a0eec58e89c30f2a1cb4a43464386ae0aac4e98237047623b479343bb8ebe20dc4199273228647dc8ee8515163a190c4e143678efa198c1dd81df16b9012664986ab0d3e1d7c59c86631446012406383671bca15ec6198c672c9a05ec5e6955b0d762f121b3c0490f421124037849b0042075436682b2818f003c0634049897e17041b38609009213221b3d64d06ce01ba04dc75f2632026a408c66318562f641e58811184129165e989c29447198c5a5866d0cae2c3c2628b4690231adc29c84b70b4649c44d38811114e045c5228a22967300e464983c30cc61d7c32b8ced0c122bbe3348cf117a613222bac5b70ae9)))) (q (q (ReplayFast.packedGroup 6 0x15c0948e328f8b00ec3e4886b0f8e21fc2958b1f09ce1f12454c0ef245520e67fe90c1206d20c62ee909b08fa45e23f3c7e7102313b427147e7800e186c8c6887f212a14ac2ee909b0c7240dc0a58ffd202d01a64dd8041089601a23e2c7f521291dfe371866f001e424c07780d115320a2484e85d508d6508237ed6990a5919e603b8f2c8c370f8c13f46179ffa40da2f0c3e309da09fe0bc911084fb4b9c80b42299cea08a4aef908e8453014c077827f04fa08a22edc0d90fce024229bc157202d1486230845f213a28c484d44ff88963c5a27dd0c10aba15f48759094829b13b40a69016847711844c640ef81de08ec84444e38296405a11dc23b01d23cb20adc15b202d126626c83792b850f7679683e5212500fe481803f04b6097c83a8f8121090d5e2be81c0866f13ec80b427b8e6e1aa4471426f859206be19290c8832f1e6c4bc40ff832e06bc10580fe835f065c1ee8337055e06bc4f1827b22521fbc41c9290835f065c1ee8337055e096c58c858b0ef61dfc9d08ae506ae09a441a823d1026209c137808b04f60dfcaad861702e6598c0d782c906960b9e83f82e721910f760ed8b1884c70c8c4ab4197832e0f74ac84197832e098a19bd58909c632d2131c26301fd09ee13d8bed18bd09ee2ca88c884c7197c63541a18d6e0a1c6dc80990bb5065e2f08b190b165ab4063c72b1571028e64a8197014606845e540a3832e08240518cf50672382439b833704c620d447a929123ea0aac70996190d72031c97b8dfd102249ac5d18dd1159230da131ce09066e1cdc0518cf5067222ec13d88108343082c7044197814633d419c8197169e06845e5867f055e20d44098b7d1afd06860d080a319ea031c6fe833904c655720d0c197169e028c67a83391c2647d441a8e0912ba431a0cbc197034209ee063964c8343028c67a83391bfa068470991f504c720d470485371afd068670483371c12065c35c80a319ea0ce456281a11c22180c1318dad025e09ec1c588111881098e70480a319ea0ce43a08d7e8343382439b8dfd014633d419c81a11b5a16543c088cd117620bc45488f50e3213fc30d41a19c1237f40cb80a319ea0ce4562812f04f60e2c5c68d7e832f028c67a8bcb0cfe0abc41a88331026450c8948e110ee6593435a92251bfa49ac6e88e091452165403781cd1b59031e3d086b9032e028c0d091e72062325435c80a303420a9c1318dad0dc6096c67a8b4f0b3a27d41a58e39069e37ac6bf80c70a4205ec15592cd1cde374412687c484c7068435c87a10b4e028c9b291e7032d068670490f104c62d3c0d08dad0b3a12620d0c7a10d72169c0d044999c12098c5a78737014633d41a086b902fa0aac8ae83378d5e35fa131c263014654c481842638f421ae40cbc6ff0f421ae40cb84990df9065e3d086b904c62d3c2d481970341098e64a80a319ea0aac4fa8deb0dc6096c0638d7e834306443c74197958a06f40c140c7a52220cc8a18835110a209c19c817b257a4194387871b0e2a07ccb559335229620c2051cc9503b6031c6f581a1032e1adc7048737014630dc16a8b4f067a05ec1318dad09661d249328829105a20bc45e888b11fa17fc765841b12c61a52131c0c71bd606840cb80a3186e10ec1888dfc818f031cb2681a1032e1adc0f88dfd0b2a382439b80a3186e1e8c3308d7f169e1abc19e967f11c61aec92f89e916ad065eb26826304b236b47088e09014630dc16a81a10f461ae4504882911ee1d240cb833d0f2e1e545a786790cc20cdc2b18dea832f028c61b8749032e599a131c2591b5a382470881a11352384c50488b304c653ca504c1a10d721e8c3018737014630dc16a88a90e9222f42598deb0cc235fc4ae845693531b8cb26487b8e9246c20d0c25903410d1e39b887a8343079c6fe8dad0e72076c5a7859917960d0c0518c37068e35fc0d086b30e921ce41a184cf1d6e17745c543478642079c6fe80111b5a1ce40ed8b4f0b322f2c1a18d7f0d6602344618dd10a863c047ec4301860256f2063c2591b59028e9d0964d1afe028c70486af0e6e0c540088c95169e0cf456286b9150626a41a38345141221bc9d880c70d7637f44998c9f1ba1028eafd810b062a25746bf8c95169e0cf45e580a3011a38bc0d0c08d0d661e0440181a094134e6cafd83152bee07dcab48a528097012cb314327864e51a24d2ca090da90bc687390df09d243920b4cf0b02ba05a41784625869618944d28afe93e327c40c04a73819a129481896308c3311cc30c4a2b8e5a1cbc08449ad80fe3a124d2c3f507c644224c6c6e7092125262ae85cc86eb0dd42c0493f80220d2a270c12909c224fa472c79d227d22b64568d891a9922b64c68d391a8222b42f2926b11ea341c29b894918b122b647291ad134a2c548db8d41115a0e741928b9291cb23944d2c011195a263469c85991a821cdc82c86af1a0d26362ab83252329252619c80111959246e1928c5091cb4e8458a489b8ea615143b748778e920bdca8a91c68e77575c93547018046350a2f2c5e51a42193468f45e59a3e21dc69385e50df71d449b146cd8f361bfa2f2c65f1a49138639891bc87bf0f7c1614415945633c41588b7a876f0abc5da435f8b5e03f2161cb1b00e10a862da8f82820b1ccc8c28105151509c6031808108c648ea129cb752a6904b61db89688237) (ReplayFast.packedGroup 6 0x37403687c9212a21ac04496230926015c9fe406d80764b4458f404183aa00d47ff8041202e03dc8489097213201b4796803b0f86483c8ef406d801e077402090172122426401a8fff099e465403680391b1e13ac84d847d0be2346c59682b311da06247d8406da12e03bc03687a111b901b60778d1b0c1a593402bc6e70daa4272020c1532122425c84c83e7006a3ffc26785d91e5a10643e2403f8e4a239201ac4e3006a4244225909901de00fc1e883ef107100fe01a9091008201b40778057213617bc84b879f02ba3cb401f867880af3a8c81b844b21322e148c687c7119201040eb403588964264020806d006a424c03b9097213e3ec402b909502ba3cb430d84e909f5015e03b9097006a424c225909922ca3cb41f18077212e4594796837b0082427c7d880352126015c88887c710fe05341d2c4cb07490536225909900da1764b1b84e280ef00d48498077029a112c241815d082e570a0a6c44b21320f6c22e837b212a053443488c900da176406e85e912f2123a0a6c44b21320f6c02092190f62578c0a68f2d03af44444ae4077808203bc03b837b212a3b0c7d88443007e232203bc4cb21260574796844b21320f6c2f487e71f6100d601a80771e5900d601a909700ae29da01ac5e91f6200d41bc844b213201b42ec83f522221f24435803f0886425404484770bea4ff41e788530dc6075c373909c83af1764077897d21120a6c06880b983ae02e21e7c0ef08be118484d909d0b82170c36a83ce807f112c84c83f522221f2443587c322aa035403685d9091e118422d909d212a022401f8521211101de02b80ef07fe01da24cc2ff1e59112e26c8555093201b4225855509b20594796865508be116c84d96732129126624c90908bd303bc0208e7c89b3059479690930aaa17a484b8a5108ba195484884d90caa424406e804100da17640778ec32b863ec41bd9111212a1f2422189be8bd31554849806d02ca3cb42f4909b02a214fc48190168aab15540364655808201b42ec879f00764b4446c40418082223a297c9731e59068e842896b211101060ae80412122064c03681a3206e14bc2714617a12e3cb41fa8a5109fa4262297c1b30a5e17bc2fc909b21322e143f692232c8a15742b1915f212914be79685d90a5e425a1a4c1b30fd6228c42c828905e60d24847452f836600d406a83f70652444422187c10f9242542af886b2c8a157498f865508b2427437384928083010406a88c8808301b4020909902ca064c7968e89089717e484b404189c614bc27384ed09d6424c84d81a3206e03ec0d9847d00da01040c9844b01221f2c2af81810aba1eda225c44b0bde425a297c06d0082064c30b88510fa214bc0489093088a42542fa855d034640dc0d98a428c2f46347fe88b28a5f579486c909709f717bc84d4329a22203543eb406d824203bc73e88c906520f447d891110f82487c03684fb0c2e11bc07793610ce612a402a8617011214bc84884fb0dee1be484e891f21260e049fe88df16c5185e0a59017212a185c44990988c2f13ec19483d102ca10047969093113209fcaf18fb110a24d84339918d0c2e492244cc4fb0652100484984e709e22262449d01709f6224c27384eb1133255c84d489382ba405c84a832907a23cb444c89630f821fac7fe889292c73cb488893610ce649247d848998a5e42440c98899111f06ac7d8452f89f60ca41e8812900ae101c20483fb21323cb4849814b202e13b4297909504fe578c7d88851213e463430bc1a90c2d14be1bd83a488e711cc9a944fb89f6424484b83290296405c297845d08b6424c84a83ff011214849b0452f8a5e426c0b09099111e139c276909308fa4f5a447c9632126223c0d9889292f3110c7d849638a5e426c0df84fb2122425c19480ef07fe11f4796800f01ba034414492e711273a8c81b488f82c2426484b832907a2000409b87c102ba28847964137a43e1fac1d5800d026d16fe3ec93608a5f425c22f816121321774194814b202e16fc46484eb07a214ba2dfc4eb036e1fac4478b850b7e40dc2ae90c08a5f037422f85dd10ca21f424986690a5d13ee84b84fb2136117c0b090990bba052c80b84eb12c606dc81b90c10aba16fc0ae88931e5a1ec401d496389f6426c0b09099212e052c80b8b85231a1f1c01d88c982ba3cb227dc15d0296405c84b8f2d00761f043f5883f09f640dc7fe84e7119125767d880ef1cf922a63ec86728f3f03bc22586799cfa3ec2194c16121320ca433c909111523cb41f7819b02520ca484c8ac91a150ca633c909101de0ca43cf8957212e48ac464c5cd0aba3cb401d87c1107e43ac84a847927ad1e7e1948679212203bc27393030f361e7c8b7909711523cb401d87c1243e1fac4dd90930a0a405c0df8ffd03d622ce0d1903686531d7c077909b11664c0c3a9879b065220e69158f2c8653426c84c83290bba128c84b4329a132139c33c909107de14bc0a5887d202e0ca43f588389167426433c909102ba052c796901707de13ac2f248119c76425a33cc0ef00ae22cc84988c902c24264408909b09d219e2408c16111924264459909312ae425c1ed88110bc9255e23993d6920713c41f285e49193058446448cd87ca09fa464c4e72132232479688b3212604a4ae1837b212a186c70d8fb09193015c07780768cf317941f186789167)) (q (ReplayFast.packedGroup 6 0x424c27385f524e206ec06882890b7a010451988a28313487c84a847708f6424c84e84e90d82482a0bcc08f006a4c7c938839d1e5a426484b83f5006a3ffc01b80710f821facaf4901703761f2443585dd08be02e420b408fa13200d47ff8f2d006e03bc237808f094a12a41e880710f821f1c90f87eb10ae21fcaf4901702f251d4808909309d21dfc0e3908e82f311bc07784a507a212a484c80351ffe424426790d921264ff42fa92710cde1b8c04480ef08820a24367909d08da1b2430e962309ce270c296408f9e5a00d4077825f22be49c40bc969526c219cc1fd87d921263ec40478189206d097e2ec9099006a3ffc01b909123a60fbc26780710f821f1c90f887f21b214ac298909309ce0e0471f849b0cd218320bcc49b0739056e0bc8070809b391c81b400d801a4d84006815b04b60134494908e801b00d47ff800d01ee0eaa0adcf2d006a3ffc00680f7202e425c46583f500c3055c84c400d801a425c01a8fff007a056c84c825f0526018479692a72221018600680ef12e6018213ec37b1dea17d2030d097001a056c84c825f052600d47ff803d212609f408787e91102018484d84e90bba14aa030c37b0c7258fca44903700c2423a13ed09701b201340ad825f001a0dec849845d04fa0bfc37386ef213a42244ed829b03a64e0217fd09721261174006815b2132097c14980d9006a3ffc01e886684fb426407785dd0a2e426c5558639051240dc0a9827c85270f6c0b1909284bf056c84c800d212e036401a8fff007a03bc84a844301221f3c3f2810f04be3cb414983d105fd0a4e00680351ffe00f484b9099212a110c12f8f2d01b202443e9886b08b603bc24785171d8225cc849425f87ea0ca20add09701b200d47ff803d02d63cb40ad9095240a4b1a0adc16b1e5a003484b80d9006a3ffc01e808b000e0acc84992a707bd003684b80351ffe00f48488e891c8a3cb43e787e5001a0f9c0ad400da12e424472287cf0fca3a2479680351ffe00f4006815ba132043401a8fff01ee056a006ce450f9e1f9406c84cf1c52003427f404da12e036401a8fff007a097c84c804d21220f9c2678e4509fe1f3c0068a56809b097c84c86e3212e00d47ff803d009a4254221845b07e6176a026c29306f2097c84c86e3212e00d47ff803d079e426c2ee845f10a63cb42fa804d07fe3bd21e7c29302c60de4077852f0763022488885f50c720ec2149c25f21321b8c84b80d9006a3ffc01e808b21260f6c22e85db08864254044837b079e0a4c31c85792c7e40dc26f855d081e3cb40d183de881f0dec20743cfa12e424c22e909907b61b8c84d85dd10a6124c7968865059e0eae0a9901684bf05ac371909701b200d47ff803d1e5a3a24848825f22220ca43e087c9088621ac84a8089000e0acc849845d092617641d5909b139e58fc1d8d0370aba068a1d5c2cf0a6d0ace1fe87f484bf425c1fb8f2c847f00d47ff84e709fa5a7480b422b81de3b0c044837b04564bc2003c4e7011203bc00383d107fa102c20390931e5a425c888845d0f82487c1d885d508f60e7a003c37b09ce00d47ff800702c659cc27e909b202e06dcab7918d0f8e444411f8f2c800f001c84b846f1e55001e0038f2d0a720aca003c4e706f6424c12f80d9006a3ffc01e807108ba1f0490f83ab001a001c29b439f943a423a003c007231a3ff472490370c72426a159c37b0565097e1bd848321260f441ed8a51213208fe026934c82c70f440778163047e12620b1c3d101de426c0b182ff04bd058e1e8837b08ee1fd401a80ef0bea15742bb8163212e1294984839c82c7139c01a8fff01de120c22f839f202e058c24682991f620694761439f87a200d427e8617247a0ace026839e853301ec01a8fff01de03dc0db84310512004a12fcf2d047e0f442fa937d073908fe1e887f501de59cc84c83f5212e457c2be95992a6d068e01a8fff032a03e43e087c30abe45540d1818082ff00d47ff9037032a3cb406a803700ba03e403e80ef21223a2477e9097213211bc42785f90952424c4fe836f119644443e087c3243e157c3d4915513a207b40d1909d030205fc34686f30dee1bd42ae823f2aa20cac1289084834700d47ff819501de06d484d908f08f226cc4c281a284bb03bc71d953713d9075e14c908e83ab17d4849410386f601342048f28816715748af408f88de176404480351ffe03bc01e85f90372004c14480b3014e06dc8479017053e261408190852112097c0ea8989011d07568429099006a1f3c3e5921910164364848837b22be51d4938866f04ba242c83a40b3a13201ec23780890166035c8448985211d02ce274846900c648ec05992190aba43648af9090831300d47ff85d9032a05342fc9098829b00d47ff80f908d213a4448855d22be424402bd0d9293238a2020c0ef008225cc02083790bb2425c01a8fff1e5a00dc06e8057078e033422c83f7100e02e202bd0971e5a037401a8fff006e176407783d107fa01c43e087c9001e1fac43580570172116423080d1213a0a6c9b040b9801e03bc249897d0dce42244b7909c80af426401a8fff037e426caf481bb202d010684b90910082015c0b580b908be17ac84d40b9a12e3cb401d87c910d6176406e83eb092625f437180b92111015e02090910bb2425c2f5909b08be015c03bc16b1e59015e07783eb0076) (q (ReplayFast.packedGroup 6 0x14c80c92f12012064c0d690370366023c06e80df1e5a42240b5827304f24264842907509da00040f78e3c811f06cc01a8fff01ee424c0039095011e1fb4710922304e206041448563213606fc4ba8481213a0a34148908904e64212047c1b3090600d47ff80f7000e4254849846300c60204ab78e4909da426c84c81bf02d63cb4528803700e208a41a487c0811311c40348e3b094e489404e406994f62ef2028c0f9206d01060d8894921d5004e00780ef0dde1b9c84485c5213900363488360800f001c848804101de39d40068fb1002611bc2fc8d291e5612a4849840d00c63cb402880cb0512022484e93950baa247c23583a71d72029c034408988de022437a86f31532545ca04843480d33cb490c825f24750146020801308de3cac1e88d292126001c8488089006a3ffc0778aab149a110484d8a6b206e405c27880f900a23922009c08901de425c009909308ee01a406881bd211d01a603481d726c1004e020853708ba01040098077000e42440348f2d00761f043f587b101ba01740778e49213617ac4e78aab206e0a2403e81b3247501de01a8fff01ee14da034c16b0081004e00390910082004c3e0803b00ed004e27380072122010490f87eb1376424c27c823f21350036020816b001a022c003909100823cb406a801309f2426c11f918d0f8e4ada009cf2d09ce001c8488041006a3ffc84989fd05861f0490f87eb1cda02c4535956f066d0036003804102d600341e887f513f9003601a8041000e3ffc0069037032a05ac79680891196096c0bf400d80f6010401a8fff02ae405c07b8a11213606dc0068a4d0512004c8498a6b09e2023c218401382f20102006c04102ae405c508909b036e00d47ff80f700be01ec003909101de425c00680d9032601a422f909308ee1fd400983d1080a0a2491c896280d30f4c22e80579c9213c4028c7f310aa39b2003c041006a3ffc1158fb1000e0acc8498051212e003406c8195206e05ac7968a5105861f040ab9017059e284484d4051808211bc2038f2a808300d40348fb10082011c02b805121220ffc13e40518142064c02b838108ee02cc81b8051213606d401a8fff01f2426471487e10abe27c2050c0691f62010402380ef0139015e0348fb10082011c077809d00a2426c84c9093006a3ffc059903701f201a47d8819300ae08ac848404180a2426c059903700d23ec484c841b01de39d4796804102c6036c84b908908de071c3ec909307c602840c981ad029a23ccb4940a189d200d47ff909f0136424426786fd21b1014623c80351ffe02cc81b80f900d23ec484c80ef0312424402880a1013e56cc0c9801b1e5a38a477e84330fc2029c2ae8e5080a300d47ff818921220114059903701f201f40348fb1213203bc12d81450036011c02894891e5a41d4337805d07de2aac144824b210a07bc124880f0f621ebc01d807106de425c0e39092828b06248488479006a3ffc059903701f201a47d8909901de02740c98e290fc2157c0d6814524ae15740c080a703661f8c80b819982a63cb20a2c6b70af211e4044803501de0d4455581bf0be2092c847896d06ca1a5c4aa860f06d605141a5418980d208ac7d840b38312426c2be81c50166064c90b40b38166425c84c8189213611e42be931f212200d47ff8199202e03dc71487e1243e57940ea419983120d5c84d418980d23ec40d280691f62106c059909711da058e79680dd008102ce0348fb1083603bc73a846f0166426c0b185770312064c476809d271a3cb4020801b01b610d484486b706d217b49a8418982c615dc01a92711cea03bc0348fb10166426c237909908363ffc0c488ed013a4e3484f940f1e5a010400d90910136036c21a84cf165a422435b92872d5a4ba20c4c069034a3ec20b1c0691f620694aed40b38afa071431c802d23d101a684c8089006a3ffc0348f2d01aa058c84983e32222062481b81951dfa068c00680b3212106260348f2d2132058c84983e322221f1c43f87c310861f0490f841b0526426c01a8fff0afa06248af87d52122139c267836f075e14b432491448313106c0348293213615f4796909902c6424c1f1847901aa425c00681932bc2462c17f901682c7106c034829321363cb484c803502c640dc0c4800d032657840b841898bde3a020b1c38101aa00d47ff81951dfa0ec40b1909080d303bc034818900d211dc84c80351ffe425c0068195206e054c80b8199261e426a0ccc0d908be13ac14c410381de25ca034d099006a424c03490910206425c1ed829a80d3424c84c8153202e13b401a8fff099e0f54034909306de00d47ff84cf007a39cc07b84ed0652066499680b116d10666267803d109a2144421920f10fe0e54714852b0b2e113c0cc91b8865357a48c790d88537424c84c80351ffe425c00680d90326065481b8153202e0bfc740909b0bba0a6a17fc0351ffe176414d909b0afa39940169606853713b407b845d036e0b3c4d0886510fa26dc249418988060622149cf2d01aa01020c4c38108ee17d40c484a6838f03bc0e384031e5a097e06d88a92111071e2fa838108ee5a5c0c4ca37094905e623b80ef08021fd429f84a4811f035403b4041a132425404480351ffe3cb401b805d01de023c84b83f50bba117c03888530f821f1c90f87eb10fe57a480b818902f2424426790d90a56) (ReplayFast.packedGroup 6 0x5601e8f2d008e42441f8804d213601040239091007a3cb40008015047e46343e3803b1a52425a00ac041008e424401e8001000e425401a8fff01de426492084cf02e2141c02b84451f62005421e8810802b23940ee8d192306005202bc041006a011c7ff90912132133c01e8171027e24ec0039095009a426c23283711e5a00dc1ca8841109220fc3e484231df644442ae90371e063ec2026c041007a000401a850509f205c2020c041212e015c026909b037e17bcac640578082425c0008047212200f479683ef00ad01360209097000201341e3801b006a3ffc01e8f2d01de39d402e954b2222036c7d8908900d23a644b1405d800e4254232805d000201341e3802d008e42441b887c1107e108c77d855d206e06e40c581dd17e501760209097000201341e3801b008e4244003909501de39d422280891f6101060039095008e424401e8f2d007601b43e087c30bb220fc02090eb0b66426a026c047212200f47968001000e4254238847d212e426c1f5803b00da17943e085b10f25011e01a8fff007a3cb401b800106f2011c2739377078e51b484b80cf08b211f484e909b009a42641fa85dd00c6214c37186eb03b62bdc844404d80020de402384e7078e51b4a7a807702ae000423e909b007a3cb42739377212e037484e84590c3a001c84a8081202e06dc02e804d21120a343da908f05e62bc202ec1b7007a3cb406e909d00ba001c84a8081006a3ffc84289eb135a0a443d887dd2556552c44b81b10d9216dc2438426809b03bc84780cd019e0d8c749934f04e628f2023c047009a425a02bcd2921310136847800108e2003c01e898526c1011e01a8fff007a3cb401b8001000e425422d80dd07ee01c42f287c910d6011c80b81bb1ca613f405c909b0bba4262023c03d1e5a0fdc01a8fff006e037403887c10fd60004099956f036e426c7628170807b0004081816b213200f484b8001000e425401a8fff212201141b883e7087a133c1ca88451082211c2ae883f10fe266433780390a6214b42ec84e7106100f60b59165007a0eaa021c8470606044201ec0351ffe426484884cf000e42541b880450002100c07783ed261a3ec4222839510821facaf480b32135000600081530002424c796803d07c6018201ec0351ffe00dc0218193007a001c84a909306e609fc0548fb1241e06940264043807a00048498007212a00d47ff8043212e054c7968a51006e03740ad4043807a0004003909521260dcc01a8fff01de054c7968157006e426430d83e31f62578c054909f10a2210c848887f2bba133c296940f009100f600081bb2126139c021909909d2426c035808f2126010c84c8001007a054c79683e3006a3ffc01b81bb09ce001c84a846301ba018c03885170f86483c023814901ea0442023d09300864264000803d00d6054c79683e3006a3ffc01b80dd00e21f043e19155107e13a484d84e700ae424409e8047000206ec8498007212a00d47ff898f088640dcb1e911c80d7424c021909909d2426c01e8001000e425423185d90bde425c1ed819900c7001c84a80351ffe00dc06e806d00e242443e4886b091e110c023d0191f61010e0ab8000807b00040ab803d09ce00d40238017008605d2023c4e7000206ec021814900560094016806a808700d48ec403d82a600068499017008e0004276816b2131000600080351ffe405c07b8007212a424c1b9846300c6020402187ed0362455488e84250aba19bc042909b0ac640dc0508193034a3ec401e809101ae02543d6908904b607b41209477210902860dc9216810b424c003909506e6118c80b800101620ecc02187ed03621094337861d010a423c2409560810b424c003909506e6118c80b800101620ecc02187ed03621094362909c8087001c84a9093202e000405895e307a20dcc2318047006a3ffc07b8063010203bc09c8e491ffa0bcc84d9037211e04d483a8043010a109442d87af03de3b24842408581de02144b68007014102c601a8fff01ee001c84a837308c603bc42688510362463421281391c923ff4179909b206e423c042896d01433b244f54047a02e424c0039095006a3ffc7968037008e0f7405095e2808f3cb400090172126139c27884ed213642640df85eb008e563452840478bd606fc01a8fff006e001c84a909306e6118c4fc909701ba01c43e087c9243e20fc4359635223a10940238490811f563484b4057837e001c84a8463007603743e087c91d7220fc435899921d62304023c6bd0aba529484e4001806a3ffc80b80f7000e425484984630002425c0479091088a3ec40238f2d13fa015c84d81bf0bde11cc0228e6d0143214442a918d0f924944ab74047806a3ffc07b8007212a118c02388ed201205ac0c99037213206cc1ea84ed1c5204dc3f0408fa02e000484b909301de023c7d880a11e5a1024059909b036e02c2059c5ef2a6d02c60508f2d02d6426427680351ffe001c84a956f0fe621541f095e28143001c84a80a10bc24262050c007212a101c2fc825d1199023e80b8001212e001c84a909308c600d47ff8e75213e54f40d281ad206e06cc047908922ca3cb401b80db0142426420385f91e56128c23a96ad014f18fc03740a187c613b403881370f81023e84f805311c23a62000c0351ffe03dc003909521260dcc031808101de110c21e8fb12122))))) (q (q (q (ReplayFast.packedGroup 6 0x14c9848083018638c43fd811702b201441bc83a10142060c2bd40519c624f541a5819b0c4a2b3c113805100c1045e9208025096e433c8db8053261238c43fd8bef10ba054c4cd80a10c6e0de457d819a818703340a080058a2200142864083837e4c249389191236e07aa029c129236e23b40418025219e14e46ae962b1c62427c029803106f2464c0cd40bf804a053a050c539096e006c45382e30f1a4eba012c4b7004a582a043c02f022d009625b8f87236e433c1cc80a104b2206c2d385a3022e021c0128bd52315021e09f82610061009625b85352846009440d85a301421adc1cc917d272e06542fa83b904961b7c34a40259036168c2d380a10d6e0e6425b8f87219e2f4c0d18087004a02fc061891512aa174c390826112a1068e1cc84b71f0e028440d85a3022e00c409f8bd309b6169c3c582590d6e46dc29a8bd510ba4c7c0d1869516ce459c4a8825303b256d20d1d17d0ae628aa08bc6b70c2209340ca40a1903602841cc84b71f0e1e3426d8a6113c902860d181af001e0e6425b8f870a6a02848c28031027e4c2c3098aac814346dc29a82bd036204fc08b80a12b6906c60078399096e3e1c3b041afa19e09641a541a38a6a433c25b87850e3e1c9c39588d7032247cc8db81a31cfa1b0c14341a38d862d520ccc3d708cd065634b8ded0d35062e26182df0eb6119c31841898d561abc61941818a2e44020bfcbbb18b619d4698417991021fa20bac8ad05625282054c33b015105c619c88ee82c73b34a904007800e12243a385b50b323c6c2f14007800e0cf42cc85b502e205e40ba817f238e23d40b183271aed05fe1938c050ab247520bac5b50e8e1e5c19e859911ea23f40b1883d2aba32da0b8c33d0b3205d439d817082eb064c0ba8263000d05c665b8c9d19de1cdc24580f58a3a239a003c33d01ea16642da86e30bb235f426b87370e96058c56182b9014622746038d6b000e356c16e8d0909ca05c20bcc33d0b321d2c07a8d7d0d82166419e874b279223d447d88a11692221494b88fd107a16d4a4a81791962178c377835a82f3179c6b341758e8e05d468186c129ce004464e417582ea1664245851d0c0d05d65908651160d05c628e85de82d747b404441638e6e32420b0c20d050d015e3538056806f0c6401b415b8cbe33220abc02f0f0505362a384f6829316442fb40918d9602420a2c6b7163904ee2cd84d48233009408c41398182272a09bc5ab1a45044648a86e081cf0cfc073410f8b1e3a42013c0271009040e0e1929881f31d5c15d40f58a3e0f12077c3392351039e356916881bb18241df40db8aa6004206cc54521c9035e3cd8faf064a241a047cc55011e350c011819a811f023c37d8011194e035c06c834b17ea023c35c879b067234f4a86837f042e207c3de88210556209c47e8837226e4b8ca05823d0d761b149c982830e060aa469f8e7701ce35545398a9081b347b404740d78022329c5c3867f106a20dc41988271042450c06c80d717e9036604782d5226e46749b8823d1a7a598c69f40d7811e1e6c8a08f111a6649ac2f2408f81ae036c38080db01b2036c62a8d330e76023c2f240db98aa0ce40cd82cb01b6037407780ff1e8623ba077cd331096179445682b7054103760cd88ad01be1d443298d3c81b72fd41658b0f01b634f43a880dd1a66037e3ce935e81bb0ce47b88d4f128a46a47a140db8ca622b206cc0232282350a06bc011194d03561a581ae817305ec38292bc81671a944ca40918c121e6c35a897f01221bfa058c3390f0220bc38e9065257a16e438d81f302763862054c6ad11d102563b1833f273220d2048d57f01e50216111804080e332040428c870c9a01c464140858ebe0212047c319113502263cd86b50d961f3414b86fe810b32043318c8680ef0c9427040718ea201c49b18c8480e30eb42ac8c530cba3202036c7530f361514942406b8c063102034d29b0135018e15b967680c33db411990a280bb19640514057848609a2028c3f91ab10136abd9120808f0ef43ab8513045e1ca4396828e800f1d1c2da80068083085c000403b8eaa524201bd1d90eaa05843b74035807600d48f68da10cbe366a01acc0b006e55c401a803b064600f61118000806f00ec13180358082368401d86fb1b3a366c01b8b9f007a00d2020cd9b01fe330415b86a90e6e59dc636403d8076302c9c99571064a000201dc03b1b3500de6cd80370077198c6d140379b3600dc66082630c9a367201bc0ff1b361cdca2086b31aa100d666080ff18da0ce401a8da104f6450c9da4035806a195c6d140359e42330460586b90e6e03fc01a8ba318d900d63578d50802b0c8401680250056291a009cd4505d5001e39c924e800300d47ff8007212a000401e8f2d006e00541e8804121220fec1bc909701ba01c43e1920f0026110c7d890190326014c804903701f20e940874013807a3cb400a83d1006a3ffc01b8001008242441fd909701ba01c43e4886b000e425422d803b2132123c24885dd213606fc0094041802a0f4401e8f2d047241d402087c3222216fc7d84041806a3ffc01d9099099e00f47968007212a0dc400a803707a208e483a80ef1086483c1ca84451f62503c0c981a500a238a201dc01507a200f47968001000e4254077840107fa425c84880dd007610f400787c910d608ec84e847f073d) (ReplayFast.packedGroup 6 0x3760ec80b180f63f947ee8f9b09e229542d98a4e8157025c03e807b1f4a0bf47d1402b837e00c404b89d32302020403d8e37124e47a494c810700561ccc2e9807b010201fc7e280cf090211f479f80ab074d02be03d807f063e3ef2056c07b00fe3efa055ceb504423ee2018c09700fa01ec03f80311f3e569c7d240318eea1694b5680ad015602bc04b808100f601fc0c280311f8a47947ef40af81fe01f403f8a0f00e200d454d86ab06724af439c8e3480631dd42d296ad1d0200c40dd40ab93b207b44e44031806212fc3a98187015a1dd404b819300f201eca8c842f015621e40a2824b210e3bc448589670a8a06c2018c03113e602ae05e80bb030e025c03c80af2a2210bc35b87750b4a5ab4322811f02be05841268c630bf602ac14240af812e169403c808100f601fc2bf8fc5049a131c08f86448063025c0c286b70b4a1dd4b56807900620064057872d0afe3bbc34a89a5074e2a3c0a040af80f2025c3ba85a52d5a00c400d86b7030a047c05780b115661a54125842d0c8902c635b807b00fe18241d380b1050a0a0c4cf8fc31f924bcc3158fac816318241d385a5010201ec12586930c8a16047f9847d0c423fb2057c6b7010201ec03f89a5015e3f143478374815f1adc21690fb0bf60a0a018c6b7030e061406e80af006205841268c632afe269450a40af8d6e061c06e8185005e059c48840ad897252da055c7511de1025e04b86b92c120694711879b1f5e03fc05281c510da02ac50589c5133a28b419c873911c61abc53a40ab8f3601f404091710b66222c47d80ab137a471c25984d312c102ae03e808122e2222c47d888d105e16cc03f92bd238e264c4cb895f20d21d548e88990814b01f4040807f139229c4038803527464af204bc25b014a02ac05680af00fa020403f80970342071c4e48a0f14e201c43558591257a02c4416870d225d071e03e808100f601fc0e2885f038d06860eb8a9a812f06942d281eb03de07cc50f8097115a12140d04097834a07ac2d281ef03e6276404b809900f201f403f89af257a20bc47e926b14ce254c2e4854101e216bc06891c713060c7c0a1851a834316940f7807d00fe411c830827504e60a7c0ea95ad034107ce2d2809700fa020403f81ed03e6419c823906104ea09cc14f91e52b5a15c406681a12a0107ce03c807d010201fc245848913c2264c95e882b105e22d447e868124d64ed450d8a07074e03c41c641efa56a35bcac741ed80fa01fc4dc898b2006217c92f93a11d9e25820f5c1a50132283c54d86ab0b4a07ac4e48e2300f201f4040807f00e20ce495e882b105e22d447e8681276a2a5c1d3842f0c1207b441184c70b5e2a148e3897683db1adc03e807f049a093c72690452b5a1e049be80fe83d7272403e80811cb6161c2c284b90b5e03fc38e8070838f40f44dc8993038e282a0ebc07d010201fc4ec89af1502071e86292bc838b01f403f925f038a271495e899c838b220c03e808122e106ee0e293fd1d0201f403f857f03ae071c0dd89d9135e4f1c95e8a67105e234a0ecc1c10bea1d4c9b68513071203349b341d7838a12140eac59700fa020403d807f038e276456389af0d4a4af422988631059071e03e808100f601fc81e885f24be054c4d592bd13a9071603e808100fe26e450f8a1b0d0222e40e1c82f037b4af44c941bb93de27844fd8153115906de9e987f723d106d6abc825705b20bba0d8c0a5001201ec03f8edf1f8e1f8c7e041af92721d24a954117931652344af40db81ce531477940418082045c06d8aa4832b4e947114117956a045c565900d117220bc0d74117822e24d40ca895b144a06c435a8ad1068e2ad20d8c19512b6010451286b3022e24d42cf83430ee601f40408ed103e2169c5438a491d961ce48ab4195808210ec35b8a49032a20b40d7c9b5022e24d403e807f03470cf4199419580821e9403e808111163b2c3b48a86822f0784020c195010201f408b80410ed62a1c12c8a491d96222c47d888710e201e419091c7130e57ec499810b1c9e29b20cac11700821dac2d98a8680832a841918263063a088c1d3804112ed045e3b5811682b30bec3404141810201ec7218fb8822f2ad408b89350b4a0504784865f15a105065508a250b2e045c49a85a50eea020403f8acb02a62b448e48ab50d724e9c0a0895a82a7020403d807f207a484c3404141867626d208bcaa10282289408b8ad1156a020403d903d10c2166439b8152822f045c4ad81410b32020403d8ee914922ad4491839304ce21840a9c8cf067a26d20a0ca250d5e2ad208bc1170d66289208bc3430b3201f403d807f04b2292439c87811006205c0cf916d04d9030e294815123b1028619c8070810704bc2a78a3480c30a7489994a880a70b5cafb83152c424782024c66315aa51140248add17722dec39e866d011e014c20a80612aba2daa030c735106a20dcb5592731786195c68b8bc117a62ea2029c66d011e1cd41ae92a3106a147cb5588bb17522f0c15f865717a62f02024c6b3288a2b5402482090e6a1e0441e8061011a1bb402982ab01060abc4a592d28107026ca0f8129288610fc4ff927124de102c32d40618ec62c02029c7350dda0abc66d8ce50796311a028c34509dd00160948539261246dc01284b72482020c0288bd5000901468db930917aa009492084b7219e)) (q (ReplayFast.packedGroup 6 0xce4417882711fa20d4935891923ea01b4497400980061adc015800d032a0104004800b1391002600186b7005600340ca8009001601c2004c00300fa01fc95e800900fa01fc95e8827106a0ce48fa400b8f3a1bc2004c82d10020ce435b802b001a065403e807b00f200244fa892126ca162c0cf810b292e25dc04485bb074d00263788a9a8007010403e807f0006002400589ab13aa2b1c95e882d10023f344fa8a968017000c004804100fa01fc00580ab006201340d1898a809b166403e807f257a01343528992815701f403f89af257a2762018c07d00fe00c495e89f5139100c64fa80708017000c004882b105a22d4400900d008227345578fcd13ea2a32004c00d1256027c41588b5201a2492001c00d010201fc00180091256056404f400980fa020403f859900123f343ff87fd116a497c34092bd1355002602080811316275419e88f88007020403f80090d0222e445b88b5100620bc431800b013e000c018409f801a010403e807f12124af4486400b8016010e02089b88017020403f8681117220bc03e81bc80130104015800d00fa01fc49589ab13aa2a5c95e882b105e218447e93b5074e53944fd8a1b010201ec2cf950880071a840058009000601f4040807b00fe0d042cf82671672461c9d3819f090e010c1cb40918a2e231a03cc79b0f3a2a6a026c08100fe0d047e687ff100622d4026403180820034486859f0d4a00ac040807b00fe1a0435f8153116e2724431879d0b4214f48c384551382120c24389e7139a1d1c2fe8603116100ae0188ad1008227740068935068226d40158827106a47d2018c00d126a01044ee803115423f343fe925f00f100c602089dd00622a1c55a807f13ea256c10586b104d100c63d08031111a20bc03cc02b136900c600689350b2601f40408ecb0ad615b452485af096a05dc536402b8082277403e807f25790036006802b2742261a015c00d0082277403e8d0f1369003602081dd00560c64015800d00fa020403d8fd50062415a015c00d069601f4040807b20be06947ef400d805601f400685af012201e44a0898b12c20cec932928f238d01e6048834b00f2003474085af005601f4040807b00fe027c08b92bd2a5620ac41687130e923e943f7888b0ade09dc07389712c12260a04fc07d00fe06bc49e409180f20034740807d00f60c6479091171f4501e60068e8100fa01fc03c834b208901e603e807f063e410a026c6830e161e02018c1a9292d003603c803103520034a4b8325069601fc8594031801a01ec03f8fbf015e0d2a006c079005601ec8f58815001a4f9401881b70afe080c3a987512c460e9c0268fe71f6618ac7ee404d805606a40da403180f20694018807900f64f947f240318d2600ac006881500f200c402680ab013e00ac048818503ae02b436083a6813f1a4c0068815013e02b63a8863c813f0e9c9b3809117f618a43a986c1013d02ae345802b001a1e6c37f846f02ae55f2026c693005602ac3cd903f04a200bc0268782815702ac0188079005602449f280ad01621b9c0488545013d02c603d80ad0bba3f8a056c07b1fc102ae0d28078806301e40d28079015600ac018800d00f602b47fa85dd0a8a3fda056c07900561a2c05640ab80561a2c01881a5015602b68f581a7149a4ab45fd40ab801a47ac03d8ff50bba3fdc0d381b90f1e4ab49b38765013e0814abe8fce813f16d45334079805601e4006802b00f2027c12a8257019e4e7a04fc079005601f403d807f0d161a4c0558fab1cc641bc04f80ad20d602c407290510dd6075c4ec89af0b4a254ca95874714cd02b634992b5177a1e6c195901c815701e4345802b102a02ac056829501e502b605686cd256902b603e807b1f3a08c47d040ab80f21a4c345802b00fa01ec0558fa91cbe41b404f80b1015a0394374904e81631e6c381903f2541027e01580910f36027a055c0790d261a2c01580b101562a3439b809e815702ac0568703207e4692056c1d70b6a169405640b18f161e6c04880ab03ae16d4056c95314cd02ae24489431372025e03d807f01b5024603e807b00fe033203cc02b00fa01ec03f90ab2096024403c80b1208e02ac056809720921774066c9c900e2253454d92bd22a2039a056c0ad00f102ae03c802b0f3602aa058d2b508de1ad430786970b4a2812056c07f00fa4134855802b01564ad4164904720821bac4ac82af13b102ae35a96092826183a04fc07d00f601fc4e4811d00e2253454692bd0d6220ac41787ef0f02039c2c58e71153501e603f807d209a01e454b86bf208a2a6c8f6834a80f301f403f90ab0056286482380790bba41240d680e30356027c632801b02da04aa04bc07d00fe1d9c821409188f642ac03c807d00fe038c50e9044806301f403d807f139201c44a6951b257a1d1441583a70fde02440738a9a805700c404b802b124e01ec040807f1f8a3f7c71c8e5c8063025c015807b0102033c49393e31fbd00ae0158031012e02ac06780cd08ee0d3c0568107038206dc3b980dc815702ac056c097215601ec03f8e2b006202b494a834b02061e443aa8438815b025c05640ab805600c404b80ab0ea61d543a8834b2c46041c0e080b0815700c405591e5020e4a649b381b70ee6199a083c09700fa01ec7d240ab80624f4c3b9802b0062025c2fa8433071200b405581c12aee) (q (ReplayFast.packedGroup 6 0x165c2cd8dc12c2a362a016c76b086d00a6661815b005a332c0148657198900b60148cc523da01e45ef40298df6330c3318cca80371aac8e04013863624ca001c0031c79002616b831705d20024009803b0af500260048013007601ba004c013007608249d080090022433c0118caf1a321ce451180092742008c58b90cf1a3200446578341001e0824260808f070e352c3a08d08802700b48f6831700220024014803f054a119c0fa801b27420b5c1758f4900aa04540a890bd061a10a4009809f153e1d74011817f162d00fe18b82d71ac900b600488ad0cbe023a00dc029062e030a004c317007e006c004802d07b22bcc2338e8f20aa01640a881150252015416b80c10176033c6af84ab15a647b4ad1855a80b305440948055002201642148e390c320d3c34e91ed2a3a156c53f81f50201016618491a725d900fe82a801b001200b41ec8af32282119c74780550be600fc35c86f3087e029a01fd1410af500b600d8009015e47640b282c68037324c18b801b05ae01648a7846720aa04a473480298eaa1d64037401b80361d643aa802300b9006e8b0831705ae0c3c15180112a09002616b801100120de49c2801b062e458418782a32a09006e00d800922320de49c282d7062e050c09e846716460164176401b8012006c1bc938505ae004418b8143140253d416d8b9480370de400d8379270a004416d916080370f241e3821b1591002601f838500360b5c014802f015a06447a5802d07062b4c1e680bd0012595c18b8a3e815b00fc1c28383003600b4014802f05ae004418b81991e962b4c16d83cc807f0c5c9c28011015a38fc74a80af08ce00fc71c80b1270a3a5471f80af08ce00fc008842908e20b5c10e8a930c6102c69c28e951c7e02bc233803f002210a40c582d7284e140c0588ef105d102c600890f8815f03b400440ad947e03a4004403f85ae491401f830a80271cbc30580128157083c97240a98db21fc2052cb4d1bf20c44647409f83ea01547b0407780ee04a44fb40978b6616dc60a4015802e005204ac3b719c1022644a84d081033784a728dd880ff0ac415b8b7680fb083410d824d040d01ee3a891d080f3085c021c325007901061918263007900fe2818630806304a40a6402b8e72399a006c2371881002609a92268007000c004802b0515000e001866313450026006800300120f0c32b8039048a0e9a006c031001a2aba015c02b0063198c001402b904e000c4d1802b004625ea015c07d00fe3b3a006c6690005002600186631399000e0188041007e2584001894100fa00243fe925f2aae262a004c00d0082000c0188941068601f403d8043139200240858129033e16744de4009801200aa021c041006200340018941068601f403d8599033900fe0068041000600c44a08343005601f403d9141139216640ce8031008200ac48d89bd0e72200400691411392166418f80031282262c0548a1713b100c60068003005601f403f8031007e24e48a0894d1f9a1ff492f92bd127900fe018800300fa343c49e4031801a0d0403e807b00fe0abc6a3826b0ef60674400883b0ec50036020800d121a000c480807b00fe0abc018877b012900c60068041121a000c480803112261ce4157833f22ba1ac4492403180621544015403180560034018892f0f360104486800312020abc19f880d23ae0e9c482837f121100c60068041121a000c04b890080130c9401f91bc800700240218003006201e401a8a710b2601044e4802b00fa020403f855100e24af405c92cd105212bc389871b14aa2084a958753219e16bc2868fd112ed01e602084cb0149010e05580310006010c53a8041000627141a0802b0f3a0d442d38a0b011228b2021c0ab00561e74018808100fe164c02180ad00f2027c1a885a7147212cc05c89a2813f0d042c9807d00f601b4401819c80f3010403e808100f6273404f86af1d960e4c03c8888815b164c015879d008201f4040807b2332222443083510b4e02b44e68a5f137902b603e80812332222c47d85b7096a164c03f80b9238e45044af4043808601f403f80ad03862232056c07d01023b2c015879d06a2169c50140ab80561e74018800300fa020403f80ab116e222c05780ad0b263b2c8cc809f068248fc9d386a51425027e015879d008226f404f89c0815b000c020808100fe271453a8341274e167c50540ab80561e7400180ab015a02be03e808114fa164c76591990ad629040628a62815b01f4040807f201a1a1453a83a71d961d4444f8a38815700ac040807f111602ac34086850c821bec1d340ab800601044ea8a7d15520d042c9873711d21abc50d4031801a0024490803100561e74001800d123a01f40408ecb2332244c48c809f8b4e02fa004c003001a01f40408009123a45c4018c88d105e027a004c04100120cf41a0898a80131664001802b008201f4040807b001227148b8888d1006067c085949712c20c444c540098082000c7e681c50ff9000e018804100062764004800d121a26e480186ab10be218492f898b0b3201f403f833d066a1c3c467400380820034018890d00061adc015879b268a26f44dc898b067a2734044c08100f61abc1c98b3900f321841334031801201f403f8031068216647e687fd1006497c95e8993134601b639b8be4809b1cdc9d64031801200ac0068909013e) (ReplayFast.packedGroup 6 0x2e745d7933f009a2e9ca5e8bb481030204610406f8172010405f80c11762336c30a8d93055e1ce4037915c8183030405f803f018a16743268d94818b02e405b864d176502fe03b80ac80e702b472a8094807f02b459d8afd007e2b9c8f6865f167d00fe05c8adb055e2cec3588737015a0254020948d0c9a45742d78b3d29ca00fc03980fe817302b404a80b91676359c05f8c21010201e46f040818c3a098c0408cdb2c0a3e5c7b888331b6a16bc8a1854125c23df205fc31d23da336c6f282b7017e18748ba80810a2a1f6a05fd1ed1bca194c6f040b9817202fc061c65f0c9a37a2060c64d19b902fe0568095018202fc1928e4a81830c8c5f540bf815a02fc03b85ac817f1ae48f680be817302b404a82630ea2539405c91ed204a1ae42d680bf96564ab205cc0ad012a53941898263008202e4659804d1ad102e6020806d107a02b405c865f2c0a2cfa05cc2630cbe3382056c0ad0082379c39b80b919c60304a2e8d6b0d5e233c45580bf04b2366432680a31a3a07a422b8dee817f02b46b58de70e6e2d045db820b0c9a29a41a380a31be2032405f40c1815a02e40f38ce2817f31fc1218dee817302b46f38737168202e45db820b141a35aa05cc0ad1bce02545a08d1d0c9a028c05c8def0d461ae439b8a890082353c6ef817d0f560aac55f915c817313145e98ddf1b7a1cec63f4095801602b404a86651bcd02560058325012a02e428c8523013a36d42b28dd8817301dc00586651b25025619280770022002400580951b2600a459380b90e6e1d440cb88e51b2e086401a40b9981201e46ca409d8cca002a04ac00b0cca01dc0208b3b0c2a004466d800918421ce482c9605106a20dc41988271042450c9ec8c792cce543404e8de080ff01fc04a40ad8046198c05640b185aa20a44179273104223f48fb91c70a2a245c2d78f7d1b6902b632b8de1007219a42248de4813b08f434f86bb0ce259ec6f140419576027419e8c43015a31fc18e804104c631ec5eb40ad813a0cf43318c78813b2aec57e8b3b013a198c5a0409d863a01041318ae7042e2cf2037caf91a5e1ac45c7401b8cc600847928cb716020ea462382f300721d7c32b8ced0c12006c5778cd080371d0c27393e92422339466d892d0822006c9698cf10d6627d45bd40218cae0bcc01c808f1ee20bcc01c8657011e58143a18833293e20dc939913b106a0bcc04786630ebe1cd433480ad0d6a027403780211aee37cc4e18f351f2e2f040128dc6813b0bcc04e83ba815b16bc28a875f2c9a15ec7be809f860e39e407085b7125a379204ec5af106e49cc89d85151efa198c3af86b52cc600842798083089a07dc04d408f8cc61d7c5a386090cd213245a584c517a6142c5a140838bae331a018ccbb01062c14679873700622dfc10583470c9a29a467c80a3047a090cb318cf6806333cc0188ceb0106300435794510e6e009466b8ac3219e2fa2018c08313be023c0188b7e811f33cc65d89df0a8e2c141058347011a33e40ef838b011e1ad43d5408f930232ec67b82bd1a76180c7e9408393be048c041405d96ca002e02e809d015a023c3ce8557064a1db438f8751013e002c696409f815a0174047879d064a155c3b6875100ee344c04f8b110b3a3c3c2f2921118ad029e1058a0c813f023c04e805d018e544a047c009011e02c402e80a7032e027a026d1f5107a0132058c0b101fe02b45fb80111952023c39b8d350e9202fc05c833918ad02fe05686af1a0502e6056809d00ba45748d88d4f056e34b45889609115902de39b86b1288102b6326808e814f0c9402e409d813a023c02e87850f1a5ab404fc65f11590276053809d011e0044166805d0d6a02b45b88c9d195630f48f6820b013e090c5ee8e59129e599a056c6b5011e1cdc00882cd016e2e045c480b91706166c3a08237015902e602e87850d3e035c0fe88ee816f1ad43c2805d011e1cdc10582af016e341450680ad1626166c06b8d14816f023c105878500ba1cdc00882cd015e3134506874115da035c62740af8416015a04ec0a70d6a1e14008808f0e6e0b3434f80af119e02b445580b1013a02dc1578b81171208dc70540b796e23274655820b1c1502c603b805c815f017425d80d701fd02b6047873700220b3434f915d0f022dc4655921d1879029e00882c902ea002400880d500b9027e35a80111956180c3c6878900ba0e2c05b814f0a92179440689a72b6215d4651409d97060abc014405d8012066a02cc5a906a10156014851719ad00fe0ff8b308077121430340199cde596400c809d02c100b66e3802d0d5e3582016c65f1b9e00fc01d865f1b9e1ae439b802d19a630643a480590072028c02e88f500aa37046a78b352c1236dc8d8833918e90156016927500a9017660c91c700ba027c0ee8b34813f197c6e7803b0d7230648e3805d028e36dc39b809e80b3306401d865f1b9e1ae439b877300b2471c02e9031028e2cd46db809f860a31d202ec02d19a600ec32f8dcf0d721cdc6e0866301d6353c0519609166901663b98c190076197c6e786b9005a334c39b88f511fa20f402a8dc10cc658140518b352c1231d46db833910f5015601d802d19a640c43258b35065a362a01fc02323da028a01dcdc70076197c6e7403b886e2eac6e386b10e6e00b4669833f23da3064157933722ba16bc33285e51ac2)))) (q (q (ReplayFast.packedGroup 6 0x323c9d08b4d1dba05ec82e81e70b99004e0038b09007e00bc6798c8f04b236a42b481db1699001e0178cf3002637341908c8f017e2d3419e802f19e601fc6fc926b000e23d4707825917d636a45cd965280ff00bc0f38cf2802700bc6798ab700fe004c61a407f805e33cc03f832100f501fe64782d5005e33cc00884bf0a86508c33d837680f70bcc04280a2805f022c0178b4d00fe00fc1aa8c8f067201ec70791f5107a02448d980b11b52163c26b87808123323c1aa808b005e2d3403d8e0f056e01fc6e68b091f05022e0178b4d016602e4647402f83260d5403f8091191d009e017802680ff323c0458dcd00fe1cec6fc407f817e2d3403f8093178e20d41578f830b5e030425c8da917360cb2060c093106a209c41e80bf169a0d0407e817320ca1c3c4a38b9b0f01022e64780bf169a557441a80c1065a022c6d440c1991e55744199143106e208441a8827097e135c68680c3226a08f4b3180a327f2543406040c38e2a0b54060c797186a16bca12800880ff27d403f40bf83b633cc64780bf016602e205fc1db191e33cc03d807f80fe024a05ccdcd067237e49d085b5288e30d205ad61b04961dc2059d3a1186a323c05980b5007e169425f94470b5e160c0b98d0e816b37e48db8da905aa02cc27385b32b7a47f499b87b911ea0ab415a888525ce35f420e810e81670ce464740b1a366248a04ac12f0b9e46d4a6b8a3516b2143c4984093a5220adc33f8e0f13ea2f1a03fc7751c1e0ce455b8835106620f44139143276a028c03f8e0d0c12024c2178d7d09ae00ac6d484b9237630d43ac8a850c5e42841698dcd06621d1c0b9835f0f2d024e7528dcd0e8e1e5c3ca85af0d76430caf78d7d005636a203fc833228620d490688af20e21d1c20d8ea51b9901ee67985a906721e8476d8e0d00fe00fc03d8bc728e635f4157876300ae1efc41e8209186a00ac16b916b1b5101fe2d48edb19e635f4686828b0b2238346798339241a22ec384870b00fe02ca048c03f169a33cc049817b021641546878c34811703bc8678c3480ff01fc2c88d7c80ff022c2ae8cf3067201fc6fc921b23621e5c38688f5110a10842b3407f8aba01fc5b9408ba80e383203fcab700fe1d243a393f9186a23446e6407f807e01fc584879711ea22145cb407f99e60ce40028da91246163c68688ee80f71ae4330404380f201ec66a807f00f6335403c80430df600b2021c2170c3a0bcc021807880ff47b45f0407b8cbe334203cd1cb19ad01361c384c0808f0b5c6ed95f7062a10fca13403f812a013401f80790016011c0ee823519b1011e04a804d19b601ec670804d012a011c3cd80b900521f7c04a804d199a01e4005803f0da2077466c407b812a013466d807b00fe01e40238077073901fe04a804d199a011c3238cdd0ea201e4005803f28ce00a436880df19b101ee03f8095009a336c0238079001601ec01483910a8a0c9404a807900160134023856521de148c66c407f80f20e7403dc047109600fa03cc0470dba011c03d94e5009a154c5528cdd0f3a475c03c8be280f7013402385cd00f6333466c85b500ee0c942ac8181005101eea4a8046809b011c0268501001601ec02680470cd61bec6f2404d809a01ec0238325007a296c610407b807e4e8403d8bd7007e4e8403d807f008e00fc39b835506962d6c35882af041619fca20864d00ae20d42c58c23184a204c0b58a650592022c83f82e702c501fe01f93a1007e011c332800b016a01ec60483390e6e0d545ff8a950d5e018c45d8c270f361ae405694bd183e0244609407b86aa0bcc023834b00f602c403f826e8163197c03d80b11ad102e603b8046816300fc03d80470cbe1994061800b016202d6097854d026e12f4a6b40b1808e1d44a718ddd1b2e020436e8dba815b2cac818407b807e011c03d8725157101ee9b18047808e02b45b08047015a02540268039016a096c03d8c2118f20b54a5986b52cc61b2c75d8609047a205419780b12b0902d605a80ad18f102d6023804d00721dcc01f807b017240c405680bf184237649f48db5236e195c6c98de10a4a02d205fc0ad012a336a05cc0ad176101ee023807b0cc63792056c663008d02560ed803e80f719a4023406f87160e3c0ef800a808f00fc023806f28c6537c039c12f0a9628d2037c047176e31fc19d8de7041635ac357873700de233c32688ab0fde028c0648def04864e9c72c844504d901be68e8de6808f00fc023804d00de36648db929b1b7a004403d406f98fe011c6b58de70d5e1cdc01f859b00de37c4031957319c501be0268c29008e31fc01f8d6b1bce1abc39b86b92ae62e8c6714047807e4e846f38d6b00e636641c994df041201bc0518c7f0d5e1cdc01f8047012a22ac59781e119c5025604a8de6808f30a46f38d6b00e636641c9820900de028c02388a5012b39646f784491a39011e6b58de718fe01cc6cc8ddf010236f416a8749041e083403780a31512450c40e91c705f216bc0998047013902062688abd24d501ce544803f236e36f4039807b0246004203dcc2918fe00fc671833903ba35ac6f386af0e6e377ca318ac280e700fc5448123001101be3268de6809b4e8401f404187261c5c09d403f812a02b4a4a80ad00ee010405c803f00e602b404a806f29ca020439b804d16ee52c403d807f0dda32ca026c0ff016e) (q (ReplayFast.packedGroup 6 0x1ae472095d30e7e125c36980d1039e1e8c35c873f2ba60b043378018807703d4005402f830e00fa002c0ed005e01ec0368005018e001c357873724f6035406b803b01ba03240668f970169032603689f5007e0ae460d403b82b601ec03680c90246165c005851d00750356017807b00da0014063800724f60adc06a80dd03ba03341508c1a81ab00bc93d82b70d5e1cdc1a0859f22b902d686780d480db036c06e80b501da167c017927b067e001c036881715ad036e05a8007025e1cdc0a2803f1836036c2c6815b83ba03320a2c12f016a306c076807b000e1cdc06d85972b2e033203dc03900f5036e017927b067e22ec41a867e80f7036c03d859b01d901ee06d802f24f6051439c88ee8027004c03d40078026001a02ec01300b900c6009803082b3004c3a641578026325a02ac01300a9028e00980a282ab004c9014153802634da0a8c0131861053e0098c00829b004c363414780260b120a2c0131731050e00984d68283004c1e0413d8026549a09dc0130d0d034e00980d2826f004c67d413580260db2098c013173504be00994728257004ca2541278026289a08fc013126d04760098aa28237004c53741178026292a08ac01313bd043e009852c820f004c6eb410380263072080c01318ed03f60098c4a81e7004c67540f18026301a077c0131ac503b60098d8281d7004c65d40e980263612073c0131ae903960098b2481c7004c5a240e180262d4a06fc01315c503760098b5081b7004c6d840d78026385206ac013187103360098e008193004c56640c780263752062c01317d1030e0098ba48183004c5e840bf80262efa05cc01316fd02d60098bce8167004c70140b1802630b204fc01318d1026e0098b6e8123004c64d408f80262f6a045c01318dd02160098b5e8107004c61d407580262c12034c01315e901660098bac8097004c59b404980262cb2023c0131b6500e60098d0c805f00bc250801315bd00be00981db16a200445e78c99067609646d88c710e7251cc011802f1872079c3a48e01158659fc9278dd50d7616bc2a18f7c805f008cafd814b008d008e00980070c9a028a010d507007d006e25c803e8027004c00d80390cc61d7c017878b009217649d081211d3e01643d393e90042149402593b7228e00fc2d786bb18c6057c1078023239631cc21580be8043333c009801b005e1e2c0908e9f024600843318d1080b300843af802f0f465932025d1f711b6228402485b324f9012600d8013004200e43b986630cae37cc818964e805f198c009801b0072008402c818f005e004c00d803900b21adc3b98e9d0042198c3af86572c4a47da017c013003600e435b8661007e16cc47840238d6e19842d2835301e2060c05a401b8cd2006c0118cbd0026008401c87730cc61d7c32b8e0719121ad4912833b1be64fa401681cd2c4a03fc09892d28037008433186571781004e01186570cc60084617801b00261284b2740138cc6004ca2280210072195cb278bc11aee37cc58186b324ba4b4c016802f0109004e0f38012804301240ee86630046008400981e5013600e43318023197a01242628021057e1cd42e588bb0cd223d403092d3013e4772009c09b0412198c39a801b00262d746018a0d15d101260118cbd007201240258061877a18243b98bcd286a25a452e86348097008c65e8049077a026c4b494a88093008c65e804b00d2008401c80230092022a025c0210cc6008c01c875f01fe020c0308049057e4b4c05880210072008c0308049057e076c331875f010603fc03a808e8093198c122804b0036012460140618cc6008c3af808301fe01d401c809b0122598c365806081230f0c0108663057e023e20991c0810f16bc100803e80ff18241a64021807200840f486b700fe07c4043808b8116198c9f480b88117198c24e4087807201fc0118cbd0c121dcc3ab84bf077a25a4399407f8072008c65e8609010e02cca1a803f007200840f4807f012203042db808b0046187401c864f011d030633187351b9631cc599968f060902e63348dca8123076c010407f8cc6008c01c802103d219a461940218cc6008c01c8735004200fc04380c90166024403f841f00360ea46018c1703124fc203fc0210072008c65e80c9010e02cc22380b90d76451c091807e81731adc304837d0d2902ce304829d043e1b5c5594091804632f41de87571cae00e2010c0230072111c35b8cbd0ebe02cc35d86cb228e19a4813809100420b82048c6630ebe19843d3815501220382059c663004600e422386b7197a18246318ab30d2a08f414e842f01661d5c31f80b9098a02fc00d811b145e175c8fb88d5104e4fa4021913718e502fe33181268173008c33187350172006c0098bd91866300c78a86ab00c502e601c86090d6e1a542168ab30496111c3af866103a21e9a059c0390c12008c559829d0c7902c6331862d0b8e02cc1a180b1175102ce3318495166502c62cc85b5095902963b992690c85024e2c0803e8123151c04a408b8cd214ea042c66d0016198c52285d680ff19b400586630cd2593c0708609286900be3318cbd004a00bc6018259009100be12c801a8027198c00d8be6800f323c0178cf3156e0044003803f00260c842a18933186a0b5403d83bd03ce486c05287b9293a04cc00f4013805e33cc0098c352bf60c540038b09007e) (ReplayFast.packedGroup 6 0x20743ca879705ee0be435d85af042604cca6086330a1a0e7402e820f02de016a013c0d701aa32fc55881628047027c01080710b6612cc00386b9072602040158023000a180c1688027027900ae00480a1011d008e040810117a6058a010d3a10159005e01093a10042002400b804912461ae403280b5029e22ec41a88f5004601d408f929105564fc4025817d01c6449418b80a301561d3a011c923002e008403286e51889008600b8021029e248c03280b5004623bc0624023816a0c140b880748043012400b8923000e0194056802b005203cc06284b30b660b5443d87492602180c0028021004500ae07f806502e1005e024892300ca015c07f801702e200a200bc0170e72012402b80ff00ca008c47780ea80470ce40754017800e005c00280490b361ce402b80650726008c19c8b39005622ec430882f11ea193405190bd2cc6106c11e8451009a44dc058926b00f62f4c081404d888e0132011c393002e0014024859b00ae03cc0108009004642f4b318bd30eb2010c02a8809265d008604080790c9a028cb318757053a1eea00bc04900ae03540038063022a03cc00b8209041a083c705874100d622940a79143103a4e84062874905aa19348e382f9014616bc099802100bd005e024805700c603cc08a866f000e035401180871c161d0403588a5029e035c8a1881d002e026416b804f153d026608a866f018a52a43a482d50c9a0bdc3ca82d90146084c35d9077013218ca043c04900ae018c0798007004602741168c93018a020416a8877010e01e2031c00700ca0ce4015883d1c5a1d0202bc0d50f42036c9b2404980ca015c05a814d000e248c024806301d602e403a83930067082c32688bf028a00ca031c92300ae053405a8065117620d403180df0cfe01a2031c06500ae053405a8923117620d4003804900c658340538e2d0135029e03283930c9a028c01984cd013a2f4c262815880c71e0440b88bb106a19fc0ad8a648093465c0618029014e012202bc0650006001c02b892300ca018c3a4813b015e22ec3c0881f106a20bc05b876322ba026c11895d4816f04ec07e80b92a1a28ecb3380a31b8a0012031c92300ca000c09d800700ae02bc03140578186022c014820b016e015c07f8edb000902be032800301fe166c76d960d01d6027c00380af0009018e03193a1011d018e03288bb106a058433f806280cb04c401c8065017901b6036812680cb050c032877d01f6001c3579197000e035409180e706b24cfc41a80ef104e035c0b186092cc6556411e966701e1048e06d8eda81f7050c00c806d01d5019603280190285019603280bd80da027a032c0fb096602f40a180390e920b543bb869f0efa048c8e387950b6e1aec032823d2cce20a441088bd05ee17fc10986270d2a028c4e393f5000e1abc07740658e921e5435d91c70b6e16bc16a8ab30d321c443968721138e158445e8007103e019417c8f9301dd048e3a482d511ea23dc4138f1f1042599c17b823d2cc6187c05140fb80da465a05ec0bd028601b407880e7001200e400384c502c502f603680eb01e20d9c9d080e48143048c18040898b6e00b2035c0290086022407540358c060012019c06b0009003e0078077004b0274003400f825212dc29a800f2616433c1308032801f01dc29a91c5004a003c12c814c801f00d4104800f0cfa143c0e440358a6a471403b8007014618040128131096e00d41c5960a806b02d462040338a6a48f43c392410736433c25b83bd1d7a4c2a001c0ed0b5216ac0018035006600a4079873910f6018e9d080c4806b028400180ed0b56027c04587390b16493c01a80bc8067162c07685a90b56000c05080331246018c43d815e80c7000c07685ab1246001c0b180a1006b162c4719143249e1c4c0b2403381ce00d45c587390966018c3a2915922b602cc051841b0065028600185a901da16ac2d980e700e200d4003816702c5000e2d480ed014216cc3c685a9014204ec2d580ed0006027c045800702c60204013c101032604849d08027011e56f48fe88f50ff222143dc814905a6001465f81ca8007001c19c80eb0b5600a42d480a102761de40768163072602040014033a17a0012001c043005212cc08a81212742009c06282d50e920c043dc91fd10ee4c04a3e8133036603ec10a86051e2600cc00140a1814203ca0b3c0ed09661abc2d487370b16238c8a181650b6605c407941658b161e348ad91590f321aecb3a800482c719340514137826e45720b0d3a10109057e9d080f082b7026c046809e81bb037404941518036037426f4145883642f4051410f87a2043a005c3eb001504e61fb800a826b0f94005412f87de002a095c3f50015048e291800a823315742e9403f8b0600fa07cc585007d03d62c4803e81db169401f40dd8b4600fa06dc5a1007d035e25f803e81ab1dd401f40418d5e0102032c73700c903469888122819b57dc26e4017802e0462064c0bb0271031e2ca8ae080bf2b0407c400380be000a05ec745014502d60a88135125a04aa03dc485001501b635780068033004400c800500da01ec12581d3262a149a03dc2c100da1ae40ed8e6e80db00640028f09262a0b043d186b9093e1c0c05e86888033574c3d186b9058219bc00c870705821e8c35c849700da063443a406daad61e3c0e781ad14b24c4a00cd3150f46))) (q (ReplayFast.packedGroup 6 0x4ac06c4009927e05a409a8f548003001430e8225001205a449f8f550002596c005d4f52cae002c86e4001801224fc002861d044a000400c80030c3a596c23f8f230dbd002600194bb00061874002800f00222a9447580090dbe1b64240847f05e100260018011154a001430e82250002001c00d80030c3a003c00880092c462a94002801524c21b6c82990e121ce158c07a80f90e4623fa00ac00f0022001430e82250002188c815910509d6440a004c003154a001430e82250002001cae886db01520022007c0030c3a005c2ac8003000a001c55288eb0dbe003c55386d90902005200dc0a90033188c87440178022000c5528005002e38748744017800a1874112862300010056873903521c900462ac8002800b000c002893f292a0d2a004c00100ce4cec2759022800b0024003800510b9003e01686531b8500160018007001e439c44d8004801f000c55c872f0e4a1cc400780ed2a3e035406780bb000e16bc049803f020a43740089469032e05a42558f550017002c87140118242401402285af032600449309623204203dc086920f21be1fb4724401180062ae43928731024240140c984e70a8a439428484cf022648cc0bc810e801f000c06780cb000e04640078015001a439c00b889b0021005e01e80158006002406780bb000e51a40cb816909560d2c009cf550272438a008c2170111003e001889b0196033c0038119012e439c006c34b00131dac0014007a2fe000e00180150022000e0078009000e1cdc0068003016a053c477400380060344012400f802600940038003001e1abc01c813100da03bc04f86770a660392009c0250006153c09481508013004c001800d000e1cdc007804301d61abc00b80b50036053c00e801901e6169c35c87a100122cac3c7401783ba00340758003001e010c0798597003a231400b401b800e003407586af0006003c021873701fa04ec00d80f30b2e00c400c401b8036003405c800701d61abc0018737016a01d40a6801f068e409c0378032803f00340a680b50d5e000c00780430e6e03cc00c801d8006003401880fc803701cc001401980f600ea00bc07b0c0d00560018907262205b404a4013801a008a008c013002a04c4006814d016a001c39b8003001e233c47188612286005c021807501d61d1c9f8926b011a493c07985af00de004420d8266802f02d409880070e6e510200ac131001a053405a80070e6e23bc05c4013826200340a680b5000e1cdc00981370171004e39b80b5119e1fbc006801301d2409c56b80e0802702d439b800d048e01d41a380ea8023006c06e400d84b2000e0108002800b032c8df4003801a005c002800300220064afb826505d2001c0b1812d050100160068017005e007400a80050026040c00f80b08027000c3d1801d104a0064132801100261ecc652401f801a000c017892301fe006403288c303b6034a002c0030f46007441280011246001c00f801529d203fc00c80050186016404280bf028213d425885b50026120c17a930112fe00d2002c00702c6005400187a3003a209400887b30fe20004491801f0032084407f806503b6275c0fc80d32cc6001421a8027048601c44618100804f42e482190bb216a158c11980f51e7a101452e401f8006006400e87a3002a03fc0ab81590026248c0fc81532cc60b544878004803b00540018011003257ec085801d000e588456c81e300a21ecc0b1401d80ca045c08e83e9018e046a00ac0030022150c00c805304ca005492a927705020ed40a5801e802b000c00c805304ca00442a180150f46084441280270e621cac392872f05b20b9431d90871276106400180110032125c4378ca512ca032415388190039009e00187a30032014c412821104ca0044175812523564dfc0fd81e3004e125c65281d3022225940ae8e61003b001421a801c804f000c00882eb000e150c0ae8027077a058a013c003082e0042006c00d004e038419e8090804f076c00140178642000a006c04701d2166c39c89b1000601944748873001a005c01780b30056001c268964d020e376c013402b810600ac0838749008e03a42cd873900ca005c006964d00fe1aec7fd402f83ce000a015c04700ca000c01581e7016500ae074859b0e722b0a00bc0c10006004400680470e720194074859b11d221cc46788ab000e051c10584cd2c9a010408581e72bf636340309254801b03a40028047000e1d041048003019a5932001c0650006005c05a8021008e409c070873906824574074800d000a001c11b8740801b000c0108065002e02d4023902701c20d040158091065a23d439c915d0f0220bc35b8719000e051c006402b80ca000c00b80b50042011c070902706821ce40aa915c804f0b5c052807d16f1005e00180170042024200bc003002e008e81380218cbe001a00bc01703ba03fa00bc065124605c2001c923002e03f400180b5029e01a403288bb106a5812001c049002e4bf40458007004201c4011809f0102040406b81210006009c09f802f0211000e0328049002e022c01080ff004601c4001809f000e0e4c9d080810202035c04782d30e5e1934051802b10be012c59488770d7616bc049841b08a2521403d404b84260e8c04e402b8092001c00b808b0042008c04f93a1011e0b4c32680a30e4a01c4040810101ae1d241a592fd2286) (q (ReplayFast.packedGroup 2 0x1dc2ac90e515ee145c8648029056e36aa008c003292a0022003c003001600040028009292a001c6fd8ce7056e2bdc864400f801252ec001400b800651a4004c009127e000c0cb8007094605a40094009800624fc0b48f550012437c005800f21ba04bc06c400f800624fc0b48f550012437c00585d121c6) (ReplayFast.packedGroup 1 0x60c940018037001a000c00494330006002c000800f005a002400280070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35931 : (runProg 6 (evenMask 217) (s35931,get4 s35931 0) p35931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7100,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4508,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,(R Z5457 u102 102),Z1849,Z1849⟩,⟨(R u57 Z2509 57),Z5848,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3732,(R Z7523 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z4639,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5566 u93 93) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2743 u61 61),Z6436,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4055,(R Z7763 u28 28),(R u65 Z422 65)⟩,⟨Z1373,(R Z4985 u114 114),Z1373,Z1373⟩,⟨Z2228,(R (R Z5657 u102 102) u114 114),Z2228,Z2228⟩,⟨(R Z2927 u116 116),Z6756,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z621,Z4356,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5247 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2342,(R Z5747 u102 102),Z2342,Z2342⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6864,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7248 u28 28) u31 31),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4544 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5482 u114 114),Z1879,Z1879⟩,⟨(R u52 Z2619 52),Z6012,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3762,(R Z7599 u31 31),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),Z4667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z5589,Z2076,Z2076⟩,⟨(R u62 Z2774 62),Z6524,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4095,Z7809,(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5007 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2250,Z5675,Z2250,Z2250⟩,⟨(R u121 Z2955 121),Z6793,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z678 u16 16),(R Z4396 u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5271 u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u126 Z2377 126),Z5771,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3304 126),Z6921,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7332,(R u1 Z42 1)⟩,⟨Z1030,Z4575,Z1030,Z1030⟩,⟨Z1927,(R Z5511 u93 93),Z1927,Z1927⟩,⟨(R Z2663 u116 116),Z6192,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3825,(R Z7659 u31 31),(R u71 Z325 71)⟩,⟨Z1223,Z4702,Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z5610,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2830 63),Z6632,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z526 76),Z4203,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1516 62),Z5034,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2276,(R Z5695 u114 114),Z2276,Z2276⟩,⟨(R u57 Z3021 57),Z6821,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4435,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,(R Z5298 u114 114),Z1803,Z1803⟩,⟨Z2428,Z5797,Z2428,Z2428⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R Z7365 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,Z4604,Z1080,Z1080⟩,⟨(R u7 Z1987 7),(R (R (R Z5536 u93 93) u102 102) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2680 52),Z6276,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3868,(R (R Z7735 u28 28) u31 31),(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),Z4933,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2186 u122 122),Z5629,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2877 u127 127),Z6720,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4319,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5222 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2308,(R Z5720 u102 102),Z2308,Z2308⟩,⟨(R u52 Z3079 52),(R Z6845 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4471 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u52 Z1826 52),Z5434,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5823 u114 114),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3412,(R Z7004 u31 31),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7133 u28 28),(R u1 Z12 1)⟩,⟨Z864,(R Z4520 u102 102),Z864,Z864⟩,⟨Z1857,Z5465,Z1857,Z1857⟩,⟨(R u121 Z2544 121),(R Z5855 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,(R Z7578 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z4644,Z1129,Z1129⟩,⟨Z2044,(R (R Z5572 u93 93) u114 114),Z2044,Z2044⟩,⟨Z2751,(R Z6460 u31 31),Z2751,Z2751⟩⟩,⟨⟨Z436,(R Z4067 u93 93),(R Z7777 u31 31),Z436⟩,⟨Z1388,Z4992,Z1388,Z1388⟩,⟨Z2236,(R Z5661 u102 102),Z2236,Z2236⟩,⟨(R u57 Z2933 57),Z6760,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4364,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z5254,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2347,(R Z5755 u114 114),Z2347,Z2347⟩,⟨(R u126 Z3201 126),Z6870,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7254 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z4554,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨Z2630,Z6052,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z306 7),Z3778,Z7609,(R u7 Z306 7)⟩,⟨Z1177,(R Z4679 u114 114),Z1177,Z1177⟩,⟨(R Z2080 u102 102),Z5593,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 Z2783 62),(R Z6548 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4103,Z7841,(R u90 (R u76 Z482 76) 90)⟩,⟨Z1452,Z5014,Z1452,Z1452⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨(R u121 Z2959 121),Z6799,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z683,(R Z4404 u93 93),Z683,Z683⟩,⟨Z1765,(R Z5279 u114 114),Z1765,Z1765⟩,⟨(R u126 Z2390 126),(R Z5777 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3317,Z6927,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7339,(R u65 Z63 65)⟩,⟨Z1046,Z4583,Z1046,Z1046⟩,⟨Z1934,(R Z5516 u93 93),Z1934,Z1934⟩,⟨(R u52 Z2668 52),Z6224,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R (R Z7688 u28 28) u31 31),(R u71 Z329 71)⟩,⟨(R Z1230 u84 84),Z4712,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2131,Z5614,Z2131,Z2131⟩,⟨Z2848,Z6656,Z2848,Z2848⟩⟩,⟨⟨Z545,Z4220,Z545,Z545⟩,⟨(R Z1600 u93 93),(R Z5043 u114 114),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2280,Z5700,Z2280,Z2280⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6826,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z749 71),Z4443,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5303,Z1814,Z1814⟩,⟨Z2438,(R Z5803 u114 114),Z2438,Z2438⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,Z7385,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,Z4612,Z1098,Z1098⟩,⟨(R u7 Z1995 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6368 u31 31),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3876,(R (R Z7740 u28 28) u31 31),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z4960 u114 114),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2194,Z5634,Z2194,Z2194⟩,⟨(R u52 Z2885 52),Z6724,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4328 u102 102),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1652 80),(R Z5228 u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2318 u61 61),(R Z5729 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6850 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u80 Z804 80),Z4478,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u52 Z1830 52),Z5441,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2485,Z5829,Z2485,Z2485⟩,⟨Z3420,Z7011,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7145,(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4528 u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1866,Z5471,Z1866,Z1866⟩,⟨(R u121 Z2551 121),Z5864,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3752,(R Z7589 u28 28),Z269⟩,⟨(R u7 Z1145 7),Z4654,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R Z5577 u93 93),Z2053,Z2053⟩,⟨Z2761,Z6484,Z2761,Z2761⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4080 u102 102),(R Z7786 u31 31),(R (R Z464 u12 12) u26 26)⟩,⟨Z1392,Z4997,Z1392,Z1392⟩,⟨Z2240,(R Z5666 u114 114),Z2240,Z2240⟩,⟨(R u57 Z2939 57),Z6767,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4375 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,(R Z5261 u102 102),Z1726,Z1726⟩,⟨(R u62 Z2356 62),Z5761,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 Z3228 63),Z6882,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7268,(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4562,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1918 u102 102),(R Z5495 u114 114),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2655,(R Z6064 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R Z7633 u28 28),(R u7 Z315 7)⟩,⟨(R u20 Z1195 20),(R Z4684 u114 114),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2086 57),(R Z5598 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2790 62),(R Z6572 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4112,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5022,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2268 u12 12),Z5685,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z705,(R Z4412 u93 93),Z705,Z705⟩,⟨Z1790,(R Z5286 u114 114),Z1790,Z1790⟩,⟨Z2402,Z5784,Z2402,Z2402⟩,⟨Z3322,(R Z6961 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7350,(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),Z4592,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1945,(R Z5524 u93 93),Z1945,Z1945⟩,⟨(R u52 Z2672 52),Z6252,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3854,(R Z7696 u28 28),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),Z4723,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2157,(R Z5619 u114 114),Z2157,Z2157⟩,⟨Z2857,Z6672,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z576 76),(R Z4232 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1604 u127 127),Z5052,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u76 Z2284 76),(R Z5710 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z788 80),Z4451,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1818,Z5310,Z1818,Z1818⟩,⟨(R Z2450 u127 127),Z5809,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3376,(R (R Z6992 u28 28) u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3710,Z7489,(R Z163 u12 12)⟩,⟨Z1103,Z4623,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5552 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2723,Z6408,Z2723,Z2723⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3880,(R Z7749 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4971 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2207,(R Z5640 u114 114),Z2207,Z2207⟩,⟨(R Z2902 u64 64),(R Z6738 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4339,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),Z5235,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2323,(R Z5734 u102 102),Z2323,Z2323⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6855 u31 31),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4490 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),Z5446,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u80 Z2490 80),Z5835,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R Z7218 u31 31),(R u65 Z22 65)⟩,⟨Z943,(R Z4536 u102 102),Z943,Z943⟩,⟨(R Z1870 u116 116),Z5476,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2572 52),Z5980,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z290,Z3757,(R Z7593 u28 28),Z290⟩,⟨(R u71 Z1163 71),Z4662,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,(R Z5582 u93 93),Z2064,Z2064⟩,⟨Z2769,Z6504,Z2769,Z2769⟩⟩,⟨⟨(R u90 Z472 90),Z4087,Z7799,(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),(R Z5002 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,Z5670,Z2244,Z2244⟩,⟨(R u57 Z2946 57),Z6772,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z669,(R Z4384 u93 93),Z669,Z669⟩,⟨Z1740,(R Z5265 u102 102),Z1740,Z1740⟩,⟨(R u62 Z2364 62),Z5766,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6892 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7323 u31 31),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4567 u114 114),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1922 u102 102),Z5504,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2659,Z6084,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3809,(R Z7648 u28 28),(R u71 Z320 71)⟩,⟨Z1206,Z4695,Z1206,Z1206⟩,⟨(R u121 Z2115 121),(R Z5604 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),(R Z6588 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4195,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1504 62),Z5029,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2272 76),Z5690,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6814,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4427 u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1796,(R Z5292 u114 114),Z1796,Z1796⟩,⟨(R u63 Z2415 63),Z5792,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3333,Z6965,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R Z1075 u93 93),(R Z4598 u114 114),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,(R Z5529 u93 93),Z1977,Z1977⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6268,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3861,Z7714,(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4925,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2177,Z5625,Z2177,Z2177⟩,⟨(R Z2872 u127 127),Z6713,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4243,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5210,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u76 Z2288 76),(R Z5714 u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4459,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1822,(R (R Z5425 u93 93) u114 114),Z1822,Z1822⟩,⟨Z2454,(R Z5817 u114 114),Z2454,Z2454⟩,⟨Z3385,(R Z6997 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z7495,Z194⟩,⟨Z1114,Z4631,Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5560 u93 93) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2735,Z6420,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R Z7754 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z4981,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2220,Z5650,Z2220,Z2220⟩,⟨Z2920,Z6748,Z2920,Z2920⟩⟩,⟨⟨Z606,Z4344,Z606,Z606⟩,⟨(R u65 Z1689 65),Z5240,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,(R (R Z5739 u102 102) u114 114),Z2332,Z2332⟩,⟨(R u62 Z3190 62),Z6859,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z845 65),Z4496,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1838 52),Z5450,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u80 Z2498 80),(R Z5841 u114 114),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3445,Z7040,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z7101,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4515 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,(R (R Z5458 u102 102) u114 114),Z1851,Z1851⟩,⟨(R u57 Z2512 57),Z5850,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R Z7531 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z4640,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,(R Z5567 u93 93),Z2030,Z2030⟩,⟨(R Z2744 u61 61),Z6440,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4056,(R Z7765 u28 28),(R u65 Z424 65)⟩,⟨Z1375,Z4987,Z1375,Z1375⟩,⟨Z2230,(R Z5658 u102 102),Z2230,Z2230⟩,⟨Z2928,Z6757,Z2928,Z2928⟩⟩,⟨⟨Z625,Z4359,Z625,Z625⟩,⟨(R u65 Z1700 65),Z5248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2344,(R Z5748 u102 102),Z2344,Z2344⟩,⟨(R u126 Z3195 126),Z6865,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7250 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z4546 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5483,Z1893,Z1893⟩,⟨(R u52 Z2620 52),Z6040,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3763,(R Z7601 u31 31),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),Z4668,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u102 102),Z5590,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2777 62),Z6532,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4096,Z7823,(R u76 Z479 76)⟩,⟨(R u90 Z1433 90),(R Z5009 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2253,Z5676,Z2253,Z2253⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4399 u93 93) u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1762 u114 114),Z5273,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3305 126),(R Z6922 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7333 u28 28),(R u1 Z43 1)⟩,⟨Z1032,Z4576,Z1032,Z1032⟩,⟨Z1928,(R Z5513 u93 93),Z1928,Z1928⟩,⟨(R Z2664 u116 116),(R Z6196 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3829,Z7675,(R u71 Z326 71)⟩,⟨Z1224,Z4703,Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R Z5611 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2834 63),Z6636,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4211 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1520 62),(R Z5036 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2277 76),(R Z5696 u114 114),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3022 57),Z6822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4436,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R Z5299 u114 114),Z1805,Z1805⟩,⟨Z2431,Z5799,Z2431,Z2431⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R Z7366 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z4607,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6281,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3873,(R (R Z7736 u28 28) u31 31),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 Z1317 90),Z4935,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z5630,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2878,(R Z6721 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z586 76),Z4320,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u80 Z1640 80),(R Z5223 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2310,(R Z5723 u102 102),Z2310,Z2310⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4472 u102 102),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1827,Z5435,Z1827,Z1827⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5824 u114 114),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3413,(R Z7005 u31 31),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R Z7137 u31 31),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R Z4523 u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1859,Z5466,Z1859,Z1859⟩,⟨(R u121 Z2547 121),(R Z5857 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3739,Z7582,Z247⟩,⟨(R u7 Z1132 7),(R Z4650 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R (R Z5573 u93 93) u114 114),Z2047,Z2047⟩,⟨Z2755,Z6468,Z2755,Z2755⟩⟩,⟨⟨Z440,(R Z4068 u93 93),(R Z7778 u31 31),Z440⟩,⟨Z1389,Z4994,Z1389,Z1389⟩,⟨Z2237,Z5663,Z2237,Z2237⟩,⟨(R u57 Z2935 57),Z6761,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z647,(R Z4371 u93 93),Z647,Z647⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨Z2348,Z5756,Z2348,Z2348⟩,⟨(R u126 Z3202 126),Z6871,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7256 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4556,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1909,(R Z5488 u114 114),Z1909,Z1909⟩,⟨Z2632,Z6056,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z307 7),Z3780,Z7614,(R u7 Z307 7)⟩,⟨Z1182,(R Z4680 u114 114),Z1182,Z1182⟩,⟨Z2081,Z5594,Z2081,Z2081⟩,⟨(R u62 Z2786 62),(R Z6552 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4107,Z7847,(R u90 Z483 90)⟩,⟨Z1455,(R Z5015 u114 114),Z1455,Z1455⟩,⟨(R Z2264 u12 12),(R Z5681 u114 114),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4407 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1787,Z5280,Z1787,Z1787⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3318,Z6929,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7340,(R u65 Z64 65)⟩,⟨Z1053,Z4584,Z1053,Z1053⟩,⟨Z1937,(R Z5519 u93 93),Z1937,Z1937⟩,⟨(R u52 Z2669 52),Z6244,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R Z7689 u28 28),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),Z4715,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨Z2852,Z6660,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4224,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5044 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u76 Z2281 76),Z5703,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3032 57),(R Z6829 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4444,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1815,Z5305,Z1815,Z1815⟩,⟨Z2440,(R Z5804 u114 114),Z2440,Z2440⟩,⟨Z3372,(R Z6983 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,Z7389,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,Z4614,Z1100,Z1100⟩,⟨(R u7 Z1996 7),(R Z5542 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6376,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z366 71),Z3877,(R Z7741 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4966 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2196,Z5636,Z2196,Z2196⟩,⟨Z2888,Z6726,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4332,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1654 u94 94),(R (R Z5229 u93 93) u114 114),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2319 u61 61),(R Z5730 u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6851 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u80 Z808 80),Z4480,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1831,(R Z5443 u102 102),Z1831,Z1831⟩,⟨(R u80 Z2487 80),Z5830,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3422,Z7012,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7154,(R u65 Z19 65)⟩,⟨Z917,(R (R Z4531 u102 102) u114 114),Z917,Z917⟩,⟨(R Z1867 u116 116),Z5473,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2556 u114 114),Z5866,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z270,Z3753,(R Z7590 u28 28),Z270⟩,⟨(R u7 Z1148 7),Z4655,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5578 u93 93),Z2055,Z2055⟩,⟨Z2764,Z6492,Z2764,Z2764⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4083,(R Z7787 u31 31),(R (R Z466 u12 12) u26 26)⟩,⟨Z1393,Z4998,Z1393,Z1393⟩,⟨Z2241,Z5667,Z2241,Z2241⟩,⟨(R u57 Z2940 57),(R Z6769 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,(R (R Z4379 u93 93) u102 102),Z652,Z652⟩,⟨Z1729,(R (R Z5262 u102 102) u114 114),Z1729,Z1729⟩,⟨(R u62 Z2358 62),(R Z5762 u114 114),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6887,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7278,Z35⟩,⟨(R u52 (R u20 Z980 20) 52),Z4563,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1919 u102 102),(R Z5496 u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2656,(R Z6068 u31 31),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3805,(R (R Z7643 u28 28) u31 31),(R u7 Z317 7)⟩,⟨Z1197,(R Z4686 u114 114),Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R Z5600 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2792 62),(R Z6576 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,Z4114,Z493,Z493⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5023 u114 114),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2269,(R Z5687 u114 114),Z2269,Z2269⟩,⟨(R (R u121 Z2964 121) u122 122),Z6811,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4414 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5287,Z1791,Z1791⟩,⟨(R u63 Z2404 63),Z5786,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3323,(R Z6962 u31 31),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z7353 u28 28) u31 31),(R u65 Z68 65)⟩,⟨Z1072,Z4594,Z1072,Z1072⟩,⟨Z1948,(R Z5525 u93 93),Z1948,Z1948⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6256 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z334,Z3858,(R Z7701 u31 31),Z334⟩,⟨Z1235,Z4724,Z1235,Z1235⟩,⟨Z2159,Z5620,Z2159,Z2159⟩,⟨Z2858,Z6677,Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4235,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5054,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2285,(R (R Z5711 u102 102) u114 114),Z2285,Z2285⟩,⟨(R u121 Z3047 121),Z6835,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4452,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1819,(R Z5418 u93 93),Z1819,Z1819⟩,⟨(R Z2451 u127 127),Z5811,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3380,(R Z6993 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3713,Z7490,(R u76 Z182 76)⟩,⟨Z1105,Z4624,Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z5553 u93 93) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2726,(R Z6409 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z370 71),Z3881,(R Z7750 u28 28),(R u71 Z370 71)⟩,⟨Z1341,(R (R Z4973 u93 93) u114 114),Z1341,Z1341⟩,⟨Z2210,(R Z5641 u114 114),Z2210,Z2210⟩,⟨Z2907,Z6740,Z2907,Z2907⟩⟩,⟨⟨Z599,Z4340,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5236 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2325,(R Z5735 u102 102),Z2325,Z2325⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6856,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4491 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1835 52),Z5447,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2491,(R Z5838 u114 114),Z2491,Z2491⟩,⟨Z3430,Z7026,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,Z7219,(R u65 Z23 65)⟩,⟨Z958,(R Z4539 u102 102),Z958,Z958⟩,⟨Z1871,Z5477,Z1871,Z1871⟩,⟨Z2585,(R Z5992 u28 28),Z2585,Z2585⟩⟩,⟨⟨Z294,Z3758,(R Z7594 u28 28),Z294⟩,⟨(R u71 Z1165 71),Z4663,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2073,(R Z5584 u93 93),Z2073,Z2073⟩,⟨Z2770,Z6508,Z2770,Z2770⟩⟩,⟨⟨Z473,Z4088,Z7804,Z473⟩,⟨(R u76 Z1426 76),(R Z5004 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,Z5672,Z2245,Z2245⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4388 u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1753,(R Z5266 u102 102),Z1753,Z1753⟩,⟨(R u62 Z2365 62),(R Z5768 u114 114),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3301 126),(R Z6908 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7324,(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4568 u114 114),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1923,Z5506,Z1923,Z1923⟩,⟨(R Z2660 u116 116),(R Z6136 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3818,(R Z7649 u28 28),(R u71 Z321 71)⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z5606 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2825,(R Z6592 u31 31),Z2825,Z2825⟩⟩,⟨⟨Z519,Z4196,Z519,Z519⟩,⟨(R u62 Z1509 62),(R Z5030 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2273,Z5691,Z2273,Z2273⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4428 u102 102),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1797,Z5294,Z1797,Z1797⟩,⟨(R u63 Z2417 63),Z5793,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3335,Z6966,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3665,(R Z7358 u28 28),Z87⟩,⟨Z1076,(R Z4600 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z5530 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2677 52),Z6269,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3863,Z7723,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4929,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2180,(R Z5626 u114 114),Z2180,Z2180⟩,⟨(R Z2873 u127 127),Z6714,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4247,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5214,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨Z2289,(R Z5715 u102 102),Z2289,Z2289⟩,⟨(R u121 Z3060 121),(R Z6842 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4460,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1823,(R Z5429 u93 93),Z1823,Z1823⟩,⟨Z2455,Z5818,Z2455,Z2455⟩,⟨Z3386,(R Z7001 u31 31),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R Z7502 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z4632,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5561 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2738,Z6424,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R Z7755 u28 28),(R u1 Z398 1)⟩,⟨(R Z1367 u31 31),Z4982,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2222,(R Z5653 u102 102),Z2222,Z2222⟩,⟨Z2924,Z6752,Z2924,Z2924⟩⟩,⟨⟨Z609,(R Z4347 u114 114),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5241 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,(R (R Z5740 u102 102) u114 114),Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z6860,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z847 65),Z4499,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z5452,Z1845,Z1845⟩,⟨(R u80 Z2500 80),Z5844,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3446,(R Z7059 u31 31),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R Z7128 u28 28) u31 31),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4516 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z5459 u102 102),Z1853,Z1853⟩,⟨(R u57 Z2515 57),(R Z5853 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),Z4642,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,(R Z5569 u93 93),Z2041,Z2041⟩,⟨(R Z2745 u61 61),Z6452,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4063,(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨Z2233,(R Z5659 u102 102),Z2233,Z2233⟩,⟨(R Z2929 u116 116),Z6758,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z629,Z4362,Z629,Z629⟩,⟨(R u65 Z1701 65),Z5251,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2345,(R Z5750 u102 102),Z2345,Z2345⟩,⟨(R u126 Z3197 126),Z6866,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7251 u28 28),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z4547 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5484,Z1894,Z1894⟩,⟨(R u52 Z2623 52),Z6048,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3775,Z7607,(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z4675 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u102 102),Z5591,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2780 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4099 u114 114),Z7834,(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5010 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2254,Z5677,Z2254,Z2254⟩,⟨(R u121 Z2957 121),(R Z6796 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4400 u93 93) u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5275,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u126 Z2384 126),(R Z5774 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),(R Z6923 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7334 u31 31),(R u1 Z44 1)⟩,⟨Z1038,Z4580,Z1038,Z1038⟩,⟨Z1931,(R Z5514 u93 93),Z1931,Z1931⟩,⟨Z2665,(R Z6200 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3830,Z7679,(R u71 Z327 71)⟩,⟨Z1228,Z4704,Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z5612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z2836 63),Z6644,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z535,(R Z4212 u102 102),Z535,Z535⟩,⟨Z1584,Z5040,Z1584,Z1584⟩,⟨(R u76 Z2278 76),Z5698,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6823,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z746 71),Z4439,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,(R Z5300 u114 114),Z1808,Z1808⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R Z7369 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,Z4608,Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R (R Z5538 u93 93) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6292,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3874,(R (R Z7737 u28 28) u31 31),(R u71 Z363 71)⟩,⟨(R u90 Z1322 90),Z4954,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2188 u122 122),(R Z5632 u114 114),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u52 Z2879 52),(R Z6722 u31 31),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u76 Z587 76),Z4322,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u80 Z1642 80),(R (R Z5224 u93 93) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2313,(R Z5725 u102 102),Z2313,Z2313⟩,⟨Z3103,(R Z6848 u31 31),Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4474,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u52 Z1828 52),Z5436,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5825 u114 114),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3415,(R Z7006 u31 31),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R Z7139 u31 31),(R u1 Z16 1)⟩,⟨(R u90 Z895 90),(R Z4524 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1862,(R Z5467 u114 114),Z1862,Z1862⟩,⟨(R u121 Z2548 121),(R Z5858 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3741,Z7584,Z267⟩,⟨(R u7 Z1139 7),(R Z4651 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R (R Z5574 u93 93) u114 114),Z2048,Z2048⟩,⟨Z2757,Z6472,Z2757,Z2757⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4071,(R Z7779 u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨Z1390,Z4995,Z1390,Z1390⟩,⟨Z2238,Z5664,Z2238,Z2238⟩,⟨(R u57 Z2936 57),Z6763,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4372 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1723,(R Z5258 u102 102),Z1723,Z1723⟩,⟨(R u62 Z2351 62),Z5758,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z6874,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7262 u31 31),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4559,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1911,Z5492,Z1911,Z1911⟩,⟨Z2651,Z6060,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3782,Z7623,(R u7 Z308 7)⟩,⟨(R u20 Z1187 20),(R Z4682 u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2082 u102 102),Z5595,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u62 Z2787 62),(R Z6560 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨(R Z2266 u12 12),Z5682,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4408 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1788,Z5283,Z1788,Z1788⟩,⟨(R Z2396 u102 102),Z5781,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3319,Z6959,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7342,(R u65 Z65 65)⟩,⟨Z1056,Z4590,Z1056,Z1056⟩,⟨Z1939,(R (R Z5521 u93 93) u102 102),Z1939,Z1939⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6245,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3840,(R Z7691 u28 28),(R u71 Z331 71)⟩,⟨Z1232,Z4716,Z1232,Z1232⟩,⟨Z2145,Z5617,Z2145,Z2145⟩,⟨Z2854,Z6661,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z574 76),Z4227,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5045 u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2282,Z5705,Z2282,Z2282⟩,⟨(R u57 Z3033 57),Z6831,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4447 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1816,Z5307,Z1816,Z1816⟩,⟨(R Z2448 u127 127),(R Z5805 u114 114),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3373,Z6987,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7391,Z141⟩,⟨Z1101,Z4615,Z1101,Z1101⟩,⟨(R u7 Z1997 7),(R Z5544 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6380,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3878,(R Z7743 u28 28),(R u71 Z367 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4967 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2198,(R Z5638 u114 114),Z2198,Z2198⟩,⟨(R u52 Z2890 52),Z6727,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4334,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1659,(R Z5230 u93 93),Z1659,Z1659⟩,⟨(R Z2320 u61 61),(R (R Z5732 u102 102) u114 114),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3120 u122 122),(R Z6852 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z811,Z4486,Z811,Z811⟩,⟨(R u52 Z1832 52),Z5444,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2488,Z5832,Z2488,Z2488⟩,⟨Z3424,Z7016,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7175,(R u65 Z20 65)⟩,⟨(R u20 Z919 20),(R (R Z4532 u102 102) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1868 u116 116),Z5474,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2561 52),Z5869,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z272,Z3754,(R Z7591 u28 28),Z272⟩,⟨(R u71 Z1158 71),Z4656,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z5579 u93 93),Z2061,Z2061⟩,⟨Z2766,(R Z6496 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4084,(R Z7791 u31 31),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1421 90),Z4999,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2242,Z5668,Z2242,Z2242⟩,⟨(R u57 Z2941 57),(R Z6770 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,(R (R Z4380 u93 93) u102 102),Z657,Z657⟩,⟨Z1734,(R Z5263 u102 102),Z1734,Z1734⟩,⟨(R u62 Z2360 62),Z5763,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6888,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7320,(R u1 Z36 1)⟩,⟨(R u20 Z982 20),Z4564,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u102 102),(R Z5497 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2657,Z6076,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3806,(R Z7646 u28 28),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R Z4687 u114 114),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2095 57),(R Z5601 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2800 126),(R Z6580 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4115,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u61 61),Z5024,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2270,Z5688,Z2270,Z2270⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6812,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4415 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,Z5289,Z1793,Z1793⟩,⟨(R u63 Z2407 63),(R Z5790 u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3324,Z6963,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7354 u28 28),(R u65 Z69 65)⟩,⟨(R Z1073 u93 93),Z4595,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1949,(R (R Z5526 u93 93) u114 114),Z1949,Z1949⟩,⟨(R u52 Z2674 52),(R Z6260 u31 31),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,Z7707,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z4923 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,Z5622,Z2161,Z2161⟩,⟨Z2863,Z6692,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4236,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1606,(R Z5208 u93 93),Z1606,Z1606⟩,⟨(R u76 Z2286 76),(R Z5712 u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3048 121),(R (R Z6839 u28 28) u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4455,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1820,(R Z5419 u93 93),Z1820,Z1820⟩,⟨(R Z2452 u127 127),Z5812,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3382,(R Z6995 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3716,(R Z7491 u28 28),(R u76 Z185 76)⟩,⟨Z1108,(R Z4627 u114 114),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z5554 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2729,(R Z6412 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z387,Z3882,(R Z7751 u28 28),Z387⟩,⟨Z1355,(R Z4977 u93 93),Z1355,Z1355⟩,⟨Z2212,Z5645,Z2212,Z2212⟩,⟨Z2912,Z6741,Z2912,Z2912⟩⟩,⟨⟨Z602,Z4342,Z602,Z602⟩,⟨(R u1 Z1677 1),Z5237,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2326,(R Z5736 u102 102),Z2326,Z2326⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6857,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z5448 u114 114),Z1836,Z1836⟩,⟨(R u80 Z2495 80),(R Z5839 u114 114),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3441,Z7030,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7221,(R u65 Z24 65)⟩,⟨Z961,(R Z4540 u102 102),Z961,Z961⟩,⟨Z1873,Z5479,Z1873,Z1873⟩,⟨Z2613,(R Z5996 u31 31),Z2613,Z2613⟩⟩,⟨⟨(R Z295 u102 102),Z3759,(R Z7596 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z4664,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5587 u102 102),Z2074,Z2074⟩,⟨Z2771,Z6512,Z2771,Z2771⟩⟩,⟨⟨(R u90 Z476 90),Z4091,Z7805,(R u90 Z476 90)⟩,⟨Z1427,(R Z5005 u102 102),Z1427,Z1427⟩,⟨Z2247,Z5673,Z2247,Z2247⟩,⟨(R (R u57 Z2948 57) u61 61),Z6775,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4391 u93 93),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5269,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u62 Z2367 62),Z5769,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3302 126),Z6919,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7325,(R u1 Z40 1)⟩,⟨Z1023,Z4570,Z1023,Z1023⟩,⟨Z1925,(R Z5509 u93 93),Z1925,Z1925⟩,⟨(R Z2661 u116 116),Z6184,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R Z7654 u31 31),(R u71 Z322 71)⟩,⟨Z1212,Z4699,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z5608,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2826,(R Z6597 u31 31),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z522 76),(R Z4199 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1510 62),Z5031,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2274,(R Z5693 u114 114),Z2274,Z2274⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6819 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4431,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1799,Z5295,Z1799,Z1799⟩,⟨(R u63 Z2420 63),Z5794,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3339,(R Z6972 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R Z7359 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4602,Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z5532 u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2678 52),Z6272,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3864,(R (R Z7733 u28 28) u31 31),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z4931 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),Z5627,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2875 u127 127),Z6718,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4248,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5216 u114 114),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2295,(R Z5717 u102 102),Z2295,Z2295⟩,⟨(R Z3069 u127 127),(R Z6843 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4463,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u52 Z1824 52),Z5431,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2459,Z5820,Z2459,Z2459⟩,⟨Z3388,(R Z7002 u31 31),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3725,(R Z7512 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z4635,Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5562 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2740 u61 61),Z6428,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R Z7759 u28 28),(R u65 Z418 65)⟩,⟨Z1368,Z4983,Z1368,Z1368⟩,⟨Z2224,(R Z5655 u102 102),Z2224,Z2224⟩,⟨(R Z2925 u116 116),Z6753,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z615,(R Z4348 u114 114),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5243,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,(R (R Z5741 u102 102) u114 114),Z2336,Z2336⟩,⟨(R u62 Z3192 62),Z6862,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z849 65),Z4504,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z5454 u102 102),Z1846,Z1846⟩,⟨Z2501,Z5845,Z2501,Z2501⟩,⟨Z3451,Z7095,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R Z4519 u102 102),Z859,Z859⟩,⟨Z1855,(R Z5462 u102 102),Z1855,Z1855⟩,⟨(R u57 Z2518 57),(R Z5854 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R Z7569 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),Z4643,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,(R Z5570 u93 93),Z2042,Z2042⟩,⟨Z2746,(R Z6456 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z431 65),Z4064,(R Z7772 u31 31),(R u65 Z431 65)⟩,⟨Z1384,(R Z4991 u102 102),Z1384,Z1384⟩,⟨Z2235,(R Z5660 u102 102),Z2235,Z2235⟩,⟨(R Z2930 u116 116),Z6759,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z632,Z4363,Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5252 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2346,Z5754,Z2346,Z2346⟩,⟨(R u126 Z3198 126),Z6868,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7252 u28 28),(R u65 Z29 65)⟩,⟨Z969,(R Z4548 u102 102),Z969,Z969⟩,⟨Z1895,Z5485,Z1895,Z1895⟩,⟨Z2626,Z6049,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z304 7),Z3776,Z7608,(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z4676 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u102 102),(R Z5592 u114 114),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6544 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4100 u114 114),Z7836,(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z5013,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2256,Z5678,Z2256,Z2256⟩,⟨(R u121 Z2958 121),(R Z6797 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4403 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5277,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u126 Z2386 126),(R Z5776 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3315 u127 127),Z6926,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7338,(R u65 Z62 65)⟩,⟨Z1041,Z4582,Z1041,Z1041⟩,⟨Z1933,(R (R Z5515 u93 93) u114 114),Z1933,Z1933⟩,⟨(R u52 Z2667 52),Z6212,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3833,Z7686,(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z4711,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z5613,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2839 63),Z6652,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z538,Z4216,Z538,Z538⟩,⟨Z1585,(R Z5042 u114 114),Z1585,Z1585⟩,⟨Z2279,Z5699,Z2279,Z2279⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6824,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),Z4440,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1813,(R Z5301 u114 114),Z1813,Z1813⟩,⟨Z2434,(R Z5802 u114 114),Z2434,Z2434⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,Z7383,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4611,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5539 u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2683 52),Z6352,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3875,(R (R Z7738 u28 28) u31 31),(R u71 Z364 71)⟩,⟨(R u90 Z1328 90),Z4958,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2189,Z5633,Z2189,Z2189⟩,⟨(R u52 Z2884 52),Z6723,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z588 76),Z4324,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1649 80),(R Z5225 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2316 u61 61),(R (R Z5726 u102 102) u114 114),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3116,(R Z6849 u31 31),Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4475,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1829,(R Z5437 u114 114),Z1829,Z1829⟩,⟨Z2482,(R Z5826 u114 114),Z2482,Z2482⟩,⟨Z3417,(R Z7008 u31 31),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R Z7141 u31 31),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),(R Z4527 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1865 u116 116),Z5468,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2550 121),(R Z5860 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3750,(R (R Z7588 u28 28) u31 31),Z268⟩,⟨(R u7 Z1141 7),(R Z4652 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R (R Z5575 u93 93) u114 114),Z2052,Z2052⟩,⟨Z2758,Z6476,Z2758,Z2758⟩⟩,⟨⟨(R Z462 u12 12),Z4072,(R Z7783 u31 31),(R Z462 u12 12)⟩,⟨Z1391,(R Z4996 u114 114),Z1391,Z1391⟩,⟨Z2239,Z5665,Z2239,Z2239⟩,⟨(R u57 Z2937 57),Z6766,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4374 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1724,(R Z5260 u102 102),Z1724,Z1724⟩,⟨(R u62 Z2354 62),Z5759,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6878,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7266,(R u65 Z33 65)⟩,⟨(R u20 Z976 20),Z4560,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1914,(R Z5494 u114 114),Z1914,Z1914⟩,⟨Z2652,(R Z6061 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3801,Z7624,(R u7 Z309 7)⟩,⟨(R u20 Z1193 20),(R Z4683 u114 114),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨(R u62 Z2789 62),(R Z6568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4111,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5021,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2267 u12 12),Z5684,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2962 121),(R Z6809 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4411 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1789,Z5285,Z1789,Z1789⟩,⟨Z2401,Z5783,Z2401,Z2401⟩,⟨Z3321,Z6960,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7348,(R u65 Z66 65)⟩,⟨Z1062,Z4591,Z1062,Z1062⟩,⟨Z1943,(R Z5522 u93 93),Z1943,Z1943⟩,⟨(R u52 Z2671 52),Z6248,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3841,(R Z7692 u28 28),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),Z4722,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2151,Z5618,Z2151,Z2151⟩,⟨Z2855,Z6664,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z575 76),Z4228,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5049,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u76 Z2283 76),(R Z5709 u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u57 Z3034 57),Z6833,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4448 u114 114),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1817,Z5308,Z1817,Z1817⟩,⟨Z2449,Z5808,Z2449,Z2449⟩,⟨Z3375,Z6991,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3708,Z7396,(R u20 Z160 20)⟩,⟨Z1102,Z4616,Z1102,Z1102⟩,⟨(R u71 Z2007 71),(R Z5549 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2719,Z6404,Z2719,Z2719⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3879,(R Z7744 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4970 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2202,(R Z5639 u114 114),Z2202,Z2202⟩,⟨(R u52 Z2897 52),Z6731,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z592 76),Z4336,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),(R Z5233 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2321 u61 61),(R Z5733 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6853 u31 31),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z817 1),Z4487,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u80 Z2489 80),Z5833,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3425,Z7022,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z4535 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1869 u116 116),(R Z5475 u114 114),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2563 52),(R Z5918 u31 31),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z287,Z3756,(R Z7592 u28 28),Z287⟩,⟨(R u71 Z1161 71),Z4659,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2062,(R Z5581 u93 93),Z2062,Z2062⟩,⟨Z2767,(R Z6500 u31 31),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z470 76),Z4086,Z7798,(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5000,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2243,Z5669,Z2243,Z2243⟩,⟨(R u57 Z2945 57),Z6771,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z660,(R Z4383 u93 93),Z660,Z660⟩,⟨Z1736,(R Z5264 u102 102),Z1736,Z1736⟩,⟨(R u62 Z2362 62),Z5765,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6891 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4566 u114 114),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1921 u102 102),Z5501,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3808,(R Z7647 u28 28),(R u71 Z319 71)⟩,⟨(R u20 Z1200 20),(R Z4688 u114 114),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2112 121),(R (R Z5602 u102 102) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2807 126),(R Z6584 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4116,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5027,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2271,Z5689,Z2271,Z2271⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6813,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4416 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,Z5290,Z1794,Z1794⟩,⟨(R u63 Z2413 63),Z5791,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3326,Z6964,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7356 u28 28),(R u65 Z70 65)⟩,⟨(R Z1074 u93 93),Z4596,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1950,(R Z5527 u93 93),Z1950,Z1950⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6264,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3860,Z7708,(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4924,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2162,Z5623,Z2162,Z2162⟩,⟨Z2864,Z6708,Z2864,Z2864⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4240,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5209,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u76 Z2287 76),(R Z5713 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3058 121),(R Z6840 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z794 80),Z4456,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u52 Z1821 52),(R Z5423 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2453 u127 127),Z5814,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3384,(R Z6996 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3718,Z7494,(R Z190 u84 84)⟩,⟨Z1112,(R Z4628 u114 114),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R Z5557 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2731,(R Z6416 u31 31),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4979,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2217,Z5648,Z2217,Z2217⟩,⟨Z2914,Z6744,Z2914,Z2914⟩⟩,⟨⟨Z605,Z4343,Z605,Z605⟩,⟨(R u1 Z1678 1),Z5239,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2330,(R (R Z5738 u102 102) u114 114),Z2330,Z2330⟩,⟨(R u62 Z3188 62),Z6858,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z843 65),Z4495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1837 52),Z5449,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2497,(R Z5840 u114 114),Z2497,Z2497⟩,⟨Z3443,Z7033,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7222,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z4543 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,Z5481,Z1876,Z1876⟩,⟨(R u52 Z2617 52),Z6004,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3760,(R Z7598 u31 31),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),Z4666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2075,Z5588,Z2075,Z2075⟩,⟨Z2772,Z6516,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z477 76),Z4092,Z7808,(R u76 Z477 76)⟩,⟨(R u76 Z1430 76),(R (R Z5006 u102 102) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,(R Z5674 u114 114),Z2248,Z2248⟩,⟨(R u121 Z2954 121),Z6778,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z677,(R Z4392 u93 93),Z677,Z677⟩,⟨(R Z1760 u102 102),Z5270,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2368 62),Z5770,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3303 126),Z6920,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7326,(R u1 Z41 1)⟩,⟨Z1028,Z4571,Z1028,Z1028⟩,⟨Z1926,(R (R Z5510 u93 93) u102 102),Z1926,Z1926⟩,⟨(R Z2662 u116 116),Z6188,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3824,(R Z7655 u31 31),(R u71 Z324 71)⟩,⟨Z1217,Z4700,Z1217,Z1217⟩,⟨(R u121 Z2121 121),Z5609,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2827 63),(R Z6600 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4200 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1515 62),Z5033,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2275 76),(R Z5694 u114 114),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3020 57),(R Z6820 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4432,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1802,Z5296,Z1802,Z1802⟩,⟨Z2423,(R Z5796 u114 114),Z2423,Z2423⟩,⟨Z3341,(R Z6973 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,(R Z7364 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z4603,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6273,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3866,(R (R Z7734 u28 28) u31 31),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z4932,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u122 122),Z5628,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2876 u127 127),Z6719,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4315 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1637,Z5220,Z1637,Z1637⟩,⟨Z2304,(R (R Z5719 u102 102) u114 114),Z2304,Z2304⟩,⟨Z3071,(R Z6844 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z799 80),Z4464,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨(R Z2475 u64 64),Z5821,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3390,(R Z7003 u31 31),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,(R Z7513 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z4636,Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5564 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2741 u61 61),Z6432,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3922,(R Z7760 u28 28),(R u65 Z421 65)⟩,⟨Z1372,Z4984,Z1372,Z1372⟩,⟨Z2226,(R Z5656 u102 102),Z2226,Z2226⟩,⟨(R Z2926 u116 116),(R Z6755 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z620,Z4352,Z620,Z620⟩,⟨(R u65 Z1695 65),Z5245,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,(R Z5745 u102 102),Z2339,Z2339⟩,⟨(R u62 Z3193 62),Z6863,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z5456 u102 102),Z1848,Z1848⟩,⟨Z2507,Z5847,Z2507,Z2507⟩,⟨Z3455,(R Z7097 u28 28),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35931 ok35931)
