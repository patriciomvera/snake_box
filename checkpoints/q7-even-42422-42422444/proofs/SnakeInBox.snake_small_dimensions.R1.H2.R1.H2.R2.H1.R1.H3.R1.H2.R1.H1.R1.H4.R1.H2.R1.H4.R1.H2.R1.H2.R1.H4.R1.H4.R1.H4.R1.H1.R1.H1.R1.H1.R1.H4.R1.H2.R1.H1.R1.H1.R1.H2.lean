import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s43082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1044931881713664038) (lf 90117)) (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 1117021358502264884) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427854647335) (lf 6493974564656153624584) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 106507) (lf 3309935) (lf 999913472794427460) (lf 106507)) (node (lf 125905692565637) (lf 1008892084880998428) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 5903624713299868942348) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 100059182333963) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 1080958476085526572) (lf 1433767) (lf 1433767)) (node (lf 65427317907479) (lf 1080983764853276744) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 720657308803399700) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 116557292929096) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 15033172020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862871) (lf 9372026973210245202010) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 6125039693076896153626) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3178833) (lf 101166881472560) (lf 1335431)) (node (lf 14966579351) (lf 8412679151501408124952) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142137864) (lf 136351656640566) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1108016365720846502) (lf 7010510420318724866056) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552966797) (lf 3424633) (lf 8781650092559614853200) (lf 112711552966797)) (node (lf 127005875298467) (lf 1080958476085461032) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192777) (lf 131955623329876) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 8781325796003048243212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7748434236364146507923) (lf 11543085063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 125355869110316) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950549) (lf 8855392030659290234956) (lf 16711950549) (lf 16711950549)) (node (lf 1720444884563640414) (lf 101165002424340) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268893321) (lf 1053959967663112203) (lf 10268893321) (lf 10268893321)) (node (lf 483373) (lf 136347495497780) (lf 483373) (lf 483373)) (node (lf 193520556818512) (lf 9372026978707803340900) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195163) (lf 828753601639006240) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 936853188446388286) (lf 4630814725)) (node (lf 123705863938193) (lf 1144000075715117084) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416439491) (lf 125356808634426) (lf 120410416439491) (lf 120410416439491)) (node (lf 199018786078794) (lf 101164197117960) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1302673) (lf 9060024331) (lf 1302673) (lf 1302673)) (node (lf 15772016813) (lf 14227767336) (lf 15772016813) (lf 15772016813)) (node (lf 8855446076609906966672) (lf 136354072559706) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 8191102043237306908684) (lf 811091) (lf 811091))) (node (node (lf 86321931657349) (lf 954863185621057590) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 8265123224305089069100) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 8412679184486756958292) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089185) (lf 8191291198819703324692) (lf 2089185) (lf 2089185))) (node (node (lf 120407194837147) (lf 1144037459110920203) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866543) (lf 1080980466318344244) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 630578719320277000) (lf 7181475939) (lf 7181475939)) (node (lf 3375401) (lf 855771894828744736) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3424613) (lf 999913478834339920) (lf 1122313)) (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 9150611983537613340730) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833839) (lf 1071931485487398920) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 981868290710913048) (lf 3288473609) (lf 3288473609)) (node (lf 11879686309) (lf 1117015860944044072) (lf 11879686309) (lf 11879686309)) (node (lf 14430134419) (lf 139653412798566) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 936825693676290060) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 12214255668) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 9150593984532266614870) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 101165136642070) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 10200973336) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1026943867054456884) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 1044916486537379848) (lf 15772442787) (lf 15772442787)) (node (lf 3309885) (lf 1044926384021225508) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 909828290939273254) (lf 155659)) (node (lf 6375596059) (lf 1008889885857742872) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1144050653250650164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 720650711867850760) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 130857453862980) (lf 80999653353768227677749252)) (node (lf 125355399856260) (lf 8486457122796149047324) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 125358016593996) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 828743704692031500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422740499) (lf 9060286504) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 1144037459110920264) (lf 14430134423) (lf 14430134423)) (node (lf 3080313) (lf 828752501322055700) (lf 3080313) (lf 3080313))) (node (node (lf 18143619751945) (lf 139646433034247) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416630936) (lf 16107044916) (lf 12416630936) (lf 12416630936)) (node (lf 140202699612367) (lf 8634112177562782056544) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195157) (lf 7674566195271317061658) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3293521) (lf 999900284157935664) (lf 1597603)) (node (lf 53328528793625) (lf 8412724187497681911832) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979639883) (lf 9371909859828724056118) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 7674593206973476683784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 1035927981061849222) (lf 116553870114856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901283135817486237712) (lf 123159664394326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 693631313126834188) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004497941) (lf 1080958477629521964) (lf 29139004497941) (lf 29139004497941)) (node (lf 131953275027600) (lf 136350985551916) (lf 131953275027600) (lf 131953275027600)) (node (lf 136354475983060) (lf 8855419052257054507084) (lf 136354475983060) (lf 136354475983060)) (node (lf 17114783983) (lf 127555698065428) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805780629) (lf 1144031961552699403) (lf 10805780629) (lf 10805780629)) (node (lf 368669) (lf 981896874993221684) (lf 368669) (lf 368669)) (node (lf 15101321425) (lf 9150666050922397696102) (lf 15101321425) (lf 15101321425)) (node (lf 3178785) (lf 828759099197227040) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 12348604484) (lf 10000375941)) (node (lf 1008894837821505680) (lf 954848888547082268) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982156300482) (lf 136351925076026) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040943819) (lf 127555697967112) (lf 16040943819) (lf 16040943819))) (node (node (lf 1433735) (lf 117656804573195) (lf 1433735) (lf 1433735)) (node (lf 12550791331) (lf 15301640232) (lf 12550791331) (lf 12550791331)) (node (lf 5839167571) (lf 128657893703776) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 792710504929165324) (lf 2023651) (lf 2023651))) (node (node (lf 702645114753925252) (lf 1144014369970962486) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 8634103163766457532500) (lf 122610245001371) (lf 122610245001371)) (node (lf 139654621692128) (lf 6125039690877872898070) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 102815008776339) (lf 6715317487938654404632) (lf 102815008776339) (lf 102815008776339)) (node (lf 860289795624386718) (lf 1008923970718318644) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913024067) (lf 1044912088490803208) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 999887084515262496) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 1071978769453793374) (lf 40134926016521)) (node (lf 1351717) (lf 10469572636) (lf 1351717) (lf 1351717)) (node (lf 114362968260748) (lf 9372062984415078187066) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332567638062) (lf 127552476200968) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 1116976279532273688) (lf 5436219409) (lf 5436219409)) (node (lf 96768634421388) (lf 1144040757645852712) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 136355548954736) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7674755338759085572108) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 15033171979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1008906378532012084) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 8855473100950141190230) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 127555698081814) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 1143997876691959832) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530236715075) (lf 1117015860944044084) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542276) (lf 675614715594063880) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277119) (lf 855785095276511268) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 1071957877524906022) (lf 548883)) (node (lf 10805829787) (lf 8265060162915189489688) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 116560447045686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 6493992579054663139336) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017453136196747268) (lf 3359091) (lf 1071967769371164742) (lf 81000834017453136196747268)) (node (lf 56627600613411) (lf 8486511165991677591580) (lf 56627600613411) (lf 56627600613411)) (node (lf 1071978771065200842) (lf 136353133035596) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372026984762365821102) (lf 7453151215494289850380) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403094675) (lf 117656804573224) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 102266124582956) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068439) (lf 1144040757645852744) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130793) (lf 8781397857995132813332) (lf 16712130793) (lf 16712130793))) (node (node (lf 88520954929301) (lf 1053954470104891403) (lf 88520954929301) (lf 88520954929301)) (node (lf 136351858475160) (lf 116553870278708) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161194702) (lf 8855491120846208843872) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211543) (lf 101165405093914) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 96761721421872) (lf 1409359877)) (node (lf 10625473221738958618640) (lf 774704900767809564) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385855918090) (lf 9150666024534118629430) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093924) (lf 828759097586614280) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 22542605918217) (lf 131948911951912) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595533) (lf 131955757547606) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145169) (lf 6493974566855176880140) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801187861) (lf 9060286516) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 1116987273641525292) (lf 3959857203) (lf 3959857203)) (node (lf 136354475983000) (lf 9150611993433217990732) (lf 136354475983000) (lf 136354475983000)) (node (lf 17114587327) (lf 127553281490964) (lf 17114587327) (lf 17114587327))) (node (node (lf 12416458905) (lf 1144034160575987723) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672815) (lf 1117004865827602484) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 9372063014101892137072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293473) (lf 855785095008075808) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1105927) (lf 3375457) (lf 15570763844) (lf 1105927)) (node (lf 2617548835) (lf 1026906483658752028) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 8634031091878768312378) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856929895) (lf 7453340364479616499720) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 702645106632753159) (lf 1695919) (lf 1695919)) (node (lf 128654538801314) (lf 17046683688) (lf 128654538801314) (lf 128654538801314)) (node (lf 5839151123) (lf 126459138850916) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 936849886958714892) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 1105992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 9150593961442522431532) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489179290) (lf 9150639019429028773972) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227907) (lf 1044923084546768918) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615122) (lf 8486204919017992585240) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019320927797406) (lf 1117010363385823284) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 5903624711100845686792) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 936836688792567840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 936853181466984510) (lf 79791760605864921497911300)) (node (lf 55528894275619) (lf 119857237147676) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 14630469704) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 8781559980984648679432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940557) (lf 10470088732) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 819749693805723692) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1008918473160097864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130775) (lf 8781650055176219508748) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 15435874315) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 12482723892) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 8855446081551400173658) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 127553415708694) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 112160387203096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 1080989262411497524) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425509) (lf 5903651732698609958920) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178821) (lf 999900283352629284) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 936839987327451174) (lf 1204357)) (node (lf 10671579287) (lf 8855392002071987912728) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 125356540198966) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 7674584199774221926408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 3506547) (lf 127558247759942) (lf 112711552868493)) (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 8781316788803793485836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 128649974317063) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 116559775957036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150809) (lf 1117024657037197384) (lf 14430150809) (lf 14430150809)) (node (lf 2039993) (lf 792714902975676436) (lf 2039993) (lf 2039993))) (node (node (lf 88520954929289) (lf 1144030862041055243) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325083) (lf 125351037042740) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918370892693662) (lf 9372026976508780085344) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326231) (lf 127553684144154) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 936845484885590064) (lf 2483134469)) (node (lf 88521357631641) (lf 954848888546983964) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206509478091) (lf 116560715481146) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801099) (lf 7453277314084833198088) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 1333088032240467976) (lf 963872580610506792) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 132506252353681) (lf 125358956118106) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 7453205258689818394636) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980840616371656237060) (lf 12214255623) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 9150666036628746534988) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 999880487445512212) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85231410240267290920763402) (lf 1080987064931844192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070564040734) (lf 1008922871206674484) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843361) (lf 6124949611188743929864) (lf 1843361) (lf 1843361)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3490145) (lf 15570763846) (lf 581639)) (node (lf 1351843) (lf 1116978477548339228) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 909801896486141960) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 10201653272) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 1144026463994478632) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 139653278580836) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7453340366678639755276) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 13690830859) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 8855473077860397006892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 8855419057754612645974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7010555464011580047382) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 954846689523728408) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 1053962166686400564) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 666607516205088776) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 8191291205416773091360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 684626317392527492) (lf 3162479) (lf 15569829956) (lf 684626317392527492)) (node (lf 55528894308389) (lf 128653330300956) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 15704342600) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 1044957168468213768) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 1008892087498440732) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 981879282806980652) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 981902372551442504) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 828747003763834900) (lf 17114783927) (lf 17114783927))) (node (node (lf 7895918115861830975622) (lf 16107044875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 13690830900) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195735) (lf 9150621008329054142554) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 127553415725078) (lf 3326221) (lf 3326221))) (node (node (lf 87971467526284) (lf 125354526933016) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926090784102505085681668) (lf 1080990361923141684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15571132580) (lf 7453178234893030866952) (lf 15571132580) (lf 15571132580)) (node (lf 3162439) (lf 936838887815823396) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 855785095410728998) (lf 155653)) (node (lf 6375612447) (lf 139648178307096) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 1144042956669141044) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 828750301493461000) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 3342703) (lf 127557308121156) (lf 221195)) (node (lf 94569074278532) (lf 8265060165114212745244) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 117661435084876) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 6051198665889813790732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 327687) (lf 1543675923) (lf 1543675923)) (node (lf 1564847) (lf 1144008871808237612) (lf 1564847) (lf 1564847)) (node (lf 65426780905495) (lf 1117012562409111624) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924214) (lf 720657308937617428) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 123154362794056) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 15301640244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 9372063002007264231514) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293455) (lf 828750302701420570) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3211601) (lf 101166881488944) (lf 1597575)) (node (lf 14966841503) (lf 9371909843336049639448) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 139650191573046) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 747672309497905160) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 774704907479523460) (lf 3449251) (lf 1071984268622544976) (lf 774704907479523460)) (node (lf 127005875364007) (lf 1144008871808172072) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 136353669906516) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317723467824) (lf 828747003226963980) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 11543830572) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 126455380754476) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101239449) (lf 9150539935839179931724) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884563640382) (lf 101165002440724) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416393367) (lf 1080981567373705302) (lf 12416393367) (lf 12416393367)) (node (lf 483357) (lf 139646433034292) (lf 483357) (lf 483357)) (node (lf 193520556818464) (lf 9372063007504822370404) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244315) (lf 747685503637438496) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 999903583229689918) (lf 9463472261)) (node (lf 725166411895472272) (lf 94568469331996) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509461699) (lf 126456320278586) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 101164197134344) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 100064618266635) (lf 1433745) (lf 1433745)) (node (lf 12550774947) (lf 14362001448) (lf 12550774947) (lf 12550774947)) (node (lf 1080987069898670224) (lf 139652607492186) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 811059) (lf 828759097855049740) (lf 811059) (lf 811059))) (node (node (lf 117108525703317) (lf 963870384875814966) (lf 117108525703317) (lf 117108525703317)) (node (lf 837769598262853778) (lf 8486484153190006341676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765570287405265141786) (lf 9150548947436481200212) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2040049) (lf 8781587009179482718228) (lf 2040049) (lf 2040049))) (node (node (lf 102814874558611) (lf 1117019160485757030) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866527) (lf 1117009263874179124) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 7453115184498247565320) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 7674701306558673305632) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666164741) (lf 3457381) (lf 127557308973136) (lf 22541666164741)) (node (lf 15235080355) (lf 7822257242551085383708) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 9150639005135377612858) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438291535) (lf 909801896486158344) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 5435957257) (lf 5435957257)) (node (lf 11879686285) (lf 1144039658134208552) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 131957099724906) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 999876089399001100) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001951) (lf 8486529212276024311894) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 101165136658454) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 1026904284635496472) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 1035951066443415604) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 8781316786604770230280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162431) (lf 828759099465662500) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 936849888703545382) (lf 286731)) (node (lf 4228112407) (lf 1080947480969412632) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 102266795671606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 7453205256490795139080) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 936859778536783942) (lf 81000833945388945089052676)) (node (lf 1026915284114751620) (lf 8855392004271011168284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 126457528238156) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017742) (lf 7010429357724455305228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5570224147) (lf 4832165899) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 1117018059967332424) (lf 16577716439) (lf 16577716439)) (node (lf 16712130793) (lf 828753600833699860) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261021641035644936) (lf 981896874993221643) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16644513974) (lf 16643981364) (lf 16644513974) (lf 16644513974)) (node (lf 140202699612319) (lf 8855473106447699329120) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227925) (lf 828753601236353050) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873787397950718084) (lf 3342673) (lf 127555698294832) (lf 873787397950718084)) (node (lf 53328528777241) (lf 8855446045267516456984) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 8634058111277509328950) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117024664621465828) (lf 8191102041038283653128) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 1035927981531652230) (lf 119852807651368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901350691461298487312) (lf 125358687682646) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194321) (lf 7453178237092054122508) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 425991) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275011216) (lf 139649520484396) (lf 131953275011216) (lf 131953275011216)) (node (lf 123159665344664) (lf 9150566957436944203852) (lf 123159665344664) (lf 123159665344664)) (node (lf 17114783967) (lf 1071957876316946452) (lf 17114783967) (lf 17114783967))) (node (node (lf 10268876937) (lf 1008926172358901850) (lf 10268876937) (lf 10268876937)) (node (lf 1423169371576303644) (lf 1008918473160097844) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1843423) (lf 9372063008604333998182) (lf 1843423) (lf 1843423)) (node (lf 3211553) (lf 7010555469509138186272) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 111063023042628) (lf 11074117765)) (node (lf 1008894837821472912) (lf 963856087936040988) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1053955576194228418) (lf 139650460008506) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15772442827) (lf 1071957875511640072) (lf 15772442827) (lf 15772442827))) (node (node (lf 1695879) (lf 123154362793995) (lf 1695879) (lf 1695879)) (node (lf 15772115119) (lf 15704342568) (lf 15772115119) (lf 15772115119)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 101164465553420) (lf 2023635) (lf 2023635))) (node (node (lf 7822122132367603810436) (lf 12482723847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8855464092651374805076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 6493974572352735019030) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 85772107743256) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196298414) (lf 1026938369496236084) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6913024035) (lf 8781280757807751200776) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 127554086797344) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 130857454469230) (lf 40134926082057)) (node (lf 29139809902627) (lf 112160655638556) (lf 29139809902627) (lf 29139809902627)) (node (lf 13758972044) (lf 13690830920) (lf 13758972044) (lf 13758972044)) (node (lf 110621361578709332299202606) (lf 1071931485487415304) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 1143997877296545816) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 1080992560946429992) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 139654083887216) (lf 186922681647172) (lf 186922681647172)) (node (lf 7986667575) (lf 8191264172823892541452) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 15301640199) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 9372026971011221946454) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 1071957876451164182) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 100065759117336) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1144037459110920244) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542244) (lf 7674521149379438624776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309887) (lf 101166076166180) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 91264163282982) (lf 548899)) (node (lf 10805829783) (lf 8855355973274968883224) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 828752500516749320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 86321394720901) (lf 3391859) (lf 999913472794427462) (lf 86321394720901)) (node (lf 56628003282983) (lf 8855446047466539712540) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 7674512144379207122956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 123154362794024) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 8412553061706957799468) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553951382) (lf 1080992560946430024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130745) (lf 828759098391920660) (lf 16712130745) (lf 16712130745))) (node (node (lf 84122774184073) (lf 1080976069815566412) (lf 84122774184073) (lf 84122774184073)) (node (lf 16644513944) (lf 117653516124212) (lf 16644513944) (lf 16644513944)) (node (lf 8265145767599913156766) (lf 9150639026026098540640) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227927) (lf 999900282681540634) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 936845484885573680) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 85765396955164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 9372062982216054931510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 7010555456314998652936) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 26940786663433) (lf 139646432870440) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353741) (lf 136353804124246) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145137) (lf 828750301761896460) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801122309) (lf 123154362794036) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 1144008871808401452) (lf 3959873587) (lf 3959873587)) (node (lf 136354475966616) (lf 9371972922318135263308) (lf 136354475966616) (lf 136354475966616)) (node (lf 140204310388959) (lf 1071938082557165588) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12416393353) (lf 1026943869403299936) (lf 12416393353) (lf 12416393353)) (node (lf 69823216672799) (lf 1144026463994478644) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321377) (lf 5460866824533992112136) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 101165807730720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3408225) (lf 130854232637508) (lf 73735)) (node (lf 3422871587) (lf 1035913683047710748) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 9371900854828492554298) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7674701293364533772296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837191354318982) (lf 702645113813434392) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128655344124076) (lf 139646433034280) (lf 128655344124076) (lf 128655344124076)) (node (lf 6107586579) (lf 128658162139236) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 127555697999884) (lf 1728691) (lf 1728691))) (node (node (lf 954848893111279748) (lf 589835) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11437260579116744491030) (lf 9371954890327439704108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410617757850) (lf 9150666041026793046100) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260675) (lf 828752501456273430) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621714) (lf 8855139800492854706200) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9371806279240076607646) (lf 1144031961552699444) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772459235) (lf 6124985639985762959368) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 999887084515278880) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014209030) (lf 3441003) (lf 127556100079678) (lf 79791760605869320014209030)) (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 15033172040) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 8191291192222633558024) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 10469212171) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 11543150636) (lf 4228243495) (lf 4228243495)) (node (lf 186922681532436) (lf 1117004865827602504) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130743) (lf 6493929535256949604372) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 15704342535) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1026922976333217844) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658228184424664121374) (lf 9150593986731289870426) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 1071939182068793366) (lf 3195149) (lf 3195149))) (node (node (lf 87971467575444) (lf 117657945423896) (lf 87971467575444) (lf 87971467575444)) (node (lf 46734143692805) (lf 1117018059967332404) (lf 46734143692805) (lf 46734143692805)) (node (lf 15571132642) (lf 828747002958528520) (lf 15571132642) (lf 15571132642)) (node (lf 3195205) (lf 127555698196516) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 127554489466918) (lf 1335429)) (node (lf 12819095707) (lf 9371900836136794882072) (lf 12819095707) (lf 12819095707)) (node (lf 1477224663142154308) (lf 126456051843126) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071984270166999206) (lf 1044925282630533128) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 95118293049477) (lf 3252619) (lf 1071978764487606342) (lf 95118293049477)) (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 125358553464916) (lf 62127843418185) (lf 62127843418185)) (node (lf 202317723713616) (lf 5682272791614206427148) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161207443) (lf 136348502523944) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 117659287601196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711950551) (lf 1144046255204073544) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 7674638249566820237332) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715631349911) (lf 1008923973335646294) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824091) (lf 126450682888244) (lf 12550824091) (lf 12550824091)) (node (lf 9371950412022486253726) (lf 9372063005305799114848) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424537) (lf 936833390257684506) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 127555160555568) (lf 4630618117)) (node (lf 123705863954589) (lf 1008892084880736284) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 117660227125306) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 7674638242969750470664) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 1333091880732491784) (lf 1053944574500093992) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1080987069898670284) (lf 126458467762266) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974947) (lf 8781370831999322030092) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 12214919222) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 9371864818334892130348) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 9372062994310682837068) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148553160883421374) (lf 127553281507348) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590831888008332066826) (lf 1080987063388209163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 1026937269984591924) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101206689) (lf 6493884492663606050824) (lf 15101206689) (lf 15101206689)) (node (lf 3260711) (lf 127555698163744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3514795) (lf 130854232637510) (lf 1122439)) (node (lf 12013838499) (lf 1144000075715215388) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 8412724206189379584058) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 936823494653018120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 10200743947) (lf 3288473613) (lf 3288473613)) (node (lf 3288703013) (lf 1053958868151468072) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 128658296356966) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 76970512121868) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 14227767303) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 9150638997438796218412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701915) (lf 9150566962934502342742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3449251) (lf 792716002353086486) (lf 3449251) (lf 3449251))) (node (node (lf 2214830107) (lf 774702702281457688) (lf 2214830107) (lf 2214830107)) (node (lf 5033746499) (lf 1080983764853276724) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 666607516339306504) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 8781587015776552484896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 3244399) (lf 130849266253892) (lf 79174032212100)) (node (lf 55528894341157) (lf 131951865233436) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 16107044936) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 1071984263790706696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027071633) (lf 1080949681536499740) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1008900880973856812) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 1008923970718318664) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 693635711039127572) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 16643981323) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 14227767348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 8855491117547673960538) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 1071939182068809750) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1117019159478976564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7674539163777948139528) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 1044957170347261988) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 101166210383910) (lf 286725)) (node (lf 2080595991) (lf 918817891968155672) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1117024657037197364) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 7010483398720960593928) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 614411) (lf 3375473) (lf 1071971067906097220) (lf 614411)) (node (lf 125355869642914) (lf 8855355975473992138780) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 119860458373196) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 6124985642184786214924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 1105960) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 100067101294636) (lf 1958063) (lf 1958063)) (node (lf 12618104422856248672326) (lf 1144034160575987784) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25233924214) (lf 7674566191972782178324) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 126452897726536) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 15435874356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612375) (lf 9150612004428334268512) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 720660607338283034) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3244369) (lf 909828291610361904) (lf 1335443)) (node (lf 8191210140627843104918) (lf 8265123213309972791320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829040083011) (lf 9150503894947532996662) (lf 58829040083011) (lf 58829040083011)) (node (lf 136904835916005) (lf 747672309632122888) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918820095555379332) (lf 3473785) (lf 1071984269562069086) (lf 918820095555379332)) (node (lf 819750800901554310) (lf 426024) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192721) (lf 139652204838996) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 7010456379322219577356) (lf 16175194345) (lf 16175194345))) (node (node (lf 29138736029715) (lf 11543085067) (lf 29138736029715) (lf 29138736029715)) (node (lf 131953275027628) (lf 128654404042796) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711852185) (lf 8412679180088710447180) (lf 16711852185) (lf 16711852185)) (node (lf 1720444884563509310) (lf 936849887495585812) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954912905) (lf 1117010364392734806) (lf 88520954912905) (lf 88520954912905)) (node (lf 434221) (lf 954875276826345524) (lf 434221) (lf 434221)) (node (lf 1585320401457250336) (lf 9150639029324633423974) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277083) (lf 747685503771656224) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 127556101013566) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 819740897712701468) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314800843) (lf 128655343566906) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 936849886690279432) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 1105931) (lf 1695889) (lf 1695889)) (node (lf 15772000419) (lf 14630469672) (lf 15772000419) (lf 15772000419)) (node (lf 1080987069898653840) (lf 125359358771296) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 679987) (lf 7010555458514021908492) (lf 679987) (lf 679987))) (node (node (lf 117108257235077) (lf 1008906381149601846) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187621) (lf 8634058105779951190060) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066955) (lf 8265123246295321624660) (lf 122610245066955) (lf 122610245066955)) (node (lf 2040033) (lf 6125012669280108625942) (lf 2040033) (lf 2040033))) (node (node (lf 120407060603027) (lf 1117021359509012586) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 1144030862041055284) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806307) (lf 7674476113383164837896) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 87965628399648) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541666230281) (lf 3506533) (lf 1071971072872398928) (lf 22541666230281)) (node (lf 1466531) (lf 7896044218846057807900) (lf 1466531) (lf 1466531)) (node (lf 114912724082829) (lf 9371999934020294885434) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291503) (lf 936823494653034504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 1035911486239457304) (lf 3288604689) (lf 3288604689)) (node (lf 11611185293) (lf 1053968763756265512) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 136355146301546) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 127552744636428) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 14630469643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 963870381587218484) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701903) (lf 8634103164865969160278) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 936849887629803542) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 1035911484024455192) (lf 2214830093) (lf 2214830093)) (node (lf 124258908455107) (lf 1053965465221333044) (lf 124258908455107) (lf 124258908455107)) (node (lf 1876069) (lf 828744803935240200) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 792723699068698660) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 999900283486847014) (lf 548875)) (node (lf 6375596055) (lf 1143997876692123672) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 12214403126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726957799) (lf 7674566185375712411656) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 999910174259494982) (lf 81000834017446539126980612)) (node (lf 125355869642884) (lf 9371900838335818137628) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 128656551526476) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017710) (lf 666609715228344332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3422773267) (lf 112155286634503) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 8633895976193365557292) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 1053968763756265544) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 747678906567671828) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685128) (lf 1008918475777507404) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136351858475160) (lf 17046683700) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699579599) (lf 9150621011627589025888) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277077) (lf 828759098794573850) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1071957878195994672) (lf 1089541)) (node (lf 53328528777233) (lf 9371954879332323426328) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 9150593966940080570422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 1044926382142177288) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 123151745187880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298454544) (lf 126458199326806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 8191048000041778364428) (lf 16175194289) (lf 16175194289))) (node (node (lf 29138736029701) (lf 1105972) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 981879282807144492) (lf 1466419) (lf 1466419)) (node (lf 1117015867253227672) (lf 9150593979034708475980) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114718431) (lf 81368558632980) (lf 17114718431) (lf 17114718431))) (node (node (lf 12416393365) (lf 1008926169741606923) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 1053954470104891444) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 9150666053121420951658) (lf 15101321377) (lf 15101321377)) (node (lf 3244321) (lf 792721499911225376) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 114361557975108) (lf 11074183301)) (node (lf 1008894837687255184) (lf 981870486713958428) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173398221003) (lf 1144016568389795898) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130857656139978) (lf 855758700554993672) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 126452897726475) (lf 1433759) (lf 1433759)) (node (lf 15772115107) (lf 16107044904) (lf 15772115107) (lf 15772115107)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 101164465569804) (lf 2023603) (lf 2023603))) (node (node (lf 954848893111279762) (lf 12482723851) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489244874) (lf 9150611997831264501844) (lf 122060489244874) (lf 122060489244874)) (node (lf 3187075) (lf 828750302432985110) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 8264843990133075312664) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019321196298398) (lf 1053959967663112244) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7181459523) (lf 5534689829625983565832) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 1071944679626932256) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 104458302816318) (lf 79790579942186610048679940)) (node (lf 55528088969251) (lf 116558702215196) (lf 55528088969251) (lf 55528088969251)) (node (lf 13960323212) (lf 14227767368) (lf 13960323212) (lf 13960323212)) (node (lf 110621361574202983892762670) (lf 7674755336560062316552) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 85764591550471) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 1144042956669141032) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 139654620758136) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114800375) (lf 8781559983183671934988) (lf 17114800375) (lf 17114800375))) (node (node (lf 118207768879251) (lf 15301640203) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 1053942375476805684) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451359) (lf 9372062999808240975958) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 82468070260758) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 102264782405656) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1035953265466703924) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 101166076182564) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 936839987327434790) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 8412670144302153367576) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 119858981978166) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 738665110377365512) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293082253) (lf 3424627) (lf 127557308121158) (lf 95118293082253)) (node (lf 56628540153895) (lf 8855464061865049227292) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750412361) (lf 117661971955796) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 8191020978444014092300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 125353386082344) (lf 14161191059) (lf 14161191059)) (node (lf 62125695639569) (lf 11543314476) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101255893) (lf 1117021358502264904) (lf 15101255893) (lf 15101255893)) (node (lf 2040041) (lf 7010555462912068419604) (lf 2040041) (lf 2040041))) (node (node (lf 101715094462613) (lf 1144026463994478603) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 119852807815220) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 9371999954911015813216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277079) (lf 127555698114586) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 127555160539184) (lf 4630585349)) (node (lf 10625756950164884652048) (lf 10469310492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113813212455107) (lf 12482838586) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549880548) (lf 792708305771692040) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 385031) (lf 3408255) (lf 385031) (lf 385031)) (node (lf 26940786647049) (lf 12214255656) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556881) (lf 139652339056726) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 720652910756888588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83417800140907063963435012) (lf 128651921014836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 8043699245025388494892) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 8855473095452583051340) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 909808493555925012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6789122479188201341064) (lf 1035951068658057312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732412989545260630046) (lf 963886874261880884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843409) (lf 5682227753418909384712) (lf 1843409) (lf 1843409)) (node (lf 3162407) (lf 101165807747104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3440993) (lf 114361557975110) (lf 188423)) (node (lf 6644097059) (lf 1053928081825628188) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 8634040099078023069754) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 8191210127429340741640) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 83571943833624) (lf 1187857) (lf 1187857)) (node (lf 128655344107682) (lf 1053954470104891432) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430150867) (lf 131956697071716) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 1071957875780075532) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 13690830855) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8855464070661142249516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 9372062998708729348180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9371648634557661675544) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1008926169741606964) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 127554086813728) (lf 3506485) (lf 3506485)))) (node (node (node (lf 84122371432581) (lf 3457387) (lf 114354578571332) (lf 84122371432581)) (node (lf 55528357437477) (lf 125354795368476) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 15301640264) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 1044949471886704648) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 954848891969896476) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 954857684640104492) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 1144026463994478664) (lf 14295916693) (lf 14295916693)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782210711) (lf 15704342539) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1053944574500094004) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424395685918) (lf 8855464095949909688410) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 936831191234428950) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575436) (lf 119856968712216) (lf 87971467575436) (lf 87971467575436)) (node (lf 55530236715013) (lf 1144039658134208564) (lf 55530236715013) (lf 55530236715013)) (node (lf 127558718603428) (lf 693629113969360904) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227973) (lf 1071957877390688292) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1044957170481479718) (lf 1597573)) (node (lf 14966579355) (lf 8043744270026546003992) (lf 14966579355) (lf 14966579355)) (node (lf 1477220814650114056) (lf 128655075131446) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1108013067185963174) (lf 6494001586253917896712) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 112710479093893) (lf 3375481) (lf 130857453862982) (lf 112710479093893)) (node (lf 88859811120685952419553286) (lf 981879282806915112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 126458065109076) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713584) (lf 6493929530858903093260) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 139646432772103) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795094032) (lf 119858310889516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101255833) (lf 1144050653250650184) (lf 15101255833) (lf 15101255833)) (node (lf 2089087) (lf 8191147083631627206676) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 104466155454618) (lf 128649974579252) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 8855491123045232099428) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 828752502127362080) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 104465953226814) (lf 2483200005)) (node (lf 88521223381137) (lf 1035913683047612444) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 119859250413626) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018987479138) (lf 1044931879700398088) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 81605370723245044590002182) (lf 83571943604235) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468579) (lf 589864) (lf 11745468579) (lf 11745468579)) (node (lf 1008921229322190992) (lf 128657491050586) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 117108257235091) (lf 12214255627) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 8043744281021662281772) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 8043744303011894837332) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2089209) (lf 1071938082557181972) (lf 2089209) (lf 2089209))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 1035944469373550644) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 828739306377019400) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3375461) (lf 936859785516154954) (lf 1237127)) (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 8634085135074296856634) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574799) (lf 999873890375729160) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957261) (lf 954846692946640920) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 1053959967663112232) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 131956831289446) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1071933684510654476) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 14228185172) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091763) (lf 9371999926323713490988) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034719) (lf 8412724221582542372950) (lf 53332690034719) (lf 53332690034719)) (node (lf 3482023) (lf 792716002487304214) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 94568200896536) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1117012562409111604) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 7674512142180183867400) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 83572078723204) (lf 3260783) (lf 936859778536783940) (lf 83572078723204)) (node (lf 55528357404677) (lf 136349911810076) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731147) (lf 16643981384) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 5534689831825006821388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1026915279751774252) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 1144031961552699464) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781943) (lf 693635711173345300) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 17046757502) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 14362001460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 9150639022727563657306) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 8191291199919214952470) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 128653061865496) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 1144040757645852724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 56631493189671) (lf 6051252706886319079432) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 101166210400294) (lf 548869)) (node (lf 4228112411) (lf 981868287690866712) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 1144046255204073524) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400242012120989734) (lf 720650711733633032) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1155085) (lf 3408241) (lf 127558247759940) (lf 1155085)) (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 123158993305676) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 6493920523659648335884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 327691) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 819749695013699628) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672278) (lf 1117015860944044104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25233924214) (lf 8781370836397368541204) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 136348502523976) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297241) (lf 15704342580) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099679) (lf 9371972933313251541088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178773) (lf 720660607472500762) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3260753) (lf 936849889374634032) (lf 1597587)) (node (lf 1318945) (lf 9371927857734559154200) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 7453232278088559411208) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1035923583015338118) (lf 112155286732840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553310987325458780586000) (lf 119861129461846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 693631312992616460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801122323) (lf 94567060275244) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 131952938975276) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950489) (lf 9150548943038434689100) (lf 16711950489) (lf 16711950489)) (node (lf 1720444884026638398) (lf 999900282278887444) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349909) (lf 1144031962157006934) (lf 101715631349909) (lf 101715631349909)) (node (lf 434205) (lf 963882476215304244) (lf 434205) (lf 434205)) (node (lf 193520556703776) (lf 9371999958209550696550) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326235) (lf 7674593220167616217120) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 1071961177267748926) (lf 11074084997)) (node (lf 1008894837821505688) (lf 10469408796) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314768067) (lf 131953878499386) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943843) (lf 999900281473581064) (lf 16040943843) (lf 16040943843))) (node (node (lf 1302663) (lf 112159246352395) (lf 1302663) (lf 1302663)) (node (lf 15772115117) (lf 15033172008) (lf 15772115117) (lf 15772115117)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 792710504794947596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 8855419034664868462636) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 8486529211176512684116) (lf 122610245066907) (lf 122610245066907)) (node (lf 1974497) (lf 828747003898052630) (lf 1974497) (lf 1974497))) (node (node (lf 120409073885339) (lf 1144046255204073483) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551833759) (lf 981902372551442484) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 8190984947447971807240) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 936836688792551456) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 127558248497246) (lf 40133852274697)) (node (lf 1859747) (lf 8633913981795782049820) (lf 1859747) (lf 1859747)) (node (lf 13960323274) (lf 9372026955618059157562) (lf 13960323274) (lf 13960323274)) (node (lf 110620845065368920025317422) (lf 999873890375745544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 1080947482513244184) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 1080990361923141672) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 139653681234026) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 1071933684510670860) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279848181766) (lf 15033491552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802505339063) (lf 981884780365135924) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 9371972927815693402198) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 1080947480969248792) (lf 1946329101) (lf 1946329101)) (node (lf 46734143692867) (lf 1080987063388209204) (lf 46734143692867) (lf 46734143692867)) (node (lf 55531981545509) (lf 675614715459846152) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 1044931881579446308) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 127555698212902) (lf 286739)) (node (lf 6375858207) (lf 7822338305145354944536) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 112162400469046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1044923083607244808) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098442) (lf 3506545) (lf 127556905418822) (lf 81000834017453136398098442)) (node (lf 1368103) (lf 8855419025868775440412) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 131955086458956) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 666609715362562060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 116557292929064) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 9371765739143089799212) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650839) (lf 1080990361923141704) (lf 16577650839) (lf 16577650839)) (node (lf 16712130745) (lf 747678906701889556) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527668744) (lf 1008918473160097803) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136351858475160) (lf 112155286896692) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699579551) (lf 9371981940512506298464) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 101165405077530) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3391829) (lf 855780690921766960) (lf 872488965)) (node (lf 53328528744465) (lf 9371972893730832941080) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291179273090748661770) (lf 9371981917422762115126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 8781397851398063046664) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 26940786663461) (lf 126450682724392) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 128657222615126) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 8781343810401557757964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 425995) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 1008900880974020652) (lf 3691421747) (lf 3691421747)) (node (lf 136353804877976) (lf 8855464088253328293964) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114718399) (lf 936830091722784788) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805780617) (lf 1053962166686400523) (lf 10805780617) (lf 10805780617)) (node (lf 69823216705591) (lf 1080976068271767604) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321425) (lf 9372063010803357253738) (lf 15101321425) (lf 15101321425)) (node (lf 3277089) (lf 792721500045443104) (lf 3277089) (lf 3277089)))) (node (node (node (lf 738671712145571973) (lf 3342687) (lf 122058139484228) (lf 738671712145571973)) (node (lf 1335331) (lf 1008892084880834588) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 9371864826031473524794) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 855758700689211400) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 131950455947275) (lf 1695903) (lf 1695903)) (node (lf 102266259734690) (lf 16643981352) (lf 102266259734690) (lf 102266259734690)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 909828289194442764) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 589831) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 9371972926716181774420) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195139) (lf 720658408449245206) (lf 3195139) (lf 3195139))) (node (node (lf 837756402579759250) (lf 8412417942723020161048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1144019321196232862) (lf 1080981565829988404) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7181459491) (lf 5682263782215928414216) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 909815090625691680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 909831583300108350) (lf 79791760533807327459983364)) (node (lf 55528357404707) (lf 117658213859356) (lf 55528357404707) (lf 55528357404707)) (node (lf 1695823) (lf 14362001480) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 1044946173351772168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 10469212167) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1144046255204073512) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 981896874993221704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 8781587004781436207116) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 15436144742) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 1080963973643681844) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418591) (lf 8412724223781565628506) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326217) (lf 936831191234412566) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 10201137176) (lf 88521223348365) (lf 88521223348365)) (node (lf 42336097181701) (lf 1053967664244621364) (lf 42336097181701) (lf 42336097181701)) (node (lf 195719848296484) (lf 1044917586049024008) (lf 195719848296484) (lf 195719848296484)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 127554489450534) (lf 1106053)) (node (lf 14966595743) (lf 8486457120597125791768) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996386) (lf 7453223270889304653832) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 112710479126669) (lf 3473779) (lf 1071971067906097222) (lf 112710479126669)) (node (lf 30239724199971) (lf 9371972895929856196636) (lf 30239724199971) (lf 30239724199971)) (node (lf 62127843434569) (lf 119860995244116) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1044916486805815308) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 126452897726504) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 112161729380396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711868629) (lf 1144042956669141064) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 792714902841458708) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893333) (lf 1035944471588290644) (lf 10268893333) (lf 10268893333)) (node (lf 12819325107) (lf 123151745351732) (lf 12819325107) (lf 12819325107)) (node (lf 9371954918371161129118) (lf 9150666047623862812768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 84667093516314) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 909823886718713904) (lf 1409392645)) (node (lf 10625756950164884619280) (lf 918820090991149084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410416455883) (lf 112162668904506) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 792708305905909768) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 1333091880732508196) (lf 12482723880) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 132505178579089) (lf 123159932829786) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 720652910891106316) (lf 16174948529) (lf 16174948529))) (node (node (lf 83418980732527781374738436) (lf 131950455947316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 8265060173910305767468) (lf 3691405331) (lf 3691405331)) (node (lf 52232909905995) (lf 8855491109851092566092) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310257855) (lf 936830091722801172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1053965465221333003) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 981901273039798324) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101206689) (lf 5903588682303826657288) (lf 15101206689) (lf 15101206689)) (node (lf 3211559) (lf 936849888300892192) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3473761) (lf 122058139484230) (lf 319495)) (node (lf 11208532131) (lf 1080949679992504348) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9150548933142830039098) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 74771488866312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (node (lf 128655344124066) (lf 1117004865827602472) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698586323) (lf 136354743648356) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 855760899712466956) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 13691314252) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 8412697199984778100822) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 828759098526138390) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 10200875032) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1026940568519524404) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 828743704423596040) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 1071944679626948640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 684626317392527492) (lf 3506539) (lf 122052099489860) (lf 684626317392527492)) (node (lf 29139809902597) (lf 126454307012636) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449747535) (lf 15435874376) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 8781587002582412951560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026940553) (lf 963856091224653852) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 963864884029063212) (lf 7449600047) (lf 7449600047)) (node (lf 14295908500) (lf 1117009263874179144) (lf 14295908500) (lf 14295908500)) (node (lf 17114783959) (lf 675621312663830548) (lf 17114783959) (lf 17114783959))) (node (node (lf 6715326495144419672198) (lf 16107233392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 589876) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658223678075989245982) (lf 9371972930014716657754) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 999881586957139990) (lf 3260685) (lf 3260685))) (node (node (lf 86321998758028) (lf 123155503644696) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 1053968763756265524) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781412) (lf 693629114103578632) (lf 15369781412) (lf 15369781412)) (node (lf 3342661) (lf 90164651655204) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 855785096081817648) (lf 1204359)) (node (lf 12819095703) (lf 8265105198911463276568) (lf 12819095703) (lf 12819095703)) (node (lf 1477224663142154248) (lf 131953610063926) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1108016365787996326) (lf 828753600028393480) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552835717) (lf 3408249) (lf 1044957173300052048) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395921) (lf 128657088397396) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792661942320) (lf 7453160222693544607756) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 139647037456424) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868569) (lf 8412670172889455689804) (lf 16711868569) (lf 16711868569)) (node (lf 69826438225983) (lf 855785094202769428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 1053959969609433174) (lf 101715094462601) (lf 101715094462601)) (node (lf 483381) (lf 131948912115764) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 9150639028225121796196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 738678304516898848) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 104465953243198) (lf 4630683653)) (node (lf 123705863938201) (lf 1053928081825529884) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314784459) (lf 123157785346106) (lf 129207314784459) (lf 129207314784459)) (node (lf 199018987479114) (lf 855785093397463048) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 1187975) (lf 85770966892555) (lf 1187975) (lf 1187975)) (node (lf 12550791341) (lf 13690830888) (lf 12550791341) (lf 12550791341)) (node (lf 1080978823360118928) (lf 131956025983066) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974899) (lf 7453232280287582666764) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 100064618414134) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 9371909854331165917228) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 8265105231896812109908) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2089201) (lf 7674755343157132083220) (lf 2089201) (lf 2089201))) (node (node (lf 102815008792731) (lf 1144037459715145824) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866551) (lf 1053958868151468084) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913040483) (lf 630578719186059272) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 855771894694527008) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3391845) (lf 127556906319946) (lf 1368199)) (node (lf 1368227) (lf 8264961085922410414108) (lf 1368227) (lf 1368227)) (node (lf 1495239061920104460) (lf 9371954898024021098554) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 127552476184584) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 963853892201398296) (lf 2214731785) (lf 2214731785)) (node (lf 3288702989) (lf 1026943867054456872) (lf 3288702989) (lf 3288702989)) (node (lf 14430134467) (lf 136354877866086) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 909804095509413900) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447049751) (lf 14227767307) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 9372026947921477763116) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 8855446079352376918102) (lf 53332690001999) (lf 53332690001999)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 9371720692151699734552) (lf 1946378261) (lf 1946378261)) (node (lf 6644359235) (lf 1144034160575987764) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 8191020976244990836744) (lf 15772442819) (lf 15772442819)) (node (lf 3178813) (lf 747687702794911780) (lf 3178813) (lf 3178813)))) (node (node (node (lf 83572548509830) (lf 3285391) (lf 127556905418820) (lf 83572548509830)) (node (lf 125905692565667) (lf 139648446742556) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 17046683720) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 5682263784414951669772) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7674638256168252833928) (lf 3489988615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1053936877918650412) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1008926169741606984) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 828750302298767380) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 17046683659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 14630469684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 9150666044325327929434) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 8781587010278994346006) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 131951596797976) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 1080992560946430004) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 792724798580326438) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p43082 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c8ff8160a44b105c911c699095148863fc8764a43f014c0428755241148763d087faa437224c43451cda39a08da8c3d1870179486607e8aeea3131fec407c8ad101d2bbe17c80d295d70c8406947fd817a46240b1477b817a1dec3bf88ab11361d943fe806f000e1022573cae715d6197c577521780be0bec06952158832129a908c20701064842909c34f0f794846083834f2345483e0628328a40b4814228520d805e0232904c47100a60f6c904520b80a6482620b840aa407480c05e5207904212a2902c02301a5480e3bf876900e11e163c280bca403014c0c38162a3ff0d2c15250cd8b3e43328fec7691049473e0c391cea3f71dec05e51f98e3e14e4661428d851a0a6a449c8af11261b1a8fbc6b5065147d602982b1006601b28f9c18701be0acc17687bca3e3167c25651938182033438f866b22cb1a5c19447bd80a6464c42687bd0532003c0029164a327014c3b687972325461e8c3829c8fd321fc3f451ef8d6a0c9a8b5c0bd22d608da8f6d18b0f4545ce00a80bd22e61d3a8f5c0d1098547a602e82210a1a05e23fac89b0fe9479e12c828890071fb440147b58f6a02f28f2c04b05ca478e12c82828efb1df405e50cd817a12b4866877a8f1300c402980df03ae01bc3c48134a3c346a4118517d84ae45f28efc04d235d47760d38392a3b7014c06b808900de47663b48774a3af133c2ac853ca3ab15646c3515180be45428e9c4cb09d546f68de8c44a3a30e7c62251cf80a6037c0ff823102c247368c587aca3971c6c1c951c990561fb43bc51c781de0b9c1914a67873e299a8e2c6d90ab61d828e1c2fb05491f0e44687c2a3831c6c1c751bf8996453a3afc75f1069454617d9150a37b0e7c5c351bb916a21064578840a373168c26287069143228c45047838f0602f2417c8af105d46de37185610e4946d610d83d2916322cc45891428f131e244568766a36703cc0cc8076a363122406951af84ae0a0a8d6c05d043e0d940bb51ab808e01f23dcc89b0f7146a63d6876991361da28d3c1d70461467602b82b3233946960c38230a347015405e918902d1468610a919f81f616dc1254079808a01e28cec03100d91dce4568772a2ab455418c5187a30e1ee28c0c1fd03b202f404587b58ef622ac3b84759808601140fb4755900602f43ac87848e9b1ed43de874d0eaa1d944009180a3371dfc05e5181a30201c28ccc89b0ff9465e1ed84ff082146560839184a32701b40018160a323011c86a5183a30602f23e3c773115a1f1a8c7c48501a546368c480bca30b461405e518b91361e4a8c4c793230f226c3bf51858f0243bc0b051838f060c6c3e5c7550f954606003840a8f1f22ac3c7517f830201da8a9c06d017a454c3b2517d860e017c1b182a48f4b21fc3d2517b840a05828bcc307070145de45587b4a2eb016c03b47a1915a1e823fcc8ab0ff145ce456877ca2e31ea4119516f81ca45b611880bd22d7454c3d4516981820c8a8b3c10f02ed1e563ca887f0f7545960b0806d22c71e3c4558764a2c322b43c4515f81ca455a8aec7550f79456e45a8871915e21c2146c7bd017a1d543c14285850a006c1465159822e074a8abc31722ab02f43e2915391561dea8a8c2570549222e02f830704ae0a9a3aec75d11151d6e3ad88a10e1142de00e802905051f762498466879b1b6485b43cb879a03341e547618942440a131c7610fb9098613082630da9453e276914d906a1c1c3afc75f114d1d8e3b188b0a29708ac2d1514982e20e028a3c09708d9451636d8702a2871b643925141913e1f3e45787ce8ec71d8c44e8706a27f1b9c2028504a27b088c1e7913b81a2166289cc33b005544de36c8706a26b09740155133906213b2898c04b050d44be37287248fb322cc3ec512d8b4220bc4578852a257089c894c14303e5449e267853ca24b132c27650978cb2101484b512382ba0d5a44ac8950d8d20c645188308f3b1d7c3ce5121905a20fe459883ea23f20fc459889ca23b03e4191511b8eb61f6c1ab51198d8e210c4518894907322cc41c5117873a0cfc16847d191461f4288ac025004e178a889c097048207d2888c267060a0b42887c6eb221b0574283510b86060b3a884c30105a1441e21f8466a20b1c8434d88b111662212881c70322031684262c8a11146215225dc4bb018a131287fc4c909d543f61ce825921f70c0c16850f980b603d403b407d80b601f287bc113029143d60a48025051143ce3a287470c691f8e45587e2834b0314067824480f3016c07981a500f143c63ff90ef90fe1e52876c0cb0055097612d825d0da943ae2458450a1d31c6c0d88532a1cf066412150e5891e034a871c11509cd438624390df842e164a86ec0f30426066412250db81e6016c0d78078909306a4299424d91562122123c24d0182091a86cc4870985435e066824880f7016c07a807aa1ab016c03d50d381f20ca2868c4a7219f1fe4866c8ab1041432e24384c30182165a2cac217048516462ca80cf0b21432602d80f700f5431e12f82cea18b109c31f50c38e0a17ac860c89f10bf22bc42f50bf8da61b2c10c821b06fd42f62138540a177045408f81f2a1731b64310864f216f1c14391889d216b22cc45850b38dba1c1a858c11f03a142be36f8706a15b136426d802aa157097c18082aca1531564853c4cf0a7534b624d84a11a59) (q (ReplayFast.packedGroup 6 0x20c4275533990de190299bc6cf0be54cd62ab9142a667194c31f53318ba61932997c43f0a994cb64338816a65720bc2b0932990a61682993c1c70a9d4c962ad853ea647229c3835133a266210a990c303079d4c7e44f8706a63b051c27b531b8bae175401553198926168298bc4ed02464c560fc846d044e124c2d3531389ae1532575c31f15d54c46120823b01a54c3e45090ae8a87133c2a1530d835a07ca985c5d30be94c2640e8844a60f09641685305810a020497d5303810a4bca980c64125ff1c0c97ec8a110e54bee24e845ea5f3475c97bc84325eb228438352f38b821902978c4cb0a8146d6181839923694bbe37b873aa5db015c400919922ba4bae8cd800b05354ba6042847d10b54b9e07680d2a5cb0064141521ba4361812943c231250e0222971c46d08994b863b987faa5bf102c91080709d8b0bc417b8ec4a5bb085c07d8792a5b7015427f889b21e205a296cc03700aa036496a889525af1e3c3b852d583c20222969c2ef07694b462ec864ca59f0bbc3c187eb07694b3601a841508164b2e910806e9dbf3bb42ff8edea593010c05252c78b064b1626e854ca587086408b81cea4db0314061926d2583176434852bf81124a1c11952bd8a12153295dc6d504ba00ac2ea828aa3c308048f052b984160d3c0b052b78a1a05fa95ac111042207a40e752b381ba00ec22d808ca55f07bc95752438bc2490a958c80308114abe2dd8246a55b21d4421853aa23b0bf488e52ab899614ea954c34702694a9e0d191e8a2d303348b451f781fa47da952c6b306514a8e0ec8230a54311d442d529f85fa0c8a94ec02f0832116c037929ba3b2022a94cc6b706514a5e00c9174a2e31e3c8b852958ba617ca933c21f05fa499a949c2ff06454a4606884bca51f088c872528d87ae1022945c10f02fd46c610f805d23614a26119808b250f1dcc3d55281891e4a02872c30b21c94a163c58774a50746a411952818e7249b293fc45b011549f60d68392a4f7097414452798d6203b491f52778aa6166a93ac765233949ce42d87850eca200c0388007081149c627f8168a4df216c8b8520790b6481a936c30b0d2549ae0b191ed037519a643f8668a4d313e42c9526786ca0f22932c7a90469498e1a583c8a4c314340be525f872a06e292ec25d0515496e3b48070a4b30f5c2055257843e49560878176a4a71ce418583d0a4a306b48e55231872a0f22912c20910b5487e036916322f5485638b838a8e5f0c2c39783d0a42301148ba520d90b21682905c0fb097948061c18178a3f7132c1f584eaa3e7075412351f1830e45ea8edc71b0c65465e1cf813487071bfc1be437b86f61b341c1477f80be1dfa8c9c483232506660408198851b015c146518780ae461a8c0c0d9230143d60749224916711e490f474d80b21d32457c0e3242922b623a91f091570bbc18e48a385e6484244dc47b232d1e260828788913302048ed4897809a43d244ac1ff246122460ff9200911b07fc8f9488388e6482a440c081241901c6029807080db014c036406f80a601ba039c05300e506e604181b88533015c14c408d81020232048c081012106ee04181ba837b020c0de440d80b21032205c059081502260408088885f0214217440980b21022208c0590821103e02c840e853f015c14f429b80ae0a6a14ec057053905a602a816882c701540b1416580aa05920b3c05502cd058602a8160885b02142164431810a10c2045c0810115023e040808e90f3127422e4433810a10ca03bc05d00ed21d6451889490d7228c435483b914620ea403c8a3100d1f6e45187da8f37228c3cd48619146218240cc8af10311d4644d87508f17226c3c5485b915647ea3a5c8ab0e95203645588788fdf22ac40647d78fde1f5a42cc85b10b1211e42d8846907b216c41e483590b620d240fc85b103d202e42d880a90df223443a486d911a21b240ec88d10392026446880890c7223443147df91661f7a433c8b310dd213e45988668fdb1fb4441484d8fda213a415c7ed10551fde3f687f68eaf21343ab487f909a2202425c87f10951ebe43f87ae8e9f22b43a747f3915a1fca363c8990d8d1f8644b86c68fbf224436343ab8fbe0eaa3abc7e1075500563ab80148ea71d4c00a47518ea200523a7c74f00291d2e3a58014a3c3037c02991e0a2f7041c02a917aa48b07f4922524f81d6010c8ba51c380be470a8d9c05b236543de02690f6854b017c15242ad80be0ab2154c05f05510a9e02f82a68557017c155417780ba05da0bec05d02f905fe02e817e80ff016c03f417b80ba05ea0bcc05d02f101ee023807aa49b03dc8c850ab80be42aa8d8c30b2361492e02e80432365492602e8213033605da923c5d507c947868f0806ca2cf084c02e819122cd4916041810503ae06e2921c5df00554676070919ca2ff0bbc0728316a1c3010c075805b22fd16c62d890e0a4831a9c91fc5b7098548f62d68246a477462c3f352398b2e166491bc4dd0aa51fae42687eaa46b158459e48158fda205287cc04721f101de02280768f3f22ac3cf5233891211a2918c10303060582917c21d23fd48b60f18232a45709e4861522982d60482913c257050d1e061828694817b1e0405e51ff81fa1e4e24380d283331ed40464193833201740bc8019236501de0c980768f1b21fc3c6477f80a602f4029877f1136) (ReplayFast.packedGroup 6 0x426420b8e789deb238c25088e69cab0f5c96649a780be016c7128fdf056a3ffa49fc0cb018e1bc449f499d8fe60fe24a2c945136a0a54489493f8dda1662389c93f0e2525f63ca897d1bae017402d899b830637924bec05d0f2a016c70147958f2a061c0c48ef48f2b3bfc0c28f4c82d30a7c3ca81689293007c00b814e927f1c6449f4947817e032c4a1c6b1098524fe0c080cb018e02fc3a1824b098624fa48bc05d00b637b41a78e54922b4074487d0990bfe4292389c7150e7a017c46c85250a3e26743898387121e245448b896f0c3e250c32789a713361b94a3e49438dd6017c30f864f12fa51f44b3491780be25144a18949128e1b8c30f85a10c9e4dcc42849158bf6245c14a8914933b147c292873d28fe4b044ce8915128d267639e92c1018e032c28f859920ae25bc4a886e9080a2672960c0cb0192017c377861d0c3e1d0c960499d818e032c2cc805f134e266c4ce85a110a242d439085ff203951fe06480c700be01741bd86f307020ce41e7547d8e42483690688baa8f70abc71e546f838e07ca4cbc05f0cee187a4c2c05f00ba0efc19c8384930701ac701498180ba016c7b18e43030e3ed24a0c2b305623f8a49fc05d00b63d9472281871f6d245e02f805b122e26144da8997133a251c26486eb0b42214c42a882f107613ac28284151c59245e4b0893f1306260448b85a0927f017c202901a922f132442a883b227e254248ac93f128a250ca378940921f017c48989111212243c26485a110a62154417883b21fe44fc1f88917122a51e62e8861ca8ef016c7218fed85623fb2a3ac05b1c8651ce1599022a8e3005c0108288a8df132489f85a110722142a02c0cb017e5012a36c12f26d951ae3b587ff082e1024003806ea8d319243258616a5a70804969546785da4bb2a32c2ed05191d363a6829aa8c7047408981f2a8c30b5ca2fc3390739517617a829aa4b7129c92d8824a8b71fd44085459819e03140ce824aa8af031406187390d2951562d68248a8a70bc406d919a8a8f151c0e9545184c20a92409c42f0cce21fc409544f8a7206f2a26c4df28970f8c36a5449803605220c8c19102f1054e0f681529ca71c7439c83b71ca5511e21b92c6a4d7081408381d7030649aaa22c0eb21a9510e02685f6950f07d40fc811103a52856246864507c6112a4f1c86f10891f3643387cc939f278c50a89cf025e2a1a50ac129026228524f1c9e314a204ac5dd544180be034aa1fc89f10be17a2a1ec4d528771bfc36a4837808a01f22f6c3f109e620cc41b88630fae17b4361c6c3069150e61f894378b8217a2a1ac1710dfe50ce26e8512a8630fb42f451418e0a45041a4542f842a4e223eac55b0faa1b0435e863b22b61c823eac55b0656508a3e9c27906921f4c3ea8863106a17ac36084eca85b0fc49a6542b910e1a8aa14c43f08d5509e21c8468a84b16d423653538ca617049a9863aa847156c29d54218ca2507e2e3863aa83b414c725841520b5506e70f9419a00a1054803541784d217aaa0ac8611111504e14a900ea8231f3c1a4540f82460d22a03c559280d503613a85eea817109c82e540989361a6aa03c15d1ecd501635384c2a80742d43915401906a13aa9ffc6f70b253be677f8ef903b23a229fec3af07994fee2e085eaa7f3109c31d53f7884e14ea9fac6eb22454fce2138640a7e3135c2a946098c121b52131c6df04c5446e88d88b684c70d5c383826311514fbe45390aea7db156c29e53eb805e01bc8ec8880a7d3194c83453e790ea22da3aac75508114f9618093e384be0a9a8b1d16302c14f8617d93d6a7bf09949ed53dd867e4f6e13386d4a7b342a42ac884110a6168a9ebc257054d4f5623c83db0822462421953d38b5a16629e8c05704a21d2a9e7c5ff081d4f3608387fca797021423d885aa793036c0728db6a78f01249e2c0ef05c6029a9e1c21b0732073a9e0c63705a14efe3708722a77b03e49ddc21501a54ee607c93b7842e034a9dac2f905c24ece12c82cea7633b4c01b8f28a75f011c8ba48b1916222729d6c5c121854eae265853ca75317bc9d3d0c10e094e9626e9326a74717042f653a188ae11547465397a72e0e429cfc69d273b1d74452539b906221ca9cbc215272d4b2e9658408a73346ec29e53978e8a092a1adc0fb01da3a4a1a9c3530d7e0d6a788c2ed05e23c429cac53908594e4e026814ea723030c125538f8f4a1ddc045538d840a041c0dc538b834e07da9c4c30301a54e1e18382a4a70b040c0838e7ea70704740e947fd80aa1ff28f6c205037247b40b153818bb64dfe37e86d4a6fb031406187390d211f1e3e38318a6f70a9c00d90d4a6f3086408b817ea31b07fc8c68166a6ef086c1cc83030791442e1cc910a8657211c45d884510de194c31d86bb0e410c9619580c306494dd605081f8a6e742d43905371844e168a9b7c5bf0bd54db626484eca6d718149b4c84f10b94d862649360a6cf217c2f553658ac246dc2d1936390b222ea9b0d1b709da4d7e41888b6a6bb1b648df535b89ba153a0a9c111039d05360a9801902994d663298722a6af0c0c1e8535581e213029a9c5e926a32184439534f8ab6168a9a6c82f10be17a436084eaa697135c27b531581424c529a4c0a1268f071c0fb53458c9e1c829a1c17126831bfc289533f8dfe0dfa996d32d26654cf62b085a2a677))) (q (ReplayFast.packedGroup 6 0x443fe4e538ffe4664877919b0012058a6fdc5330f37255c29840b38b3a1c4c30f805b0166180693e8e4281671804059879a93874664208479b8e260e4a300c2e70c3e032c05f805b1c8a130c2d2c6b11c9102ce38982e70c3e02cc06580bf00be016c0d68e451c3e384c2618e49280a392c2ff89c30c4651c2059c61f05ce1c4c059805b0b4a2154450879b031e18040d681a91c05180638488e88167187c06580bf0166130c3558600901717442fa46018166032c05f84c30d6e1edc30047bba8f638b23dbc71324f9180602f805d00b6387c6f28e4b1c6209440ff84810bfe0abc07288c128c9100e40588a68167016c1738e731c8a09a438981ad1cb60f5c0208e75080602cc71d86b30bfb18d431981098ba217da059c05d00b637ac0ff805f1c52094415780e501660422201c05b0102020c45e8dc51bf608ac0f688be82130bb4028877d0f0651943a7915d0c0217f4084810b05321f7c0ab889d0e0623a2059c05f00b638a4176805d1bd607fc06580c700a2007c0598481080611e473b829b1cda1edc3dd874f0fd2041c6fd85490b2e074c1ca8e52a303020c8c0548ba92a3f1a30fc61f0e2649f4a45549385e6484a4cbc05f0c36193c38980cb017e01740d69497082a3dc480b908309861abc4cb9495206a524c7e554978e26017c30d864f019602fc02e909520363de426186af132e525481d8fd52927038415982ed030e07fc90988e9079a23aaa48c6ab0985270ea4889c28c3f524c30f84151e61187ea498f3a8c37187c364861aa9270b9c38980cb017e525c79b9493098552662328e8ea927017c7878f370d6a3c641599492a92f0b9c20a89471e5d525606380bf2799524e48d9491a2021c227c0c1ff1f01523e4a39474a91b3d840c38fb2a9170b9ca43c0cb017e519c4a19475a0a2105482c431d80be105401a90071f6a408c17a80df00da1db43e5831ca8cf41549b9c41520994b7e35a900505664082874d467001a1042467c8cf20a9261602f900728ea1ad482c48cf819602fc26186b120b10b9e02d8985127e2614467841905ce41da76dc1e126e50b9e17387131db614a406580c721d149ae9358f8703ba3ada935c1e103ae3aa27fbc7090ebe43fa76dc1ad1db51afe36286bf0a093bd63c781609db70b9c735c7130a610b9e4678419130a0174173818113263db40c38fc49327031c05f824a91cf01747a781851e050b9e46789850932128c473899309f2106402f805d002e00846ec8f6d202606c40818fc511221e4487787730ed647d48ce8ff720620a0c16c82e711023b6a4c9c7130a66255e26a84f692531b6439048fb887e1932473c8cf0832261424a84a309421c4c0d688e911ce1c2444e88a7216a21642d188bd09f2017c02e80511eda404c47d91430e7e23aa47dc34f05e64632467c4a1130a016c73388cf092a128c38980cb018e23ec0c081ad0362376c704892909f224de87485289253016c02e8de903fe040c02f8e250196032406387fd05ea0bcc7358e4f0e72165c1e78535073249ac6fb48cf80b6032c06380850106233c7318df70a92521a47dc98500b6031c05f88fb0496382247dc98500b639a402d898500ba37a40ff87130a6213e4299805f1c4a125424c84a3092623ec4948ddb0206060c96f82f505da39ac3548e369253255c02d805d1bd207fc389801f002e11b40a4805f00b6389402e8de903da37dc3528083020e0e34735834b05ea468a47dc4990942124c4c98ef5045623ec49b9489074a24a2a44c0a108d943a627b84d70b2526162508977130a43a2a43c73f0b2d43a620b805b1cc3104c72f49978dea265a4c2c41708261cfc8748e6113094f360d8824a9cc3104c20b84990926016c72e854908ce255a4c2c4a10946125420b84130e7e1a94874853509321c4c06580c7017e017c02e805b1cba166427c8e411c46379c7308df5130a0bd428c824b0192031c02d80510106041c10288a3279a1df48d187a1069606ec1e8822b1c0943a606580c700b6165c72e498580b6104c02e84171bce14cc29490e9030206b427c850b1c0e37640ff810302c61e443cb880f10fe261429a926b1bea152472c948387b610b24c2c05b00ba379c0ff805f1c46032c063801f0b2e1c74a418df503a626144618e4d24a6398417a94858bfe19aaa41c08311464f3472682f50e723982a40c2052799465e8cb92449be30e146e7c6d30a25230e028834f05e6230c8c64db7869e46126dacdb51ba236cc0ec8dce9b6b36d46db81dd1be136d60f081d71b6951fe06380bf0302092c4be537381164a169428136a5bf1ff446485191179241617a82ed1c961aa471847138e26241438d895100b624fc02d92cd882e3f7e2098e40927f407472149058e264b344828517018e02fc0c0824b00b6007c00b814f12a251fc9b9948103063782482c90512a124ee009800525bd241606380bf259a060412587130196017c02e8fdf127e1664a3f89612902057449d89050c3a187c36887390709520602e805b1bdd51fe02e84171ef2061c7ea537380b6383a482c05b120a25844b7806b080a39a2966c71312a23f7c06580c70e7a1d0c2cc851f1de94b0601a806f07f61fcc3b350998b7e17a26eccdd9082e10647964dd980b6376c2098dd892fb017402d897c82af05640ab9172a03b105c20c90489fff4b840454fdf80b6) (q (ReplayFast.packedGroup 6 0x39121a6c05b1c8601746f284ff08fe032c0648803109a10442ba85fb0bfe1c741a68e4a8afb0c7402d857d1bb6494473448dd8b6a39922bec0b3063a16d430084ff0af9180602e805b1bce104c6f5457d92c20c742da8255003e06b4300425580b609521efd39d0d350d363538692863b02cc2ab805f069a15f420c831d200e3c3c80c901b035a16d41ef431d91ba16d446e834d063a523c4a394951fa90c7606588dd017e130c34b857d006a0d34059822711d251d44c28981280a1ad418e905a91d3080c06f80cb017e130c25e805d00a223a477b8f3b030e3f1ca0286b51e7a3c6424182b300da1d949e5885b1e6a0204a4c48e98aae1c640d6805d11c714cc93e853091bb15f420c834d20aa3cdc928909491b30d3c44648c9830e4a0c03648c385ba02322bec34d01664124796857d118623242dc8fc49193412479681ad00ba3db40c388d8918741d40d6805d1eda264c467859f030e238a2bec34d20923cb40d680b30aae15f41ef90788d4317442f9457d869a01747b685b71f8a061c24990491e5a06b483c841b0e36202447484cd914a1c221a6c4cd069a01ac0c08417082a02cc02e857d1ede3cbc27f9299122115f62da84cd869a060420b84150166155c02e948711ba13340c383df1ee113361ef94951f950f7e38d94650a610d364618417082a02cc23f80cb017e017c02d80511ba2083427f83df28ce51d4802834d0986501435a941d204217fc07082b321d2374a1a6c05f200a13fc106847f00a212cc2db84cd1f66147429380df134623246ec89a5069a1c249ce86a087bf02cc20a84171186374402f83df035a3c3479888dd0a3a3f7c6ec8f1687bf02cc20a84171186374427f820d08fe155c46f83df0afa12cc94c8f2e8afb22f402f805111ba15f480a90831ba642267ef90328afb237c45e805f00a2519480b8dd3206a1abc30d857d2111519602e871b0a6649f627a927c91bb3cbc4a38f3087bf02cc20a84171186374427f847f019602fc26684c31e5e105420b80cb017e02cc23f88c31ba213fc26684c32106155c46f83df23b5133646f820d0b3a146c28a88e911ba1c2444f882f09de133426581630ae221343cc43df80ba1bec28984f507bd374606580bf00ba3dbc7b88dd125bf16d42614dd18966251a461d2df1ba2472c20b8415019602fc02e94671ec2230c25e81870b6e3eca6e8c415082e4b7c6e88181035a230e46192df082e105405980cb017e017c02e94671ec2401425f8dd90d6a4082461d2df082e105406580bf1ba2230c0d6851d097a519a6e8c0cb017e3cbc35884be918702cc2ab84f925be105c20a847f00be0174a32904d1ede405438d820d253214cc27a85130dfe1bdca45805101be061c45e88e9118637444754601802e1802a32c0cb017e4a6425e52df882e105405980cb017e0174a3a8f3121063dc40d684bd09fe16dc7e5818711be4a6628a8948a4fb144c37f838e9fbf1acc46a4fc780be3c3c17682f51e323cf435488d49e8319643014f3980ba3c4636786c90a2539de201841a9bc716dc4a34ddf8da61b342894ddd8192031c3a083d09bb311fc028820d09fe23246e9c0e105660bb442d87fd0eca000c0364dd1869a0f326e6c0c9017e4a62458c30d0566269a3dbc8b1226d15f62ff88e486a30abca3240b3816616d41a8805b0afa1edc73984131cb9235606480bf06511ede2d580b28d7f071ca2f46018a2a053a2bec05b06a202cc2d58e6686a302cc1a8805f00ba180420c84150f6e145429185210b6a424c80c8f750b5a3f4406f818703fe23a446f86dd0e06227c44e87cf216a20e435f8505099e23842be88eb0e4a0bcc90982b1069223523dbc41508321edc2d483df20ad1ede00f80170f6e519a300c0b30b5618024cbcfb7082e3ed2467cfc5082e3f1a300c60120ed1ede0d6814e8c03105c2da908087bf06b44a443dda09a16a482740b386a202cc1ee8601082e0f7ca43460181660f7430089b5019602fc02f805b0f6e38b472f85ff0826233c73d47b786a21edc0598601136a0f7402f805b1c3e17fc725940512673f7c722460181660d441ee89330c02032c05f805f00b6265c70f8e410826391426186b50c4638c448982af28e2384a4cbc7b706a124ce30080cb017e017c02d861b1cbe104c467d4911ce9180620b8601132e51d2300c415082e032c05f86010986519c1efc1ad07bd180602f891300d6238c0d692df28cd0f761a883dd0e26016c29981ad1c86407446743dd8c020d4405983dd07bd18061a8871300b618021eec14311f20e9c499435186a20f746ec8f3687bb0d4479c85a901660d4479d805b1bb6017c78780cb017e130c35a8dd11e310d461a884151e620d441ee89471b99374615989129b9b105420b8f2e87bf238c035891287bb0d4420b85ab0b6a3d021a8c3510e8a1c4a1a8c05b1bc2016c6ef8dd306a214746eb8255030213e402d8dcd1ba10d462d58dfa84ab37646ee425384aa094c3ef434d8bfe0bd48cd9199082200441ef83dd23460d441a68dd58e061f7c44e4dd1836237426e9c05b1bbe16ac02d8ddf0196031c30fc713126d02ce06580c700b61674173861f0e2602cc6eb8ddf1bf606c46e889370302016c6ee859d09f237846e6c05d00b637340ff80cb017e130c02f8dd31bb6014435a94051baa378c78880e5090217fc7298411001a) (ReplayFast.packedGroup 6 0x49e2280c501062d22fe16e80888ea716ec4a143e7a0f2106484a43178ea60c5c1f38fae916316d425e43e79fbe3f5218bc0b300ba1d4c7a7810300be3e94091825511ce007c8ce87650f1e4ae47e083e703aa0c5c9e1926a862f02cc12a875307ce075409188e700be3e948ce876d0f960bb415980e1017e005c05182d9062d0f9e02e8f4f0206048c473805f1f4a46743b2876722c21dcc0708031026e22c47e88fc507d60f9c0458eb723ca3e7c9e88085118e11947e748b189261064467475384aa01744588753117e23240ff8f7508323db2464c2550166062402f805d119240647ba9039233a0acc17688c111c5232612a80b30312037c02f841905ce08cc3d687692062467480948bf8ea6095406f80b30062048c064805f00ba22fc46582e7119a401c7b181ff119207e48e39476919b232c17382550ea602cc0c480df00a223340ff82330f5a462c44a834b07120e2c293896685cf167417348cd80ba3f7c7bc48cb91623f7c84a48bf8ea622c412a80b300ba22fc46588d31eea3e6c46e938d072a01747ba805f2032062406480c700a223843b288e30f1e0bcc466889491c3017c80c80df23ea4ed47fc48dd83fe062406f879f0f5208c2469c25501660624469841911ba148c28e852711ea23dc7fb88fc919722fc12a80b30312037c02888cb11d623a446e859d11c2080c23a926e91d7017c7ef901a91d3007c17993c31fbe41ca465c01f117e017c80c88e905e6232a474c05d1eea017c80c818901be005c01088e323ea3fe4472c2e10505238e0ff81030312037c01880510eca1d9c3b5878f10b645843d78891026e08cc27c84e90b3a157c38985288ea722c412a80b30312037c05f805d002e07540f081d70ea63dd47708f9b03fe028c171801f00ba3dd402f901920722394159921311974f0c838475384aa017420c8f6d04aa106402f901303fe02cc0ea801f04aa106447181e10312037c3a98ee51fbe3b2447282b324264f0c76b475384aa02cc3a984191fbe41e23a9c1ff003e031c0e7818901be239446588e911d61d4c238908e91972394063801f03a207fc20c818901be15248189077056622342cf847524260d2c3a9906d1bba232a475c8e5018e007c0ff81cf0312037c474875308ea125423b8471092e423484885ab0d4a26e2474c085206e0e64159921320dd239600f82ed05e64f0c817475383fe062406f803100a2216c3b2806d0c3e1d4a471c1d71f2d238646985230a3a149c47a88f711fa132436e8505107a4c8a46ec2e711f123369319070916322c40ff805d04063ddc2d7805d019602fc26186b11ef122c612a80b3019602fc2da84bd098622c446684530d621adc0c480311dca40ec2be91d92339233606580bf098612f423286b10d6e1aac84e82f50312037c028908f20764ba493a48b1819602fc261805f0d62406a3a9c8b1134e0ac47f2428b819202fc191425580b602cc72182550a02382414588dd0b3a016c02e8de903fe040c0c1816323161eb43cc884d018e007c073823303aa075c6fb81d10a6a16ac73384750ae10a2e02d805d1bd202cc72182550a0238240ff81030306058c8c587ad0f2e1f2c87787910516399407382e7046607540f087531b810b9e2cf82e68ea7039c02d805d1bd207fc081818302c61e5c3e590ef00be389405f8051002e028c3a982e30942125c71b88cb05da02f2145c05b1c12032c05f84bd09861a5c14588cd007e395a466c4530ee6016c2be8dc10ea702fc00b80a305b2017c02d8e250c3e0b8c70a8e37055e0bb407283188afb07842be461f817e005c17280a28517114c3b9805b00ba37a4704810300be389409180c900a2005c01081d526ea16946e084651cae398c01f83d9010a1d4c12882d11c2a0a2c35892948b4b00dc2bec0d9011514062dc949489fb1bfc1c2441d8f161e8a12ac05b04aa02cc02e8de9083a060c474441d883a016c12a84f90166048c27e85ab0e82399c47585692696238227ec7450a5d1076059805b1c86095420e81b11cca3824073805d1bd207fc2ce810300be3894028850104661eb48c5889525720d2c27e450183c602ca27ecddd1c9d12ae0f09288883b16d412a4403806e036476d4255819602fc12a84c30d62016c734431d8be60a4e36784f684ab016c72182550e36264a12ac05b1cca02cc72188e500ba37a40d88e09063a167c23a84fd0a02039c0ff818109f2040c02f8e25024614a44de8255007e264c381889d04a60a4c4dc849b131a13dc36586cf09ae26ac2b489bf0196017c011846708a218cc33f86208527232c0288697080626cc31189b5128a244c1a582932309100e1f683e9095620ac00a431d80b613e405981230196031c30f8e6684ab1c0c201841c8167016c059831d0afa09542d288cd1bb606b447188e589f21c6429848e3835a25241c9851712c1233602d89471cbe251c23f80cb017e130c02f805d00b60f5c6f08def035a13fca4a820d1c1e38b4355805f00b6186c73d805105ea17fc4da88e5119a10448cc822f23351696065857d017e0954261831d00b6169212ac31d00b609544998e4284ab0c7412a8993035a1c6c059855700ba15f447149a380b6381c70684131c11264e02d8e691cbe104c73a4985882638a24c0cdc5082636fa488ce35082638ea474c5b91c1115f618e805b0afa390c72084130b6a)))) (q (q (ReplayFast.packedGroup 6 0xa62473c0eb2591238e26b854e91c3177401544ab8db212aa46fc3d908aa10b2469c25f22112336079807e918f122c2a48596917f177c21e864c8d1b087c1e8468b8d16034434647b18b7e4dbc32c936a8ea7020c083820522e5056e1eb847308b600ec95981990eea056c8cc84088c0303d403f45a58db616fca1f870484ab17fca2e40518c02014412a8753082a017406580bf0b4a130c3588f708ea7014430082550ea616923b6c2010f6d1d4e02d805d019602fc26186b11bdd187e0f088be8c0316d412a80510b4b01743008415082e3dba280c4131ce50d361a688a689571d8c3904351806e12aa18bc25106a1014618b805108031c641c9431b8e7216ac2cc42e7a73e1c0a14bc5350b2502ce2a481d080a3140418b81b1030202cc0818255019602fc02f805b00a2231c173876d0f6223340ff85b5097a114c23282971c4638d46df82ed01ca07842d2877306350a5e06580bf097a119422981ff0206016c02883d7007e10042ab8713052e02ec056848106361dcc2be8dc9280a372a14bc0cb017e12f4232805b052e187c6e44297819602fc25e845303fe017c02d805103c2036414b87531c5a387417894051c5d100601f83d700be016c02888d309fe10046e382971c55234e0ff810300be016c0b187910ee615f46dc8dbb1b8e0bb423f88c4919f144c29448cd80b6383c30fc0cb017e187a3d8c2550a020b9c3b688c7062e06c40c080b30206017c02d80510f62233423c83db119e388c7038e351c9a0bb40ff80e51b6d233e081805f00b6014401f88cf1bfe380470282ed04164ae41a791850f224f243a7825123ca37f2467c03f0206017c02d805103fe233c7198e1d25720d3c1798791230a1d3c06c82511b76479470848cf83fe040c09180cb018e017c02d805101ca234c7168e210e360bbc46288cf09f213fc11b8e2b0b3a24da469c0e503fe040c06580c7017e01441769185118a13e427f89170b52166439f84c2919b017c02d80511c16389c71c8e5103fe0394176834f1cde233c11b91850b3a1204a028e708f63095428082e70eda231c18b81b1030202cc08180c900be016c02880210f62382c7138e591c7207fc1eb803f01ca0bb418d87a10ee61d3c1288e17119a442c1678df9072a075c9c648cd85b20b9496a8dc2918b07fc07287fc8f970a0c2fb47b184aa0c5c28082e70eda231c0d881810166040c2da80cb017e016c26187cb03fe23143d880e50d6238f2462c6b100be016c71e82ed1c591f2e02d86b11c1d1ec606580bf097a114c26183db08f2031c02d80510ffa0c6c27c84ff101e10b429a85930d6239e23b6c76d010a032c05f805b0f6211942da84c30d6239ba3d8c0cb017e22c23b6c081019602fc02d8dc90c3f1ac496f42e784aa14043b6805b118e244417683170362268c07281ff030202cc081805111a61a5c1738e5b07ae00fc46288cf063608c43a781d503c209444c0861f1c310c6e3c888cd0ef90b9e12a85010eda016c4638911062e06c44d181810166040c20982e705da03940ff805b00a2008411b87ad0f62233c8c587cb01064ae418d8df51c9a0b6488548d384aa140402d831713261c6c469898123ca17f246ec34b26ed1d4e08187fd10b613e43c3875291a70954280876d00b6231c48882ed062e06c44d180e503fe0604059810300a202040f08231119f1eb43d4918b10b62336200816291970784464c0d9250d231e2808dcd1fbe264a406d0f108211db602f805b130a388a280c76d04aa105418b81b100be3e8c2808dcd0eda140412a841501660c5c0d881810206032c05f8fcb1f5a1c6c8ce82b305da1d943c7880d12360c6495c87b71f923efc48f85a90e72130c7e68697090252123b6c50104aa10540598181019602fc02888c70eda16d426186b7019602fc26186b12069231e2808255082a16d406580bf0986017c35890168ea71d4c09b450184aa105c20a80b3062e06c40c0805f0a02405420a841700a21db48448417117b1054841476d83fe037c081919d05660bb43b287690f1e45dc448840508024baa3a9c4e90a51140620a88ce87bb139c36a434d90b2169a18bc3170166048c4be85b928fd0c5e12a805b062e24cc02d805d062e379402f8e1f04aa02cc0918e491c820f5c1ee87970f3243bc43f88030a0206d470188bd03fe1d4c2ce85a9069a391a3a9c05b00ba37940ff82551c92017c70f80cb017e01442619405120a1ad4a0e8e310902039405e450184aa016c72083d71c9201746f2805f1c3e032c06380bf0b6e130ca028697120a507424085ff0cd6104438e84f909fe4f4c72343dd80b60c5c7248de300b60c5c12a80b300ba37940818123036a380c0ff816309f213fc1ee8e6a852f00dc040810303fe15f406c87750ee2462c3a8885b052e05821eec05b00ba0c5c6f282550166048c0da88df09fe16a47234317a8ea0c5c06f80e101ae095420b8fdf204e3b0c4638fa8862f095420b946701660c5c12a84150192017ca3a9005233a47dc8104317862e51d218cc20d09fe058a18bc7650f1e095420b8415016601748268f6102060c5c2db83dd1f6613fc448431784aa105402f9005082e41343b687cb0eca203406580c9017e016c01084c3280a1a5c35a941d204212042ff82f105660c6433382d92781095606580bf04aa0c5c280901d28ea1d4c82a48c78196) (q (ReplayFast.packedGroup 6 0x2574181937705ae1be49ef496181422e1c4b0897705d125864b0874892ef108c13482591e620a045c68b89170625be99985c11795258617c82d70e1a4f7a4aec0a1170e25844ae82e892c31cf4211825905ae3cc4182828125de3c324aec73d05f20b5c72b93de8e5f008406482d6802f0d3405084370876108c15f81c705864d249d281f50a9e048c08a8191098e1b2c36786d3073a0854630801700be053c0d383810e5e0f44310873d12ba267c4b0896f27364db24b7c977284225ba4cfc9c51dee267a630c02b1bba316e02682e8869b10dc21d834d18b531765bd839f1871316e73d80a103ee07d42a781150e8e316c00d8e6f02820b5c066824a98b73cc40a782391e810d3621d84371cf6028421181c503823d0416b8f3105f20ba4134804d05021cfca4484b309264dd411387431c1a0d341cf8c5b189639446244c5b98b631842d384c5898a1c221a6d48909264dd4113839f18ca317463186d9069a1c0a7a0c02104b22bac1744e7b81420afc0e39349274a07d42a7811503221b2c3698e7b073a1cfc3a3942f042a092c02f8b7587a2069c1c04603880a180a53ccb7514f1190e2e3865f0c853cee32984aa9e6b09642fb4a7994f2298453c8e009c3b0fc487f4a559c3a2952482c9051a253cc616b8ee5819200aa53cc54f09ca1b4c36784c726b60e741d68ee514f21d1c3a087451c2e0e9c53f8a7d14f63c3e32983cc9def1b748a74a7985863bdc78783a714f2108c53983ad14fe29ec53791b722b64cca787c43b0e7a0efc1d388f114fa29e45378a5d00561b741978eb70e0e29d444f85c111253bde1d6873f0e860e9c53e8a7314fe29bc36c87638ec646da772c54f0da60e741d682c309ca1b3c9ad843b08463bdc7878ee50e8a2e1c5c68b892666194c43788b90e461b643718bd09dcb10ec78783ad1dc93cbe4378f1f91721c8a787c4230e7a2e1c478802b1d6e3c32702c5c11c0a42ba786cb8317162df42e086dd26013bde2a786d3073a0eb49ad87470e7e3b967178b8d1702291c5be936103c64d9275bc2810bed2dd65ba8eb71c993b6e78f8f2b0e3e3c9a76bc8a1226d3ade21b88f11c4212d404c846c9cf702647374e79865e21d44394e718cb24efa5bacb751cd539be25b846c9cd72e04732c3a714e52e6602a918c939b04bc09889cc96eb2dd45cc4e638db2197c2e392ff0c852e665cc8e4c9cbf227c89b4b9988da10dc21d8b991cbe02fc26186b10e8617cc79c8528926301444984e5f85860734710802b01fa0a041744b99973238ba728c5c11cb52f2e9a885ea973311b42118b99179639441d38a7d14d229d4a168e59913e1c22728c73d1c2e39441d38a7b14fe29d41f893529ca30e9c5344bcb886e12dc4788e2097330e641cd846d0926152c21b842311e2388407e84b705d209a47288e591cbe16f435d86d51cc6171c2e08b9917e22fcc5f68bf50ec21bec2b08bca9cc72fbc5ce8c0107e24ea272fce5f0c8221cc45088610e1217ac5f94e5f98062fbc6008e5b8db2430a72cce590b7a1c3436a4e59970e1904439886116ee2e0c1f893a29ca31cf45c38e511caf1bdc2944e518daa1cec2de864f0c8221cc4388861110e17ac34d8bf09c9f0be41944e4d94c2380271ec22b13f138e67928eff0b3e3c9a719c28905d138be5bd8e2d874e29b2715d42d094250aa478c8f1125938a686a81b49c4f097c18082d69c4b300c5ff8b9d17ee2f3425090969c474cec4394b75886e10ec04f809916e9388615f81cb01a538661cf83a714c52dd670c8b749c3b0e9c5334e1994c20afc0e580d311e30e9c4784a61874e0e7c5304e17874e29e270ac3050d212dd65ba81cd1c012dd6496802b0586380252acb7507462952706cb8b1c172e1c5c18b8d1c1344dc703c5c11c0b4bf43204e01948e0e8c5b84dff842209226fec0e324b5204e23e88129bf3036495f4df784424ada30fc0e50c3d0d4606c83509beb1b847a04def81c651aa6f5c08128a537a610692da918711dc87a48b381c622ca1f3c49307cd00e601c88c28fab194c3ea4de78412513a6f1c481279d378606e927e9bbb0bf49de4ddb842e4f4a6ecc10723d9374607e91ee9b9b00dc96a4dcb81ba4a72456c0e7115922ae07288aa9137016444d478983121e2244cc02f1131237e23888de919b06bc46648c7843a231a6e4c21d016515f601b857c8323084c0c84dc78446494a44ac0551129220606b88808a8f08742a34dc5808651126e0c647222136fe18090c6937326e468880a69b774d2c2264db9889a112c01483e1264e0b526dbc19d0349344600d801d1a1b0b44068844a937f17fc3a649bd838e15424dcc0c3018a0b44014844a936b123c18280d2936712742d049ab874a24924d0c085134242a44d749a7a8da1d7c85949a5838e238a4d1c2570549264e19c837c931b09e42f54985a5ee42a2447c81f111d260617d82aa92fb009400c82888ef71dec000800d2595259e368861c92931a8c9ce8708928f03843a649458da60e024a1c1890062478249dc047235d24de24683050c921a3a3a6c93b0e9924ce24782230e72165a48fc58526b5246e1cf89e0922f01340a8491387ee4e8a1f3c41707cd24464828d110ca2345a482c6590ca6343247ec6fd0ba2185a47cc0f5065123de17090fc8a8f047c2a348f580b603ac87248eb8342493a474c25105e6) (ReplayFast.packedGroup 6 0x1bd431044ef87c617ca0efc2d7005211420a8c0170846054427787e103be385a632cbb718ca2efa70bd06f223e47848dd8e16a3db4bdc80951e1a23e2e1c5478b8ca23f453c5c54ed79dae22da78fc86f075a3c7a527c37f12bb086408b81d083bf108c3a0907903be0e9c7328e2f14fa29c42658a4f12ba1cec97786d70df21bd45378a5d14ee42a419785c7223125762658395075a0efc52e832f0dbe098c383889f105e210427692f121522572527c4230c9e233c31f4a4d84d217da525c6c509d9291607d84c283bf41e45c58e2f0e820b0c15f84231712077c5268a4f23c21bdc37c8a4b148a42a488f90aea3c3108c8f6873b077e2914857889f10e2508432091e114a547b6211864f091a24dc31f84510ba221cc1f088a10daa42bc19c8a4483bf2dfc0ef94210c7e19045c2864f23c316f46ec41df899621cc43b8831108e077a6ecc6f50c421cec1df82a492bb04bc6ec47e189de054400b84230fc241e4837895d229e46ee5479036a29f0e9c53e495d9c5e2e34999865310e621bc45c8b8b0db21c8c1d68b8316fe25742e084cb036e453a837d06f171144ce1e8839ca18f0e9c54550b3891a1a42839d013099644ca632d0b317892a3e9998a598db24bfa0efd2f103be13b2528cbdd0faa30223f0c4230fc2385c1d38a7d14ea170432088cf8eb621ca3f0c4231c5e2e1c3f088cf14b229442e0864110e6228438190af0dae29141df873a919f2e0c5bf8c650b82132c0ef8641273613b23f0c4230c9e1234394863f08a221bc1f083e30daa0cb419c8b8b17062dfc5b085c109961b7c3f044ef82a2005c211873d119e12343a28a8f210646ec8e384ef1c5e420c7329073197e404c422886f0c863372277c4ef218d471e81b8b8ca377420c3a2873d0846385c87451af875a06dc1ce50838c4a17448414a8f8e8a1cf42119079211a3994717903720e62a3c1d38a94a33b1894350518d836e0eb48a7c87522430cb41ce511190e24426443869aa02f1c6c70144efa032405c5cb8be317ce293c5ea85c70c86132c439887710e220c44358847110e37d42a0869b03be104c2775017a032405c99987d510e22e5444390f589421a6a80bcbdb202e2fe2836c56920d943a65f28bff18062efc5ec8bf70ab6404c8dd90e58dc2196439050c7976e42ce5e087d51771426e2e0898ca02f404c4f18642951f170432083a710ee405c5475091a1220c3417482690bde0fc45ce50918d4612845ce48cf802e0544467846508a20f8c84890978e2a17ca848c451003a0b0c15f828905d2423e07e8328919f1d1439e8423119e41d683a908d97022e345c487d516fd233e39e845107c61c544675089877a0dfa467ce1521061d1446750838dde185a83cce17170d41d6732903720de41ce3ea9071874e29c2837c3a714f541b6202909a9e573cac34c8f24a077197ca0e5037874e29fa467ce17119d40d68138fa90b3e40a2687c6530cbe343a6c5c6530cbe362a69ec55b0ac234f24eac131025e2752817c3e1004e1bc480dc513289a0ce40bb50198ca6197c5fc48cf97fe300c5fb8bd917ca2e7432c855b094242820a8c017119e054280bc8472027132ca114ff996fe2dec5c08b8b171a3dbe2658f6f28453f3e2758505082616827e3c02b06823f1627086d4919f10d425880cf0196233a7d2c51302da14ca706c4cb25e2448427548cf8e860b0c15f84230e7e1d1c23682e5013e00ac70685f70d9e1b2446783d11f4614a2467c341073a045c4674f9f94fa29fc7cf8a769f4713840b993409f3f197c1e64f9b87e23de69a6889e9c1b0d047bc839d1c1a0eb473283a714e229f47378a7e9f2f04c409789ca9ef306dc630cc611c193dbe36c92f682a33dbc0a84f759cca3dc42e08641074e21dc5388a6f108e42a27b8c3a714e93dbe17186b708d9054600b845107c60544631c5f30bee25861728f4082a30b0c00b8451003a0a24211801708a2008c1f08027003a05444b0874305d2119415f809901a61d1c6314e39874e2972631c2e90132318c113942f04260e7439f86cd0a26383473283a714e24f645374c639c7208941e183bd18c539ee07492069cdf156c3db4e3985860afc10f94610e7e318e1c58e0d1c5e385c7328c630b8219041d3887314fa4c3c52e4c6394ea04c471c4961802e11441f181b712c20b8c1708c630bee39bc23686b50e7e399473d8e2e9edb17049154e6f884631945c34961802e11441f182c312c20ba47378f4f8be63d06358846c9cf70e9c5388a7f14d229d42ad83f1210d39be728845090a320fc4284e51803a0a22632c95d16f5318e25992e292c3005c22881b707c6108c17285f712c21cfc3a38c619c2e0e9c7328a7114fe29d41a6932494f34bdc978496f907e4bc24b0cb871c5e25765bf8b8325e20d362e093391089005e53c895d087610dc050801712c20714713834d08463184174826904b20b5c7988303060a0a048e8839f12de1cf439d86f90dea0e2c3168ab71816504c621496f9896311c4b78c4098c310ec21b80a1002e25840e0872f15de271607e846c92ef4534279495d887610dc050801712c207040e2895d12ee0964798804d26ea267e2dd948892ef1cbc05082e915de12d4236496183ee07d42a784e512c20ba412c804d1e61258639782f901f20b5c577801b0472053a4aec34d002e10ec0e2854b12c2))) (q (ReplayFast.packedGroup 6 0xd047d18451073a233e06783d08a430b0c15e8d85119e42b415e88cf05863614630852109ee04440e8802b0292030406783e30a46130c798c5f705ca11b2290c2bd18c2108c83c8f310a421d0428a8a5994b2453c81b83a714e229ec53786530ad212aa52ccb8b171a296494c4f31857a41e463083990736108c79887490e521cec97786d71e1a39941d38a7114d229ec5378a7d0ab21d82394c48d0e52512c2284f31857a41e4630839b036e108c39e870d0daa16f43208877108e42347329037074e4c945384e01997a42a46574c61857a233c0db8d8508461cfc3a187471c0231826abc5611aad380616184f70222318e01583e318c5294652892ff2531233e00c801d03a2033c22842bd89ae10ec21b854f119e1cbc70080a1038a070498e82bd1e61498e9318b769c03380426b854f119e2982700c4d70a9e233c700528790e62184a1b5263873e30d2710c4c329110af612c82bd05d2034c07e948891e312842d348cf886e10ec0e388f1119d261e028898692a301444a84c5b8bfa17e2467c1cd0586135c710802b013211b427b80fd18b505460678176802f005c0a880a1119e077c93181d303ee07d40d49286a53b1c043a44c47873e311a943d393029e0ba400d927d85f20b5a931c025004e0b5c92dc0d108a1077e06680cf03bd484e10d83cea3df210499451e1847e43a6013801d029d38162658bfd814230125f7cc0717d62ff45d18651284249f487a4bbb873e30fa5b5c39f18912d8e1cf8c4a951f0e7c61e4a79a28a2ff249ac74319c9233e0a8801708462dac5b18935119e29e46508a8f194929e6467893516c6108c96d8e170e822eec64d8e051821233e49a8b63057e233c53c9213177529e6050842317de47849798a792666336253cc42314f233aa5f7ccbf17de330a467c93516c60afc05084230e822eec46791e10c821aec8f748cf919e4bcc65c493596c6108c49a90e91942328c64b8ca50e8a1f5464c50e9926a41ce39e8ca2926b2d8c15f8423126a2eec874874119824784676933319d124d65b18935057e108c92d926323c241cc99992f319a9498e65f8cb919861704999887310c22634562525b857e108c39e8cc123c219042e08cd6a4a30cbc1a44b63993e02842118cbd16c649449098cc8a4a3496c6734b63997a132c5b180a10e82301466452138b6a52225ddd0e905860afc5dd8748a1d30afc0508d85291212142288027003a0f841f1929d0be60e6c38586d49b0b008c9434b639b0a32f464f842316c633243a28ce496c7132c5b18ce69b2b137c0154d858e7a33925b5c01702a20b0c15f842325061cfc5b58d951b0a43a49098c9b01421704320887710de211c45c92510e8e3262928c55b28464c9485489292286131c0db8c950cbe0eb40fb81f5193a518437d91670a25484e36c80a1084647be26592b6a37f04bc8df50e9994a108c8f090738c82170466c4d858e8633b4651842323c24bcc3a1842320e61d1c6c24d95a506365466186d9084632e4848c5c1260136563a18cc096d7005c0a8873f197a327c3a384cb0142108c5b592b901423654602d2790e112dae26587430846364c6d78b638ab6508c42188411062214c2d184ed044e048c9ba4935857e108c5b19283212243a449a8b6b180a2f045e28a8f1785301605084230996478432086bb256e30149998c0894a330145288be896d72f745ed8a8f17bd24d6050842317b224d45df8c0324263004a448b6b090a12d48f750e9a50642cc21190830e8a31948748b7f23c218fc32090190b8e2ff2848c2c316c64a0c15f873d1777498ca44848508a20f8c6ec8b678c6617ca5b1c2bf084649445b18b6721224a6443891e1110e2f045dd8bc4a53319042e08bf526662fc293ec86711094786050842310ee211c97881b7291212142288023004e007494e509197b62f7c5f7d33310e2221c5ddc6530d36124ca444b678142108c5f78bd9177e300c5b38c0114f31b645b581b714f12dae0fb812326b92d9e5ec8bbf0996300c5ff84230e8a2f94a118843108a21843ae909096c74944211873d23c24b6c70b8b670e822dac5dd8bc31c0a2d8a5b5c0a12532132c9718b6b24fa2f82971c5c10c8221cc43b88a11062216498b90af16d14a6626580a125322fca5b3cbd717ba38145b352db857e0284246893708a21bd40118027003a0f841f19489253a4b261cd86d4a53b07dc0fa814f01f649d611c80d2a3c3494439e80a117b22efc60084cb24ea385c5b686df0e0a49e48f0527597b2132c5ff80a10846193ca4484930d364a7444352518e7e49445bd87470142108c96484cb24ea496c5f092998b82190443988771062211c94c52d5824613b293acbf517d61704320887310ee20c493a52c98e86108c5eb8bdd1c122f7a928cbd924a22efa95fc23d029d4ae636c92b78e0e227c94ec82f10824a6627692f1024606dc0fb52898d761c0a943c0cb08a14a0e05094891e8212142f9927f87c61142909cbd924262efa93ed279215d385e1df8e16a4f3227c453882f24eb216498b52638e7e1d04050848d0e5224dc22885d107c21b54a44839b098603ec0fa525b8996404c42188411062214c98b5253908e22ec390525188461d1c909cc0317ca41ce80990731082048c4299314a3df06fc06951e18e822f920a8c1511c9946ee2e386db1ba9385e37c873a8fc3) (q (ReplayFast.packedGroup 6 0x35e200bcbd726464ce466681e70846005c2268485091a34346959085a026156c42388bb19be35e632f86e10e4134ae6bc8d2b1a06197c1f5849921094ce699c81e70846005c2268485091a3f3e6869137113e3f3c663533983ce108c7b78017089a12142468d0d226e227c438864319754c8e5eb8ced199e005c0f38423089a12142468d0d1926338463f86db07d6126497a881b08b94c5e1978dd4a3db0fdc9a64bd797ae079c8f65315874a2ca2987c3a5163d47b621190751ff244cc1d28b1f1ede2ca2899c3a5163941d65c68f75874a2caa5ebc1e7262a2f5c00b84231eea333466b8cc12026210c4308c9120ea244a7bacf75196e132c6629133190d3dd636c91ed197217047ba8c8497af4c540f3801708462f5c5f98bb1261e2f725ebcbd717c22eac9878bd497af1b645eb85c123da3dd45d44bd78db247b45eb531583ce005c2118cd91986324c987c4cb22670fdc275883310de4bca587c6cd2265277e5878b3f02ba277a980c6f10da927a609589e8a5ff09e455152b78ac21c820f3c73f03cd29262df86db2185079e0f38a49256e4bdc71752b78e86108c5248c9f1936328c7048ca49f9f21c43214a49a5fe079c52492f7256e35f241ec859107a20d437184c90ac23f3a97fc1e714924bdc95b8a46a5ef071c2a786cf0da643f42fb52eb8da243f296ac339257f1bf41c052b981f20c8c0668242949329240f387431c172ca41d28b8a9493079c70592e31c164adc5248dd9086e079c21192831afa071c2a784c70da64bcc1ce8873060620c4168801b00424544a1792d503e54a0e1d28b209c17108c7055151812e07d495f81f6a033302432f8bfa9b7340645c64d7d874a290a688c3e1289534363118f310c361ae447e915096eb00a400e928295eb343468889b911a636e40e393a503ea0344067844121da153c0fb911704ca1b2c0a7819116e929260f38d7d15ea2924859c3a5163129260f38d0d1a2226e452481c703ea07dc0d4814e95eb0e9c0f38d7d07522bd26bed2b703ce343485989b9084635f495c92e3874a2c9295cc3a5162e2c8495c8a429afb291c9d28d7ca5730fdc97981c703ee21cc2a781231062131c27852b783ce0e9c94cc3a915e5343601280271a1942ce68890b300524a0e1f187caa167112c87690a584ce3cd2846c04b014941d613c8acea037126482650198cbe2e127bac3f70bd2430489b4e79a69a397a631c3e30bc51f363e6864083cf1cfc3a1801703ce318c83c41e783ce005c73c8c630846388c1d38a7d14ee171c36d93009e63174431185f49cf3079c2118b8d171638ce7318b851c47174431185f29bb313940e6854e9b47021c17441e7802e318c71781e7002e318c2119079074e29d453592f310e621844898d9f84f228d2230c3f721fd079e211801718c638bc5bc8b83148e2e1c1fb92f310e621dc418881f09e6079c2304d938df6185a6bfc339270135f65bc8b8316fa2e1c1fb92f30992388a631c1c70a9e13941f082c308961d1c06280cf21da026c0fb81f50282092a630cc0917f640ec5d04c2b8e8e14a25cec1b70a7d29461c581b4921f1484a4447b18dee1b52290c48509850af637d8620844b0af494c8d85058642b411280a1291213dca128485028604fc22883e30a4217cc94187150c6614c426186fb0182406a290c2bd044a361494c82c301425224242845107c642b427b8143284a148436285310e1a130c36a80fb073607d2362c7430a61148615e82251b0a4a6416180a12912121422883e3215a13dc0918493284a0afc21185170a42130c07d80fd03ea0ba40db839b04d25134a1e86d70dee1bec85986c514a21ec463187068f631ec4487865322224cca487cdab1b4650849a8936e8f6318ac6cb8db11afe36a42ad865f21491b163158b9d0f621c1c44f87cf10820d24362832f0a8230aa3d8cd7d1b3e36b46c98daf1b4a156c48787b094b304fc015452181420b0c94c94890d6e38ca112c2c3057a361494c90ad0a4208947988a590e8e1d04a12852305ca42342fb83410ba20e741d69079223e39e45c690190799296615e82251e620b0c6308d852532148452c90791bb2453c73283a714f629bc53886dd0ab21d845344dd98e922e2429882c3215a13dc15f8423027a00ac1f185f70be60b9423686330926376432791110c7d3cc61618d85253242b42928715211a17e401382e51f3d318e44f87cf10e21b0c3204c619b0a4a6485684f70a324234013810f08a2144c24286c91e6129661618d85253242b427b82bf0e7e1d0c6308531027a318a112c2bd08464adc83c82250e8e1d043a28a589e1b15a429d4225a0f24adc15e8423044a3dd4786422585860af46c29299215a089483c84230e7a41d25cecbff180630045f28bd9238a2e7295bc52105860af46c29299215a0afc28c908d18c21bdc289810f09ed4a6600e809f1f3f1144242846c844b148415f82bd0e7e1d0c94c907918c208942984e79874e3e7a112c2bf058631846c292b9057e361421183e3086a13dc0d4819703564adc11283bd075a0e5c36a86d725c60e9c53a8a6f14ba29c42e092f3099e39e2971cb7f17162e347378b80a5b709e455e4e3d9c7a29d295cc4510056033c1a0813d073a04840b583d0a56f034c5758099096e03fa630c51918c2423294cc01d013e1144258846ca11b052427b4c61804e) (ReplayFast.packedGroup 6 0x1548ca4d01893a12646804b478dc651f25a2c49d0932344a42bc5c70cbe18f2321d133168a4c3c321855b168e0e949718857277938062138b1690af119c700849310ae1d74593928b8ca61a6a700d31908cd2d1e3a19314968b190c987928b0db23804a0083a5168a2d1c59a8653287d48362b0920d125150061d292e3277b2c5c21393bc9c03190c987928b08ce124c97a8e01273e0e945a3539f8db2194ca1552f58db2156c881528b9f9e388c971928b22654bae2b08ca6a517156c1d28b171646420e213933a9f9f119c23586b10be617e436786d11f9e43f27bec6cf0bae175452c84f696bf17cc97585f896b313dc38a933696874bd44444b3d8ad224a259dd39f226d190e321848b118e165c4efc0cd0446445a321d2e3044a108c4d2930f074a500428b9097089a113c0678485091a0f841f1908309ee4e34292928b0c862d7c5a58b3f13be2cec2ac849d1ef9190e5ac8b3d0c862d0a5acc55b0faa4cec5ac5401874a2cac1d2930f134a4b8c11294011692504c5a3543f893a50ae1ef8706a827194c89b88a50eba1a6c2508b2ca803108c9dec7d5164d425e5f99096a12715842554d69a2b646dc8498d68a6a7133c2b4832b0a75496e2b48720a29f09741414bf38d9e2fca2a0c1b70a813c362678f0ca127194c31d86bb0e451ca619c8e17091a1ca41f08450a103048c11381f2a05f06dc78fc339077e0e72739c6ef038e10dc2a788d31c2a1b3c3104e33880a37d2700c3a5168920ee41d884297e713dc36885d707c638242288111019e121481781d0844b1d1c1a68935044a0d34664873f069a2fcc65e834d19ce2fcc226844f07c2009c067834d002e108c36c907909ee050c383889f114221048d78e010d9a0ce46abc1770a2534368409093082a39ca112c34d170e08941a692e297e7005c4d29079069b1d0c1a64bed8ab6355a54fc27b04f22a7a321c56126750d363a3873f1c663c7c22783e307c200a4226848d01a2190c2118bed17ba2fa4604855b26762fec7118d7f1a562fcc37d8bd1069a42a25f6ce330c863c7c22783e307c200a4226848d01a2005c2118bed09ee050c6608ced1a1a33349a98cde9e3f190c5c582251e3d43ee0a18530844b089400b4f1f8c864c522eec6fd0bba1b525f6c643229d2c3e2b4855b1ac1190e39f86428d8b2fd48ad8bec8c871d1c3218e330d8a113c1f183e10052113424680d1002e108c58784f702862e347318b851a1b35fc69586fb0a612c3e22783e307c2009c014844d091a033c068842303a22e347318b851afe2c3c69546c58e7e1b141618e330d8a00a422884b1002e190c6868b8d0052114424680cf01a211b478f925b0d961b3c87d8b84a4b713dc0f6911727ba0f4437e8b849e3f108c7314d938d9e1b2c9de46c5802e089400b86431c661d1c6c28d0d24b61b145c18b8d210a42b42118e630db2170478f8b848d8b108c24286b10d5611441f083e309ee050c3628b8d1cc6364c5c24f1fa63a3614211846d09ee04fc0f6802b07c64f24327867b0c763c7c88b53c99c121b3487dc8d30c41421604e846ca05f11b47e7c1ed09ed382687d839c9a1b4214321c73f0c8529c6383889f074a210458f8b1d21522c6a321c7471c664f2422783e307c2108c32185c11c1229c436b86df0daa0ce46114a71a4562b42321ce332792113c1f0844d091a121406780c501a20e9c00b842314e213dc0a1824b1f9e0f8c21194010db21c1c44f88a7114221c442c864307c60f8401484231a1a32e466891af1afe40ba686cd0d191632ec63b855b280b12642d054019926336468685f30bee31fc9d786b327ae12645688393206a4f6680582b31c893f3e6678fcf198929c6226848d090a108c5398a7514fe29c4686855b267629da9e4c73f2792005c11293d90db23dd29ecc5c121854f4e1d28b14a1874a6486153cf874a2c8a54ec27b15394f263a3873f002e38cc11292830846388c7ba9133261e156c1d2933b1645496e5ba925b21494f0619c943ca77b0a843104d5d8ad2357281bc275156538ce00b89a5223e40dc7198017134a108c711873f14ee398c53f4e33874e40dc211873f1c662e32848c6fb0da92b7e1398adea06f005c4d29091229e424400b89a50e7e40dc36c8f710b820e9c9158a34a747039418b509197161cfc5c686d9084642445c1539d89ae4e6e02684f6a35f156c42188b7264a079e8d79142802f005c0f38c9ea2b7197c321915b277d079e3a181e6a71b0ce437986d4a14b4294168535d976e2f145dc93531779079e39f81e6a6a7156c99d41e78e8e005c9a981e726ba325c6528ca31932156c9c684932203440489b538d802e38bc1d2948916314dae9d39436a6bb108c226844f01a2123401483e107c6325c6528ca319321b642ad933b193a35fc69586fb130a32529a9c01716f54cee321915b1af1005e39f801690cb2194a1b533987e250e4432d40110c94c8e6be9084a53309ec13c8a98a10b4a645234d7d874e35f2817c6cd1a570a9431040178e86005a5ebc51f205d005e3a3801696bb04bc2764b4f968a0e945ec48bb98060e945ae401783ce005c2118cbd1992339c7b78ce4802f1d0c3a381e717ae005c5ba8451091a113c2588d0d20ea108c45d8cc1210a333245dc423117634ac1d28e63169d34ae7b7913291772dfc5c090130ab63dbc4238bfb1176))))) (q (q (q (ReplayFast.packedGroup 6 0x20d49f78b6c94f3132c1f584991612474c213882f14f24ca2583c8510c862dea3adcbab172e2da45f48bb90eb62f52428c729123e07545f28851074a2c1c5a48b5b16722cc4585c4cb165d2c261f5849916152c1e1d28b07166a2c2459686df07d61264383889f114e2064417885908c613cc2d085a7006e04bc10188c8960f0e9458b8b070dbe1c1c44f882f23a60fac58a4b0789962c1c5868b2f87d612642138b0b89d6117440e883290a30e945a88b37165e2c2c5a0875b87d61b7c8a691d28e53247c70686430eb63c7c0db873f21fa155c3948b8116fe132ca3388530b422f3c5c44729974a2e445db8bbf0e522ee23adce0d0672247c4288b810eb62ec46048ba117ba300421383eb0932404c421d30908b91d6e5bf875b10862e345c38b79084e404a428c643174a2f145c88bb7177e2ee4213855b093231949ae8c0310a138367069314a1fb385c18290a4a1f707cc0fb80ed014d13f60b884fc980706dc3118c02a143132c85e5097893a4a2a706c91f212e3c7c0db8be5074a4b8c58b8b15163a109c1f58e0c9807300c87e85f4a13f17449bf5097923e2f947ba83a5261e4b8c58b8b1d2107109c7b74f7d89964fb279cc55b163936162eb85d528b92f9632190b297b316149d2491f97ca2f646c2891f18c2300c8f185f69e6b42cc5bd4d8597ca071c6308d850be617e42eb82829b0b071c630873f23c617f2630c01d013a3e7a617c3131675301e19786df06a92f965ec8be50e91300e36885d71c112ffe0a7906c97cb2ffc5af8f410d6202742338b7517c92ffe32181c7037e2ffc2cb88c7090e119a5ffc1c3002e11ac233809d0d6217cc2fc86cf0da21b2479c92ba97f7121c21b846697f3122c2cc4bf7804a139c8ca42c980420b2406940cb81f6451a05fc0bf01952fce36c86df0db630ba5f7c17906f5032e0658d850986119a5f2d0a501920b24a2e47cb805200742ea87ca97b3190c2944bd1884e2dfa5e7c49d09422e3a53ccc030ab62f62321ca790e7a190a5e6d1d70ab247ba394c42709322142321ca790c86135c4d285851689190e53c873f0c863cd43948bcd17162e245b086df16fe1c0c44f88a5170e20643ae8b79093a109c351845f05be2bca5e6cbd517562f9457d8be917ce2da45cb84270dbe126c5e887029727171c328863c96df1b7c36e8b648e5329e479a873f0e522e4c5f98b6e9727255c09f85190dee1354233846b012e130c067858d1aad2dbe2fb872909aa29e437b9195263a0a0a428c5a110a214fa5accbcf17b6279ca038b6e8e531ca45a2d0fb09ed1ca653c8f350d9e1b4ca1f8bfb0bee37ec39490fc94f350043218a790a2e1d0c5ac9471175a4c6425d8b451efa2f3484f84a117252eb66308bdf0ab22f4a5a2c4bb28e2189438d868b17f22fbc3458bad18062d145fb865920c92fe65e78baf17b62ffc6038bf90ab2420a5e6cbad17b22f345a28559213d3df65e78baf17b6301c5cf85690932427a5f7cb93094238045ef8bb3084e2fba700c653214231862b0855b178d2e4e5c78b931c022e525acc743212e2d64233846b028e025c261871501963df42f94bd1913e20644a482df08bd0f7e24d83de94f32f4426a84f714f251ec2f985f7028e318419f828298c3135436a86fb0c6529e63218bd10a32388ca3d85f30bee1a948d5851927820e3453c8c61180151ee26a84f7028e04fc2eb85d51efa43b4a3bc0c70b2e3ce253cca79113e21c45c28b8710ae2e32a3acba90ab22e9aa38cbd517922eac5f28beb17ce4d4e2139352a8d73c3c5c6506da89a0e7480cc21503e53f3e17c80ef064d2f465e8874897f71b3c36984d90bee43f40f68f9e97a314c42c88fcf1c46190c0a184f7098e1b3c36985f30bee43f435281b728d630045ee8c0917a240645d0906d17f551ae53c9467113d29e689b8a78a8cf21045c38b79217a2dfa7e7c2251f9d5196538839ca8bb29c4015945383863822a27cf1f03863c7ca2281bf02f13b96062859294e30cfc1a0802a8c87190c53884d7134a071c2c584f70aa604fc0a181471dca1cc44dc53dd8dbe1b7460949b9a22e030c4dc824b03e929c653886430e561cf439893dd09ee4c7409189511efa1b542fb832d289d054622681510a2529c653884f7028604fc09186431e6a1cf429886f7232a504c704832d0da217dca27c26906921f5c45487092629504e0df8d5694e3190c39e93150c863cd439f84d5282629c4987544d83e607dc076824a94e3513436f8a70a89b30546078c13183e3074700c49d289929c61d292e314e2380458e544d884e42a2a09c64309aa1b4c3678f350bee1cf487e87290a613e7e7cf846a8e53136439f872908a2119c23580f109851ca60a184d526f21cf436785f7018a1ca48c8941308d53cd637c8f1f037e51341688f3527bd5136a2280d1060a385c2868592a8570be416853dd89aa50aa772c1c708761cac39893dd1dca445aa25c3e50055511619c83bf0df2234c1c2542b8da650ac1ce543f8da61b3c2fb90fd2857087485280d10b25370619c8e170df2370436a4f358d9e3cd2394c14309ee1b3c2fb84d90e5211449bc80c5090a4644236941383d62942321c6432803135c0e38553134a122c27b814713be166428591951c121b443e553bd8ca624a298cc5170b21465619f85d70da9190e3218f74a15315648f790a89a27) (q (ReplayFast.packedGroup 6 0x1cea214c6df262d09be1378e24859306dc384889f10822df48eb8b7e84df0b2479a92350e7e09bc1df86f9289e51140d1911684fb2bcc5c38b7d154a1b7413a93ac84df09bc1d28b1b164a1b748f78347275909be579892b170e2e245b78b7d16fe13242ac8985275a1c0c214842b04fa09bc16d889f114a227442088710eba20e429e86f10d46141c32b84a50ea50b2679a9235038e3c7c16483a516362c9458286dd0992170498b42c9838e3c7c5c38b6f16fa1704264870310ca227c5bc8893065a0b2291ac6c51c150b260e393ef21020e7470483c30036454416450c1a1824fea8f7c707113e20bc9b684ed0996329a896c1c709ae4fc42a9931d28fd448e5a683a517c12216a018884a24301ac15d511791a6264a840c02528a53cbe04e81f89c4b4c3c5c04d8b838e10eca3e8a709ad3092c89646c58d8a4c3c6b44b379b162cdc6cc4d698d8a2e0254ec27915392d6e19786eb10e92d2659883a5206d2cc697f8b0296134d948409360905b06dc89046c5817e4a0c3a186c51ce51c4e9718afe8d8b1c4c28f8d690e261b1458489dd163a2c9457985c10a2e2c640978b31224a2c144168339107e2d6c5a44b0997961b146b48d590ab6194c584869c9663132c274855b0dca2cc445a884111263df419681b716912f2e1d28b868d3b170434e82db17961bc2389c713036e1d0c3628d691c4a39cea338b889c4b38047398b1b163a38945924e739c0235641d28b7d170e389637191d70ca6494a6acc3a516fd2d662ad85611ab11c4e9ab87130d8a3cbc39e86c50e2635a4712874316b20eb41ce832d1c020e945828b1b164e2c7459286e51ce52d6639e86c50e2635a4712874316b13dd62ad923496b3519c9718e010ca61c9e5ac87269c4b3894797c3390de614948f74e25975a1d0c71283ad073a0cb45b28b7f170e2d845c48b7d1ce7170459884cf27cd38965d687431c4a2e1a5b2c6e30dca2d92712cb61171244bc3298b59916a1f6e43886f08e2702fc94186c50e260ce419f873d0b2202fc6b48b590fb60eb488b80c3019a092c0fa9131071238923edcb591ad21b143898339065a1d0ca338e0125c6194c39388b70fb60e945828b1b13ba1b948914a1d8ab6158450e4e259c024a647f84e018ab64baa5accd690e7a1b142c8874316b20eb488b8305018603442618e01170d2d6639e86c50e262e1c6b48341067205ec3a18b59170e164406680c1019e130c3488e0197122ddc2508e0096b32eb42c88b2f16b20e248214b5986160e249f48b589ad31cf483a4d4783e651340668215222d2efe79786f08e271c4c386883295eb197c59147138d8a41b47048029004a13d427346f18b8218f2362c73d038e1b1438986f1274a13742c185531066112c1a0801d21f6145c28f814e8e27071ca4386cb0da6135c2728e09290a006c46990fb15ea277c2cc8b51018a0e1c0538381032207d2362c1c70e7a1b1437893a509ba161c2ab85530e2610ec419833914e20274597947d272207d2419d3db1c111b160e3873d0d8a277c5fd85988d8b071c39e947b0da6382400d84d709ca45441ce83ad0042131c05f85510846005c7398437126e130ca1781f30246389436281c70aa2048c21192f310e620c427690b3177d1b163628d4709da20cc416886f216a35a47ba4d479a9e456c6a34e25a5c6389257ac1c715ea1542a43c1c7264e154c4ef8bf8a90b071c5a4547f887629c2a3ec141013a07da5dfcbc5177e456c5de547b838e154c993843713be1662a38c3f123a5519e1d28b26a8bb5054351543f81e607e2a03c5c70dd21944a00c2950c094fc69f78e09073a006c010802506064f7c1e180d309ae45429f7c589086e15425a4cb491c114fb62458592a6ff4bc49aec9e30c754d5e05f9282a65706dc8eb5329838e4fc298cc42708b94a0e9418b82a62b4f4c5bb530d89322f3297cd13316fd4bde9718b86a5772c5c1d28b78a3df3824012802909ce4f7a432c3f710c9453624d845ca25b07cc0fa8bf78092053a5afc02917ed247e0628598817f02fc0e3891f0e2a2d7a87ec4a11291404e36e92f89787033c25e40bf978602fa706c48f0b25363e08d817a9b0b0c4c5604d7989be1ec23eec4230fb931961898ac48c871a7432188868e53122c22640bf817e1ca2601c3130d39300626f86d497ff194c59d4b5b836e3df253cc42308cd190e4388856817f1c543218743017d190e3218b5b16f1190e5ad864314f12fa699590fe94f32e045bf8b7b14f22dda5f2c3eb093244b48e94bdd8ac243925e1c73d123d2e8624e849918f52d6e48f873d16b62e840e38b5e97432d6c987891f074a3dd49718b1d17422c5c21387d50e862c9a5d0c92318c22e8234fc49d0d3d02fe63080bf174336142f94b6d8ac235e25add30f123e18a431283a51eea4b8c5938b151646194c25086e1220a155c2ad92f716392d469ab839c9693006c0128bfe967306c4986484f909e221259bc6511b1d2cd658f8313158d2c26443888510e242d439086bb0c79247e394891f16112cc632986e50e412cbe1e891169613071c97b8b090da6154c5ba8b0d8916112a584c39d06064292583c3eb21fd214658a8761164d1d6e3a587f107f51ca648f88510c861ca43ad8b0717622e845e18bdd16163002583c851123e190c394875b160e2dfc5bc8b7709960fac58491d3084e) (ReplayFast.packedGroup 6 0x7d429781ad217d1f5e5f18529262207e40fa8123036e2da41cf87d711521c246768cc11372315a4edc2e5058e0a0432482c50582193c2e98693054e033c24490ed2642033c14083e529121b2c36984d909c6137c0e99113222e2e7c4ed838706f9276e4ed8b65177638041cf8baf986a30f461b8be518712d965b28bae973f033c062814f049607c25b2ccb518fe324c6618ca50ab22f924edcb8d13b62d945cf8bad179e441288bcbe316d60e7c62584ab1c0230fa5f1cbe31715444e0e98a8703ee08fc9c9510f822207d26c6ce230e912f9e6488cc119462f9463e4bdb98e632dc6638ca90ad2101482b4baf873e317a5cfcbdb17ce2e7c5e08d8d175d44365c08b7716fe2de45bd8d8d8ab62f92570cae1052a3632884c39f187e30f461c8f6f1895031e02e80c7079e0dea80ad31101a602545434bef89ca153a5f1cb8d09562ee65bf856916f92eae1c98bee972f0e7c55b4b69873e0d241978c0a93b72ab45f18b9717722da45d589db17cd33be2508d0119dd276e14a83eb0936405234ec73d0c6514de329910484fb02fc3a392f713b61a7413e85c116562bcc36c85368d3b09f483a869d074a2e22498c3a5126120ee37584cf084e15a4584883b0a75430e60e89fd02ba32ba840cb771daf1704a18492780a2249a72fc523072538260e385528ef7105c3bd464188461902703c0c301820f426eac3e514e1351e2e0863a961315a45844c2797e61c0a5b7c2fd07a12cc626584c9194d2c26267910c905b0fdc41646038ca2180a2bcc579274917b609785ec93c7217c88449db93b6382a4efc6e30dca309a491c3bb077a248a4edc745017d26e63718569099e4e64390492d818a166a491c0bf038e3824889802101a610dc2bd89bc907b0f0c0df839c905b0fc467946c78996133c6a1433f896a12bc069427d8e8202fa131c9e3217902fe9ab8e25017e4b8c05f8b8682a31ca40a840bf817e48d413e833904c60cfc1d28b050b821b7c29bd22b15310cfe19f8af3171a1b64975433f96fe0ce45b085c106720cb436f90af113e21c444989df0a6e4bca131cb09105902fe19f827d067248d413180bf0d8e2dbc2e0832d1ab22df42678dd48d8f276c57c40bf817e0cfe13192350b8209f419c9133074a2cc205fc0bf04c648d42e0827d06720cb45bd907515e62dbc6ac84cb16fa1b1c41e8b7684c709f441686d3038e521c993855309ee050c19c833f0b1648d4366832d074a2c6c4918b0513ba44b40ae89b9075a098a19fc27d0da6521c13e882d0da6071c993855309ee050c211858b246a0cfc36886cd125a44b44dc873927922e147039144965f194c25091049613146419c8341067e1b4c4d281c70aa62f642c38d47165e051c06480c30056092c21d80a703e9238637d86d51177176c4704851838e0e7239bc56903cd09f6712873725c609f239bc27d246a1cdc2e086d9218520ce1d28a988e6f41d445d87370a32135413e923521021bdc5848833037e0e940bb8b05074a1b7c72f873f10a1397e37b84d50aae144a39bc27d0e6e48d42e083a5166241d478f81b720262c6a598cb1b099e10a4582469d8ca61a7229ec4cb03cf227c44e8841216a079c29e46c581ce481a13ecb8704fa2cc428c8737246a1b1472f855b221e1bfc76b9143075a0e4c88b510f8ab62d8485788a7114221648d785a10846109c249846716f1397e13e8b31246a397c58490749cbf2e3426a90810dee20cc72f855713bf2d8436f89de9cbf1bdc26a851928252cc691a88bb1cbe2dec42f8af1a8722dda13ec27d2469276e57b8af10ab2133c8579013113a229c0db883910b2443c2d1912b13b5277e39f8b890ec22dda266c4cd0bd51d8e17780e922ad1cde39b87630dfe277c26a8833038e44cc26a86ff1066071c5bf4b098a322cc24efc76325f242040e384dd274a0e7470485530b0e160c00d80210052112c8a893888ec72c244ef9133246a071c1ce83ad074a1b643b18b1a96134d944efd2ff261e2dfc0e3839d075a2df45848b7a8e6f4c5c38e93610e6e37048994737a6c21cdc9b093170e3a277c8995361a62e1c749b08b7f1b83071c6e093a4a6c34bfc98b871d16fe277e36281c716a2277c2a880170e914c5e45d936127224c5c8995391a6c24d9645d87378e6e44ca9b0c8bb261e2dfc98bc9a5038e2f646e0530f91764bfe39b8b7ea06f0efc37c91168e6f071c39b4dc18b0e2d4239bc39d09ae2694a43873710652cc6a22944f09aa14346e048bba46a02fc45d90371662219281bc3a5206e2192551cab3074a2a8a6b4c4230a752bfe19786e510e920b60e380bf0da60ce41a09487264e154c2c18587165e03240618d691b16112c00e90fb014e06a40fa426f89be176c84840bf84de02fc59080bf04de0e945c14753a392129a137c26f17b23cd491a92ff262e1bdc41686f7164a2c7498784cb0ea520b657c8aff099620b43a98af0a62f0efc579930f964a2c7458285c1099610a297fcf35246a09bc97f930ea4a7193c929530f874a2f646ac84cb0dee2e1c98787539e3e06dc3a98e58a61f2e1c5ec8d5909961bdc5b0882d8dbe1704381889f112620b43a952ff874a48d41df8b610dbe2e1c975d3ad04ea2a92929c55725dd47be3f78770899b218c266469d8d3a1f6c44350c1a50e1bc2432d0c10e111d4e42088710a7a1bc4215c5570c9e))) (q (ReplayFast.packedGroup 6 0x11426f0c03b1bc10b5612c82d4a62f086408b8176a5cb0094972530d907e4c927bbc44f0baa17da629cd5518a6366a6f6c2f70e3e168c2d0820101ce08c43d687a90f5e462c6f6805502c6002442d4ded9eee37bc6f651178206058a884cb750891316688b8d3a98a736bc68e8d3b1616360a626c30305ad2f7e4178c4d073e2f7c5e28ba307d62eca626cc5318b231348fd8c4ea14b0f84224504787020df410f8178838307048f28dc50bee17e436785d50bae13dc0a18147027e1acc1c9802b00be01427d8cc7307d632626eac6d30da237520e0c1c11f62026c3a38e231b8a42942fb86cf0da217542eb82e327ca44249869046a21314cc368838b27d20e6459c50a583820b947d8c747262e02fa0e0c747038124b6060892c9f4b0df40d183849db705c4634933f13bf0c1c153494397f2154a0e0d1e5038124c626e85288f970c2c34a41c19c46521c98b892713be1f2c2fb85d7038202740158fa50a51249e4988926838341d436486cf1b8a0754819948f0a9a153c0498049089628540f581c101a2121419183cf054e4d5c2949433272214cc1c5818112824c3c76d8fb1128540ce2ab93569f4b1b3c0e2854f0da21b3c299850d027604824efd0a51f4a012c98b94871c460a0c2eb85f320ea277c211903293bf277c7fcd1091ff1507e27f9480a14b3e940259317290e029c06190a49f4b4c5ca0f8fa528a53ce679c8b1e9f4b4c5c2fc85f7013a175c3e586b10d921b3c233927f21d63e948764fb188ea1c7c7d8903d200640fc71f80e728f5507ea439074a62f174c8f285f695eb2c6458f8f6f16391f2ea4387ca8c7f4d842ab854d084618fc57a83a1262d18fe89b889f10e218fc621941f188918fe89b889f10e24ff431f8c1ca92b10ec233548b888e4cc2900cb2b0742312a81cd20106f5277e4ef8ce52676337a819c6b108cd38ee71d9033082a40e24cbc9971c05521e3a394870ba6175ca45809b01425254a4bd491115151de876947700555256a4594870ba6175c36486cf01360b5c39780cd01a200ac2cb8fa4a92313940e2948f161a154aa47c54d0a9e112c0e290eca9171754a43c2e50bed5216069947f8b0e51f60e0854ea8f717fc72a546793b6514e886839f187230d461f8c3d188a2c2c61b4909827e2422823c051005524260e1812103e60674836405180a225044844943a08e392c4a18fbca89f1bf406486d4a7931c2462588a710b20e7c9cc8bb2a22700c40374bdf978a474c5ef4e13a7922ad24a0d1131c2625047ee54458702504e08d86d4a807030c06083cea7e3254406453ef85b241d29f4c52909fa14ca986c53302764c340f9819d02414f9e37f8fc49f4b3e9429452eb95ea12aa064c33b27cd031e02f80c9018d44e67d1913928790d861b086d4a03f143c28486d48ef7407c71f903f01d2014c3bd4af595ea2c927bac16d03692d4e06180c50d292cfe59f8f751c492d2e3529330967f2d4c5a58559167d444e9759112a7cf0cf401553db890e12f29e4c3af156d374e02b8dd2973f2e7ca2653ad98920ebc61053998932169a6adc7470a6534f62b08d5a943f34f450f53918a52143451353659992197c663536189561edc9b083af262d4d8660e865f18354d5e5b59343895636e41cf9317988a197c6214db99b722e1a987d0650e3e4102821cf67201a40a4723904311b23ee2986c1eb022e06d297fce0125fe44dc63e8cc119224c3465952ff913e229c4208859264a168463884991909317e62f839f17d54bae15a82af1c3d4b8e24c8420a4eb070411c81f2a46b392481592078566403a8a8c6ff09c20cf436a513f899e15a489f51499f7639247b4904520562364807512d8d4a17ca5cbcb971549008e2e980230be528965128ccca25707e40fb823903a5008e3528022a22f34741f58d5498d31bfc8a44c0998d20e7c6044d45814211a269fc17106f52f9e369837c944f14cc9a18528944b277c5f34a1f9a7e15a46a24a1d943a28942b48a1e9447289c2ac8a22a2273ff44a08e3096d72dac5c54023804640562e985f698af08fc3a44be598720ebc6084b6382ea4d024efccc10ab633324edcb6317191f5e08981150da91c3e36c89de8047008c17285d30fae1c3c19e86f322261b524dcc0c5019e092a387c02313721f5c17285d30e1e0e2409d89db023e07da4edc38902762f9436a49b98fae008c17282c7058a0b042e989b9067a1bcc36a89db02360a9c1c049b985820b1415287d70ba626e431286ef0c3926e616082c70fae008c17293b50c9207542e9863705b21a4c24489b922261c2c62b47d780460b943eb839302762d960d881f88faf0b9416393b50c92075431b82d90fae1a0424486331373417c5b283db20b11f5e011801f05ca0b1c9da86490582075431b82d90d264054365860d20be3b4c815905901b611e41ed89b916ca114c3eb501580460b9480a9113823e42fe08a81f6a02b174c172802318af1b540898be5823a07da5f1c23d24e9276e19e909f023e046c08a837f03e208541e740238ba60b1c160864905ca276c34082c5004617ca5cfc21703e52da60fa81a903ed2d9682f905920563b4c831847901b6115c4dc47d78fae12ec2d7854c937310bc8f7808e80470a043278625004622a64a8802a8faf12ec25f80c12029008e1f284e309be136401182690fae14a4988901503f2) (q (ReplayFast.packedGroup 6 0x4c8410a821b03e92d96298883706f614345b2450b92a200840e0893517a209fc1548017050242b427b813f028620dc01583430a6217542f986d50d661ac4352850f0a162f6a5b2cb6513b52f6e1e5838b17b6089c5b28ced24c64f2462f4b65a4c62d94830901d1c8d2d965b2930e97b70f2c1c590430796276c987926316cb507480e871f1c7d2d2e1c9814316ca0e4a49ac747002e008449a8b4b06722ebc2fc85f3050217544a88909a15a24240154baf8bae09fc2fa4b4b926a00840e089510bf217cc140827f0baa442415f91b4926b005c010874703821acc17482c3050217c45a58935067250f4298493592a2070401080170d660afc8da82e905020b1c1618b4b00fa0e4c2f882690d4a1d1c88490ad00a2048c1f28225118e0e74196893519da2e345f99140926b155c5d78c7d19be40ec49a4baf97e61c14255889f282236e25a5c14315eb13dc4c3c95121591dee713877b0c31005e71180168ef719bc33d82d68c7f08440e94017802e356a011c1f903ea04449c94017838200843bd89870046005c5e88f3904fe0a0416b80d108d611b435885f30baa49fc015816d838a04ec0fb40238e8e14a40e0802118021d1c73182e9050209649f2877b00460b5c5d78303060a17c45ed8c0909ba261c0b68fb11a7e50d45a588c707c905b626e8987071605b45b488c715e905b631f9356804707040108e6305d20a0412c877b130e174c1608023225a05b2011c02103820b042e98c010e8e4f943bd80230be637c43588a251a76366c68e8c5920352c3e5878d3d1ae5398e01082e122712f6e5128c528ef730ac3bd8017004207045ed828104fe3fe439782d701a211ac23686b10be61b3c36885d524fe00ac0e28e629ff3070479cc5d31e9d2f7e258942697b700840e08bd0802f1d1c29481c100422f6c163874708d617cc00b86d10baa43ac4638dc116964f946344bdb8d6252223bdc77b18552ebe9da82d7018603441828bde8ef71d1c0e0802118021dec94a8bd104fe0a042f985d5292e2ebc5ed4bdf897a1ae23bdc021038230045e8827f050217c43598f3905ae030c8c8874705ae0c1418182eb01a20334061872f27ca06040ea84bd1ff234fc5ef84dd0ef648dc57ac1c528951dee26e844b004e0d0c36a850b13b61c24453885909f24d0c987850f26ae1dec57a4bdf8e12227ca298bde9ff30e2c5a584fd067a074ca1a85572686276a79cc021038230045e8827f05020b043a386a52662254479c816da662522c22284dd00562f8c0e2813b02da518c0904f3988463fe26f8c38b16961bfc0b89213118e37c2600c7470a52070460081c716d1300601092ff050209fc3a38c010be6175479c947698030084163910d25fe4d940e0828104fe0afc2f893e5180246d44a89390a36b46d41e8821503e94e468199108a6cb07041c5833916964f941cc84fca5ff00840e092eb85d244e635985f8a21b1ca400b51098056070ca32503389be0f9279cc6d10d9e070c731c13b189f05b40904c01867231a25edcbdf1cb12ebe886839f187e30f42ad8bae97a30ba42fb831f0bae174c16b4b758dfe30024cdc13b2451008e01193309263156c0f347958f2a380c4cd8dd680431d1c0104927880a35b231fcca318fa0fac6484021804241d2145c39f189d014626c84f68043388c49881c117b602fc31f846b08da2dd425b8f9f09ae13dc98e813f028643541c989270042017c145828300a1249e01585d705aa17da31fce0b12622f6c05f8bd109ae13dc0a18531028e04fc4938e6316ea2c34015863f0bae44e2731d03326252f4679c92f7074a2e145e88e629e733ce49754bd1a5ee4aec1d28bd097b7174c0e08f4f0ba617cc2fb893103821a9499891e30846051c9ce84f703ee07e488484d5036e231c4dc81b125fe2f6a7f4c71f1fd13f1637d8fc4926324c470553618282013a9abd03d209e1c7c82952018b2e231c4cbc223073924c64cb80bf12620b542fc493183823d044984fb181923ef2498c93120e937b624385989263188c4988997017e523c05f93570aae4d82498c997017e523c3118b7520ea2c34498949b0a512d2e0fa91dd03ed2bd67d88c86932f4a544cb81c11e81265e5a5907515ea442438488a710b2174c4cb81c103aa1a942fb91e3008e096402681f903ee0844463910b038e0b3c06182eb049637b42944ed5873e30ea6f6c181044e13e4a1a838b033a38942d185a70ef715942b3877b1bda50748298ed508b631aa57ac423088a41d488683a515e9265e7119499017e48049c89499017e265c9b29361a58a14a24cbd49928f602fca409169132e03e412586b326c24d962ab9342a6c306c4833906b0e3e41124cbcb75293251ec9b280bf29024d844a881c10d6e07e40fa9085022200ac2fc825b04ae01ec9f48996a72352649b2943303824e449fec6b708d14d96a4c8e232866527405f91690382276c89b88a710b21acc99b93fd044e519c2a685570956168c9b253fd817e276c0fa81f90222074c819854ca6c3070435a846c97df07145f74fbd89ba50ea4cbd3610716260498789970b3e30fc9b293fd182d265e4cb8fb51f7a3e842ff8c76a93b2dd4225543381a250caa4dc4dd144d24c605f89310c7d52662e986b30be52f0e0608bc2a91f514c83a5487843205e2a40d403253d51ee5a99292a8670314191539196ea) (ReplayFast.packedGroup 6 0x3a04924819b0232045c0be8e7f0412081c74a8e8b272e030c70383c90b0241b4123553783fa39fc0d19316aa6b067c744517f8bfe0f5c24084108f9345fc10087c8aa6706cc8d546098c1a1822a98c09503f154be26a8512aa5b2c441d08b709df33acc77c552b98320ebc62053ada75a33b28d2c0df2349286e4ea8a1aaa53032499f5527899e4d72588c3a5073e2c4248dc91b13d95236a468e409e7f549c79f84591d25549e22d84551d2154960c38166aa47040c6b955218906216a9f5c0d727d551ee22a947aaa3f4724254551d87264cfa544c7fd1a7a296e008840894a73fcc80782b11c9127a64e88a89025e294a4eac9d513d2296aa8dc9d7158e08ac51a5519836652caa8bc11d039d545607b9210aa272a9494c8ac8aa230e1c1bd550f8eee1ebc1184e61882e3982a86c0f52a1706cc03f55098a4e147c2c8550789aa4242a82c49d0b4d4d76213935d0a7549ae36686d10c2d3bf69358efc92cf1b344b355038356052aa80c1d90465487644d921d1bcd517637a85d928b930be3298c2ea9ff00a40138342a9d31744a7454fd8dba4daa4e2c099138a0ba2a7dca47131a28d2a7cc2c329ef00ac0e69464a59310ec2354f4f8bae09fc2fb4b69814252246f884850b6a2da47cf927f00a213643978f4f02861c5431984c30a6203ec37d92c903e92da6a4480a1134a071c0fa8b6929eb085c8cf4be188b646825a6c3f7286d2bee07993ae95bf152486f416582060592556caad17c209d457d4a9f953e2b7c5a65221a442484a25fc46501e2121425f54f380260a6aa78c7730af91fc63fc87f0945b082c88b4a2381c6316250eca1d144628b2a77c6fd07090a1e16382cd050d5006374940089df13bc22554eda01e3da41a79044a9d7025417454e9a95e1882a73c3c702f153961f0854508a1538e1be8381043e5114a1e8178a63f4d3498f50018daa18841309000a8bb19fc30b5001860e0dbc1524a5994b200aa5f9c48f17e53f86a2e85ee937b10fc4de4e7987d639e270dc48f09164b424cbc21d132d1eee7f087bb1c353f867f082b305623f9a7f0cfe1056a400211ac59f0469536e2ad8928a8b71b742ac9102814f0f64217945b07f5010e02180a6a74f4e9ca1c54d3899e4fda7c1c48f29a53acea6d8f831d6553863548936a9bf19643709104a9bb19bc96854db83c23aca5f3c6cb17cd53666708c43075e306a4dfc481137d535e06b8070a9ab0c1416b4eb59fe640ac157900e9d4f3a9c0ee81d71d693a9e75381e11f093bf67478f0303b23bf2759ceb303ae3a8a7c1c1dd1f052d0e5a186a2a98300cca6054d386161a423e4c2350f5e1f221b5c2ab054e0dac13054d1804a0522a67c10702c553363eb8148a997041c0dd54c9a7be0b3aa63c25f0c1e0a9aa62c53503a145ae177916aa987182c36a54c1856a01b2a5fc3db08f2102aa5ec02f00dd52ee08d817ea97308840be54b7844e1e528e6c1ff239a05820c1c1831d1152d6803834f207d1fde3fb8778a96703dc03f54b1808e17cc1444a9181ee130c6e284bb090a11aa52fca5f14760a5454854af84be52b618082a4a95703d417d8328a9535134a53c21303e5521e08b9486a94b01140a754a381e6092a94bc17d02f6030494b54a1801a004c1464a7f999e280c1158a7ea93f120c23b85a0a93b120c336549b80aa015c1ac4721887e154a32ec65d0aca1c82a4cc10f02f5523e10f817ca8db20bca3654818ab2168aa3dc471095151de2ed861ca8cf1b3c2a7855307c62c32a31c65313c64feaa0ac69b282a17a2a29c65326d6351c22a869a8ec711d410787629cef39dc381543b888e1532a08c6530b8e44dc44f93e990e218f29f3c0e908ea455a9e4c86f0de14446888863aa6ab11949aa53918b0a4b129b2c05d28ca045c01553578a723e2a9a1c5ff20b1251e1768946a25f217c41785ef068e13c288dc6e5223644ba987c2cb057e02fa97fc21101f6463a911c0e924454b5e0f681d0a407014c90152cf806204140eb80df259706ec285806e8f2703dc02d82230f2549c618080d2a42711e41ed840885a704140fe81ba84cf0b4c16782670c9946d608b8dc8a353083493851a18afa4b5c44a519381ee16a49ed51858c9238528a0c73d071d44e60708070a25b1c041c9510d817a1fa41cf83b4a0c3108c32650438c92112a81dc0df046246a4037501d8ab614f280dd00709fe40327fcc6d10d920e0279cce1f0bfe390a731c4ff189d394e14985f68c3f00dc30f4c5f8306317a6f8c0a108d523d611188f48073036c01c4dcd81b237320c8c10f0321056e02a815a82af01540ab4def85ee464a6b9c0552309356e10092ce9a7b01547294c5f83fe445a62cc419006a01ba627c1871bde105c87788910022000c9654c0990be17ba600c4370a992fce17f93b897b70334067869097a336fc3104b6582e60e025a5c47b0a72520a52cc0c927cd24d636586cd02412426538802b0276070c2708c4e814f03ac053472f8baa17ca30ad0db03f1142e3d087668383185436a40c78a9a154c963821d01a500865388908802f00840e08017018e142c5e8827f05023d3c36785d50ba613dc3978a588a1711b4259846b058e08947a788c70da207d45b491a10739031e71187470382008400b8b4b126a2f4413f82810a16031c85684f7027e050c01585d50be61ac435293e516ca)))) (q (q (ReplayFast.packedGroup 6 0x8dc2ce84c300ce3a14179805703f61a5c35388ab1d3254843e2517b80d239f41098e8101be086473f808304423a540338e8505e6015c0fd87a910b637be23f8e8e80cb3a5c0328e990d4e033c06092de80d33a5c06780c100d201940c38e9924823a02034c0671d0a0d3c74b80cf018237bc0348e8111b23a1c35a92de9bdf019c7428e97019a1e5c8ae8def0566566a6f7c0671d0a0d3c74b81fb019a524c47480e11d063a1c6e8c2e11ba12e6610a821f1d02061c73e4793a7be0b5a313c0e501c2059e74088cd1b6501a610982111cfa45ec73f4067a95e557403380c11d2e1e4c0344107aaaa3a2a034c16717323a6473e80c1019a3a3c31385fb26f5019e5cc8e991cfa36cc03280691d02085474582171d2a084473f80cd04be0a9c15295930bf60d2c74c917b09060bdc3cb810710fe0384033406980d23a645ccc25f2b2501a66d981872b5e01a401995a31d0501a60c380692b5a037c0fd8b9900da00248b14b9980ca014c03481fb01be56b490f91531cfe0bdc10d8e8a82cf033415280c100365672034c0c1019a059c73e8b9900d237bc152801b2a6a45d26f7c167298d2e660b38e7d018203340c08def1b6645d400d955d0549059e5cc81671b6637bc0344b9981820334152801b173206048ba8db31bdf01946f78e9897330334152801b01825674034416782ce17ec0608e970c1e3a6474786270f27060403f462789023a341a588cd1d0203343138e930f263a2c5cc80e52b3747dc743462789020f5c07384131732102c74587ff0436088c877938523523a520b3c0c1019a4dea034d3e51d2e36cc2fd860f1d323a3c24080691cfa084c74080df2b4101a674b860f1d323a3c2408db30c4e01a474a8223042e059a313ce971b66030406682a504ae3a0c15a8e871d120ca4313838a82cf56a474040699d1e13fc74c85fb03f60d2c0b38799100656cc2088069001a00446b982f72aae3a2aac9c0cd2b0f561c15354f3a1e2059a6f7d5a71d2d01966f780651d0137be74b8181019a061c73e8e891bde3a141b482ab2b260a94308850904c137be0c095af1d2e061c73e8e890e363a3c06f81fb00a6087c74582f7043239fc04180bd10961e0c43f919b0f7246641108e950e3e2b4ca4e863729e613e46f754f39bc6104403594f29bdf3a5473f81fb019e14c4297859d11c615cc29c8e9100a21142569c5ff1d1d0196ad78e97019a084c1088217042a39f473f8e951d1601947428ad301c2038cad58e8695a7566c45140679bde3a1a032c1871d02085474582171d2a1c7c02a80c1019a56c407080671d0e0ca439f806515a556ce27f840eab63085474582f7042e3a5438f8483042239fc04181fb0f0a1fb4ad8955f0cd556c606780c1019a1a5c8698e870d3248fc74955af89023a3aad4d5a92b5b0d2ca5755aba3ee3a4aad4ce971b66037c74595a71d322e6474755a78c1e4f925ccc1fb05ee12045cc84ff1d2a087473f9385010635ca5cccd3d17325696006955f0821568e74b8db301be03349eb8e8f0bf6183c74c84812b433954746477fa9823a0a083c107010607ec066877eab3f0d2c152559daa8a45d2acdc4ff1d1d566610f817eab2f0bbc17b8e871d3203f42449216ab2b06040b081ff03623a02ac9c2a5004a05ea406c47107b210ba3c9c30701ee233474081ff21aa1e4c746801b1d2a0f5c15384ff0bf620340b35591835e01faa9cd5390821003e1058055069e05a48cd91a30f72003c14f41698012002c0b44e7b8d3239eaac7ce7d06ea3a2aa09c119282556360c0818702ee39f2ab4c4f909fe55a2ac5d5552b1342acac3c60f1d2d433623a90cca4ef088c39c864924ed561631b82d6ab0717ec34995818d523a5aabfc05b01ea034aabec4172af716a47495579872a07540e7557784020bbc42d521985da4864743557589121ce42d48598aae73a241b48e84aae300d474654c79d120da473e5269aac6039c02c8471010a543474394c724d2466c10181ff03fa3a5473e8e7f2adb045c0d091e8aa1b5434744556b844205e2934c47101ce016404294c724d23a54101859f10b62084ab55269a332484c27c926903fe07f473e8e7f2a6a521a934d4c700b2021423880e70efa203c42d91992a8a3a3cab6859d00fe3a3406080c50826237c909853524d1531e17582ed05e23a14a638e98aadf0bb4239805901d2123c2468e951d2202144668e810406167c42d956d9042558cab5c4732742129aab0d56300b23a1c07482b5006601c43b287f922ee558474282ed04a2550c14c8e990696123c2468e951d224f2c909820d041213e473e93791cfd5586ab18e8701d20ad401980710eca1fe4ab0556982fe39f2aa0c47f2a823a52ab3c39507a5064e1098192aacb038c038556388263a3243dd5491d0a21ec8cc9561aab6557e2fd93e4aabb0da4744555baa72220aaacc48b29c9555ea57955586c63a22aa9c3d91d1955461a5954fa6ee39faaa6c2af05663a0c6d9954baa9249347495549aa8636ccaa3d5331d1155160d98e88aa8703a417a82b3082e26faaa0c4730f263a4aa9fd1911b6554f639c8ddaa36b54f47458207041639fc73e91b504821cb4463553d89161ce432487caaa77102ca9cc3d71d1954de10f9261a4c24e5e0d18e88a4db1ce432387caa0db11cc2408e931d324a3c39c8a15096e49b22c0c1fb2a6e) (q (ReplayFast.packedGroup 6 0x1e948ae887f233220541438e9902d6122c2428e8f1d2617fc1b6801304aa553474385110c6e45943334511804a0b5c112832886db03144418db3034245d20b5c1171cfe020c033846f016a3a1402b80bd0f4a1e1440a82871d32466c8cc80c5015a3a2c0808019004a3a441b682d7072a379c74a84871d1e3a4c2ff92091b6654dc0b5917486db3a4474c846f0106019c02b8785102a466c8cc878310fe18dc1b685391d2a121c7478e930bfe0f6c333840b093610ba1b6c46f10f90a1e2378101004a123c2468e8f1d2a3a4429c8de707b623da056c0b51d0a015c08b8e7f010604640338025075a081c056822d050e11bc247848d0f0a3a3c74a8e91102a14e41ed836d08650a1e056811b0232398c0568117075a0464012884b004e02b43388e8f045a045c73f808300ce081c05a8e8500ae046408d801f00ca034c1438785102a0eb401283db23ea019431b84330a6a4f8439985110b3519c6056822d022e39fc0418067040e02d47428057004e046408d801f00ca034c1438785102a0eb40128e950ce23a4429c91f5142b18dc43ed553086519c632484b98a9e1142143c2871bde3a52143c0651d1e11cc749828708f23a42143c287096e12e45868a150ce21b54288859890973a4432491f4850f1a3c34986450e661b52116c01f00ca03540b380d309123a4a056c1171cfe081c1d680b51d0a04640338101003e00940328e99050e03540b380d31d26121c7478e950bfe1c7c056887d243102b60b38e93090e3a542428e910a7202b43d2884b037615cc0ea859d045a36dc74042879d32045c73f8207016a3a1402b808300ce56bc8cd9199050e13e4747917f1d190a1e08b8e7f0106019c10380b51d0a015cad7878310fe0a1c74a8ad30e3e0eb408c811700ce009490cd49d06db18dc8fa4287ab5e3a3c7448287034652e2143c0b51d0a17fc02b81171cfe020c03382070f0645741d6811b02320064012834b06da0a7c8c386d504a25534a308e831d0e174c14393b4a3eb0e7416b40b5aaba02d247bc4330c270e54ac2450b8c163a5a0e0c025054d02d601282a480cf019c1758025016a0a92083cde71d2102d603380b51d320bdc08340b580ce0bac01295868163184c0e0406781560bac08080270032007c01280651d0a0bd417982ed1d323a2c74380671bba034cabf8e811b6602c41ca8a71073239fc05a82d111ee2bac741937d0d1e3a54731811b09ca39f422881871d2247d42858de69cc7182474b40b59d0a0bcc74580b10732009c00f801914e2019c17a8e99004a019432380b51d2a10c42708fc70a220482218c73924ee13942cd40b59d0a0bd474c86491d2218dc1798e8b01620e6473f8395003e486474980bb020214e46f387a7102a4e8421840b19d0a0bb4743806505d6019cabf8db305e63a2c00f8ddd1d02486474982f51d3202ec055802505ae0f24990833d0e72539474a811b1cfa398c74740679d0a0bcc74582eb00ca019c1e782f51d321234748848f1d2a007c90c8e9305e63a2c0808395073239fc29c8de70f4e205446f8e8c80cf0bd474c848d1d223a3c1ed848f1d2a007c90c8e9305da3a1c1798e8b017602dc05a80b105d60404012871d0d060b4416b82e1072a0e647418e7f04a214e46f387a30f4e1d4442680330ae636cc2cf8066a4330bd474c806509124862a72c73527c3191c36a514186ca0bac8a0868ca19b080c86647e78c5a3a5a3bfc71d1d0207fc1a580d51d0e0c240328061030e03fc74483631d16565c1dc8e970fce183c3b493d70efd4dee105805502ce1d943fc80090022216c17982ef1d0a3a1ca86937b1b654b7e105818725be1d943fc878f02c200449bdce8f2abe220a96fc1670d3944e61058007000600cc0b08e830f324f8440185fb11063a3a79fc2b3227137460b384931d223cfc23884a69217059c02b88cd1d0217ec74b871b0c663a3434b8dd108263a5448590cc8cfb0c2c02d806501ea0ca41e8867d01a5485e157924d1d0545ee0ce919e9ba3233474092691d22122c0328dd11d0e03d490b86a91d0a17fc74c4dd19ba20c342fd88cd1d0249a4748805b04d245ec96f8e990bfe4f9474252df8186122c3248b5329ca1ccc9ef82e905a145ee245806501a645ec74285ff24830c1474c517b80ca49c269ecd3d08113746aa38e828f8b466c3b4869d98b23a320b3c0e301ce059a033c8cd1d01019674780671d0a1f1473e821f1d160bcc0fd82191cfe020c0328e9304263a0407380571ba236cc20b847323364664a9d85ff1d32019474987c51cfa084c74080e7043239fc04181fb00ce3a1402b821f1d160bcc1108e951ba236cc20b90cd0d2e033c06685fb0d261a7474b4dd18f8a39f40d08dd09733104c94647c580ca3a4c23980671d0a07ec3e28e8101ce2e6427f8e95044608747458e7f270a0bcc1a780831ae606040c38db31ba3030403f4b9980ca3a4c3e28e8108e6039c6278db3018222aea858e888f8b0194749847300ce3a144668211042e08546d98e7f1d2a3a2c07184ff114501960328db300d3546474440659d1e0194745821b1cfe020c10a8e8101be088c74a821f1cfa4e145cc8e9700ce3a140fd80cd08fe13fc18c8dd321de3a1c3b591f51ba23a0a032ce97019a566c03280691cfa084c74080df043239fc04182211d2a3a5c0338e8503f6033c06082b322f6) (ReplayFast.packedGroup 6 0x34cabf80f901fa36cc7408e93030e11cca0f8d731d2a0d2c25c431b84a63a640348e7d040a020c747805500ce11bc246848f09121e147488e951d26200c18d410784a63a640348e7d040a020c747805500ce3a1c31383b90f0a200c083848d091e12247488e951d260c6e1ed84ff2ac61022083ce8f00d239f403281b7126a094c74c8e8704aa0c6c1a581c11d0a0d3c74584311d2a13fc00f80d30c4e0814033808300aa0ee43c2884d0efa1e840808027020e1c742bb85350a723a443248450820f01945a983d30c920e540834431803e034c0138019004a1ce4a2b926d07a63f1c21843b980d239f40e08e8506360d3c745825504a63a64747801f00ca11bc23f847901a63a54748864928ad0c6e743825503823a1474780691cfa007c03282871d160c6c23784732a82034c1ad8db3111a3a0218dce87050e3a2c31382531d3201a473e820501063a3c033810100ca468c27c84ff1d2a123c18d428784aa189c1298e9903823a140348e7d040a020c747805500ce007c01280650a061df43c188a30b021e8440787eb09f213fc1ca8e95050e0b5c06986370c923a441ed84330a6a24b438e83b88a073a3c0348e7d003e0194237847301a63a4c07b835b1b6623647404255a482094e0e08e8500d239f412982551d0e189c281834f051b0c0c745425585f2094e74781c11d0a17fc0348e7d0202007c032825304aa03540b3861301a63a4c1a78487090a3a2c74a8e912462487212ace8f0902070474285ff00d239f4102808300aa019c3c1878522ba200c28187c11d0e553414682551b66004c002841102ba454a3e0c0691cfa07047428503069e3a2c7478481040a019c04180550f0a200c3c1887f0efa1e8412985ff0202009c03283d107921c741ca866b0cda06f434b86370a6a23e46d98329211e0314749845124123a42281ce8f090201a473e820500ce020c02a878510061e0c8ae81c11d0a17fc0808d73230e0a7caa6801304a23a1c2058e8300d601ec6d942539d1e12040e08e850bfe01a40db8e7d040a020c02a806702020d2c19e8121098e184c3c187851ae6468c8c3915d1006140caa6829f00260944129840b0f824482309ce8f00d239f4080801f00ca03540b380d31d26121c2428e951bd23a420e0c3010c26070234ac4870b52164a309c0250c260c1caaa82a48ce31ce449646139d2e184c0b386271d263a1c17d91f68c273a5c305860f2b5a3a3c74c848100d206dc49a8e7d040a020c0338101004e006400f80251ae6468c0c084f90c263a1c8e1833d289e0dfc856871b0a5d184e0348e7d0bf63a2c74b860f1d3256b402a8e8f0902081403380830f0604048d184f9060213fc74a887f004a16041ca82cf1c4e0b6431b8e1b0cda3a3c24080691cfa0814041805500ce019438e91830d3255ec2cc45819d1e01a473e8083040a040403391a309fe3a546b9818100aa1df43d08d5b03723a040ea923c8a23060403e44b9869e0db66e38e8a86cb136c27b40ad815a01c20b5c2b31e7e02b6002829880d301a49208069015a02d617c8e86815b02b474280250232046c74b8e8906d20aa430894c2815b02b4aa68e8e815b189c05681171cfe020c05a8e95090605ac6d98e8f051b189c2ff83172a963a0a0b5c0ad00ae045c73f808300ce466c8cc878322ba019474785ff04aa461c0098005069610448a984f9030205f205ad5af0c4e02b408b8e7f0106019c0328e8f0bfe461c1a59260815b01a406880c3022e39fc033801f015208240fe82071d2a3a04745928f119a37741838e991b663a1c74282b31d1e26fcaa1957d1d26130c3588e9680d33a3c1b68e9102d63a641b2801f00ca01a406980d5015a3a2c05a8e8500ae045c73f80830236019c08080270bfe12042c08e8103fa02f43c18511230e4bb414687a510fe3a5425c834b002618dc208866d0ad21c74ab381bc86db05ac74c8365003e019403480d301aa02b474580b51d0a015c08b8e7f0106019c080802508fa0db438e8e8f0bfe160474081fd017a1e0c28887a510fe3a546f386130cd9160606a88cd06b60de6ab189bf1b650db6747816b1d3202d474285ff06d905ae08d81190b024f840b58065015a3a2c1bc83d08b0305ac03480ad1d16046c08c8e630f950db61b2801f00ca01a406980d5015a3a2c05a8e85022e39fc033810108f20db474a851103fa3a04466835b2ac61d346d945118106461c1a5953686db015c0418209230e02f41a587a507a60e546f3416b803e019403480d301aa02b474580b51d0a015c08b8e7f0106046c08c80670202009c01287350e721b5474a820902d63a4423d8539017a1e143d288151bce0e5450a82d686cb3a3c00f806500d2034c06a80ad1d1602d47428057022e39fc04180670202009c1b68e990bfe55342408e872afe377407e8db31d023a4c0fe8e89017a1e0c459836524ce1e9443f8e91072a381c0de871d0a6a19b431b845086db02d474280691d2e007c03280d3015a3a2c08d81190c120db434986950d521a9c3248e871d263a441598db3119a49a4740436d8232046c3048027004a1cd4a7286d505a21a3c2f183210be20ba20b5c645097101a60b5806502ce3a4c0348db301be45ec740406982ce01a4749416b815a3a2c0b58e8906ca16020b5c46f018a02d47428057022e39fc0418067003202f43c1919b0f0a))) (q (ReplayFast.packedGroup 6 0x14d426e93851cfe549413087910f4206f41ca82d70c8e3ef41af8e8880cf231c74884791d1d018e44688d906960db200fc30906163a1446c8e8a801f009c74781071cfe047408f800f08de120423f847908e63a6474a8e911d26152422886450daa1ccc2d488c6801f041c73f80691cfa019c080801f00ca05a474a8063001e02d474c8255091e034c0ac8e9306b648bc07b8e811d0e36cc0c388c482b305640af8e8082b3060c00780b51d3209540b48e95045a018c1568e851d1e01a473e805500ce007c4668bf32ac636cc7439273038a2004401915d0ede05ac0ac8072838b3a3c1568e852ac6007c05a8e9902d23a545f98e87030623346d989470bf601a473e806700aa018c007822d04aa49cc032848f01a6484c8da8e90830702d474c82ad1d0a05a474a801f02be3a044668bf31b660acc743415f801e02d474c825502d23a5411680631d1e01a473e8067020200640ff8c4f062e1ff205ac1691d2a003c1168063020e39fc74780691cfa019c0808019003e019405a8e87245e3a4c0af8e8103fe313c6d9957f01ea122c8ba8e91030202143fe415f82be003c0b48e95003e02d474382ad1d0a23349dc8db328660ac41708e8282bf003c0b48e95003e041c73f80b51d0e48bc7498e8f055a3a142ff822d00c601a473e8067038207fc74088cd06f102d674782ad1d0a17fc0b48e95001e08b403180691cfa019c00f954d038207fc74088cd25ba36ccaa18e92801f018c1568e851d1e01a473e8067016a0c1474c85ff001e0a3205ac6270169018e0b48e9500c6189c05a822c80c73a3c0348e7d09f20ab474281691d2a041c73f8101003e018c0ff820b02be3a0474588cd0b5a0a1c6d982531d323a442ff83db03064b74749954311063a1c3ff93b921de26e4aca8e88830716b406180d121be07146ff406380c60d2c1488e8b020e553a031c2911d163a3c0348e7d09f20ab474281691d2a01540338101003e019414e836b1d3209542479575050e1ce4947877d1ae609447498e812b06101c0c180ff00c6242a148ce8f00d239f427c82ad1d0a01540338101069e0a741b58e9904aa466c3be8d730ed21ee40c08251080a101c03188e9015a0ddc741406383020ab474280691cfa0154080801905221d3c03182fa84a301a473e8067020235cc0c0805523361ee48cc82ad1d0a3a3c8c3829f002609442058e8300d60dde8d58db286d70a741568e8502d23a540838e7f1d1e01a473e805500ce040400f85ff06d6466c6b9918723321ee40c0954d053e3a1c0098251245e102c7418e93082e43e46d9436b9d1e0ab474285ff0c9e05a474a81071cfe009c00f8065010a25c4748848b0a921144069892d0c961f8214ec2ad1d0a05a474a81071cfe3a3c013806501a20a740428e91060a15242288e990b36192c2ff87e112e10a7617c8e87055a3a140348e7d00aa019c8cd87b924823a3c03385ff2a9a0a72156c30105590c5e0c082fb80fa36ca156c1071cfe047c0138019003e009415282a70a16513a143c48f2a79094e2458ade845b007c03280d502ce034c2438e9282d300940b48e85045a0c1cacf81691d0a08b418380691cfa083474784ff020e39fc08f811d00ce040401291a90f32200c12991a3010a00347488411073217ec71382ad0c960ddc36a4253804a0a1a116c1691d0a009411682530c4e3a1c17d82878c2617ec15342539d16094c747810100d239f411691a90f32200c0b48e85041a13fc0838e7f023a019c01291a3001a104418085fb04aa0ab474c837f267e1be438f89a884a73a3c08080691cfa08b48d48799100605a4742820d09fe019c12995a52345094e0838e7f023e189c74382fb06d617ec309422d82d23a141a58025295905a60348e7d02d20d3c1438e8a82d3094c7438e8f045a3a642ff82f900d239f410684ff00ce0404309816923450a1e0839550845b094c74380691cfa083474784ff020e39fc033810100ca0bfc11682550ffa468c143818106960d3c7408e8b01f20f240e1824284ab041c73f8027004a021412a8e90850f094c74382ff045a01a473e820d1d1e13fc03381010ffa468c0c3834b069e36cc33e8e8a84a701a473e820d1d1e13fc03381010032189c1298db3119a3a0418b8e99050e14443fe4287804a0214748828706371924a6a43178c4e01a473e820d1d1e13fc03385ff2a9a0702143c1071cfe3a3c0348e7d02020e541cc8e8b069e46a491d92d284a7189c0348e7d041a3a3c27f81071cfe019c0138025056607042ff8e991d2e094c0428e91060a0956246864905ae0734228425380d239f4033820d1d123a3c27f81010ffa468c0c0834b2381070697694a10821041e74780691cfa01540338083040a0ee474381070c4e17ec0e08e9509fe11fc3c288032a7107061438e8b07723a1c00f86270636041c1298e99038201a40db89351d1e1ce412a847908e63a44749906d0c3a1a9c8c2425584a63a641438e8b0e720ee47438255003e0194313831b01a601a473e8205010606dc02a80670202009c00c877d0f420c5c1a583d3072a29c40de81210a6a138449643178106070474280691cfa08141dc8e870c4e041c2fd83171d06019c7449187056654cc6d9428787723a1c0e08e8500d239f41a782868773094c74c81c11d0a01a473e820501063a3c0338101003e019417f822d0636) (q (ReplayFast.packedGroup 6 0x36cc0b582b50566070474182571d0905ae02e80d5015a36cc02980071cfa3a2c105816b10b61d9400481831d19071606182a4830702b46d98035030505ae0048e8b000e39f402e80c30002002c0b58e8304b23a340e081830eca45dc0e289a31d0907161a782988383017406180ad1b660acc1528e848307017406a80ad1b66003c03281a300da0d6c14e416b8012001c73e8e8b015a36cc15a805f1d0a0d3c480405fa95e0026745805f1d0a002474641678b5a094a004c167001200041a580071cfa082c02e80d5015a36cc0b58e8701fa03e47498e810832061c8b1806e82d7059c0418e7f010a3a44004834b000e39f4105805d015a36cc007806502d60d6c740818702c2473c3cb81d50fd607120b5c16b0ff2060c9f2416b815a36cc20c805d018a208474b93e51d12183c30586fd06be3a6436a92230a96114c85241678696001c73e820b00ba035406180ad1b66014c42d919b0eca1ea48cc918b02d6059c7438e8d03460ad474193d703073a3c2fd815e82d7001c73e820b00ba03540568db300a6003c0328e9306b603f47408e8723e2356c73f95792349059e02e80ad1b6603e417d405f8696001c73e8e8b0416017406a80ad1b66014c02f949305663a1c07e8e9302b31f1405ac05d01fa3a4c0038e7d01aa02b46d9800902c243bc746876b18b1017e1a580071cfa3a2c105805d01aa02b46d981871d020d6c07c8e8705663a3401a81a30832480c3b2800b22ee0a62009c59f0ae9001e003828d1d09001e74780130ff2017400380fd1d2602d427c80ad1b66105c2398de32426103c74c8e910bf6538474b401380ba001c05a80ad1b66004c74281830df6142413091c32ae6004e4108765015a36cc00982b11d2e3a0c744805d000e03e474080fd1d2602d406a80c5015a36cc00780650a1a1c6c0ac8e8f1d2a17c420b84730b3e129c4568e8d08a61a5c6e887e707c61764225401380ba001c07c8e8101fa3a4c05a84f901aa02b46d9850d1d1e3a5420b8473040601cc0e0818105e63a248a08e8a800f3a3c743828d1d0a0bb40568db3056602d427c80070eca1fe48bb816702d6017c14d8013081905ae05a84f9000e1d943fc81671d0e0a3474282ed015a36cc02e82b322ee003c74980ff08e610240098299069649247444167800e1d94743828d1d0a0bb405a84f9015a36cc20b8e9300be14341168e94800f003c0328007272e05da003ce87051a3a1405a84f90696059c17680ad1b660acc02e847f0382080c740835b2ac60a7c0b5800725621efa0e0c05d01aa02b46d980530382017c749841704a10a360078065272e55740bb4251a4e6000414f422d88fe1fe402e80d5015a36cc029840f0822105c006835b04a2216a05ac00f00ca02d202ec05d1d1d06f674681a3806a1064ab240b5a72e05e202fc5ff00d101760568db3037a017474982ad00be3a1417680ad1b660acc31389bf00d302d474c405d855a017c74282ed015a36cc159862700ca550c034841708e63a643a685fb1d2e0c14069805d1cfa068c460805310b6466c90192730eca1ee4002807302ba0a620d1c20b1d16083474a86a52501017e180805f00ca0bfc749918f1d223a3c17f8e9300be01940d18e95090e49c20d1c2ff1d260ab40078065016a3a640d1822d040608347408e7d033a05da0d1c2f107b611e40428627015a36cc029800f00ca466c8cc81a311360a3420841a385e2189c0568db300a64ba43b2800f00ca17ec9eb8e83298206048cf8e810346563217fce97055a02b46d980651d1e11cc9f185fb0c1e18443058e9905e21a6417f8309056a3a0c744887b22fa268c1b4866b0cce3a2c1af8e7d0c6e1c7c36a820b1d2a22cc748848b0a8a4812184c0ad1b6655c414f42ff815a36cc3b287f92ab50ab674382ad05fe019446a8aee85ff1acc74b42fb82d23a02156c0d1254a3a5a14fc4172ac90a76ac68e8085230984153428da98e55a2056c0ad1d2d0956178919a838b07140e741678a1a3a520afc47308264962056d54523963a22034ce8f018a3a140348e8304aa3a64aa188ab1b6501a6176805902ce11bc062800f00ca552474c848d091e3a4474a808507b6558c034878310b6466c8ae876523321024ab4834b015a54fa034c00f00ca080c1068e811cfa23340348db324262004401915d0ede01cc056818102bd0956186956f2ac236ca128c2031d0108b6106820f2b1d07161ca92d28347061ca634183930203e474080fd1d2605a6744834b06d20d8c73e92df1d15057e1a5817682b3068c0bc81770a12143c1b040b582b203dc6d980b51d0e3a5c24486a71d12041c0af8e8505660bb431381690bf63a3c0c1874d037b10547464183801e37bc74a801f254e39f20b4ce970d4e476c744415f8186183c155869306d21dfc73e4159891201940af80b51d0e0bb474b81591d12041c74086270d4e122400780650e36130c31985a90bf63a547478def0406070427c84ff1cfa068c0bc4159891201940ac8e850566485c6d9415f9d0a05661849440820f03ec3538489247d02d674b82ff23ed01a6007806509f2019e0ce817880c7080c9e5401f9d0236cc00f80631d0e3f7c74b401f80ca007c17f91fe80c7017c0318e84803f3a046d98e87003e11bc03280d300c63a14ac4877f0b520d2c7408db3003e02e423780650b32165c03384f90dfe) (ReplayFast.packedGroup 6 0x2d42036c03101be062403647b981fa130a3cbc7b90f2d36b65a991892425186636686d10c3136a60508f9e9b4b16fca184d9b887e4b426cac33d24512a3624e86a2943703cc8c840c9819200ac2f0943c93ab275450d8a8d02522f126c0c0c91b01360e08191cc9b031bfc8bc95289ae3327432f8c9e94d70e9c5354d6b8a1a4b0c9ad4d5baa563362694c6cd0da61e4a682c1192b31141626785690a0934062b0940498531b7c36c8c2899f31c3c3758c3284ab156424c825499df2c3c6c14c59827a051401548f783fa23da3dfc0fb0f7d16060fe8580989f088caba4bf988fe56ca5dec1ff2a492e6637192b6972311dc9114945804a25125a9c47929052c2622a880c95bf11cc5cc4ad385c63f3a195c6fb06552a2e0d5921094af0b64a964a4f842645ea033c21300cd1ce639c8f82942f035ca5e4a15805e535a4f6c6fb28ed27a6242935493cb12348c242d383ae0b4a206c1e90819278e10c915882b7104c0ad49bf89164802063c4dd018d260619e9444928f03946ad49458032524249fc6e3161124d65ec8dc08bbb0cec2ee434d8c6e0d32485ccf91a0a158467f42ad8a920ab2480c04d226923de06c950091d30814a6748e5860a192498347c781b61f1c04448dd8d96251246cc93f20a923560a3813f117521561fb931e898b13148a54853a80a214c42a885f11424a24a1848c5a3ce0ba2460c5a10fba14ea459cf790e1122ae264927891470c3424986a28eb716fc2e5875a8eaf1d5c3c1469d8cb21a720edd1d703b6520244dc12326912236401815e910b135c5a2487d86721b52348c2a30d2121ee114819890970cb44494843847e07ca3f3c37f0f9725741ce47c58df23c7c19c83bf149d1a4624786908f83008c17447bf891201923dcc7b91b52197c6d647b98ca619646d247979b5636c43288dae8eff40e40bb476d84061db23a6c0c7088a521239bc27304ea2fc2399c6f906fa539c1c046c382320d0a354c65313c650da34ec8850d3519f62db920a8ccf1744848464b81f2092a323c37f07020c1c148463b9f423d540c38e1e84c7109c131863a8c8b11cc254462780760fe43fb808a8c3b1434a434613828e512a185c4c91ded056618582230e7205640fa461188e6313a303c1ff046516060c492ce8aef0c242f191152891159624a8565220102ee80a942904b2012c17280ba8aeb2e3c1fb8b908a8f27a42a3812b026227922a3ca1702522ef2288c6530de1142e24284488a0711ec9ca44e183ea01240f944b9809a012c0fb4115822a3652218c11103a11036088821103a1101e02480a487c733bc6808d2887a72c3c6cd43c9807603640ec938f03750ee60d5951486f30e642a34377893a1a6a1b6c3e3089d0dae42f87cf0d8617aa1b0d46929b905be0b7833921110d6e1fb85e88657176c30b43178d7a13b2184c027003a0522180c301025604bc52b4301951604a45e042ff89164eda17dc5591ad50bd66b88b591b010ab610e93ec853b08740e9429b8d961b4c1bf4299880a181a146c427065614fa12fc5bf28290956213884329a5094e39f801684a30ce40b4422d899e1cda0e0c653281106f6223864c8307108c6f8416b802e1d220b4d3271c12265c5fc40bb8146030c078910705a102d607880a2815f027423540ad8da21b241be406988ea083c42d406586164eea02fc181029a1e5202ec11125ad007e0728254801f27ac50183af13d9002e07392a080130274884400788724b42002c0050696007ca578e84800b02b4004800500ba001c74380ff05e201a2003c0651d16007c742800b000e39f40568db300123a040c3805d01aa003c12f805f1cfe487c016803311ca3a0a032c05d01fa3a4c00f8e850016001c73e80ad1b6600247408187000a02ec05b80d5227201b43b2937b1de9017e9e195312215007e74480071cfa02b46d980091d02061c02e80d5003e3a0c019800505e63a2c005800f1d2e48541a5921f1cfe07e49e1401f800a0bb474382f51d320b84ac08324801700140568db300163a1417682f505623a1c74c8e971d061aa41708324801700247408005015a36cc03295571d16565c7498169295d0026002805d01f23a1c1778e8b05e23a64176958b1d0900160028e8f000e39f402e80ad08e6120423f8e9306b63a6400f8e94800b002400295571d09001602f80071cfa01740568db3000a061c740835b00161d940de400b801202b46d980071cfa017c02e80d500a645dc005885b040a083473f8e9507321cc4a01400b8106002c73f88dd0531001605a8e8700be00240038e7d00ba030c0568db300ca02bc0028205041a07fc73f8e951d020d6c74795431d321ce40acc399079d001605a8e8700be001c73e805d01aa02b46d9805310b6466c8a98dd30eca1ee400280730536101474740af800e39f402e80d5015a36cc04180af1cfe23743de40b580be00240038e7d00ba03540568db301f23a040ff87bd069602d4041954e816b001c73e805d01f23a040ff80d5015a36cc029957122a5017e00480071cfa017406a80ad1b66014c1598e8701fa03e47498e81030e07fc05a885b0eca017a05ac0071cfa017407c8e8103fe02b46d981870106554405a405f80ba0354056869d1b6500260038e7d00ba03540568db300a63a2c10580091d0e03f407c8e931d02061c02f8e85069e0562004c009015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254496e4e9d92a247fa069c95101a53a169fd82691d093a26636873d1d113a660e38f1e9af3177c6bc4e97a90e0dfa744ce8f0e823a4c9318bd91d1231f46398c7109962ddc5fe93d29d2b19fc70b4e899d1231d2749c7410a513a4653483a916293a3e53483a716ed3a36635846118dd3a2e4a880a126ea52246f892ff03ed3a266358e5918f90d6e360835a9d0f108ca6e4541814237c40fb84230a812f462ec8bd09d0b52246f88aad01fa148272cd1ed1cb13a0e61a83a1162939f6843907f0a723e62685d44309ed33de2479238905b33dc4168d0a80572544272943b005539ee73486d49ceb0d040a44e6992a2490a730c3f718d9393e16180a11c9e0f842354e4f92a244240158399217d386e4a893270586139231fc63f03f137e61b194ae9bdf03e472743df87be1c0a6e9c10f02f13676a0981788c07171c3014d7587ae0fe259cc1b7167134f69f3869a980f3e747f8859f1fdd2f5601b88c89793380c723859f1c892eb629a8448955b028417440a9815201ba3afc75f26d92a7e36f82e69277194434d475b8cfe1f822e4c5c90eb523f626b90b0917b1b541cd94c8912b162447143e787ce39d445e9094911b193418294c890030c0c69443e787ce398473447f1a7ca264a24bc655092e1a6a335c295180d0de622b888086df2a7c556425788ce239a0e2cbad17922f520b0c1611da203a4761416181b6037481341559da607847dd405b84ae011c86a80c327ae016c3078e7c80b746ac0d581551b8a46ac02d81b31d99016e0b0815506de016c02390d501864f5c8d58257038a23f430586fd03020d2c06a8a1b010219ac7818fd7020611dc6b98205041608347c38fc106f23f4a335c16102aa0dbc02a80471b8a095c0e291ab21aa016c0c0834b01aa07fc3358f3d1e5a11dc22d803b1bde0662335c1ff0102040c8d08d7308ee36720b0c15506de011c86a91ab04ae07141a580f7143637147708fd103563cdc6f792d882ab46ac0d9804721aa371407b81611da2011c86a80c327ae46ac12b81c511fa286c06a80f706961bf4305805b06de05840d58181010205547828fdb020612046b98205041a3a0c7c483791fb1055604091ab1436060412b8047038a0d2c86a80f701aa371433584811bde0552335c1ff1ae6040c792416186de016c02390d501864f5c8d58257038a23f42fd81810696035403d8a1b1b8a22343f8893b0826057c69e87ff100243bc43f81ab0bf606041a58289000a18947118103112a058475d820b0d3219ac3db8d1892771fc46e291ab03663b2a3f8c257008e07148d58a1b21aa035406193d70bf6016c1b7847311fa182c37e8181069602043f881ab036624ec78081031ae60814105820d1f0a3efc7e4837986f2400249dc47303fe35cc0818f208fe3057c3f887fb0bca1dcc91382d92565223602381ab03020d2c14485e5127600147588ec7111a225249dc47301021fc47d68f1703fe548a1b7c04721aa030c9eb91ab0bf603dc03d8a1b1b8a0dbc05b893b1e963a747af81ab1de607847ad8de125c2057a49dc04721aa030c9eb825706de02dc2fd80f71b8a0a242f2893b1efe3a847b987f188b600ec20983d702be1fc41fd493b808e43548d581b3016e03dc7b2836f008e435406193d72356095c1448e23036602dc34c8c7b08263d821b7d1ab016e06cc7b140b7834246aa02dc0472356095c0e2834b00f6286c6e2805b12760b641b781a1016d0dbe1b782f11dce3f5c96c81ab1e790dbe7d78ec9035639ea05bcf7b05e23d7202dc93b016e011c86a80c327ae46ac12b81c50bf606041a580f71436371416c8df900b605541b781ab1e0e040c7e6888d02c10dbe6e291ab1436011c86a80f704ae07141a582d902aa030c9eb85fb03560d2c1b792d9112a3b74446c88d0f310dbe0028f331ba6057a0aacfdb1dde06ac96c8f4280b737e402391ab04ae071416c834b00f6286c6e28e85008e435412b805b01864f5c8d581c511fa182c37e900106de296473f917d05e237e40aa85fb03020d2c07b80c5018201ec50d8dc5035607e423690b1214a35d41ca83bf0b363a1c0818e1a9d0f3c6c78b8f1d082634f2742c2f105ee3b147d592d903563c526fcd1ab05b202dc74282f705e2068402390d501864f5c02d91ab04ae071447e860b0dfa060403d8a1b1b8a3d647a58e9d03560dbc80082891de629648568625006e0784294859d1bf13a168d581a103663daa69ec20d09fe53cc5fc4a899512003469e4e8383fe082c7e14e81810202147554d138106344a2a2c545091642926ced07b08b63b9a6bac64d1c4d352e240840e8cd711dc17886990cd534be6ce8d751a9642846974c298dba30a2731c47108ae129c8e4808c94b32dd452c45939cc6164a73fc6d509cb1394271802a9cfb011c14485d1296139ee96c8f189cc71d042cd4e1b9eae408c7c69025243a40a247ec25711fa0a226ffc4770d3212b26f7c2d9127537a684780d10f71245e48b85f694c329845234317905e0c5a535ca6b16f1379e6f381fd040a3d226f3cf811e89364659b8d909bc712348214dd3a5c24aca6e8c08324492fae06080cf09852f265f58569179135766ae8d8699fb156c2ac8cfc9b8f451497e8b929b8308949894db7840608347a841c5838a43524f3d06b2686403a4e9c30113a604c44f34db388ee39ea6d8c3cb14e2) (q (ReplayFast.packedGroup 6 0x27e456480a1263a31d403e806b1c921acc462518f8e020e448c48747231e33128d2c06b25c5463e26a89f9159213dc63a883700d6126472486b11c89462636f8703113e217c8c18871230f17042f491858dbe42062e09185245642045bc5185957e3b5c55e5183a5064fec8bfd2992a2609d4579517d8e8e3dca8bdc279068e2b049b68ac2a24344846555179954a36e4a0048a391462ab28a0cc1b1b8e307a3b1c65317fe3c3c9de87630d3528664d9849d06ee541410186a3293e0bc48a049d39902109c64b430193a60c0450c51778936118a8b2c4a11275458e4ff91bf197d0cce1998b70a2bb1b7c381889f10e220bc4fc84e9170629d4097912520fe32e45ae93a509ba3e1c2bc81c71c121b042f48b0d21d251328acc65106ed36ee76b8a6a8b1f163c6dd5153aa2a452e20a8e48a28308bc8ab513982f605f49bc948f0232009406691f4a26b17042f4512b82fa4de4a4c94a6a243326c4d38b82a09b4134650511b96fa44561d38a6ea2132df45c28603171138f671e8cc4a1bf2dcc9914f2d877a3cb27bdc6cd1ef537fe0748dfe99f31b7467c45058dc61412009c475002508d607382348c23037c3084945804e2512740c0831d0120061cb88009a0b0dc4682461389ea184a86bce230bf936ce1788db2a17f081ca87415b81ba056a3a6c4dd0e9942c607295768017080c00540138406004a3e4c0e50f9108d610182348c071b9c30150ad993e27f4a368caea14b52644da4f3d9e7a4a0a582c3a516093cf613e8b108bd319046f843e987d2170c2f44aaba0a24164209906286ab4e9c35e933886a7007404f8f9e866f44dc79e88a4866b1bd4555404181ca4feca1b930300824e8c1f4835506a60cd419b805522e52aae45d8aaa906720cc5525095a79e2e12848d46f268e089c04d85a32113155c70d5087a24a4d3c9228f7c988f311c5c4507f988241ee1cf8b82a0db32ac9b68c9a95fb02fc57e504d9712269c65850438ca648327a4cb85074e29da53acf4914e93fbe8818e6a8c331b4c36694510c3135761128fef14e2265a5f6cbed1ab940e61cf8c42a053072c76485510da6265a764c1cb0aa5072601380191d920afc0e480d2a04b08942a8501989964fda6abca99146328c41d28a3296e702fc5884b139f0e13745f78d5695fb2c4c5b983a115f92c465888a5715e504860e18ee103ee07cc09080950b7251647634e91817e3a4241dcce3191e33ac4ff8cb1107632fa7f7c467292a16441124fdf835a13da7ecc7011fb13f6e55283a714692a661d48a989fb3005c9914b13873e0e945894fd78cf2186a7e9c10f2ad53f46025804d03f13f3e5f181f89f9b22a47798b749f93148c5a24fc7825e292e383889f105e1f3c52583489f7f1b2436886cf0c8e043c0bc80cd043e3efa7e1c5d322a13f0611185969f7f175c15380ac9f633b545be4faf961a089218ec72f063a17cc2eb8c589f5b12dc25880d29f57031406782489f3313942aa4f8d86724f9427e4f8985360a426aecd5d1add3e1e26e947e9557261c36a4a9d953a2aaa7c2c0c1018a165a48fc0c1123d3e0e26b86d49f03261c77b419f86fa067c1c24f7f87760ef40694f7b8da60dcc2894f798b22166410e85529ee71c042984e9786723a5a7afc7010a653d760b981489eb7088c06947cb8f960e1274bce9707393d4619c8f5107393d6619c8f1f077e3d46a4383848d0f1a2434380d29e930e9c5c14f45821e0e024c0c981208d34f69f886d4965b137c4704a9f8ab6269459647ed98ea3d1460686df24c631ec4a9894f16ee0e9458a8f4907660ec43f683a5226e22943ae889f10be194c79d909b1a7a2a7a7a5c51518dd3d2689b889d216a4d643f64f458f0a31fa67dc90b0ab615a467d4f43814207d279fc15d0ad2446a79ec65327913cde09185409e67133c9564f2d867208741ce47858e7e1e123f4c7e9076d3c7642e88670de13c6e26a88e08f0b1e147474ecf8dea22ec36a4e898186435a742c6f50cfe1cea6ddc58d01a5225644a8dbb08ae11547654dbba096116c76748959da2417422c904c8c7f18fc0fb47858e7a4c5474492630f0a1d0428c814318e631f463786dd0e06227c420889501424d240fb932b18e1225663588951742516c6384895838e4ca444a82c71b751e1698a92630e3a0b6463a8953129e31ec63e89ef16ee1d046398709113e217c3c28c6b1d0a1fb61638c788f0b1c244538859114a1d7444f885f17420ddca8289b30d46527c1788229045e455c3c2827921361fb4524949c9147228ca444f19a6e24dd278bd3f107013c56050912a936b4c5ca54421b843640624a8c951136939fe4a88e7e89cb25442724a5992a22962064c951019124064a8890098b3254462c4d8192a236026d8c9511b6123564a888d48e9b25443a647bf92a21efa309c9510c250bfe4a882fe822b254408a48bb92a222ea470c95111c100264a880089e0f25448c7406592a20192782c95129f13bde4a8944e9deb2544a7b4ef392a24c6a777c9511f8d3b9e4a892fe97e725445f94ee192a24422484c95112112f8e4a88be29bab25446ea40c792a2031a010c95100413b764a88fb0867f254419f4d8b92a2362a538c95114e13b264a894649d8f2544a174aef92a22bba762c95127713aee4a893889bbb25446ee4aeb92a22baa758c95125cd3aae4a893109d43) (ReplayFast.packedGroup 6 0x48c0968125193e1d3c27b934b0fca1b4c26a8cbd218632bc1ac83570a0e08b4179820f076d06360908701031a13161298cd2831b048436f8703170e2b2c44f87cf0dbe0cbc915827923a20d243608123025e327c3a3873f09ee4d2c6648ce70da624c465e4121824227ac0c6812105632c145b0418d831a04840c7ce3916c106360908ab5031e1c2444e90b5114a1d7460f893d12722d840c6874118463c3c3298bff277a0bbc107869b062a11d4886418d82422d840c7818d18321c244538859114a1d7444f870107220ac4608812f062e292c134914121ae202a158cc1716c2307c55a839f18162da4607849d2a0a26cc49d82270aae306c2e88eb7181a01f425d806b1791063e0908701031a094c60c418d956a2d840c5c5c104f21332090c18b0242272a0c5c12126460ac409089f9098a1b7c38188a70f3a229443687010caa062c36f8703114e1e7444f87cf0e020e447ed814d031a0e9c5bd8b77025601ac0c78dd703ca493c002418d94da2494523418b87223f6ca038f490ba23adc03e8757074e2ddc0358515223605740c5818d1bca075c98b8df28eaf29a4035851514de057489c8de48cab091c36f8703113a1f64452875d10da202438083911fb6501c7a485d11d6e01f44c1832f074e526c4798f7314e629a427c849700d643d42508e030d46108420f8229003e0f5c4e142b1898a41bc090c12105620aee4ee83a513c10ac609082b10dbe1c0c452875d05761d0450186530d36124c4f783df291227c215dc12111b6235c4eb82b103aa1b7c38188a710b222943ae89f705761a8c34d8311062a19541d5c5a72206080c8b642bb894227ba158c121098a27fa090c2b1024213141d58e730eae0aec09082b107562a943abc6df074a2c644d391bf16222c6c2bc8b1c87570ac43a0875710760b640ea86df0e06227485a88a50eba24bc552892b171a3c3c3298bff277a0ebc1d8869b062a01a41d5483b8eae13145c44757898a27e415881210dbe1c0c452875d113e1f3c3ab883b124b1c04097925104d2316a41dc74118da32943298bff28120c3464085b90142008c55647578dbe328482691630af2311a212c31316350ac60908f5e84ef37bc556415797b21d22090c4c513f2055c13b81d50dbe1c0c44e90b5114a1d74212812105620aee5798c2f0e822e32158c92b125e0b643a08b77171a125c7878bff07620ecc1d783150ead048636f8703114a1d7444e90b513f2055c2628277084a16740ea88a70f3a1f643e1832f074a526c09089250a2a2c6c0ae93f527a6125c035818b031a0d1c10082bb062a42c49324121873e13144fc815704ee1b7c38188a50eba1d040908c4b0ca630d434d849b0926522461b412193f2055c3a084c504ee1b7c38188a50eba227485a8425114e1e743ec889f0f9e2da428a82b124a2048c0288e5304fe0a044c3812111510ac619786df068e0ac40ae8cb51906194c1ef8c6e884b240c4838aa5074a1d8c3a08ad084ef2e241d28b270e82311c5b48515107609ae2d589a482af367c38084c513f20e4436f8703114a21b43808a19280e1d740ab8b81170a17445bb90f50ec2193c32985570a6209ac5c64157a1be1b7c38188a510da1c0450c9407114e21643ce875d113e20643e7839f02ae30fc81c85d1186a43d43b0864f0ca6155c29889db04d7135437b900125dd055e798815724a2048c729415796d209dc135834702ae042464541578e922da42988bd909763ddc0ab8c73196e126ca054157a60a12740ab842520b9286636f8703114e2164452875d158e2a94483890321be0e941cf8a19156e2da455f4d9f898a2e2462389f9098a2b3436f8703113e1f3c1d28b270e02229c3ce889d0fb20e445b487491b3e3cc6134827f05024944010812300a1367e1978d9f214a32c40ae8f53068e0ac26cfcc8f19962f645d084bb197e3ddca0542b183160ac41ac49f99b3e420436f8703113e217c4fc4d9fa1021b7c381889f10be4fec79884c51b3e2deca1c87eca103420436f8703113e217c8c35081a1023cc426285150e020e4488d91c11fb527e64fc918322ba44828e0c15d0fda18d47b4806b252e39228c3d18713ad46d693e82e882af0ddc24e95050cae1954351822f02ae0ad40c550818e020e442628f31236a1b7c381889f10be461c2628f31210146d6123951b2369420612387010dbe1c0c44f885f072229d47ed85c129f6420411591b58c6a3eea8d4c07f249e20dca1f4f31898a1b7c381889f10be1c041c891831e62461c3f6863500d6392403f883701e654c28c3c9f9213627828aed15d19354206662909b17013cc636f8703113e217c8c18871230e2b22262d0811e621312875d0eb04493cc63a393231e6246ac13486df0e06227c3e7870107223f6c4c1925123523e5e7cb8e2e9307091c5238b8113c22ddc1158982a3531b7c381889f0f9e494409189571ee53cc638085330bf21c041c88fdb1e62394c7a788370d660aa44a049cb93960e9c4f0518f9ca617dc8c4c147027e3bca840c70104a61312462c295170904861a08120898b231436f8703113e217c53a93fb114e21643a38d9f148e27845c0822b098a169c2ab83a309262dc4840822508cd45f636f8703113e217c9fd882f22f5367e1d38d9e918b1b7c381889f10be460c380839122fa46248ae8c9b118a463c64448c589aa))) (q (ReplayFast.packedGroup 6 0x2f521d1c8a510da227c41787cf02421c04091813b028213b489284c70d820e8c1ef8ef30bee09a413f83430f622384928917917090e8e1d18b7e87bf2f640b543b78a32075416c818119322dec640839f18720edc8488c9713a631b4a0284992732157422e845f07de23221dbc123027605041d1d2511de62932199d0df0dbe04840ed833314ea38bc42a8a6a8667060436f8703114e2164452875d03aa0ccc662896d12d6326c644907f074633541bb9505093a2d0ca4f85c487471b7c38188a710b2227c438882f06ae048c8488cb921061cfc66c435789da449426386c11972190470443338dbe1c0c44f885f230909c69cc940507d6118c1018bd509e5076e09085190081062e0a180510a0d05163808252824b0b0c62c404184e2076c020812503164c8c36f8705114a21b419985d106ae1b7c38288a50eba227c41783a717122dec5bb83a316e22df45838a6b0e823adc8e38f3b0ca63c3c5dc869b075a05121abc6df0e0a227c452875d105e29a453788f311de29b45238a7b146a132421484970b9a173c87f936d07e6049c3a091c71e762ffc2b78311062a45ca199c4eb074e0ccc5c442718e8e01020edc18b024a1b7c382889f10be29d48be8af116f5062e02085230241051678284932929010609286df02420604381889f114e20bc42c81450082076c0c58a4717022df45bb8b7b17124db425081e30b4d076e36f8703114a1d74436818b17022df45bb8b89221212843b085d10d36516c82185570c9e2dfc5c684d70dea400439d418b8dbe1c0c44e87d9065e526c38188a710b222943ae8e8f074e399453788f306ae29ea020c121024a05143f6818b0dbe1c0c4538859113a1f64452875d10da227c438885f148e2e045be892f12562e0c5c483a309421d84301849716861a6c2d390430ac6039432b80bd0fd201020c5c6df0e0622743ec832f29361c0c4538859114a1d741d38e65074a29d453788f314f6062c9e484a10ec2125c32b8b430b4e158c8af4145828a1b7c38181db17022df444e90b50e7e471c5cc8e231b71076e36f8703113a42d41d38e6514de1cfc71191c716da3d220a2c6df0e06227c0a283b707be2ddc5c193a716f5051636f86550e06229c42c889f108209c45238b8116fa0e8c0ed8b7116fe1cfc6e084d72696155c5fd81451fde16642498d5d1d9109c636f8703113a1f64197949b216a227c42f8e8f074e399453a8a6f11e61cfc2e083e9286e4fec13891c708520fd48db85610aca13441d983b11fde128c8b946558e06227c42f8e8f1b7629d2275ca3514f6501c53b43df87be3dc21dbc82f14ea17041db832f074e224c71784c914dd0f7e42f8355868e4fea199caa5280e2e12092c33302421b7c3808705113e0d541ef82530caa08fc0f9937903f21c04129882f024a4c547398b1128de2cc427583eb25761d0404b90751e7619ac5dc90950b8e10a2335c5d10cd617da092d379010e206436f870126ea54c404d866b024a31bc6588c8307d645da092c4c9024a17da335d19114a104962de8ef31126070c09246558dbe1c14452875d113e20bc3e7812326da25dc6378b7d19620fac1d2925119062c6c13488a287bf148c11f8701192a094c65083df03e64de40fc8f352a62026c86a8a5087bf05045bd8f35073e30e43a08ca51e76155c2b48e1b192d0d5636f8705113e0ccc090823f0a461954335835526ea3cf21aac82f06aa0f7a335c6df0e0a227c438882f10be048c836936d0b8250dc1fb8c830bd2063232ac1210666148c64d86df0e0a227c42f93fb105e45ec5bd4541a6ea1504a448df1047a32dc21b84c28b8b195c07283aa86670ccc2e1c7010a510f7e64d8cab18ea2c1c6444355905e217c1ef83551d190f7e6408ed718d909f62f4827c876f2dec9b68b7c866704840a186df0e020edc6548c73066617141298c870b86332c1ef8653199d1716028934b1b5238922e1cc730e061cfc665814300a2227c4208c870976126c2e18cb7089e133c21390bd167241722e1c14326950cce639833319890ede0908701076e05ac09083b70dbe1c0c45388590286170c2e2833319562bf466c85611e311716381889f10e2498c63a913504f9170e36f8703114e216444f88410286170c1998cab19b2340464445c398de31ac63f85612696534c63843b78286014439f83b70a0f4d2c6d490de876f1b7c38188a710b222943ae889f103207540c08359076e25646418955191e0d5e24b84a10ec21a6c35185a70ac60d5a1dbc1430dbe1c049cc8ba1044e07e4043845f084e3f249a58b7f098e32fc214863907bd0d664a7895318f631ac5d0950506ee26cc3518203293e0d5e32b916e86671b7c381889f10be050c38085c11dae3f249a584c709b23cf42148da916f106365be8157874a2c6a092c32f066504860908c1d024227f4092812120f1049609092f7031a04840928cd3170e1b7c381889f0e0247441cf8357193e42b48df8cbd0af2055a1abcacb0dbe1c0c4538859113a20e43ec88a50eba2da464683570e8214541358ce7195e24fc65e435799c625d44b9870119921d24a82849d13660ddc38e8229045e1a8c24183110f061fac43f83b70cd619b2092c121024a2e1a096c6c118090496090897512e62b2c36f8703113a20e43ec889f105e1f3c42f832f131a09e48e8839f0d82170c2e2925116ba) (q (ReplayFast.packedGroup 6 0x19ae1f9906a8caf1bec45d86208cab281c506855b141105460a88027089d19062ec86028c730a544e845cd9dfa36d420a8ea7000a17340ec8efa8c073f1459688a88b9f106420b90308b9b3c0420a8f028b8b1764a83456f8ba23efa2b2c0970985157e1f88be88abb3464679849d1a0d15063378bd08a0f282c502849d141114062808a2b09362842275c44101a510a62758e1e87e710a41f945018932128450944f3a0c6414422d8ed289d7401c20b900a89a339742808e6689930c1416744c5a046408420a8e30894733ec4858cfd1a11127e018802f0009125e71a84131c6d10a6488842888c7037c11b445f91b24b349b98e4488a313fc82d42fb9c92418c20b905885eb0bec17a44299a1e346a208c4991a710bd66af8d990ad20bd217dcb5905f60bd21fac9df07010fce4828d1687bf405c70743b39de64fc4a1e41e39ca601447cf804b15ea3d3c05180c501e2114423341db90e229e46a3418fa70222ec77b418b8f0a2e8a090cc8707ee326200ac015183a04841d9818a824300540c7818b024208fc0f181db002a4f74158870526ea227c091882f07bd078e0ed818b002a1d046148705113e20bc0f18c0c87bf30449b68c1283c730446098b07181d076e09085230317062c0ed80150242437c60b85c316c230441cf83a7181629741fa8e051829062e090801503b6062c0c741db802a305c0c780150e12227c41790df03c6076c38083df0e12229c42c8c0f16c230441cf8c0b212230545858c0c87bf048c5b08c11073e4db48928c0b18260f7c60a41e383b600540c780150242060438081d50a32094c38488a5114e24e449e8c17181e304c60f875d10b2078a0edc0150242303c60c8e59182214649ee936b07da303200ac1db002a4bda0edc1db002a41e21d1c1c728cd076e0ed83a307671474090435b86b644ba0edc01503b6338c09083a30a32327c66486df0e0622943ae818103aa25cc4ba88a710b20ec464680a124f2132c65e870107e50ec624e83772a0a26cc351949f05e2080c8b743a3802a1b7c0908caf0746332411f83b126ea048c0a187050ebe327a1d8c015195e0e8c6648121191a148c3a08c9f19ce44dc44f882f160e31e21d1c01503b6338c4ba897303aa1b7c09081810e062294453875d10b2078c64680a111560e8c64f43ab9ca63d3c1408af4874700540ed8ce30dbe1c0c45388590242050c9ba8c79044e23c20f1d505093a26cc1bb82030d46157c178916e83b71d1c00a812103b6146464f86df0e023324381889f10be078c64680a104a649e466986c1099632f47c3944715d6505c55641e38dbe0054380812103b6146464f88550989076e00a8caf0e8e005436f812119921c0c0ed8c8d0142078c4558c9e83c71b7c38188a710b2050c39f937519ce089c99e41db802a33244ba897303aa04840c081db0e7e339a0edc6df0e06229c42c889d216a15848db8b992202168c1d983b1293e127c8b6412789963cdc89240419b8a387a00ac0410242147486f8041002a076c0908181024e14641d1851d0dbe38bc3808705113e21c44178e6b20de393420883e9224a3a3c38288a710b222943ae84a1092e2d0c34d85a701ca0bc40f188f311de0eaa208c4dd0e921bdc2c29391232a3764211843b284222a47a485d11d6d0e8e09080410a3a0e8a1f9c4dd07ea1d2437b83f301861e4a1dbc90f1be10e8e09086df008200540ed8127076e1c144538859113e21041d19375044e08f41f98411085232dc2658540885338142d384a118e110466658e05197d0fcea238e20876f1c144538859114a1d740ea85190302257c4ad8b7b194232641cf8c3907ea325c6368ac109421d8424b90f50d46169c2ae8657062a45b2093c0410242049c36f8a750a320eda093c041024214740908041002a1b7c382889f10e2049c1f983f5226a33147028cb887eb13747048d8b12690fce36f8705113e21c489a907e824f14640938c9a83b7076c1abc74721bd076e3a381db0242010436f85190e02094c7358e2f0e06227c44e90b51c9a0d5c39f91c707d23dbc26594db203a18e442543e9a0e22dfa1abc4dd0e7e471c1ab84ab0aae0d342a643578cbe388c7a441db83b60484020801506ae1b7c53a83b79c5e4e9c74743578dbe14643a383570e0a227c1db8cc51972381464d43b790e244d21abcf87288e2bac55682690dbe1c1444f885f105e21c49fd8c9b20fe226c1ab4015802a048428e804086670fb4730412796f63db45604015a1be1b7c38188a710b2227c4178819002a0b640208121030229ac7478e6b066638bc1f5812709e50cce28c8120824f501424c939908c6078c1f440158dbe1c0c4538859113e20bc40c87cf066601040908701076e0e8c00a812704e2474c93183eb06b32de41a1c39f186d09c65478b7e824f13744a282530e921bdc2c28513033a07e404d8ef30bee1ec413f8342802b1c04020833307be1b7c3818121113e1f3c40c88a710b20edc4178015190e32dc8e983eb18e5005636f8703113e1f3c40c88a5114e21641db875d105e075427c81810e0209c45bc895912aa321419784cb224a10a48dd8133024e17342e78c8b002a388c40184bb06b2323c1c584970942104482a42718dbe1c0c4538859114a1d7444f882f1032075416c81810e02094c13843ef95d653ac069427186b22e8413843e98406) (ReplayFast.packedGroup 6 0x307434b81d50e02179439f83cb096612dc35886b7155a4644a57838b047248d47699045201e40ac01682f30f8d12ce5b4948900c908e68f38aac80cb2da400a8c1d00ca12cc38084b70e7e2c4447d849312121adc3558239072201fc724902b0e020e442f282851fe60dbc15a8aa325ea2a7211cc8bf096612dc25882390b461b3c3208b270a51242660e86b100c9190647d86cf0da21b242f089bf1212144c0ce8c048b4719349878be3183630147344239981a08e44a14065983a1d1c588870116d2005460e85e50b46019431894dd08721cfc61f82cd1c0e0e5c9bb8ec709c2190429840658bca0a14380838b16d2005460e873f162223ec7f9836f00ca30fe8428c3f17b1168e2f282850e020e2c5b48015183a1cfc58888fb0e12229c42c845303aa338c31890631fe60dbc032904519de2f6400d802d013a050460282a9284e3b4c7e78227201e020406e808b05d6168c02b80690ee133be1428ff3005222fc15486ad1d6a544a032d063119e381c7e0929f20ce1ae42cf80651f75338e33794dd181a4c3c21c8be2987f10f42334c1d96d230fc050942518392546234864d012e2542625c43d1151307600a8b690e0217946258c1d199225f45f485330a6213543a4931d0dee09744544cc981422ab4160908f08d9315e81c8b84983b1c042f28c4b071a18d42f28285064a30722e7c5cf11f5312e5b4845303aa1c042f28181071630fc16c80a1189613a40a1851903ee4de431a8f691da63ca49d88103250a0242625c701002a312c21f8749272214a2625c709187e005416388a50eba00545b485e5188e228c4be8f15058a05041444c49835606bc9ba4c3f8bca0a141928701071618d460ed02b1fe620cc16d827915e523ee5fd86cf11f530366028c1b1819173e0e385ce80572fbc0154c0189ae3002133c0d1087230641334c1b838604ec0f94c018b12300260cc4390912119a60bc43d2065304e0a38f2e8fd3304c3f48f46982708141048f66981f2fa44804c0d917e0b344544c0582823cba5fdc43f1c11250e326930f128523ee21f88fb137a071c8148cf697d300a47284be5914e2164452875d113e206498283b097b30b347704bd5858e4c8a5e4c2c700292f0621f84dd288e48dc997821d178211a404c82c101a52f061608fac9427536c5099422973344947be81d7269d21fe43f949c96e3272c53a8b7114d50b5e16b91b496e32dc488d8b991d1d2e862b495269733393499183ed29fa0b1c83c4b719c9a4c8c5b48b711cd60b1c83c8ba1238e0efc5cc8e8e974341e436c936b07da3a3a5ccc3ed10a6494c8604b719c9a4c8c163874120f2471c36c936b07ee145471744f187ee13c25b6c5d91ded2da600a8b59a6462d0e1638e4c96730fc47fb4b318b7e38ca593c519164d2cb627c8cf88c2704fc3094b2981ce4332593c5251f912c4e37c8f58961f081468943c983fa0f22128ce9904a12c16a1b90991b4d2c062e0935c94830e9c520435b90be0d6a578c27918112afe4cb8598956f0fac8d2441b9b4a106a54dc6592811106ea02849907da3b5c2ad856108ba4f5420d4a9784f22c021adc3f706b52a3e1d28a9a95072a5c1d38bf494fb11141124a798aae193c25589da94df0efc74b49cb8212272a536c74121bd291e19c8b109397291c39f89ca946b05cc32349cb8e0228d40b589ca94a3026c9b04a4d81ba398a523c70118b528d6380874718b528ae00b8632943350248a68a138c9e41824e5ca2b139641e450c8f489397284c38089cb261528ae39f8a128fe31be41df87f09433371c8374a13a02a28463848a0d913e21c483c91c710ae3d22505c5852869151632685450e752826367918909ed245e00c81470c7d1f5e3eb89168c07373c30148d78356235a502c04f11511d6e2e9875a94070b3401049fda18e2f024fcc0f505d127c61d38a5e93bf0e9c54949d1891e4cc24e5c73f0c65270e37d8eee85af101c06182d6934f315c0fc498d9a2237c21f3c3e70f09152e847854b1a89260e7798e7e92ef030477249738bb218824a7cb0714dd250e21c80d2927b3c749fd4685992233942138cc08d071a1434180d292771bdc2c28b1292731944213849d22211c86a8d8fba8b9f10fc39085510d9e1cb447d41e3a696078a24bce3b0b9e125a49acfad0d71249e4938d1c926334442354893a0b241448a98aaa8147006c051482d912620b2275c4eb1a71141e250849b15051406341864c853f1404283403380660a7a464c4e5119106f673481bd115118162df860483b71a6c24981da924b14ec85384cb1a8121b6500886d14f9244668a8cf3084e340a1d0c3a116510ebe60783af186d243e7d58a448a431484235490b82fe06d2482c4e50a9d212e701884b1f650e861d08c4891e3071c27184470aa5233e06888ce8c2b137c980404380861852477d3690bd5236e36586c907c9236606180c50d25235e02181af03f1232622383e49137354c3298d549127224c44d8d4c91572f94652489b87d60fc4698489387da0fc4691455d9a5a1572436c22b1999212e20a8fb4907705441f2480ba3aa35da3f4c20d1f251a76370869c8fcb07bc23547d99286153a3d8c445258d13ae1fb8d52818f3e1c27580c68f3b39247dd81871ed10f4e58783d319de15646b6475f835645d23abc63105f519ae345866a8cdb3d94820834f2015)))) (q (q (ReplayFast.packedGroup 6 0x3c2c6e984f9081e401a51cc7670ee61d9480280fd1ffa0bc407b8e1f00a603c475e802f010203ec7d080d5147242c442d900303fe3d5408b8c0d08b240242a48c618732278a606c08b150307549e14a398902401a4fdcdd31e1527662868f5492133e8470f863b0312495478541838b820284236849303051e4e05094288e171a2c83546838b9e02fa33bc27f0502260a2ddc2e901362422094ca39155204a44ec40c7818e27fa115c22b13f5152e21c923326610e0e9f8838283bf1a4c341868e82db1c2c0b693751e8604442dd80a10a960fbc9648df11a220e6c0ef93828a9705b49ba8f43022216ec2a58c610ced152e55682f902da3d0c9ba81110e16364c2dd81c70a961e4a385c6c90bee05b49ba8f43022216ec05083ef259237c438581df03a51c2e0b693751e8604441f7872f0e16364c3648eb70d9a1b2c0df86170e923b3c31945bb981a174c75b8277858a22a20b6c16d1b2636620b6c16d014216eca1382c11d5505b60b69488847b18a4129416d9b2e08f46d3816d1b3e18a413b416d847a2a046cb823d014205b26d3cd9704a608f413b8d9f81420fbc0b6c16d1b5108f66cb823d047e028439786b10a41365e2dc8d969b330284a4480cb0a41365e6c989b9148a52226c9c74304a5359e372855b0a6d2fb6371865324b52dce06f926e88a341a42288f6a96db4eb40328d5a968f15845a34b3f8eee0e946e64b2187b211642818a7ba3de022a53bc4871eb523d600d94d082b323d40ac49ed8a6a1642207d28d081e414c2ff900492a33f4414148d5828e261a361c4230c9e4cc45c3467b84463aea33ccf1f1d32070c33b901518c119de77985f68c2f0afc19f94888bbb091c77f438da7ca3d421aec35d071913d61408f0489a3117c63e449f875e2eca1f7c28104fe22a21bdc49f00dd0dce12d86c280e7037c039435f830e288a1abc059010a11e48cd432b83f207d408894a48537245ca898b8304e62c82115ca770456331a0d8c07f00fa030400c8176818f29ec1158cca809f0d7c00a86fd018e4d2c1af80c70e8e2dcc1ab804f05862bd2027c1b106be031c195874716e6026c0fc81af009d06c61af80c7065600541ab83731fa212e427b81b1033a0e6414d43738bca0d7c5f4874716e60d5c161802086c3389c31043578e8e0d7c063801516e6190438488a506ae13dc6c98af486af193c9e491bc8657031c38087470f3503fe5c382791595031e27a835f002a031c38080ff028e04fc2ee88a906562fb207fc14706be00540a1870109ea0e4c09f88371286359a063c35f002a051c09f84f512860d5c3808143072619dc33c867b09ea04fc0a385e506c200a42ed8be9018e0304a0183ef06f6374c8f49033106e1134688890506e61ab495a81ed13da1ac407f437b86f6183c48b8ff2818f19e433d81470e8e2d142ed8029018e1134819436189ea051c46a8ef686af0d5c36788d509ed0d5e1ab86b10d56185a1abc35f29120d5a1afc35f059a176459f86fd06721b544c382c71f061cfc3a393c10cde185c35890850b221c0429888d7262a2544268435f967e1bf42ec866f29ba2db400e83e11a220d843108b2706be01f46b3c6b117f7117c9314b6d96da1bf426b8bfb0a812db698e8b6c97f7176416286411f012cfe380866f295e2cfc2ec82bd17db1d1c5a24b3f8d9625ca405c80b17da359a16ac0bf05a926f63a18253050925460e283a5167d16be21f8bfb137a40a436785af12a1362e35b87b891f7116c868815e84cf227c44e8841216a284a05dc43f017623ec6f882669aef053477f447188e2115445746458826191252dc78f0ff213fc23f8a5b0631357e01a806f1446037c7d3480b97da202a6a9cd5313b9357665083131631354e18989fe9a9b384c56844259586109465849c981a2483a31cc639139133e60fc8cf903ed351e32580cd21a535064dc8a449a63030c9484d2d9d9a36f420a8eca9a43014c02c8e429a3b3c8c6eb84151e41346e7958f129a33493ca528079221d3456184814927e23d12689c1f903ee0844a514d0f89121a4a4c0c6cb13013436803847f2019341e7928f2108263c8a4eac30113aa19642a3451389be40cc2898d038916165a680cdef05d12a4e2508d2089a313446864a81975e22a414085f88a0f2a042838a92946b1bfc9f88a35115133f61408c5a89a3134420b841920ed33ee3678eb7130d33e6108864a96cb1bfc5b24807900e2222446c4dd111933de7d68468911b174c4464cf389ae4e748a74cef8ac216849b190e499c719648824ab1808e068478b43e38ab60f8a550cfad08d92a5e31890d514a518b63168fe68307060c888427b84f62a5c550427b84ea09ec558488ba08e222c9eb837f019a05e2290c521097530fe3798f8906f52d9619e8b64983b05d410b829b268110f6688844e87cb176421e83e493031b3c3698980974b0fc45d24c0d887a37c22b2d31d0041094626b825084cf50a41338565220d02d602580b4911b10fc4464aa39a760fdc6aa455d8942518a208c55d1b2e104468c41c99efe0722493c9271b551f6626b87d8953b30fc05f4a6f8df229ba4a1c339031d245e2f2917e92130b1401547c79b8a46443a6c0f708d9031e3a680c7292d190604d89168b470fc41f68c8083b7194c0ed44b38da6296211cc13b21f5019600a8065058e2da403280a105b2) (q (ReplayFast.packedGroup 6 0x152405981ab1fa63e2c6f381ba801b0c3c75e81632016401c00080c50186387c0f28fa11d8a103c006900504d203140618fa11d8a3ff40b1900b005e369c1eb8457142e06042b187750ef246643fa882b15be057c1fd8b910dce18149b4936e8ac716b401780d523e6022a256c4f915bd115e3b3877305be2202006cffd1fba00348ec8038881f0c3c0348ebc83cb3af470f81632016089c0cc81e520090de606a80c10afa022c5a98db483cb07946e5430f8002007e07580ed0332007c80241a389f214343088f54811f254c858401f81de3ff40758e1f02c6402c80384731b4e035406280c3006a023c72a806f0bf61d943b787690fde20ac00f86970d324044347863716121924804401f82c6402c3fc8adf09f203b47d080ef1ffa11cc02c8da701aa51ec25690090b3a0ab47c5808303fa42c400f90030c1240420cccfa11b32387a047c0eb01de369c91a8abc80030004019d0070017030406180c502c6402c806859f1f423ac475e8db90016402406080c3018a058c805859f1f423ac475e808101e6387c02980f91ffa11d46d3803305b20b747ee88e5260e404431b82f10d3236cc46185670cd220a2019c0c1018603140b1900b0b3e3e847588ebd01e6387c017805301f23ff423a8da701aa22043ba877923321da44158a1509520c440cc85630065002e0b1900b0b3e3e8407c8ffd0182030c0628eb11d7a03cc70f84751b4e0f6c22b800b06f21dd43b891990fde484c2ac842c8017058c80584571b4e035406182d905ba3f749838637085e20443f787691042285418984a88003058c805900d08ea369c80380011d7a002c7d080f301f2387c7fe802f0026402422b8dcf149a0c3c6fe401381e6387c01780f90026058c80584751b4e035403484a71bfa208c4a0877311020b64472406982c636e4805400b810201640b1900b08ea369c06a8069001636f2034c01302c6402c23a8da700d2387c07a8ffd05de400c0d18825104646644078773011e40241ed84572426140c21684ff1f1614d46308f54811f058c80580d5018619246dc80391fba0964983831b05b20e646f5808e8347369c0b1900b01aa129c256845308ae1a5c80781a3201101a60b1900b08ea369c06a8069104a36ea034c061044e369c0b1900b018246643b48a17030218ec0c48f0b1ba613e4019cadf2009004e80880331ffa03d470f80f91f4201646d3816320160304034860d115a20944108769081e093450b86650026060431d818909f227ea306c163201611d46d380d50cb623ec802440f9b4e03048cc87691a962fe450b84f91eaa06040c489fa80d33e84101808102c6402c23a8da701aa0304005919b0eca46642074033810201640b1900b08ea369c06a82f10d3237fc594882310423e843b9885b00d23744079820d20063e2c70f8f55005e045c6064001a00e01648068da702c6402c07780ed1ffa3e840009009010a00cc80882f10d322ca2019d00907b603bc7fe80eb1c3e058c805900d1b4e193c8028475006a11c422a8dfd104a208c15a87f5101e0fec49e8b08801b387c4a080331fb900060778ffd02c6402c23a8da701aa00043b2876f0ff220ac00684a71bfe0f542298de3202100060778ffd02c6402c23a8da701aa000425384ad1bfe114c34b900f2022068e6f189370c1a3442006cda702c6402c0778ffd1bfe404423a80d5095a1a5c0758e1f110617ec49b400181da3e840758e1f00b2058c80584751b4e035441288212332068c00580011ba200340c0863b1f16102427c9486834703bc7fe80eb1c3e058c80580c505de0bc480190110c92068c22583d51a22220c39a85fb0f01068e0778ffd05e240440758e1f02c6402c04c88e5200a25040d14deb83b23e2a6ecc45520090006029882510421da4005800100dd30366dc8c0c9b9f387c01780530102058c80584751b4e03540618457149a129c6fe82d9104225046e8806927663e2c1cc90029b7b20846ddc4a71b73116c8024db59e1602cc8044dab83c245c462f4da782c6367e8058d97a00e104c8024c4f9f1655b47aa480183423d52304c6491002556430494568eab00e42be8fdd1e1606ac8d5416381aa03c407b8ebd1c3e00bc3aa81631473506c037416381ee506c0b140b383aa07647c58111016508c62f2878482c728e480880fb1f4203c475e80fd1ffa08c462781631e15313e3b3877305be3732118c203040207fc80690031eaa14346274163a00e1dac3d787650f1e1d5451c901101ee387c02980fb1f4203c475e80fd1ffa03540608d9708f234348048d9f09f214347aa88e902c63e2c0808dc903aa08c26cfc5a9055a4a8c7c54d978eca1fe404090b12006367c27c8c4f201a296c7aa81971ba51d5651c901101ee387c0788ebd005e020407d8fa101fa3ff406081810c7606247858dd3021e13e428685090a1e401c686900d0406365c3aa87650ff2367e94690049b2f03dca0d475580a603dc07e80d500e2481c4a086a7120231ec1ea83110ea928e607b8e1f01e23af401780fb1f4203546cb900d283628e40378d99830218ec0c4850d1fa63c2a51cd0070902365c80680fd1ffa0bc407b8e1f00a603c475e808101f63e8406a87651472216c0fe8f8a9b2f03f47fe864f01ee387c02980f11d7a03ec7d080c10906080c6f591990ed2506c207ce1f1f42285c0c0863b0312) (ReplayFast.packedGroup 6 0x5064802928d0ff64664009c773233637841758f072015000e030822703324034101863b01be014c0c086cd0da2000c75e8081005e004c1b883390676400c8029419200e343403480331f16278c9619487258a075400f4033805e403410180df03b22c84019900880d303341758d9d233613e48cc928c8067400c0178053003f0204167831b05b2404404482f70f69004e0018ebd00c2089c0cc900d04060624785863b01be06044849257262e52640668f8b09f2401c68681d928364014006d003005e02040298001251a1fec8cc87732336022417782f705b23ff480886ad064d000e03082270332403410181891e1618ec08780df00a60604001821f04323e2c00694991a1a401c27c808320060124000826511520f54a0d84092332466c17782f71ffa40441719292801b086410f80cd009240340878339067605d40a481d5120a002e80182cf05b20b8c1728ffd12821f2456285591585000e02486d10d9a066431d810f030224246ce837106720cec1c184f92006054c0a4814f07aa401c6868f8b0c26020ca0d84092332466c17b831b2021000606080010d9a002c7d080031d7a03ac70f801303aa00340c0818912123c2c0248d14801b000c75e80eb1c3e03bc006900d00163e8410181632016167c6d380d5003e0b944a080730ed61ebc11b401f80063af40758e1f00a603bc7fe800d201a002c7d0820302c6402c2cf847500021b4436686d301aa030c13282cf117a0e5c7c59003010645aa009c0031d7a03ac70f800b02c6369c00987ad0ed2007c00080031d7a03ac70f800b1f42099405981190182030c0c0818912123c2c19c8049059e02540a44013801a40340058fa102c608d48054003801a40340058fa102c6402c2cf84751b4e035403484a7104e1ebc11a80131e16002c7d08033018207540ec80028027058c805800d201a002c7d0859f08ea369c06a81e102b5002e006900d0002031406080c31d623af40468f0b00161e8c00982d903463e2c1048265059e0774082925e8027002c3ba80c1018603147588ebd02c6402c95990048017023478580c1018603147588ebd01e6387c006900d0002369c8cc8769142e06147aa811900ce13e4803800b2426004a046c0c1018603147588ebd01e6387c01780010d9a1b4c6d381632016044c047808d04b624041ea82890506179416c900508b64acc3fb83fa811b030406180c51d623af40798e1f005e03e47fe81632016369c06a89411fba285416e87670ee636e4046408f81f23ff406080c3018a3ac475e80f31c3e369c0b1900b009a25047ee9005142a0b748ec92b28067003400086d30a6a153c01981d50002030408e839b039d00ce0068033011d004e0099008811f03540b1900b1b4e00348068475011e3af40add00501db116c3a98de0811f058c805800d201a11d40008da701aa030407580ef01da387c7fe8fa100a6167c059815b200608d404787a882b704641018d0506e213e40bb8571030221343d982328167058c805800d201a03b47d0859f01d6387c6d380d51eaa18ec30387ad0ed2007e6af9004801b00046d3800d02b63e8416a90050ac6387c1188035207602cc00f8ebc816740146d3816302b6158c1188e1f1abe1d943f784571f42000480580c103b202cc7c59009023a074429a88de8ac7115c0ad8fa1000203040758ebd0ac607640f08f8b1e16545c02281ab1ce9158e22b8da714d1115e8028da702c6402c22b80eb1d7a116c8a38c6a88af07548028001001a056c7d082d51b4e387c118840f806a40ea16ac20103fe400c6828f548167078405942878b023e2a118c15b001a000436886cd018206046ce863a82b7401406280c31d8a3ff40608eb11d7a03cc70f80010d9a1b4c6d381632016035422d82311f16056c6e593eb03ba0b6416e8f0b1fba044c026890124ba0f542f292c082b708c47c580c1018603147588ebd02c6402c22d808101e6387c0298ec51ffa003400086d10d9a1b4c6d381811b3a3d540c282050b5a3c2c6d9897702264044143900305de056c16c82dd1fba096c48090f7059e23c416a415b82c6402c00086cd01821b440c08d9d1eaa056c80342318182030c0628eb11d7a058c805845b01e6387c00681a311021dc43f785ad12ee0ab429a82308347000436886cd0da6030c16c88bc801b058c80584f9200a068c0068e1f06f3288c3b2830f8ff22b7c803423191be40220d1c1a3001b401c80280eb1d7a00ec0b1900b08b613e456f87fb101e1dcc00641a38a1a13e480281632016387c8038adf0ff61dcc0c080c50182030c31d8eb11d7a116c2b141598346401a059c0b31e1500360758ebd01e63e842be8f0b01aa0304045837903aa076429a800388623e2a000c001200e0c3c75e800d200a058c805845b01e63e8407a8ffd1b4e000c8088b9110461dcc3aa400380b2058c805847308b605648018da701aa000c49986710b3a13e425390cf15bd05660798fa101ea3ff404090b10ee21d52001c03b02c6402c22d83d708e601646d3853502b23e2c2a4900911be36b440884f90fea000c0f2c23107f5056601d81632016116c0798fa101ea3ff46d380d503b246041e4862705de040408284e920063c2c0ac80452a05000e0798fa102c6402c2398da701aa030448f892d0b3a14d425388230f42203c3b9837916a615f400190091e16))) (q (ReplayFast.packedGroup 6 0x387c6e5900b0b6e3e8430380730f5901a600881d50b3a000c000810f032e47a480680771c3e372c80585b71f42080c11987ad0ed2506450b4035942e035c94d40338406000c41387af08c5004e000845308b6101c75e40118026000c00090051516387c0088fa1035214ac27c803306f2402a019c033002600447d081a90a5613e480280011516387c80380350eca1fe494694f51a1900d6001806880670004545941a802300cc0008a8b1c3e037c80280350022004c001814d0a3e065c7aa81ff0112401ca0d83d700de31bc3b2876709fe1e7c3f787f3201a4f6c22983fb0bca1e146f69509043a14d47c594cb16a6076480484651d79022601990052016023c747403380022a2c70f900500060754019900b0112372c75e4089811e0754000804903da3e2c0fe875f0006103c70f4033802200041dc8e1f01be02247c58033011a1d943f7874321b212ec4f4900d2012401c2298b4a811b40141dc8e1f006a000c51c4033a00a0ee470f803503aa000c0194089a00a0ee470f803503aa000c0f680339d7a00cc045877500e71da4a0d8a16806700042298459178634c478390088023401400980030a5214cc42484f90356065c7d08e1f1eaa037c01a80110d2e022403787650ede1e3c4158bbd11d200cc1a58f8b201602340ea81ed0d6e3af47fe8073113102365b48c7c81130044802808f201e1ac4805403382b222b48064011a00a004c29981ab1c3e00d44248fa101be065c7aa852909f2048c001941b00de1d943b3878f0fe62ef44488011021600cc2f292c107fa114c27684bb106a402c45390af082100ce31a900e8027004c805803308a6022428c808c8067004c8059005011e13a400180b3035600ca059c0132016401404784e90006000490880339c3e00d40198a22811f000420c8a8b1c3d0236802800308b63af49278e1f083227ba044d007200a004c80584e90002104c1eb80890286065c0d481ab080e3d547d08e1f1d7a00d41af845b133a1d9a044c0030a621d0c14f401380060004009808909764f6c803900d26260ee4a0d808d18de128c27f873d1eaa065c298408d8a321cfc32a40898026000424284bc80d3285c9578ebc8027114c00981a900d1004e229801300d33e8427483b91c3e4014a0d80df006a000c03780338ece1fcc6ba90068027004c522802f8d62403a009c4850fca0692001c0031f420604019900b0b6e091c0018fa10066402c2db81811a8207540348ebd0026387c01780d700a60204019900b00063e840c0900f020e1ad48088ffd05e201cc0448771233e53d40fd9521201901ce16c82dd137a3f72038c0791f4101a60018fa100d207bc78590e11c3e06147aa8033149e402a034c0332016000c7d08181000201a42db824480d3438470f80332016000c7d0818104263d540c292af1e1500ce0c0800100d2000c7d08071048600cc0c0924f200e000c7d082131eaa085c80684ff00d2124c0c08e1f085206147858f4b029901c60018fa10302091c034c03300063e840c0800103de3c2c0348e1f030a3d54109824b000616e47d04069a1c200ce019900480730374a8f808a806706040008033083201fc70f40339d7a004c01c80031f4200cc70f845b01ba060403482d925661de441588af0952167434b8d4680d3000c7d0803308b60374000806903aa37843bc882b09521a5c17c832680d3060400192b91f4100e60098e1f1d7a3ff401c87f50026387c7fe8ebd00d200e622d877510222094440803917220b647ee901104b2239418282d1201218dc40640699ffa387c029845b007602048cc8769142a250415a80691e16013403890071e16000c7d0818107ae11cc2058d7515be0fec37384e909f216fc0a5819126ce07a47aa88691f1608146d9860480e33c2c0298101021e04447aa8f8b040a36cc80383d708e6102c56f83fb0dce1724477860480d3000c7d081851eaa401c1eb8adf07f613e42f2897d00cd01760338f54806711dc23a901117e6403200fc00122e9000e0018e1f00270604005400da49e3af2005c00100fd000e0018061044e066480681891e1618ec08780df0302401c00f8f8b0026002c0a684e911c64014a0d803507ae052418480491d7a0764590862708b64024229850b2015002e10f839d03aa03348068203021e037c0309005283600340bd873317ce0df4a3e86d70de614bc7c58d0d201a089c0fa84e903aa087c066900700c231bc27d800b07ae00d410f9003019e020c10180df00a6018412c8033081601743b3807112820b8c8b4405d84b23f74127802907ae400c04187f30e9e35d41fe810d08a6179c224921b23f24022019c7fb23321fcc8cd8d7505de114c9e38ffc801b0184a0d90051a1a401c08784f90a12143c0068ebd009239ec9ef91f48027007c030822703323434803800303123c2c31d810f01be0604000890902f21bfc27c8509203e004c75e804911c23bcc5fb8517200a506c01a928d10061dbc0388c0f152d004e7c58d0d200e403410180df03b200bc087817909f2020c0298001283240149468b210ff646640099008803f018411381991a1a000c806820303123c2c31d810f01be06040008219262e521c3bf80331d7a2a0400f403382a607b402e8f7f288e101a00fd48709f2401c017801f20125064802921308b23ffa00fc081290e13e410c80530002) (q (ReplayFast.packedGroup 6 0x14c01880df00de1d943b587f90fde018c3d782eb0466034c2449011200e0f6c90994bf0ab21984219408d88b2100a043d4f10ef900d601a808700d210a4044cdc51d79021e80684870b52000401784c2806b00d4806406980223c2c0f0810c806b00d402ac0d901be010475e403580d2121c0069009200e11e41ed8035200a021c02a87ab0ece0044785803f00b20214001800100de387c046877d05d6034c10e91a71f1501a60069009200e11e41ed8035200a021c02a88230ece01a42058059044e0214001900b1abe039c22a947b1c3e02243be808d83fa07fc62740898d2e17ec0088f0b007e003480482eb0cb64044247868f0d2618dc3c285e5014d021e802800d2012401c23c80111e16000c2ce85a92016039c22a8013094e387c41188270ee61ebc2be8ebd04ae493c0ea81a10c0e3d52034c035001a402480383db08f21fec8cc882500aa16742d4900b01ce115425340558fe6203c0088f0b007e0034804800100d2402c24384bd08a6015421640698fe6203c22a88df00ab0fec29a85e50f0a164201ad007001a40240088f0b09f2143490980b91ea9007e3a18528801b007c75e800d1f42004478581e1021a401401f8003011a114c0448e1f283600d200fc01f200d00ce001805500a623447aa81a11c3d007e0068fa1003e119480580e700223c2c802803f0006016423980691f16020c08281fd03ae00cc42d80bd0f0e1e948cb4033814a00cc043800105d6034c111900305ee0bbc8088ffd0c920b8c05182d0814b004400681f300d300cc043801f08ca402c802841308e600347d080e70006000410e80d305d616ac15684f90a1a3d540ff8a888067007c232900b200a104c239800d1f42039c22980111e16000c80680690406167c11984a703ae20940198f8b2332387c03b8ade810f007c232900b200a104c239800d1f42039c22980111e16000c2458437201a01a4101859f0466129c0ea81d710423e2c52d895d1ea9007e0068fa1200a004478580030002023480580e7003e033c237848b091a401c80680692022104c101859f046607540eb88e7014a3e2c70f80191446395401981d10eca22b429a824d0cb215ca00fc08d201600347d0900500223c2c043801f09f214348038f5508e6104c94680b9a1e2317a00fd007010e16ac00f8e1f11ce021c0068011055a07ca00fc08d201611cc80283d700b2365c0438557001a3e8407380111e1600fc2118003144639543b287f90f3e2b7c373801f0b3a0ab47c58083020a07f40eb8789037649143a590a7099e0cc42e59118803f000c046900b200a288c3b587af08e60164043800d1f42039c0088f0b0002007c06982eb01723e2c2d582ac8173020c0fe81d716e5021e0068fa1011a402c07380111e16000c80682030b3e48b4034d007000640143d687691446387c8cc900d15be002e034800a801b021c75e800d090a119433e400da016401c0019005001a387c511876f10561d943fc876901c6014c05c80871d7a00040af80d71eaa019c0ce8117042605f400c8f8b010604041048207201a400c24582ff078a376a080c473200a00048cd82eb01a61234808865b05e219147fe84532789035e23980b900ba000c802800d1c3e288c3b2878f0ed2038c0298001063240342d682ad05fe3e2c1758083040a466a02ec0111e160404081805c8173401400180b90eca288c70f800d835e003205cc4f9061e4012006c00d010f021c0009590810f042c0438e1f01ae387c27c900500223c2c001900728360dec3b287f90f1e4a3405c8d0d222e2762085c0111e1604d47c581dd021a052ca0d80111e1604d47c581dd021a052c70f9005007e000c01a84530215052e0d794b2826b02040088f0b0006045c7aa810302ce403410681351dce0bac8038d0d09fe1ff406b80db1c3e3ff40d78600826b045c7aa8167201a00447858103200a000c8059007082611cc08ec31909fe1e64401928c822f045c033411380223c2c1098219050e3e82087d22100dd043680580111e1600dc0018001200a372c6f08e1f0eea46643c5810d232204d41a38fdc821b00447858103020a3d547c581a1290e12b4803403988e6116c2098038821700447858f8b03ba387c00190051b96402c242867c820f0044785849300063d540ff808f020e114c2be83510ee21fbc5e68b53200d041e7aa808f03fe00447858003200a11641a8859d01df00049ed901a811f0044785810303c200dc0018c5f0f2243bc8b08b3f02690226229842308ca02248028ebd0eea1ddc3b9808101b2462c3d780ef011e3e2a077c0111e16124c001810511ee0f2485488e91eaa0684a59408f80223c2c047821d0a921a5427c850d0167317c7aa408fa00e01640088f0b000600048068d0d040601dc3be911705d63d5410c8f06811b121400088b081130044785845308ca15f475e407789f213fc03494871ea901ce081831880d313fc400401f80223c2c0018221042e08747aa8fa11f16075c3034013944647f4238401180022a2c70f900700e6402c2399005003e00442ce80030026288c8fe88ae803f00442ce800303aa01a475e804903de07b47d08f8b03fa4014039900b01ce08cc3d687691446387c0d5801e80d301a480240738b6a0042038d01105e23ff2034c06901ae03640388e1e80d3004400080691eaa2a2c0ea859d0006) (ReplayFast.packedGroup 6 0x5a054cf7f0029029e36586d309b6222a052c3390f95028e37086e71ad902367f48ff0803f1bfc00f400b8e8e002c341932281132d245718b5704e62fd2043d4870c3a4af200fc37d09fa0e4a005c00b010e027c00f81cd20520b0c15f88a91f5a525200fc55305861392005c4370112152421f8743003e1ab418f8aeb0d66088c4cb945f0c320e2ca5780150016000200fc08d087610dc044809104b222a404f939d08da0afc25b8fad0b0e007a048c2e9013e023e16188a8811b022421d8437004a00641a08ef5132e3aec15f809915410226163822508ce1534043809909ba4c4c258801e810f40a423482bf1f5901de329818280e352646c784f680df160c9d24069941217ca033d48b1db9018e0b680150672248c35f405d8996099a02ac4b5228d014e36e945b0fba2612020c16d1ce500f6024811103da052201bc2950001000e0018ae6806b392c159902c80673ce4725401385023f32008c325050a39cc14d8013074a00bc7f18393064a0a1414d8e730026382c94183a5005e133435d8011275100be1898aa4802306047f1862d129200441734013853639cc9418e0b002600bc0c08a4916462bcc86f85d916220e9c6be8b1f12421c24266889f114e2f94360884110b22c5c03285cf163a230413385571d2a41d2017c29b050a00ba009c29b2506382c14280130a4600be31a83931fe5004e384889f1e6a50b498a4011802206cc70840118bf611dc0718e551fc9002645f80088017002c66f400d9dee5142005d34320d5000e32c865315c90006000800b1f42293c01740019b3e00040058fa103aa043475e900b005e000c0718012800700348048033200e484c401876f0002002c7d081d5021a3af401780111e16000c8898013a496387a000c033005e401c0058fa1001a40240088f0b000600d4805800121ba387c214803101c6043a000c00b1f4200bc10980010b3a439c01a900b0026387a01ac00b1f4216dc0058fa1005e084c000819d0489004e00690090006004c8024033806613e40058fa1005e084c006900900060004033819d022e006408d8595048a3e2c80685550b6e46cc29c8429140d00ce27c800b1f4200bc109800d20120044785800303aa00cc70f8031033a017408b8f8b006a16b42db900d201610a4104853901c64b2a01ac00b1f420004125403389f2002c7d08193005f401c0058fa100023d54019802f09fe40340d7859503aa493c0058fa11d7a052c086402f806600bc0088f0b1eaa040c0069009200e0f6c23c805900163e8404280350f22203c3b98b53085e14d431b803d201a14e47c5804103aa07ac75e80370116036c048874f1ffa0b64127942a8083002c7d0821103a2006486d403d9eaa00d43c89161006600447858103000600048c88fdd007a01040ea92a88083002c7d082170002515201fc399189900d67aa80111e16000c0b288e9145a0d2c7c59377200500ce0088f0b1c3e00c40178f5502060034804900707b611e40058fa100064014a0d811d0066403427c82170b5a00d480585b11bda14d45a988110fea079201ac00b1f42085c006900908f2000c51180e30eca1dbc72a87ef10562c2446f947b0ca214d47069010806700fc94687ff100643bc3b780a9222d00be019900b08a6002c7d085b7005e12ea019c00d1bb24022005d005001601a475e80352016167c00690090006004c020400ba00a003480480111e16002c75e84590afa1dcc0319006801700cc03880350406003480480111e16401c02a83570016462c029941a801701c40088f0b200a00fc01a8203001a4024001805506ae46643b4806f2426002c70f401f8b6a007c261406380e20034804803508f6080c042805900aa1df2019c033001a402480283d9006a004478580031f1614e416987a30f4e462c40a850308a611641f58ebd0b02387c475924f11ce3d5442180ef11d100ce0088f0b200a00fc01a800d2012000c0198f8b020a075c29c808f026d00ce2da8071001a402480283d900223c2c01f803508f6080c04280330976114c803805900aa466c3be918b0fea1dcc1fc857d28363af4029c8eb00ee02ca019d005001a40240088f0b000600cc10c8f550206023475e808700223c2c0818071001a402401a847b0406021400187fd09fe401a019c07100223c2c802803f001a402401a847b04060214001806300663af404380891c3e014c8cd8769147102260198088810f037c020403380e240140069009006a11ec101808500223c2c06c81e108b200cc0434063806a089c006801100c6028c9a584f70d9e13540fc88eb0e7e1aac3a188dd0c9a00541e9406383aa387ca0d8062814706dc802800d2012000c05184b11b8a3af422c81070342283a051c00d000212f46e2846a811f10741694071811e01c470f90070017002c01a407180c2506c8028035200e000c0088f0b007e02ac037876505d60034804847b0002395452d85fb1eaa028c7fe80a500e2122435781de80e3404432d900f00e231ea052c00d201208649ab8112811f02ac0088f0b200a00fc00690090006023c70f90072836043a047c08f1eaa028c7fe81a10c01028e00082ef05e2400c8d89010811f00447858c5f0146387c0478088814743bc3b580ab00223c2c802803f0006018451c40718d6a1a9c0384063801a402401a847b0406004478580030002))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec28c9317038e06fc53885150a25044628a8111022700f43a4411192ae04fc0a38519001a044419094af24220e243a187470d5a1acc08e80151cd20b14089864c823b0e2456782e114a5044e45482c71896111c93181d301822f0c908845e8223255c0f682e9028e04fc09e88a90e86146408e8be8807b1d040b98519007a04441718cf8822305cc0a5800d02a204440a3813f04ed00f60b985190e82052c00681510222135401e931d058a22a409f89b5173e044a01ec14b02e6146400681510222135427b8147027e00f409e88a882e739340a8c2c702971cf40068015001a447c28c893b223e1cfc28c87410dee003426a839102963504a44841102a2417448884f700f2117a0a5d11f029605cc39f87410dee13545f584bb26ea3d0c556813f1202074c1cd898c82e7447c39f8741029612ec07e80a10a41052e88f873f0a321d0400684d52912104437b815107221a1482e4149a16a219c39186f11b5d04f612c82e881632da488f40ad8716337c44a8ad7006e3092043c2591151003637f800d09aa097410c824c801b14640068956809318d41f3400d801a006c0588219009246d417482bf008a051c28a80870a2e1bfca978f2d1d3a11b411085fd046500360438517040a1bfc26a82090a2a50f4056813d04c222a409f8f11001a54743988748801b1bfc26a8205287a02c410c82610bc6182c45485150a2e13e41c98247001a1adc108413d840a50f4043851707263fe2056c205287a021c05684011ff102b6102943d0bb64f92043c0ad02e602c437f84d5010e04f46b58353029104f69ef82d6810f0814a1e80ad046205cc10c80b1010e23d40a4857700920afc174851502ea145c058850d02962dc409e84310f8a51843a483751fae2baa09ecdc1097604f20a5c04905d205d40588353288e27145774087840a50f40b9821901621bfc26a8369235a0294a2f808727be344463180d70c36378c0a589e4815b08c428a81730a2e081405886ff09aa051ca1e818f046a0ba49ef93e50726064401f80ac846b082401e8393046a0e7417183750f76224c55e42359126498a119c3e70e9108c6118814702e6086428b820509aa063c31842318a2e02c41188f5d06a62dc488f42318a1a35ac10c85170162370431a42198a3208c426a84f70dfe081426a86670c8e05cca1e85d71db6175428b811d19fa28d208ec2530292013408e42058a2e1b4411985f31d6e086428a833d06760ce4058824f0c660ecc10282570e921614a6a823484af1ca4226848d0469093e11986d10be60ce4122c73f046f02ac72642338a2e086428a833d06760ce436880b10dfe1354119851909ee46a46078393046e09143bd889327ca294c55e423389aa08cc19d824da7360a22119c33901620cec26a82d709ed086628c8233067a0cec19c86d1016213541268957115205248198f4308760862122c6310d4a0d8211bc4bb0c6a0bec3c28245046d093626a809f09ee01348da424592ce49ac3488f7a846f18ac3354235867a3dec32b42338a2a146419c80b10466033469442338496030c69442318a2e0e4a058c0b106720cec19e8957046208cc11a88a90a2a110c28b823700f2482c8ee8bfa846f08dc11880b106760cf411a8957115214640a484d5088e086417281f4846f135411880b1067a255c19d8235115214640a48517088e08642218515046608241c9823684873b140fa4237867206441748095097a2fea0c8c2e303ea06443254235846202c419d833d0da240cc4544233989622a428c8df1061108c64ab80b10672051c726422196e21acc123886d07263eea10cc33d06720a745b181d28413493c4fc9174827b104483140b18a2e146405885151bf502c6a1e85c5027a146428a85170bbe174c2f088a9009a01140a382470c6202c209ec13d0b8a145c07640b187264f945298720801b145c00c80270a321454123897d02e60cf426a86ff01da0e4c6c08b65267e3e8c058800d0c1608245b8886d1f750826111897d041224d42c68748842709ec5aa40ed82e60cf401286ff01da5472108d0631c923da47dd861120b1082617480991d7508162ea903283fb0efc72641fb82da39320f7c1f91c9907ae16180be83d31c3c5968d6c83cb030c8f541e185862b4c50241df84f217b20eec6fd12e507661578fea83af28dc24c8a3a839f0e945c041cba7f62e1a0ddcb371b1106c68f2846c826f04dc738412b887e3de49974129825204ac0978a328353128467741a58dba1c0c4538859113a42d499e909317ba15843b686650cc61b142d041659a0207e206bc0d71f5d018e0b28062834706840d841998dba26120c9c4d507c9064610a8c1c83070cf44cd4167891629f2051c6db014505962d785ce800f1a0400341638df6180a0afc6cb0a8900ee01488c8807300ec01c415b97762e020accae11859054e2e393f8829f1d7440e886328620fb42de8a18824f20bc42081268297300478f81cb057e271406941378b7e196445a88b71172217c435875d213237d4209869a826b1cf4385411d80924baa08bc2b30001044e37b952e822353fc6bc410fa3ca50a2086c31315a1042e2db8d40820f354c4eb4101a49e1d3403f40ef872615ba076c39307e9037606e80ec81c73f547e584151c1d037e3298b4681af002c87540b98cb22cc4427869a81671c6c7da40ab8c52) (q (ReplayFast.packedGroup 6 0x37842098775157a1fd41fd81a11ed209b40818750829f1beca3c4145830237140d58ed32762232c7944139a6a2426a094c3d3122a337a090c04b210a304c07d85b50a4102be05791e2823f10e460c864c810b0b0c67d40838ba21a2415187e0800b24bc4d58121023e25e40428129113e21c4002897f266605d44ba40058252227c43888410272047c4bc8005010602140c78339058e3a644ba8dc705862594981897125e225b44af8cfb213d04e649789ab000a05cc00a411f823e05144b68139125d051613489cb0009047e0a78975030e25b4002811f028a23ca0c3d3fb26a24c0a0bac92f02e70e7c163894c829f24bc1cf894d058e26aa09cc279120d04a63848005800a0486479811f874e24ba002c97b0e8a0012088c32f1e7d020636a839d1a22047c2734005800a26ac4974005831e0644002873d1be20444681808082231d0c06083b6810304440c880050e7a1d0c6f88083010204847568f4303ee0b1c15f89e506a63abc7548e4f02520f445a891671d4a377c74d871f09fe26a2094c08301024e34751927f034e26e2090c191000a37c4163839b1b521c346884005822202040428139058e3a040df8191000a155c3a1873d0b2e05cc24389591dd212744bc40058272021404081111dd60b1c39e80050e86147c0c882f5029e05d44b440058e7a04440c88199039e02040c38005058e0db4227844d02520f84067848d137225fc9c68bd703e20e6c21e86ef12e242ac0908a1d143e04bc0e241cf858e1ca20ccc111030e1cf40cc89b903f106660888081010a3a041cc8ed9037e0b1c0c887430331061e0c88111010a020409c8e8107320b1c0df8ed90e86061c39e81998102021470a85971dda3bac38f814f138d061e0888e810e8606442068399038606fc15f82c3058e0e6c062873d030e3b840a389c90f81061e0408085003a061c45d89710d163b7c1538ebe830f02140408e81081a3ae430a81790b223a7c7758a1d030e48446e1413983220664067873d09160b1c2278bd703221d0c4b4813912b10666163844c832304440c781c7268e0b1c74081f505860afc0e7894503a626e40cc873d032106660e38e81057e073c9a381c71d0207d416182bf128a074c8748b0d0331074e5f18141088243b20e7c1c703ea1cf421b8be30322066410b8ea1228e034a0ccc1c703ea4d1c5f7854f27261b4c1748ddd0739064628b81f511c6085c3ec41118e7a1d0c088414f810602144e089b1132a053c9828517102e25bc4cc4175810a05d44c587d5132104464b48979014204440c7c94d073e24ba088c2c712b225d4088897e82eb020c042808125f6044440b930d135d05ce041898f136e26ec4e0828d1359053e04180850102271c4d889a925f64c248eb413992fe25e4042808125f6044440b883f134104a627b934b09b2113a090cec11de217fc771411d8252275a088c08501024cb497d408d8e022da400a806d011a002458f8111001201b415886df023a214c58a411d8aae2da400a811d0242498c54f8b3282431c1444f88a5114e217c40c880910b2106c83a411d8bca1e1439f8709114a053c73941118012019458b8b6900da0054380808d81622d1403cc4db09ae136416282c70c8222a2036c065002a01b403c8c81182231b419986df093216943838c9d113e229440c814f08ba3a1c650407980ca396463585a3116501b6032812111663262021c5bb1fa200aa018d137114e21642b09405113a20e484987b705ee1b642828199227e1d841ff8812801300240b993ee8013295c088817502e60b642f28701017e002428c806d003a177c47893c100ca0e44046804f0b8a1fb425d8079074a00c402189b5296e278203cc519023a01e422f408d85b20e9489b889f16f2425498a885f1b4901b616c80bf02ea01b40a38a0280db05d44ab8008806344dc4538859074a2e049a78b7e801305cc0ba82d9017e063c38083a5038a1edc1d6800900620e743698339263a01941c8814321f500c616c8175074a2e040b980bf031e0b22004c2d902ea0e945c08173017e063c0e2859109d20ea47b982cd02860604255864f0f6e0eb416c80311c8e06bc46b800903f100c679387b7075a12ac1d286d905b2179401881390f1a1dac0c881f91f7244c403682750119064611391b8831f135c4788169263a29c20bac17305b241d479a93150db23e6c3814173874a04440e78709114e2164452875d0e3a0ea416c90df125e24ac31b817316f21cfc5c48377076226cc546950505e2527c114822f05b61e0c524887e82e70b645888709114e2164452875d00ca1be439f83bf1e3e2e2416681c302a2124c08941518d3610ac2d0411388ce11b404e8c4a82230b6499140b1801a02c4075c4d509ee03ac16385190222135498e813f01d6044c28b8253011e00a40ba851500f2003400a818f03ea02540b98dc127b605420b9c01518fa0e440b981910d62224a0c8c3910ead063e00a808f005205d403c89b9241605420bacf43291237c4a7a8c4b0449044e28a8517022505ce37d88bb107505461c884d081d700f400683cb0a2a146408884d5263a01e428b803d001a0e443a4825324c603ac9d68d5b16da013ca6c8c270b7e227c42f9431093e0ebc14540eba07a38fc20c90410d62411203cc07922ea03ac0fa41118a2e04420a5c01516d504760a3813f1176) (ReplayFast.packedGroup 6 0x74c0d8932313961c0472f8523016e4c5406d91ab05420bec2db89508363020c71180531396074c94e40839c46014c2e886fd0672018c7c189cb03620efc04191e5260e11b400387411d0a2fac2c941b180a6174403185f31c461c0406d8e5f0e91018e0d881fb0dfa014c040802f1c46174419c86d5098e1c2444f882f0e022c641d38b5d148627740318c5b047e2d7c4a841fb81021c2444f882f03e32c5c58c8b1b160e2c520d8c0530102388c38081b113961d240e9c15f01064c1a0d8c6fd00a6020471185d106724a7404185f7216e4b940e9930681b71c0406d80b681031c0461586fd0ba206640298339058639fc0f885c30bee02041de83bb067e06c2040c3390102479423541f18dfa17440298339058e066436a8701139609fc73f91e503e214a4384889f10823a3c0fd81b718d631c463c90a118d907c601789cb23ca1c2444f882f0e0207f402d8e930a5207741c981f103ba1c040d689a683fb00bc4e591e50dfa17440cc8053067209fc384889f105e1c040f881fd13263d4402c94ee83fb1bf419c8e7f0daa0e6429481fb83ee07d48f090e283e30e9c535894f1c5d07762da845e80a7073c02941d38ba2043c1ee4053805e0e7c61b802f00a61c2444f882f073e317461d8b07186906966ca83ee80a72c444e5827f005e1c2444f87cf04d233ec2e886fd0daa1b4c196940f09ed00be0d2802f13961c042918393235616d422f8b76805f00bc3808d8c805f00bc39f8b88805f014c0d289cb0dfa1c04017874117022f3c57981d30e12229c42c88a50eba07f40a841d384fe33ec5a240539c462e240178741034a272c37e8b8100a63d3c0ee405395ee014c0e941dd8ba23adc67d8f811afe073a0e9ccf315f1073e0fd8b10838b46ac2fb41a5834a170a0afc67f0ba20ce41df815f213d06f65c087090e0239340ea892b17ca060429641a58ba21bf438488a50eba227c41787010e8e1d040d283ad17121a840e981c5037a07741b181f0837b1c2444f882f0e8e1d040d283ad03a6071444e90b5058e06f40e78bb9228507160e28b8883a71d1c3a081a517120eb40e9816d040a2e1c78791c6840b05b45a141d38e8206941d6874703a62e242e886fd0e1222943ae820503bb077485c864f1566300c5814205971251ac5c341d3834a0d8c3a386a10e02174437e81d303e3036c6df41d386c60dd43a3870102da1f5c0e9805b1b8a52ac17441d38a5e16e40da41c5970e3c3c0e741a58e82069483a81a5038a4c8c35f8b10838b1d1c5c48709113a42d444f884116fe074c5be41a5834a1d1c5c487410e12227485a889f108220bc0e281cf03e22e9c0e98ba883e31c2444f882f0e8206940e281cf0e8e2e2444e90b5108207c45da8bc723f631ba0f8c1d3176e2c1c5ca41d38ad22cf45f686c3214d073e5e98bc517662c1c5d141c58ba206640d286fd039e06f64e5827f0ba206643a086fd0e1222943ae8e7f067a272c13f8747171239340e281bd14f200aa0e2cb8713b6498c0e08b78834b174437e81a5038a06640b68e4d039f0ce478280291cfd07160d281a7a646018c58841a58e8206945dc8b8c834b1d045c687471712174437e8709113a42d49de84ab170e193c998897305460a840d28b430e12227485a93bd170e2f5416741a582da0b3c19c808083371c0400841998502272a0c8c7eb02e500be16c802f0e822e0438488a50eba1a8c2509314800b00140d2418f800a1d8a0c4c0050761061e0028d72830b00143fe4175800a251a05ec005017905ce002878282df00148d1410d800a4552083c00522ad02de4e593150dfa0c9419c837d075a4afc2e890b9020a02dc262410599d6043459540db9c1618d41929315020a036c0b941058c6a272c70540db8c1e0a8c150828f0dfa0e541a5826923be016c1418d1d08be012c696818501b6041c0b788d326620b7c78380fb0209041e22f8175020d041642581b51b9a0dd43b8903f0fc64b4a06dc0db0c1e507437e8104830b1c2445287c3057220ca0bac1890216212a082c2f106720e541a58481082a05d41ba83991ec204140c28b0e82eb001422f8d2106960dfc81e8a4f128e212a0b9c05b09890556298800d0a65051613789c2820b3e447c784151be503d6828914b20b103ce2ba83ed1749037607b919118b5036638e8074811701ac2108af1100901d639e8cc280e70e1402cc195033607e2022c741011900e66328b1c805b01140798fbb01ea40ac07b906301aa3714769905900b211cc039807d235620dc0168ff31e5241442798aab05ba055401c89ef157a0374188887a80e7011403a80f31f7603d46e281a11ed207fc0a2902b1da60b6416e91e31fe501160028dc51da601fc86a9191030201147f98f290116419c82c847f00e61dd40d081af1ed236dc7dd810309fe036430f8dcd0ffa40ac16c82eb0645022e82c807f1b8a43540228105011605cc83181af1e5e464a082cf29035e0552045d05921aa4144016801900fe371476983d7035e3eec06c808b1f2a08740e88dc90a6a417c23c845914f610b2045c0051b8a3b4c03f90d5003641440228f2902e6418c0d78fbb01b20f5c8c88ff3005a060408281a123263da422991a101160d2c3b890bf27a241149c3800080e706048c581a100e63da20b9c00520a20f5c02c90d5008a3ca48c88ff3005a01fc6e28ed308b6))) (q (ReplayFast.packedGroup 6 0x21c44208b81170e39645d486f12756193c2ab92ef28e908c6384889f105e0d6c1188c8d224a0d1c43241678e8229b439f82211d320efc38488a710b222943ae889f0f0a059c11a8ca1105e217ca3894391af508d6102942d046a32620b3c74114da1cfc11087851d320efc38488a710b222943ae889f040a059c66a823589420542119d07f18ba39641ac42178e82085c86f423198e250b465c4221988e1c24452875d18ba41fc72c822104d2228c1ac42218e12227c42f81cb27f6474210bc7010e8205520d9c0a10c7d00b60d9802c840b1d043768e5683fb4f6481341b18be21f5a0b3cd6f024e32620a5c03f0295053e12980ad9c9a00fe01f81a50d424f9201fc03f0e8e1cfc05685910016069499b814f02ce154c0e681b10da21b2433b85f8836307340d285f50e5e0fba0a7c747266e13bc7bc4129857e034a056c1a50e861cfc0a78017042d00fe0d2803f015a17cc2ea81291f460fba094c1a50bf102b60d28baf015a1a8415440ad834a02b42fc41258d1a4d92056c1a5002a1a841408225175e0b943a1838b19be04a41f781251f3e02b435589e682530694397403f834a00fc2f94125839a3e6201fc6c90baa00fc6c985d10d9e0afc14881250e86447a092c015014a13d44e540a983662ac201fc73f044a02a43a188cf034a2ebc01f85f90e8e0492054c5d10d9e089439f81a5175e1d1c3c087430a9a02a457586b902523dfc07882e9007e0492094c015025102a63c080c1077a02a4094d0ab0251069639f80ab846e08a40fe85f104fe0a043a381a503620ce452c8e7f046602ac1b388db1e0902ae3a381fd045206940d883390be20a0413f8a590466139410280ab044208c411a8abf090e117c6354235845218a43a38dc10a5108c635882308467059c55f8224846308c484688948463247c2a64205a322247c112854c836308a431193e50c520054311838b0409069631193e5045218a41198235046203140fe85f1050209fc19c8a59044208a422687470c520e64092c27f0a5214c467d81b1024a069211ac1fd0c5209fc055945f0462030421882810be20ce452c874715ea14a2118c623044207f405593e5045218a43a3908d0462033c5e1844d015a0ef40e480a511b60fba118c62327ca08a4314823104670e2c00a8205840a0002118c6b103fa08a43a385f1050209fc19c8a590b22089415f80d30d4a1242114c2c7048908864b081fc843b074c55240d78016035c1128d11086a265c9ff89be840b081456742179422447a102ccdf052a30820fec629139608f488f4145863a0e4a040c2c30ba20ce4040819914b102e605c8205193a3cd41088ca303e2174404089cb03322dec13f839f18720ce40a241f183e2328410b8c81017208446518709114a1d7444f88711e6a326c717821d19320ddc5bd839f187207f41638ca5193e3a644e992f2843b2dec0f88ca1017208446518709114a1d741a5895b073e31743a08ca503fa2cec34d83cd09560bbc0748475041e06420fecf3503e2328432981fc842f3cd410b821d1935085e5bd839f187238bc0f88ca10422328c38488a50eba227c42f8f35114609a49fd81fc84231cf43a28ca518ba3cd40f88b7b19422b046368c990422326c13c855d03f90846102919d1939081679a81f11942084432882048423317479a8211194a085c9df88b510e20b1c64f81f11726328210bc2c7193e08841778216844307c465082110c86329210bc0b906960e540f88ca1042232941638c9f0b8e18f443788b921ca083c1da87eb10e2221c4ad869b02e703a423a8172832306441da42118e7a328c36d873d194607c465082e7042e2dec0f88ca1073e30e41638dc7193d02e60fd8ca30e8a07c465081fb194630441088c9d0dd231b464c84a118ba02e464a82290aae338c11840b998da07c46508c990942088464d81fb1946084464e80b9046108a67178c6d03e2328464c84a103f6328c1088c9d274a325c11482318e7a3292114c55b29bd08866088211193a1ba463681f119420884640849b0452329434e8ce31156155c1188c990352156c64a8c97274a38ba118c211193a30441188295158108c61108c810422327463681f1194208a46528a9b111221ac60886e90cb207ec65182990a363252114c1fb20e5088679a821d82da38ba10bcd851631084610881fb1945084679a919d19361d1464c873d194a0844102c205193d084660886e518da07c465084a10b822cbc3298d672222155c2b08c9708464b1464a41fb802a07ec5bd41fd858e327a0f8c73f1e6a1d1c6528c990422155c2ad8c9703e209a40fe8c9b05022dec1cf8c391c3638b20f8c747193232941088561192a156c64b85570e86328c10b81f11396326a0f8c1f1194a35c464f8743194632748a287db113d085e5e08b710b763e1c3d88aea84231d0c6518ca503e212ac6b88205858e31720fec1fd0e86328a0fec1f1149232720f8c73f16f607c464f81fb98ba0b1c85941f1994a2dec7118c9b0b821d0c0f88e5b194507c613c8ac083a723145b040ad802a02b20d8c4d9248d02de3a3801081071c04017808300160042041c02f0e12227c41781f1050a2dc474c8709113e4a0c42f83a501e617bca068abd01122aa473c8aa6805f00bc1d2805280c742dc97284e680a7014c2e886fd06721b54031808500a6018c4e58e230106) (q (ReplayFast.packedGroup 6 0x8c03a81011972077c11b410183e2330c03a81a913ea2b140808cbb16fe008c28b80230e8632fc03b83e904220e9458e816d190a2a6c4038ab680eb01dc0808cbb0046329c20280750b3a1c74700859120ad06a60118745196e040465d8743197e01dc011851f0e7a06a46534101804604048ce8cb88203008c11a8023020206f63a28cb6820301dc01180d919861674250821d194e38042c886e3037a441429b82110c9e32f42928ac516fe008c379807713ea01ac04583ed190a4b4408094690e36391a10ecac50046087411bc5170421087603b802301b2330c5bf82790aba32f434b8e2b073e00e610e8038846b1d0c65f4231a36e4d7c23042178e86008a0f8c71d00ea008e0f88cc30e7e008a0f8cd5904e2008c58e82170c6e00fc0f8422f81420afc19c93fd19ee04f40df83bd23e907c66608709113e21c410b8857197632e410b8cc10e12227c438885f00460fa4027913503e22d34642421787d2085c660871d00461d1c00b8b1d001232e2110c0a105822f7c0a5874702a9085e10b8cbd043b0b1c61e4217873e2dfa106c2c7007d008e1068cbd0046088465f4023843a33041f4821705b2083400a8cc30046282402942219982083400a8709113a42d4452875d06961b645ff93bd26b24a2c5bf839f05de083c4b183b50fd605ca10ec21719820834384889f10e2217c1f48c71197232f476b91351909085e5bf8cbf042e330c6388039198243f41d287411681085e1068cbf19822d3c01c8bfe841b4be4163827083f70ce47bf839d059606fc06941e1893601da0eac3f100ed073e19c87e681933f0c2e984d51a1603220e6d04f1c8e105482b41bd8abe01d20d4c1a9198500e601c8cbe81d303a411785a6834b135c077c00d09ee3d3c0d285d518b203ba0d2c339213e2d9a0cac3390df2021436a4043877e0ce43a08679073a010c8f1418b993227345c041679136354207cc0f9049104e681f8077207a104c20a9041249a38fa079c1231d1501de079873d01e604e48ce8076827331d455e8b7718fe4c5493182c702ce04e463c416781e61d0c1638c7b0a2231e20afc9311b5101de63b8e8f0316057c0b3807718f1059e079874502cd05be43984cb15fd059e0c584bb18f6059c079816f02be17ec0c583f30d16419438b90a280ef31ec0ca931502da01dc63a419582de31fa0c5c74301e505be39e80f282cf31ac24e8c7281e703cc0afd263058e4c52079c15f01e63a3a0afcc7d02be1c2444f885f0bca1e140c58d1725b64fea079cc7d02be1c2444f887118f21704931827d02de31f40af8709113e21c463c88571736217ca1b86d9114a1d745c780f328a6059a0b7c15f18fa31e42e086d924562af20b3c04f18f5057e63c8e8f24c631f40af816718ea00fc00a8709114a1d740cf816f0329067e4e5828104fe0b6403180530baa00820cacc7d02be059c63a803f18f634240b68cf5093a26244e582810d360fcc0ca8c6f005e30a4a2d9103211231c20cac1d501d61c24299818117c905be63e815f02ce31d401f8c7b02da272c14091370ca6227c45284ab10e21d742ab928b1c360f8c67890c519fd059e7488e8282bf2ddc63a8c7d27a600547478c7d0e12227485a8c790e8e31ec3a089cb04fe0a0463f92630db24d64a088339075a31dc770826f005d04b6329812c82a3493c90881f88297050c7e740538332018c37c803d1396014c13f8633130e1cbc69e40698c6601a2096c8730de102760d292950295025e10684ff02dd018e011809700c604b4384889f10be41e4a1c8e8e80c7018c04e412d804638ba031c097002a018c380812d02a20efc19c93e5003d05460118e4c825b1d0404b90df0046081404b873f002a018c72683bf06721fc478f93e51eb20b0c052819f070a07340ca867713062dc400e81e1012102760118a74812f008c5ac40738ba61c045b3406380462d6403180230e82005486f80811c99018e0118a75004638bc384889f285a1e12021c09d210a3f44235930f1dcd008e011873f00862f24380801107160054a5780010eb60ac484a82951065010e0318023002a2c440b682c500860a943ad8701071600043a0873f03aa07ec02b89cb04d201cc0ad821d0dbe1c1c4538859114a1d7444f87cf065e0d246238359025e0622039cb6100db0e7c60540638e82008c036907e8087008c00a82c11621008e39f80730e02010c163801100e61d049878e99058e3c7c19c83bf0e0208142e988bd0046272c0af93d7003e018a011c5d3067220f41df82050cf2047c0698097019624c40118c0517b1010e02181cf18ba010c3a0812d04d21c24452875d1622228c623412d8e12227c42f815b20fe2c442f580a10259010e1ac874102ce056c03982050e12229c42c88a50eba311c24e89b32a0a2a340a88557044e0c341e283c7276609641728043150d059e4e5823280e71cfc05c816714da05b410b818103aa1d040398e99188e0d641108a0b037901ce0b38a6d02da085c0c081d500e61d040ad835904422dfc5c38b0b16ed01ce1df807284431c241cf88a710b222943ae815b188e0d644a5818880e7059c53689cb04fe085c3a08205067202043f8930f05ca0a9c039416794da1c244538859114a1d7444f88410e82081439f8221077e3c7c74c81b702ce08c46978cc502a2127464442318e8202e41188709113e) (ReplayFast.packedGroup 6 0x1c0405b4009831a018c83a93231e6a2c4404680091c4a437c38483391cb2407401185cf162d06369918b110bca003c0de90df031a13549e085e10bbe15920ded323162209ac0118741037906360469323162206340f88251004507c6712808d162206f48179012837b41d40de9136839b1d1c73941bd837a4c8c588808d1c4a02fc38483391cde156c11683ad03ce06341ce84c70dfe070c98e8e7a837b2c442f28515031a08b419c800e83530fac03b41859aa2348c0b38b0082f3009457a40d781ae08ba0bac49d1e3e06dc5e680231d3229d206fc1751936037c06a8a7481bf0034655873d00ee336466284a101bd05d666a80ef81de32820afc6f9032a0efc50480a481df0b0c67d815f058633ec077415f875608649c685250e3215ba042c339010a427a0abd04f209614e47c74133823e1d0c5be81331956057c6578cb11586426c42e886702ae144465a415f82be0632099c18d0266057e1638fb0826732c40998ca9195e047c03b919d195a171c8b2865127d2221a0abc73d023d04ce3a2811f96fa44545be811f026632ac0b681568267047c0af889f10e22df41d28b1b073e44d461d82c7195d047e0af88a50eba227c03b8b7d1966047c4f98c8302ea050c0348179196a04cc65582930e7e32c41cf849b18761a8c0ca842482672df40998ac282f332cc0ba811f13e6057c4538859114a202444f881910be01dc0bc8cab0836148c65441798e3a32cc0ba806902be22943ae8077002e00bc6588a9b195905d603b8b7d196602e40318cb51cf20e9465581391635057e3848cb282732df4659839f187608341638cb1195e0054a08802f1959047e09c811f195504e60af8b7d073e30ec0c0802f195a2df4384889f10e21c041d28b1b058e0e4c6578a6f0271047e380811e82bf0604057411f823e2df209cc857196901c64d98377151a120c1788070823f32cc09c8caf0e12227c42f811f27f504e61d28b1b058e3b52099c279073e30ec42f93fb074a32bc1638b1a823f09e456140d5867202fc05087490df23a640af407b9ba60d940bc404b8d9e12ca022c0ab008a286c02280af034202ac022919101aa1c046e28069015e012c38488a51012229c42c80e50926016c000807b030201dc0d5852909f2341c099841308e63ecc7b09021020607fc08f4133a0463ed47b18ecd05da040c0ff8185092a36aa072c06100ee107c0d081ab01ca493468340e580b6000403d81810a5213e49268fb7204e3d9407282ed020607fc0c28dc508fe3b442d08daa809702ac1cf924d0095047e1768184809702bc0d581a10156011c86d859d00b601ec0c0806900c601dc68391911b8a03547038139009640848118413204d012e0258fb71eca19b46c1404b8002015c025841308e63ecc7b0834f02e9012e8248fb51ec63b34a5a8be0808b01a405c807708be07740d4800f002a01142e9804b023e2912025c70100d214a400780ab002a01141348709113e03a409985d3015e01dc025884a8353011403b845f03ba12ea025c123030201dc1138f75036a37dc80f845f039a0dcc10183a5119634b402584bf1ba9052e24d83eb23f62c1c0a593d51ced052e1f5914c824304bc074c317149502be055870100d20e448d5807703ba14ca034c06916d1027607a807680d302ac022800f0e0201dc03480af0a46050c25d83ab013a478a057c069008a1c0403b8391015e12ec3cd883708bd02be05582590e020e440558077015e261c02381dc815f02bc055939b050502be380807723520e3c0ee80eb0a6101a600780ab008a1c0403487c707161c040078045015600540748a09023e05b403b92e5021e02bc85b845f17d6130c52289e90186052c0908a870a6229c478d40e980ee148c02a8393275e0772055c9cb001d01160228014813b011c0de4045801e4a54022806301563f62022c00f0e0201dc022809d002a174c4e580e90352510c8f141a9a16e4d2c8f18047035206f61c5845e83531a9c285933081d3003c04e89cb23ca3d0204ec00f252a0052022c00f0e020272007c08b011a2da4022874101d209ac4ed870100ee022c5b48045011a03a4291874104d60f2c1c890f323524114724800f00d6384a074c077011602e41f8808d008a1d040748b690e02019442a8c930352147459c8c8283531d041c8852f0af20f2c1d7903c81d31b6436f8c22808b01dc0458023008a018c05c9471106a229c89b90af18450116045808d00ee0194022851525760fb49ee8703113e217c074404581162da402281430e020e440468147028616d403b845f23560822022c08b011a148c045802316d20054022807909ed0116046851527ba1c0c44e8839008a0aec0468515031a0ac449f907481d3245c2f740d9a696008a045c015250601d6163907e80e326cca8280e90406041a01cc44513a1008e0118cbb00ea30540d494af006e2b12011c039233a008a01cc039004601dc10b8cbf094206f201cc023046a32e401c8ca700460364661807700e21494108855f037901c601189f5011608441f48075182a329c4fa815d00e22b1403b806b071204068d48de4811701dc1f88b7f01162b1201cccb9004603646618077020208441f886a9197a1a5c5628b7f04f20e7c01c8fe083bf117c03b407580ea06a638c802282032dfc1f480eb226501d601181bd035227d45628b7f00ee)))) (q (q (ReplayFast.packedGroup 6 0x67c51e400d972e002401f8acd05b2000c0438063156624741d380910e1205b445288a715b21d7442c807117c9000e04380030ac201445cb8009058e00fc566809900ee12849cf8adb15ba00340344003972e002402882c7226e227485a803f159a026438e84ab277a000c56d808500d102660288b97058e027c0048099139609a40439137114e2164452875d00a21b645cb803f159a02c448c8b8715aa3f1c0c440b18db2021c89b889d216a01445cb8009007e2b3432e8099114a1d7416c9097277a4a2c9ac8bff121a159c25282ef020d027e0048099010e44dc452875d00a22e5c1d38aa7058e00fc5c39097159902660439137113a42d4452875d00a20b645cb8099074e23fc04f802300160b1c566818f170d027e89b88a710b2227c420882f17310266004805102da021c89b88a710b2227485a889f108220bc5cb839511da0264011855b1ede421c7be92f529b64d3c8a1847d0f4a081c17b80e701790266004805102da23b489b889d216a22943ae82d9172e002c1638acd031e28fa028cb97010e1674028809900461a0c6ab4099810e156c0288a99172e0e542ce913725ea1edc255889f114e124c23b83ad05ee210442c934f01ce080423384230a7614fc26981b90f4a02f454e88ec80a32e5c1ca8087013244dc44f889d114e20bc42090b510b20144011855b23a6421c7be8f6f25ea536c9a787b70f4a081c23e845505ee039c48680bc80a300244e58a99172e014451840998012272c54c8b97013e28cc0288023013201da028c1c700a1027e54c80770132008c547800913961c745cb80870b3a01a426b8cf306721bfc0b48d568133021c004859d0e02471497a8acd04a6075a048c063148102363808c5b0f8e01dc0178633028a03d2043cac70e8e2b3441982d90e822e5c1638709113a42d4452875d12062b440c78aca80a312e48f14043808605aa004cac9000b00240028b430e12227c42f8051000a2dc413481ce800b02340028709010e024426b8023001201e444f8871113a135426380990b8203fa04cd3f3170e0d1409986dd0fbd0236384889f10be023400240918bca003c04384f70e0201440488b71010e050c1c980990e8e16d403b91a90bfa0bea04cc009012201445b880870e0200345a240918e12227c42f800504d202362f7804f87da01da018c4450a0100160488051010e1c0400480b1000a06f400a8709113e2294450885f108200c49fd812d04d22dc46498f1f1d3206dc01193c90c9e385c2ab9127190500c602881bd191900160288009012200145b8870904d2227c42f93fb058e3232002c051191e021c00480eb0122027c0288747009e023464381331926322c19c90930132197c6438955004600c4002409f80a21cfc647409989ae05a2048c35900a30144043c0770e12227ca1680b880cb03f455640518012076c09e81270e12227c0048051155a09a415f80f306d50146004812b024e1c2444f806504d20dac0918051269613dc7cf84db013e021a032c009027a019419c812b0e12227c43885e50e020ba404f80990586261c57a8a8b0396024462c81c902aa12bc0d99078839701dc1849381035a03d40e5845e83b70b8c235846d090a16d46c540fda91216d407e86b7076d072e358862a8367119c21192f2827b04ac03b81270e12227c00481b303b6072c1cf8c5501d604f462883f11811072e0e581db0256299c09341db824e0e9c0328709113e21c42e0800910be17a403b94390366076c531800d14c9076e1cf812683671c2444f882f00ee38740d9812b024e217c0ed812306aa0e7c9a58c5083b7072c384889f0256049c438800906d60e7c09e913514c1072e1d381268367049c1cf812700ca1c2444f81cb02460dac13c80090366003455c81e70396048c0938709113e17041b58023113a1b7426781da83cf049c384889f0396048c1b5827902562aea0e5c127039609e40d9812b09ee2aec2e0812704f20194004800d1572131c0938709113a1b740edc3450fbd072e0048709113e049c09581b303b6217c0e541db8142076c0288f9e83b70284091836b04d246d40148f9e83671c2444f882f00ee008ca38812b024e21c40048c51226a3862095c1bd0bca0024093812b0e12227c13481db12fa0dac09181b31c99076e1629429013e0a22095c1db0012332409541db8012076c5a186b72911076e0048aad1685073e9fd907883974fec52a413d84f22aea093c127039604ae0de8e4c824f072c00485e5024e1d1c66482c11d1601348f341278012072c05080650e12227c3808b81027a1c743a48bdf058e073c62e8bfd024e131c0118bc10255073e0048701044104f600481cb00ca1c2444f87010f26008c093813d0e9208845e2413d9702002405081cb0bca018c163873f0c822e246648077051243f4186813c83972e1c0e78b89066e2e340ed8b8700ca1c244528009039e2e249e4864f1702227c42f81cb04d221c42e085e900ee43f418682e901324bcc211846721b2385c72641cf8e7e076c0328709113e21c45c380090b8217a40e7800b1c99073e3808b810e12008c7268339238e283480e8e6f0ab61bf471783ad03ce073c2638fdf0725076e384889f10e22e1c00485c10bd222940ed87471711076e3a0875d03b6471a0dec2c700110636471802280ab01540fd84af0872119a004c0090bca) (q (ReplayFast.packedGroup 6 0x443a38709113e210419c80050086193421182cd14b20114885804b140622a4297800d0471012e01f800f06721c0400386310076002400288f1088634447e0880b06ce419a022c851073a008c4058b9c808700ec004803f001e1c040088747050a0ce40038631000a193c33981fb00820eb44288bd91f0a2dd440584ab01123fea020c005079a336201fc03b000e002438085d3002e2d9a01dc03f2646001c0048701007608a4319403b80124a5401f402f953601da006c423087e008c4058924800f001c002808b001a0ce4022400d800e010c0cd802f0086003400380090e8e1bf42ec86d529ba1cfc21184c70e12227c420800500823e0c01d40418dfa176436a873f098e1c2402080830a8100be00485d90086003437e86d50e12227c42080070e0201440258f83005e004401184c71ad25372025c051001a00242ec86fd0daa131c384889f1082001c0028063009619bca6e8d9b084600ee01d802280a31d1c025c043000e066a022c005000e41fa021c009000e001403a4041914e216444e90b5113e21040028023101614ec21194dd25a2193c4948d871a6626cc6d0403b901614ea017c00700120014380880b0e7e18d4a2e400d8012003401d85d91f7a008ca83806322a21bf436a84c70e12227c4178007000a0104163802f014218fc091815b224a099c6a7402f80c6227485a889f10820014017404180120034003800520fe015453a403b8012176400395071f7a1bf436a84c70e0200ec05b8005224500ee00485d90046018c3848007000a099c66c400d801a001c028400d80121764a83800c805f2a0c509815a801b00241638233000f00340178009000e176428e801580ee1c040e2839303b9001e00492950012003401785d9139600541408007148e3ef2003c00713960054023828100360024006802f0dfa388c2ec802300764f042648bd0807712ec03b8709113e20bc004800300c60c9424b8d5d020a47ec02e8c86802b001c4e58009001a388c8f189cb005e01dc38488a710b2227c4208fc30bb21c04040821904fe0fbc0ad804b206600ec51384230046155c955940515261682003c009001a00bc2ec800703320b147e188a9189640ca003c009001a00bc0228063000e1bf4711801501b622346df8f5f18d234fc0b88fc11bbd00563808393002a0024006802f1f86010419c833b02263932020c041001a1c04021932280830024006802f008a272c2ec8fbd00461bf436a84c71c460c9400a806300ee1c246df815b09fa099ca0181052322125a00ac009202a0024006802f008a018c7118fc3000e1ee426180f1002a043c865802304d201040618a4517d61c0406e849300ee1c2445287c30006289c369912d035a01c41478dbf056e010c08281d125ea1734539407180120034017804500c6176415e864f0e0213f41d683cf079a010c8e3404583260322020c009001a00bc7e18e23000e1ee426180f1002a1c0437e806301b636fc44690cb0a6631a40b886d3268100562ec82e9182e0fba006ce2300121c04055807700d202bc031800d0e122294453880910b20e2c0228b81171212842d3822701ca117c25d80bb004647145c6400d801202ac71180af00ee1c041c580690e12227c4178819008a2e2403185fb0c6e147461481dd008e37148648b7b08da052c5bc400980121c0400682530012005400680ad21bd0026004929d002b01040068009002a01c4043808113b5021e00480410e8e1c2444f887119ce33ac5c98ce080e301040049074808301c4020932280e301047268015001a010489b800901022832020c6d9001a1d1c02089cb04d201c400a8077010e2e2462380ef01023f1c89b889f10e2023469b88571a69023689b889f105e2c1c4ff851d0265021e00a8087226e22943ae94110382322c5bc80810685021e00a9137114a1d745c3839f191a2a6c66d8c450103021404040718082073489b88a50eba000c03b8087164a070458b4041800601040388087985e2f2a038c041001a05b40388003226e227485a8087277a4bda043c087002a0d2c011856d0ad61c4c5ff892115e60c54188839f0321021e89b889d216a1b649ac8712808300343a3804080e3069c006c03f0012001466c86d9001a0054384889d216a22943ae834b000a000c669896b19aa2ffc9459359277a0c4410781730fd60ed4002907a801b1d1c0064051800a4a0a006c015001201440068071010e1c2419c889d216a024404680230d7e071c1d69335204902460028cd8811b2284002855b045a46bc29e808d01d634942138d64811b35242138d1e810f005419c80d680a3001457e400980a200243a08071800a3312028c73f0e8200540318051007a00bc0048701010e056a028d32300120054031870100a228240ca80bf1cbe40da028c74102b5002639f8063001200f400a8051005e1c04046808700e2311a043c1a527ca057a038c709114a1d748de8071073e2de48ac8b8480e3310c8ac8c3680a3018c0048015000a1cfc5c18051073e3102028ccd319aa00f4655859d09d205d406f8c88807f001453a400d800a41fa004c59d21bd000e4198003058e2e5a001c009172e000c043859d0e0200fc0068069010a4f940288aed0df20efc0cf81a50149014600680690e1222943ae8b970012021403b803f159a000c043859d0e0245945578ae9074e) (ReplayFast.packedGroup 6 0x7e13f808b054e007c1c5800d006e00ba021c27f041a050c009874102da0b1c018807501160a9c00f800f8716003400780370085007e37c8339077e1fc41c2801f16260b9402c40758e8201d419c8e17107a1a1a03ac3290716003415284bb00ea46440fe400f87160004045808d0b8e00dc49c800e8227109c022807925562114025881d10f1004e163816d02261d04018820d0292004c21380d1018a121c09b808b0212464403a8e6d20fa03e48454013858e00c40a484271e9e05b40898741041a004c04d8095098201d483e81a900f203ac4c38b4480270524163816d02261d041068013028905260b6803c80273d3c3a0838b02920ce478f8f2d0212070c009829682930e2c1c983bf1e5a3e3414b4145897622520a1c039058e00c406b8f1f025a036c06e87310e5a1cac1ce82bf0da60cb436880d301ca025421181f729d217dc091808b04d20d242e387cc825b035c073800700461b3c1f0812c827b04e40a98871110e011434f804a826f155c2c781370273194402241378b8e549c099412d87de17da073c0d701cd04ae0df8ec71e85049e163873f057e37c411288c729123a847a14111933e3d0a020c04100860084088803e8243375c07c8f22823f4c64447928a8227122c076410f8076194c01041079c0e233c26140f581ea418a082c487052d01de210807681ff104c03b40fd892a01da07cc41500ed03d620b807680d701ac03b40f3894201da078c40500ed03be29a859a81db14d422640e98a6a113a011c54f0045039e2a8802281cb154c01140e38af6008a06fc57f004503762c5802281b7162401140d7838e008a064c4e3004502fe26e8022817b22ec0b140a789aa029a05dc5c70dc2054c21384cb10e64dfc8c6915a80171cfc3a3800a816f01b4345862b213902c609b8076815f038c03b40ad84ba0932055c5850045025e038815680df126403b40699bf2055a031c05500c6008c04b839900de02b40fa4063858e025c3a380690e3a14d402a800b00c5025e1cc806f012d01a60378399012e01a41cc806f01560154056c2c7072e0b0c1cc83030746251404a809b204a023c73f822301a6122c46d40ab83ea0152034c055058e1d1c39f800b00d1025e7a1805480df085404b806f0e7e2dba037c215012e0c7c190808701a60efc1d6874701f20b1c106809f0062002c056822f0056012c05c803d0462047c0378062812f021c04b8393012e02ac1cc938b00a902ae3a3809700aa085404a93cc812f025c05581de815b0bfc1a640ab842a1d1c0d794a2812f1d1c10a80fb049606bc18182150e8e03ec12480ab0e7e08343df8fad14ee034c1e8846f0696025c163800a812f01c4810904920a6413c72082f1149e21240708f611e42040c04b40ab842a1cfc990400b81d602ac043800b0b2208946f840ab81d6053c04f803d009604cc018807707da0954442802281532694011400380060612052c00302cd027e0018cd68133000c5004093800607a2048c0030291023600181588117000c66f40898006249a043c00316d5020e0018aa28103000c1d040798006328a03ac003082101ce00184ea80e3000c416406d80061e5a034c00318a5019e00186c680c7000c512405d8006382a02ac003223d014e0018d4280a3000c6b0404b80063332022c00319d1010e0018c248083000c5d8403f8006349a01ec003192100ee0018d388073000c5c5403180063392017c003184100ae0018cec8043000c69d4017800635b200ac003186500460018d54801f000c618400d80062b3a004c05b0151001e5f78022800b135c01140038006001c01d800f0e0205ac0024007800a00242e980068007000c0068c5c800f148c00a4003802e1c24452875d000a004401d816d001e0034003800316f2315c01789da80071c2444f8005139609a400680030242246a001c00d00061c2444f87cf0076001400889cb04d2003c17280170d2e09fc0cc8701134e048c09d83490616276c1968fcd0271005e00680170e8e311a00bc0050076003c3808021002e2e22010c005001a00ec0078701073e008400b8c668043000c384889f00220014006803b139609a40ad80e90246048448d827f0012174c0cc800f00ba008c93a802b0aae00e425585990c9e019a001c00727ca1c041c580010006008414a800d00da074a010c005000e00ec380838b001e00341e594d914564112002c005001a41fa008c00d1621003e0068b1100c601a401d874100c600f4380800f0d9e2d12007c701007600243a08063007a14c4006800f0282026c32082c100623f3a007c0090076018c39f800f000e1c0431986f90e8200f40018531005a050c008807924f500469f287bb05c60592007c2d90e02174c029400d8012003439f80070e020b1c0398010801b0024163803f001e0ce43808007001a1b249f28021003e3e947a84021807e003c003803b001200342f093e50bbe1b3c38080110e8e0a1431880032216010c7348021030603b4297400d8076002401f800f0e02004419c8007001a00649f280450c9e19d4339804103f60eb40608093003e2eac0a08fce808b00fc0078339000e00ec00693e500121c040088747050a1c2444f88410c62000c002864d0846010c428839d003e008c4df880b036e24542a18d628087006c88584e10eb244743dd400d8076002401f800f0e02))) (q (q (ReplayFast.packedGroup 6 0x1d0406b800f013e1cfc0058557002a051c0b2400d8006001c00586370e7e1d0406a4007801a0e640038f43000600341e183c10026032c0694013800e3d0c05081f700061d044dc813b0282023c21a846a800f000c006873100061d04001800b0c6e00e439f800f0026005c06b802301ce001c064808f089612e4270875914a226e200bc09f007a109c022804b0172132c1fb8879103621844188913068e13c2009c00f013e002c01c80eb0152007c025855902650036007809f0016000c39f82bf001a0b84171874100ca005c00985570052008400a80d68043000c0068741057e0b8c1708065002e004c01485570e7e003c04f800b002a0082014c5570016000c01c800f013e03ac00f80d70043036c1214017801a0b8403280030e7e1d04007800b0c6e00e436686f50dee0e7404580d70022010c0104013801a0b84032800300261cea006c003001a2ab401486f7002e02841618f431fa20e6c4988ee08053000c0148017802e5222014caad00061d0405082c31e863f441cd8ee11c9e24c45a28204802f1d0439f80fb076d003615f800b000600e4007809f0026003400b802101ae0e74369832d0046039406d80dd0846034c979809510e60ba40fb87d104d2503a010c73f00421cec37a81390115008604f8557003f1704017803d02660cbc21386eb1e65005e39f80eb0e824bbc2ab80ab002b00f405c83f702250036007809f0016170431e887310c200e484d800c8027003c04f800b0b82193c31e8871110e000c39f8741009601141bb803c8023000c3a0800f013e002c2e0863d10ee211c0db80d7009600f48eb90a1006d002e16380308007002c00885150006035c00a80110016145400180d7037e06dc3a3800f013e0b1c01885c10c2e00a443b886f108e22e485e803f00422fb401d40118006035c1638031057e0044007809f0b82000c06b81bf036e002c3a3807900ea098c9bf803d08460cfc6a24011899602e2001c00b0e8e003c04f80130006517c1ce82c7065a00c42e08111005221cc41880170a2a16e400881f2802f024c43a8015899e04ca008c12300f2132c01540038016005400185b31e85000e0058015003e003c04f82c7006217043a385570026004426382c30052261c43b8003108e406401e40118016005400f800f013e0b1c01885c10e8e088c2ab83ad0026005c01380531b6200e40c18029013221cc43788311172010435e84cb0e4a0042020c003025e00ae278803c803f16b4270401780161d1c0078015058e088c39c8557075a004c04f801700562d441e886cd0da20c1c310801f006100ae01885c11286022c03680290e4e21cc04188612131005e0058015058e00c41118557075a004c3a3800f013e145407788cf128602dc0368727011100561d6801300161d1c007809f0056005c28a931d0a4602640888053058e00c400a804f004200ec02080b11286022a00ac00b0e8e00ac00b8523263a003c0888053002a004c31b805906720d74467805080b318dc04f8b51128601b48604053827e05e200bc00b0222005c005800f00261d1c04f82c700621704943802880a303b40ab40298c7a4fcc0874017801e01c200ac3ad0026002c00780c1019e08ec1de821f04363d0c2708015175a023c60d813f0722025a00ac00b09c23d0c0098747001e00a401380150a2a02f4038862b058e03b473e40159e86004c007809f002a44a40a8809907220104027948c802b0b1c007809f0062170400980670126002c3a3803900a218f45df8873002e2d6c00a405180ea00c2015c3ad00161d1c00786cb0d9e0b1c15f82c3005603040678bdb04760ef410d812b09c2235408a8d2b00b100ae16380310d9e1b2c1d6801300161d1c007809f0c2e00ac02884df09b20164029864f021e029431083f700d1014e04f80310b8218f4439886f10c222e4860808300e62fb401f8b4d00a50166018809f011601b40518091177e21740418b0480a3004c163800b0c2e00ac00782c300a2026c04785b9217501460fa81f7047e2354038839302ad00ae1f080e88027002c01581f5047e004c0c68023017e14ba009c00b005607d40288241002501461ce82bf0da63aac07180228057002c04d80950056038c06f81288057001c01180c9011d004e00580e30cf5002e007809f058e00c400580d700561d2403181eb28be0e7415f86d30d9a1b4407280230846155c99d92f3011621bc0178d2b11721b949a2400b858e004c028802b001e027c018805900c6002c04284270079021601c945f0b824bcc017816f0171016602286970e9101463a481b7024e00f4015800f013e0b1c01885c100a2211443793f280a3109c9928f0d214201440758c988027049c3a4400f801e05ac009800f041a0b1c018816d00b101d602286530055016601e804500564d4c09981e1023e14540d48078803f022c036803d0b8e00ac5d080bb0266145405c4013801e083406b812d0e92037c07185b303ea0254094400f8e8208340b682c70286004c00f800f1c2e010c084808a8087193c01885c70c7a01140258877007a04f440f8427061a368c97d4037817203ac099400f803e08340a1874102da0b1c0188109011642ac007401f8e824c3c140827f041a050c3a082c7006205b402180c501da007c2e880370672021452c8528806f0e2c01e804b084e011424e84bb20b9) (ReplayFast.packedGroup 6 0x42dc05394e3263a4fc2009cfb51f7213fc7a64011802e33ac0998017002203c466e4011826600342b0852b002e415c4f6891f01b22a2c015400d8a56001400b800b00b200342e981c527ca260443e81df17d6079403d83cf00d1003609980170d1600d466380f120b50016668800d144228bc51480f10ac2275c82b852b001601644f68013000a00f414880ad1c863fb4000400d99b214ac6688ac90266331403580f10ac2415c4f6803d1c85002e00b800d0016012c031801117d605dc012925503ca4c5c001803b054a00fc00e944d00ed004601d81de801700fc0068041001600ec032801d00222fac0bf8119005e041c9bc8b511a9a4112008c03b001d002e006800b060e00bc346400b8082019401d800d00420154005860b002252ec5f581de8023514436a80cd023205fa005c00d008206740cb806526f200ec0f9800b003e003a005c00d0082008402a802f00a200ec0128019004e046408d93650daa1744828801100150086010800c808300340bd802702fa44ac00c8025019a00bc0928e4c8077068c006402984563bfa00dc003009600a2006c03b0036005c006801500822b1c0118043008e12ec0228ccb03c2321a021c0431995011e624803f295e0072021c325050a0dbc59a8fe28083005401d8ac7002a00ec006804313ed00ee006801500762ad400b8c1f01e601146f481e5008627ac01f802d008d00ee0068015008202e40018051026600ec026815d00d6040201dc051002e00544eb803b1599010600d80150082015c4eb803f002e2b34079804517d6012c099802f15a237b42b0906680af005c026803f00ae03cc022802d1bd207940234057802e008c02f8cd4809b005c4ff80f3008a52cc6f481e5007e011e724923520560ad44d18ff28083005c0068041159a010e0c0803f2352010a020c181002e005401dc0f3008a52cc6a0803f0f3900de01f8e488037005400b801b006e2b1a00dc015005e00dc56680f3008a041c0f282ab007e00546f4801b000241147b491491c9240aca7682f30416042c07081810f7900de00a801b00f200ec155401b80360034019c1ab035e37140fc401ba352003600a801b000601441238081001a493c41b860100fe46ac03e94b3007a014c0b080c30182031400c8045298a0a5c34b873f05563be43f48e070002297c039805701fa40d460382f3055e4c8c16c810c801b020400d8051002a091c01980c30556005c006806f03be01046f4951b128248d402685f100ba5332006c01700360144040803301860aac00080c1002a091c3ca89d70c7200743178e53075613dc00681df016a23f47594033802e020400a801b00a2091c0198795215600cc01b805113ae020c00e862f0756078c0ef80b50a96130a019c051048e011c0ef80411bd2130c24480332a35020600d8015002e52bc01180808107275c01f8a5281030144029824700de1e544eb8079807e0072037c05300a2091c44b81df008237a44a0951a80a70144123924f106e01fc03e94b3007a030400c8045298a3be4236806e808f014447a82a50077030c06884c303bd00de02884bb053e011200dc01720de00dc00a803b1fb6005c0238053003606ac01c80451bd201e40f282aa806b00d46674079a46a250402e81b0807303cc735401b807600540238053006e006c01c8001008a03cc4f88b8080a701542e880530fae3ca2023c03b0046048c00a80370036000401c804501e62e0464c813114bd00e600a8037002e243c54881b4806f00547ed8017048e00a402380170052053401b89e11cca00e46eb801701e601146f48f13295e045a00dc01505560aa40618e89003638a203bc14d048e0474a8d8efe80773f6c01f803b16f62e0c02fc1d520a100ee00a8017007600fc53a805f005a048c0da890f03bd017e05c83a70fa60cbc52e403b848e00a401d8047831603cc02294b300be011a01dc14d007638f405c807583aa3c82039d03d01fe40fa005c00b1c7d01c639b8212806b06ec32c8d90806708ac0008035006617fca39406f8a0e01bc0798a84802322ac0ea8d5a800f0044003406d826a001a034cc3f000d019ea88800680cb149c00340638a36001a02ec711000d0166379800680ab1bbc00340538c4a001a028c525000d013e38c80068097147c00340499a32344a022c045000d011e7cb89e0808b1c54831404380d63922020c007015e1c6c05983df01f23eca01fc715000d00f641b80d88077001c3a285dc80530c040144037806e00e6a598f211e4a03fc791403780d6375a018c1d500ee4d34402402f8e7a001a015d0d903bd00a612380c71aed008e8ce800680430aac15480cd004a05fa00fcbeb121e242a007c00f20b1007682c92351bd2003a00bc743000d00563a280068027033489d4007800e0152008c3870139003e07a8e48801b0484790400ba07a03e481f40038a2e015428b80eb0102145c0014007810e000e02e80030e7e001c3a0800d05863c7c06b800b001e027c008864f1c2e155c00a8013013607b457a4013801e027c001873f0016001c37c83391e3e035c00687410022193c70b8557002a03ac16181c3077e004c00e8987066a2c9c1c64013800e000c1df82c31dc2003478f80d7067220f4005873f001e027c3a080110c9e385c2ab801501d6004c08280470091004e00380031e3e0034008864f1c2e)) (q (ReplayFast.packedGroup 4 0x4b5489e9403206a46440ec400d8006005c0028051001227f40d5802300ea3352004c039008900160228017000a0032003c00300460114003800d0342005c0058009002200e40074011a95623e417e80668013002c02c8be90011003e6e28161002e2b340228007001a06bc0d581a1001e002c1a58fe31e263ea47618f570e6e4b62007c017159a37140d781ab0342060400782e900e1003e005834b1e123d4c7fa8f9d020607fc23b82f1030d003600b80530a55001e00b80058072006a001c00b000a000c0258017001a001c92793af15f643e402d80f711b22d9402294a50656006c079818b1a35001e0038036801b001c01b800d007e0014025924f0006012400b80050096000c0a6800f1e52275400885d300d9004600280170036012c00189cf03162754079825f03aa02e2006c00500961804002804b249e000c00582e922a252946899322800f001c07c803f20a1001e01f9058800b002c0028007000a002c02c81a1001a00146e281ab119a07ba003c03f000d003e12385470051001600b852b000a1794008862f001e46a402940118a56002c0f28beb00b201ec03483cf001b0ce49f28380800b001400b8133001a14ac00880f3008a042c25d8beb03ca343c03d8ded08a2004c00c8a7f0cb208aa00cc00b00b228248c7816d27ae) (ReplayFast.packedGroup 2 0x13c0178015007e0274000803323510006001802314ea005c000849300a601840188e2e8003000c0118017000a014400489fd001a000454a813117e1000600b800500a200244fe800703aa00044ef8b80800306bc0d0804b0006005c0058011159a00b4307800100ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43082 : (runProg 6 (evenMask 217) (s43082,get4 s43082 0) p43082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h85 h90 h96 h98 h99 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s43082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7586 u52 52),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R (R Z4836 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,(R Z5413 u90 90),Z1770,Z1770⟩,⟨Z2633,Z6782,Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R Z7809 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z4995 u100 100),Z909,Z909⟩,⟨(R u7 Z1996 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z6886,Z2863,Z2863⟩⟩,⟨⟨Z387,(R Z4131 u84 84),Z387,Z387⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5205 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2208,(R Z5684 u100 100),Z2208,Z2208⟩,⟨Z3071,(R Z7074 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z546,(R Z4474 u100 100),Z546,Z546⟩,⟨Z1391,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1391,Z1391⟩,⟨Z2433,Z5836,Z2433,Z2433⟩,⟨Z3386,Z7294,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R (R Z7689 u28 28) u98 98),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z4870,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5441 u32 32) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2665 u99 99),Z6809,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z293,Z3860,Z7847,Z293⟩,⟨Z958,(R Z5070 u84 84),Z958,Z958⟩,⟨Z2047,(R (R Z5614 u32 32) u96 96),Z2047,Z2047⟩,⟨(R (R Z2903 u52 52) u64 64),Z6916,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4201 u32 32) u96 96),Z436,Z436⟩,⟨Z1224,(R (R Z5241 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u108 Z2280 108),Z5714,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7129 u28 28) u98 98),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4607,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5361 u90 90) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5861,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3443,(R Z7413 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7736 u28 28),(R u1 Z45 1)⟩,⟨Z799,(R Z4920 u84 84),Z799,Z799⟩,⟨Z1908,(R (R Z5515 u32 32) u96 96),Z1908,Z1908⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R Z6840 u28 28) u98 98),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3903 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1053 85),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2080,(R (R Z5630 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2945 57),Z6968,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z477,Z4330,Z477,Z477⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5755,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7164,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z629,Z4671,Z629,Z629⟩,⟨Z1594,(R Z5379 u90 90),Z1594,Z1594⟩,⟨(R u57 Z2512 57),(R Z6724 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3508,(R Z7454 u99 99),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3778,(R Z7760 u28 28),Z141⟩,⟨(R u65 Z851 65),(R (R Z4966 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5575,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2838,(R Z6862 u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 Z1103 85),(R Z5176 u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u121 Z2125 121),(R (R Z5646 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z7017 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,(R (R Z4434 u32 32) u96 96),Z514,Z514⟩,⟨Z1370,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1370,Z1370⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3339,(R (R Z7249 u28 28) u98 98),Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R (R Z4786 u32 32) u90 90) u96 96),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5397 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z6746 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3603,(R Z7499 u52 52),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R Z4842 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5417 u90 90),Z1787,Z1787⟩,⟨Z2640,(R Z6786 u99 99),Z2640,Z2640⟩⟩,⟨⟨Z268,Z3828,(R (R Z7817 u52 52) u98 98),Z268⟩,⟨(R (R Z914 u84 84) u90 90),Z5016,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5602 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,(R Z6891 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4142 u84 84) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2219 108),(R Z5692 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7085 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R Z4509 u100 100),Z557,Z557⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5349 u32 32) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2441,Z5843,Z2441,Z2441⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R Z7694 u28 28),(R u65 Z33 65)⟩,⟨Z765,Z4883,Z765,Z765⟩,⟨Z1885,Z5480,Z1885,Z1885⟩,⟨Z2703,Z6813,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z967 u84 84),(R (R Z5078 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2053,(R (R Z5618 u32 32) u96 96),Z2053,Z2053⟩,⟨Z2911,(R Z6925 u99 99),Z2911,Z2911⟩⟩,⟨⟨Z452,Z4242,Z452,Z452⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5245 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5729,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u128 Z3242 128),(R (R Z7135 u28 28) u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u108 Z585 108),Z4619,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5365 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u108 Z2485 108),Z5866,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3469,(R Z7434 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,(R (R (R Z7741 u28 28) u98 98) u99 99),(R u65 Z66 65)⟩,⟨(R Z808 u96 96),(R Z4942 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1919 u69 69),(R (R Z5519 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u85 Z2761 85),(R (R Z6846 u28 28) u52 52),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1060 85),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u57 Z2086 57),(R (R Z5634 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6985 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u90 90),Z4366,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z5775,Z2336,Z2336⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7189,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z637,Z4736,Z637,Z637⟩,⟨(R Z1600 u96 96),(R Z5383 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2521 57),(R Z6729 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R Z7465 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z160,Z3786,(R Z7767 u28 28),Z160⟩,⟨Z864,(R (R (R Z4979 u32 32) u96 96) u100 100),Z864,Z864⟩,⟨(R (R Z1974 u110 110) u118 118),Z5586,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2849,(R (R Z6867 u52 52) u99 99),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),Z4042,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5186 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,(R (R Z5650 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7022,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R (R Z4443 u32 32) u96 96),Z519,Z519⟩,⟨Z1375,(R Z5320 u90 90),Z1375,Z1375⟩,⟨Z2413,Z5808,Z2413,Z2413⟩,⟨Z3353,(R (R Z7255 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z679,(R Z4798 u90 90),Z679,Z679⟩,⟨Z1715,(R Z5401 u90 90),Z1715,Z1715⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6757 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R Z7522 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z7596 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z733 71),Z4852,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R (R Z5433 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2648,Z6795,Z2648,Z2648⟩⟩,⟨⟨Z272,Z3833,(R Z7822 u99 99),Z272⟩,⟨Z921,Z5037,Z921,Z921⟩,⟨(R Z2024 u99 99),(R (R Z5606 u32 32) u96 96),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2875,Z6895,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z418 65),(R Z4154 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1189,(R (R Z5222 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2234,(R Z5701 u100 100),Z2234,Z2234⟩,⟨(R u108 Z3105 108),Z7106,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z573,Z4539,Z573,Z573⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5353 u90 90) u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2448,Z5847,Z2448,Z2448⟩,⟨Z3424,(R (R Z7355 u28 28) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R (R Z7705 u98 98) u99 99),(R u1 Z37 1)⟩,⟨(R Z779 u32 32),(R Z4904 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1895,Z5506,Z1895,Z1895⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6829 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z973,(R (R Z5085 u84 84) u90 90),Z973,Z973⟩,⟨Z2059,(R (R Z5622 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u128 Z2921 128),Z6935,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z459,(R (R Z4266 u90 90) u100 100),Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5256 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5741,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u128 Z3247 128),(R (R Z7150 u52 52) u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u108 Z591 108),Z4647,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1571,(R Z5371 u90 90),Z1571,Z1571⟩,⟨Z2489,Z5872,Z2489,Z2489⟩,⟨Z3473,(R Z7444 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R (R Z7746 u28 28) u52 52) u98 98),Z88⟩,⟨(R u1 Z814 1),(R Z4946 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),Z5547,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2826,Z6850,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u57 Z2099 57),(R (R Z5638 u32 32) u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),(R Z6996 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4422 u32 32) u96 96) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1361,Z5296,Z1361,Z1361⟩,⟨(R (R Z2345 u110 110) u125 125),Z5784,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3321,(R Z7200 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z647 u69 69),Z4746,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1604 u96 96),(R Z5388 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2535 121),Z6733,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7469 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3803,(R Z7777 u99 99),Z164⟩,⟨Z873,(R (R Z4983 u32 32) u96 96),Z873,Z873⟩,⟨(R u7 Z1981 7),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,Z6873,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4070 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5193 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5656 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7035,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,(R (R Z4451 u32 32) u96 96),Z529,Z529⟩,⟨Z1379,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1379,Z1379⟩,⟨Z2423,Z5820,Z2423,Z2423⟩,⟨Z3372,(R (R Z7270 u52 52) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4827 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,(R Z5405 u90 90),Z1726,Z1726⟩,⟨Z2590,Z6764,Z2590,Z2590⟩,⟨Z3632,(R Z7528 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7613 u99 99),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z4865,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R (R Z5437 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2661,Z6801,Z2661,Z2661⟩⟩,⟨⟨Z289,Z3840,(R (R Z7830 u52 52) u99 99),Z289⟩,⟨Z938,(R (R (R Z5060 u32 32) u84 84) u96 96),Z938,Z938⟩,⟨Z2041,(R (R Z5610 u32 32) u96 96),Z2041,Z2041⟩,⟨Z2888,Z6900,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R Z4173 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,(R (R Z5237 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 Z2272 108),(R Z5705 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u128 (R u108 Z3116 108) 128),(R Z7121 u99 99),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨Z577,Z4587,Z577,Z577⟩,⟨(R u85 Z1487 85),(R (R Z5357 u90 90) u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2452,Z5851,Z2452,Z2452⟩,⟨Z3430,(R (R Z7375 u52 52) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7713 u99 99),(R u1 Z41 1)⟩,⟨Z785,(R Z4911 u84 84),Z785,Z785⟩,⟨Z1900,(R (R Z5511 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5106 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2076,(R (R Z5626 u32 32) u96 96),Z2076,Z2076⟩,⟨(R Z2927 u118 118),Z6940,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z466,(R (R Z4317 u32 32) u96 96),Z466,Z466⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z5750,Z2310,Z2310⟩,⟨Z3257,(R Z7155 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z620,Z4662,Z620,Z620⟩,⟨(R Z1578 u32 32),(R Z5375 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u128 (R u108 Z2499 108) 128),Z6718,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z4950 u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨Z2830,(R Z6857 u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3998 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R Z5147 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R (R Z5642 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z7003,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,(R (R Z4427 u32 32) u96 96),Z499,Z499⟩,⟨(R Z1365 u28 28),Z5304,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z5793,Z2402,Z2402⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4758 u84 84),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5393 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z6740 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7480,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3818,(R (R (R Z7801 u52 52) u98 98) u99 99),(R Z189 u100 100)⟩,⟨Z879,(R (R Z4987 u32 32) u96 96),Z879,Z879⟩,⟨(R u7 Z1990 7),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,(R Z6881 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4094,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5200 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2189,(R Z5672 u100 100),Z2189,Z2189⟩,⟨(R u121 Z3057 121),(R Z7058 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z541,(R (R Z4459 u32 32) u96 96),Z541,Z541⟩,⟨Z1386,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1386,Z1386⟩,⟨Z2428,Z5830,Z2428,Z2428⟩,⟨Z3380,(R (R Z7276 u52 52) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4832 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1734,(R Z5409 u90 90),Z1734,Z1734⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6773,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3642,(R Z7547 u99 99),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R (R Z4837 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z5414 u90 90),Z1771,Z1771⟩,⟨(R Z2634 u52 52),(R Z6783 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R (R Z7810 u52 52) u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z5005,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,Z6887,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5207 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2209,(R Z5685 u100 100),Z2209,Z2209⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7075 u99 99),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4486 u100 100),Z547,Z547⟩,⟨Z1392,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1392,Z1392⟩,⟨Z2438,Z5837,Z2438,Z2438⟩,⟨Z3388,(R Z7297 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7690 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),Z4875,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R (R Z5442 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2693,(R Z6810 u98 98),Z2693,Z2693⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z7848 u52 52),(R Z294 u69 69)⟩,⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨Z2048,(R (R Z5615 u32 32) u96 96),Z2048,Z2048⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6922 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4202 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5242 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2281 108),Z5715,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7130 u28 28) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4610,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5362 u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5862,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3445,(R Z7415 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R Z7738 u28 28),(R u65 Z62 65)⟩,⟨(R Z805 u96 96),(R (R Z4924 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1909,(R (R Z5516 u32 32) u96 96),Z1909,Z1909⟩,⟨(R (R Z2745 u21 21) u61 61),(R (R Z6841 u28 28) u99 99),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3915,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 Z1054 85),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z2081 u100 100),(R (R Z5631 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2946 57),(R Z6982 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z479,Z4334,Z479,Z479⟩,⟨(R Z1282 u90 90),Z5287,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2321 u61 61),Z5759,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7166,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z631,Z4702,Z631,Z631⟩,⟨Z1595,(R Z5380 u90 90),Z1595,Z1595⟩,⟨(R u57 Z2515 57),Z6725,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,Z7456,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z155,Z3780,(R (R Z7761 u28 28) u52 52),Z155⟩,⟨(R u65 Z853 65),Z4969,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5582,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2842,(R Z6863 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1105 85),(R Z5182 u84 84),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u121 Z2126 121),(R (R Z5647 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z7019 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,(R (R Z4437 u32 32) u96 96),Z515,Z515⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨Z2408,Z5802,Z2408,Z2408⟩,⟨Z3341,(R (R Z7250 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z664 30),(R Z4793 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1704 65),(R Z5398 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6747,Z2556,Z2556⟩,⟨Z3606,(R Z7512 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R Z7592 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R Z4846 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z5418 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2643,Z6787,Z2643,Z2643⟩⟩,⟨⟨Z269,Z3829,(R Z7818 u99 99),Z269⟩,⟨(R Z915 u90 90),Z5018,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),(R (R Z5603 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2872,Z6892,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4143 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2221 108),(R Z5696 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u128 Z3102 128),(R Z7097 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4523,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2443,Z5844,Z2443,Z2443⟩,⟨Z3415,(R Z7322 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R Z7695 u28 28) u52 52),(R (R u65 Z34 65) u69 69)⟩,⟨Z771,Z4886,Z771,Z771⟩,⟨Z1888,Z5484,Z1888,Z1888⟩,⟨(R Z2713 u100 100),Z6815,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z968 u84 84),(R (R Z5080 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2054,(R (R Z5619 u32 32) u96 96),Z2054,Z2054⟩,⟨(R u128 Z2912 128),Z6926,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z453,(R (R (R Z4261 u32 32) u90 90) u96 96),Z453,Z453⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5730,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u128 Z3243 128),(R Z7136 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u108 Z587 108),Z4622,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5366 u90 90),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z5868,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3470,Z7435,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R (R Z7742 u28 28) u98 98),(R u65 Z67 65)⟩,⟨(R Z809 u96 96),(R Z4943 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1920 u69 69),(R (R Z5520 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u85 Z2764 85),(R Z6847 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z329 71),Z3947,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1064 85),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u57 Z2089 57),(R (R Z5635 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z488,(R (R Z4369 u32 32) u96 96),Z488,Z488⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨Z2339,Z5776,Z2339,Z2339⟩,⟨Z3317,Z7191,Z3317,Z3317⟩⟩,⟨⟨Z641,(R (R Z4738 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1601 u96 96),(R Z5384 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2522 57),Z6730,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R (R Z7466 u52 52) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z161,Z3787,(R (R Z7768 u28 28) u52 52),Z161⟩,⟨Z866,(R (R Z4980 u32 32) u96 96),Z866,Z866⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2850,(R Z6868 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),Z4046,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R Z5187 u84 84),Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5651 u32 32) u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7024,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z522,(R (R Z4445 u32 32) u96 96),Z522,Z522⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨Z2415,Z5815,Z2415,Z2415⟩,⟨Z3355,(R Z7256 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R Z4800 u32 32) u96 96),Z680,Z680⟩,⟨Z1723,(R Z5402 u90 90),Z1723,Z1723⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R (R Z7523 u28 28) u98 98),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R (R Z7605 u98 98) u99 99),(R u1 Z17 1)⟩,⟨(R u71 Z736 71),Z4856,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R (R Z5434 u32 32) u96 96),Z1819,Z1819⟩,⟨Z2652,(R Z6796 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z284,Z3835,(R Z7824 u99 99),Z284⟩,⟨Z924,Z5039,Z924,Z924⟩,⟨Z2030,(R (R Z5607 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2876,Z6896,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),(R Z4162 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,Z5229,Z1195,Z1195⟩,⟨(R Z2241 u99 99),(R Z5702 u100 100),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u108 Z3107 108),(R Z7118 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z574,Z4542,Z574,Z574⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5354 u90 90) u100 100),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2449,Z5848,Z2449,Z2449⟩,⟨Z3425,(R Z7359 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7707 u98 98),(R u1 Z38 1)⟩,⟨Z780,(R (R Z4905 u84 84) u90 90),Z780,Z780⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨(R (R Z2717 u84 84) u100 100),Z6830,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z976,(R (R Z5087 u84 84) u90 90),Z976,Z976⟩,⟨Z2070,(R (R Z5623 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u128 Z2922 128),(R Z6936 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z460,(R Z4286 u90 90),Z460,Z460⟩,⟨(R u57 Z1248 57),(R Z5257 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5742,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3254,(R Z7151 u98 98),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z592 108),Z4650,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1572,(R Z5372 u90 90),Z1572,Z1572⟩,⟨(R u128 Z2490 128),Z6713,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3475,(R (R Z7445 u28 28) u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R (R Z7747 u28 28) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z825 1),(R Z4947 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨Z2827,Z6851,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5137 u84 84) u100 100),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u57 Z2102 57),(R (R Z5639 u32 32) u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z492 u90 90),(R (R (R Z4423 u32 32) u96 96) u100 100),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1362 u28 28),Z5297,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5786,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3323,(R Z7205 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u69 69),Z4748,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1605,(R Z5389 u90 90),Z1605,Z1605⟩,⟨(R u121 Z2538 121),Z6735,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R Z7471 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z166,Z3805,(R (R Z7780 u52 52) u99 99),Z166⟩,⟨Z875,(R (R Z4984 u32 32) u96 96),Z875,Z875⟩,⟨(R u7 Z1984 7),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z6875,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4071 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5661 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7042,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,(R (R Z4453 u32 32) u96 96),Z535,Z535⟩,⟨Z1381,(R Z5334 u90 90),Z1381,Z1381⟩,⟨Z2425,Z5821,Z2425,Z2425⟩,⟨Z3373,(R Z7271 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4829 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1727,(R Z5406 u90 90),Z1727,Z1727⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6769 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3633,(R (R Z7529 u28 28) u52 52),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R (R Z7616 u52 52) u99 99),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z4867,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5438 u32 32) u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2662 u99 99),(R Z6804 u52 52),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z290,Z3854,(R Z7831 u99 99),Z290⟩,⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨Z2042,(R (R Z5611 u32 32) u96 96),Z2042,Z2042⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6901,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1206 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 Z2274 108),(R Z5706 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),Z7123,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z578,Z4594,Z578,Z578⟩,⟨(R u85 Z1490 85),(R (R Z5358 u90 90) u100 100),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2453,Z5852,Z2453,Z2453⟩,⟨Z3434,(R Z7378 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7716 u52 52) u99 99),(R u1 Z42 1)⟩,⟨Z788,(R Z4914 u84 84),Z788,Z788⟩,⟨Z1902,(R (R Z5512 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6834,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5111 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2077 u100 100),(R (R Z5627 u32 32) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2939 57),Z6945,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,(R (R Z4318 u32 32) u96 96),Z467,Z467⟩,⟨(R u121 Z1276 121),Z5267,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5752,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),(R (R Z7156 u52 52) u99 99),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z621,Z4663,Z621,Z621⟩,⟨Z1590,(R Z5376 u90 90),Z1590,Z1590⟩,⟨(R u128 Z2500 128),Z6720,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3503,(R (R Z7451 u28 28) u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R Z4951 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z5566,Z1937,Z1937⟩,⟨Z2832,(R Z6858 u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3999 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1087 30),(R Z5153 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2119 121),(R (R Z5643 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R (R Z7009 u98 98) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,(R (R Z4429 u32 32) u96 96),Z500,Z500⟩,⟨(R Z1366 u28 28),Z5308,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨Z3333,(R Z7240 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u30 Z655 30),(R Z4768 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),(R Z5394 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6741 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7482,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3821,(R (R Z7802 u98 98) u99 99),(R (R Z190 u84 84) u100 100)⟩,⟨Z882,(R (R Z4988 u32 32) u96 96),Z882,Z882⟩,⟨(R u7 Z1992 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z6883 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z369 71),Z4110,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5201 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5673 u100 100),Z2200,Z2200⟩,⟨(R u121 Z3058 121),(R Z7060 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z543,(R (R Z4463 u32 32) u96 96),Z543,Z543⟩,⟨Z1388,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2429,Z5832,Z2429,Z2429⟩,⟨Z3382,(R Z7277 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z705,(R (R Z4833 u32 32) u96 96),Z705,Z705⟩,⟨Z1735,(R Z5410 u90 90),Z1735,Z1735⟩,⟨Z2613,Z6774,Z2613,Z2613⟩,⟨Z3644,(R Z7564 u52 52),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R (R Z7589 u28 28) u98 98),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R Z4838 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5415 u90 90),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6784,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R Z7811 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z5009,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),(R (R Z5600 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,Z6888,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5209 u32 32) u96 96),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R Z2210 u44 44),(R Z5686 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7077,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4494 u100 100),Z548,Z548⟩,⟨Z1393,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1393,Z1393⟩,⟨Z2439,Z5841,Z2439,Z2439⟩,⟨Z3390,(R Z7299 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z754,Z4876,Z754,Z754⟩,⟨Z1877,Z5462,Z1877,Z1877⟩,⟨Z2694,(R Z6811 u99 99),Z2694,Z2694⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z7852 u52 52),(R Z295 u69 69)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2050,(R (R Z5616 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u128 Z2909 128),Z6923,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z443,(R (R Z4203 u32 32) u96 96),Z443,Z443⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5243 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2284 108),Z5719,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4614,Z583,Z583⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5363 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5864,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3446,(R Z7416 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R (R Z7739 u28 28) u52 52),(R u65 Z63 65)⟩,⟨Z806,(R Z4937 u90 90),Z806,Z806⟩,⟨Z1911,(R (R Z5517 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2757,(R Z6843 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3923 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1056 85),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z2082 u100 100),(R (R Z5632 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4342,Z481,Z481⟩,⟨(R u30 Z1293 30),Z5288,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2332,Z5761,Z2332,Z2332⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7175,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z632,Z4714,Z632,Z632⟩,⟨Z1597,(R Z5381 u90 90),Z1597,Z1597⟩,⟨(R u57 Z2516 57),Z6726,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,(R (R Z7461 u98 98) u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z158,Z3782,(R Z7762 u28 28),Z158⟩,⟨(R u85 (R u65 Z854 65) 85),Z4970,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨Z2843,(R Z6864 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),Z4030,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 Z1108 85),(R Z5183 u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u121 Z2128 121),(R (R Z5648 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R (R Z7020 u52 52) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z517,(R (R Z4439 u32 32) u96 96),Z517,Z517⟩,⟨Z1373,(R Z5318 u90 90),Z1373,Z1373⟩,⟨Z2409,Z5803,Z2409,Z2409⟩,⟨Z3351,(R Z7252 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z666 30),(R Z4794 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5399 u90 90),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2560,(R Z6754 u28 28),Z2560,Z2560⟩,⟨Z3608,(R Z7515 u99 99),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7594 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z4848 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1789,Z1789⟩,⟨Z2644,Z6788,Z2644,Z2644⟩⟩,⟨⟨Z270,Z3830,(R Z7820 u99 99),Z270⟩,⟨(R (R Z916 u84 84) u90 90),Z5020,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z5604 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2873,(R Z6893 u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z404 1),(R Z4145 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,Z5218,Z1182,Z1182⟩,⟨(R u108 Z2222 108),(R Z5698 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u128 (R u108 Z3103 108) 128),(R Z7099 u98 98),(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4526,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2444,Z5845,Z2444,Z2444⟩,⟨Z3417,(R Z7343 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7696 u28 28),Z35⟩,⟨Z773,Z4888,Z773,Z773⟩,⟨Z1893,Z5492,Z1893,Z1893⟩,⟨(R Z2714 u84 84),(R Z6816 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R (R Z5081 u84 84) u90 90),Z969,Z969⟩,⟨Z2055,(R (R Z5620 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u128 Z2913 128),Z6929,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z454,(R (R (R Z4262 u32 32) u90 90) u96 96),Z454,Z454⟩,⟨Z1235,(R Z5250 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2291 108),Z5736,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u128 Z3245 128),(R (R Z7145 u98 98) u99 99),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u108 Z588 108),Z4623,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1553,(R Z5369 u90 90),Z1553,Z1553⟩,⟨(R u108 Z2487 108),Z5869,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3471,(R Z7436 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7743 u28 28) u98 98),(R u65 Z69 65)⟩,⟨(R Z810 u96 96),(R Z4944 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1921 u69 69),(R Z5531 u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6848 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1067 85),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u57 Z2093 57),(R (R Z5636 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4371 u32 32) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨(R (R Z2342 u110 110) u125 125),Z5777,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3318,(R Z7192 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z644,Z4744,Z644,Z644⟩,⟨(R Z1602 u96 96),(R Z5386 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2524 57),Z6731,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z7467 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z162,Z3789,(R (R Z7769 u98 98) u99 99),Z162⟩,⟨Z868,(R (R Z4981 u32 32) u96 96),Z868,Z868⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z5588 u32 32) u96 96) u100 100),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z2851,Z6869,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),(R Z4049 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5189 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5652 u32 32) u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7026,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z523,(R (R Z4447 u32 32) u96 96),Z523,Z523⟩,⟨Z1377,(R Z5323 u90 90),Z1377,Z1377⟩,⟨Z2417,Z5816,Z2417,Z2417⟩,⟨Z3357,(R (R Z7265 u98 98) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R Z4813 u32 32) u96 96),Z683,Z683⟩,⟨Z1724,(R Z5403 u90 90),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R (R Z7524 u28 28) u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7607 u98 98),(R u1 Z18 1)⟩,⟨(R u71 Z739 71),Z4862,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,(R (R Z5435 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2657,(R Z6799 u99 99),Z2657,Z2657⟩⟩,⟨⟨Z287,Z3837,(R (R Z7825 u52 52) u99 99),Z287⟩,⟨Z926,Z5044,Z926,Z926⟩,⟨Z2035,(R (R Z5608 u32 32) u96 96),Z2035,Z2035⟩,⟨Z2877,Z6898,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z422 65),(R Z4166 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1201,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1201,Z1201⟩,⟨(R u108 Z2269 108),(R Z5703 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u128 (R u108 Z3114 108) 128),Z7119,(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨Z575,Z4551,Z575,Z575⟩,⟨Z1447,(R (R Z5355 u90 90) u100 100),Z1447,Z1447⟩,⟨Z2450,Z5849,Z2450,Z2450⟩,⟨Z3427,(R (R Z7360 u28 28) u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R (R Z7710 u52 52) u98 98),(R u1 Z39 1)⟩,⟨(R Z782 u32 32),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1898,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6831 u98 98),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z312 7),Z3882,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z982,(R (R (R Z5089 u32 32) u84 84) u96 96),Z982,Z982⟩,⟨Z2071,(R (R Z5624 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2923,(R Z6938 u98 98),Z2923,Z2923⟩⟩,⟨⟨Z461,(R Z4298 u90 90),Z461,Z461⟩,⟨(R u57 Z1250 57),Z5260,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,⟨Z3255,(R Z7152 u99 99),Z3255,Z3255⟩⟩,⟨⟨Z593,Z4654,Z593,Z593⟩,⟨(R Z1574 u32 32),(R Z5373 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u128 (R u108 Z2497 108) 128),Z6715,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3498,(R (R Z7446 u28 28) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z827 1),(R Z4948 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,Z5555,Z1925,Z1925⟩,⟨Z2828,Z6853,Z2828,Z2828⟩⟩,⟨⟨Z334,(R Z3986 u90 90),Z334,Z334⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5144 u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u121 Z2112 121),(R (R Z5640 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7000 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,(R (R Z4425 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1363 u28 28),Z5300,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z5788,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z652,Z4750,Z652,Z652⟩,⟨Z1659,(R Z5390 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R (R Z7472 u52 52) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z178,Z3806,(R (R Z7798 u98 98) u99 99),Z178⟩,⟨Z877,(R (R Z4985 u32 32) u96 96),Z877,Z877⟩,⟨(R u7 Z1986 7),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z6876 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5198 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2166 108),(R Z5662 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z538,(R (R Z4455 u32 32) u96 96),Z538,Z538⟩,⟨Z1384,(R Z5336 u90 90),Z1384,Z1384⟩,⟨Z2426,Z5825,Z2426,Z2426⟩,⟨Z3375,(R Z7273 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4830 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1728,(R Z5407 u90 90),Z1728,Z1728⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6771 u98 98),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3635,(R Z7530 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7630 u52 52),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),Z4868,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5439 u32 32) u96 96),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2663 u99 99),Z6807,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z291,Z3858,(R (R Z7832 u52 52) u99 99),Z291⟩,⟨Z942,(R Z5065 u84 84),Z942,Z942⟩,⟨Z2044,(R (R Z5612 u32 32) u96 96),Z2044,Z2044⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6906,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4185 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2275 108),(R Z5707 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3211,Z7125,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z579 108),Z4602,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5359 u90 90) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,Z5857,Z2454,Z2454⟩,⟨Z3437,(R Z7401 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7733 u28 28) u98 98),(R u1 Z43 1)⟩,⟨Z795,(R Z4916 u84 84),Z795,Z795⟩,⟨Z1903,(R (R Z5513 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z6837 u52 52),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3895,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u85 Z1050 85),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R Z2078 u100 100),(R (R Z5628 u32 32) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z470,(R (R Z4319 u32 32) u96 96),Z470,Z470⟩,⟨(R u121 Z1277 121),Z5277,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5753,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7157 u99 99),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨Z1591,(R Z5377 u90 90),Z1591,Z1591⟩,⟨Z2507,(R Z6721 u28 28),Z2507,Z2507⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z4953 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5568,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2833,(R Z6860 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,(R Z5161 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R (R Z5644 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z7015 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,(R (R Z4430 u32 32) u96 96),Z503,Z503⟩,⟨Z1368,Z5309,Z1368,Z1368⟩,⟨Z2405,Z5796,Z2405,Z2405⟩,⟨Z3335,(R Z7241 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z657,(R (R Z4771 u32 32) u96 96),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5395 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z6743,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3822,(R Z7803 u98 98),(R (R Z191 u84 84) u100 100)⟩,⟨Z883,(R (R Z4989 u32 32) u96 96),Z883,Z883⟩,⟨(R u7 Z1993 7),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z6884,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5202 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R Z5679 u100 100),Z2202,Z2202⟩,⟨(R u121 Z3059 121),(R Z7061 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z544,(R (R Z4466 u32 32) u96 96),Z544,Z544⟩,⟨Z1389,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1389,Z1389⟩,⟨Z2430,Z5833,Z2430,Z2430⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4834 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R Z5411 u90 90),Z1736,Z1736⟩,⟨Z2629,Z6779,Z2629,Z2629⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R (R Z7590 u28 28) u99 99),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R Z4841 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R Z5416 u90 90),Z1779,Z1779⟩,⟨(R Z2638 u52 52),(R Z6785 u98 98),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z247,Z3827,(R (R Z7815 u52 52) u98 98),Z247⟩,⟨(R Z913 u84 84),Z5015,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5601 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z6890,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5210 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2212 u44 44),(R Z5691 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7081,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4506 u100 100),Z551,Z551⟩,⟨Z1430,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1430,Z1430⟩,⟨Z2440,Z5842,Z2440,Z2440⟩,⟨Z3412,(R Z7300 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7692 u28 28),(R u65 Z32 65)⟩,⟨Z758,Z4882,Z758,Z758⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨Z2697,Z6812,Z2697,Z2697⟩⟩,⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z966 u84 84),(R (R Z5077 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2052,(R (R Z5617 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2910,(R Z6924 u98 98),Z2910,Z2910⟩⟩,⟨⟨Z450,(R Z4206 u100 100),Z450,Z450⟩,⟨(R Z1231 u84 84),(R (R Z5244 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2287 108),Z5723,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7134 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4618,Z584,Z584⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5364 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5865,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3449,Z7418,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R Z7740 u28 28),(R u65 Z64 65)⟩,⟨(R Z807 u96 96),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1914,(R (R Z5518 u32 32) u96 96),Z1914,Z1914⟩,⟨(R u85 Z2758 85),(R Z6845 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u71 Z327 71),Z3931,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1058 85),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2083,(R (R Z5633 u32 32) u96 96),Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6984 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4350,Z484,Z484⟩,⟨(R u30 Z1305 30),Z5289,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2334,Z5774,Z2334,Z2334⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7178 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z635,Z4727,Z635,Z635⟩,⟨Z1598,(R Z5382 u90 90),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z6728,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z7463 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3784,(R (R Z7766 u28 28) u52 52),Z159⟩,⟨(R u85 (R u65 Z856 65) 85),Z4975,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5585,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2848,(R Z6866 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z5184 u84 84),Z1114,Z1114⟩,⟨Z2131,(R (R Z5649 u32 32) u96 96),Z2131,Z2131⟩,⟨(R u57 Z3032 57),(R Z7021 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z518,(R (R Z4442 u32 32) u96 96),Z518,Z518⟩,⟨Z1374,(R Z5319 u90 90),Z1374,Z1374⟩,⟨Z2411,Z5806,Z2411,Z2411⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u30 Z669 30),(R Z4796 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1714,(R Z5400 u90 90),Z1714,Z1714⟩,⟨Z2570,(R Z6756 u98 98),Z2570,Z2570⟩,⟨Z3609,(R Z7520 u52 52),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R (R Z7595 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z4849,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R (R Z5432 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2646,(R Z6791 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z271,Z3831,(R (R Z7821 u52 52) u99 99),Z271⟩,⟨Z917,Z5033,Z917,Z917⟩,⟨(R u71 Z2023 71),(R (R Z5605 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,(R Z6894 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z415 65),(R Z4150 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1183,Z5221,Z1183,Z1183⟩,⟨(R u108 Z2225 108),(R Z5699 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u128 Z3104 128),(R Z7100 u99 99),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4527,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5352 u90 90) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2446,Z5846,Z2446,Z2446⟩,⟨Z3422,(R (R Z7354 u28 28) u98 98),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7698 u99 99),(R u1 Z36 1)⟩,⟨Z776,Z4893,Z776,Z776⟩,⟨Z1894,Z5502,Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u100 100),Z6817,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z971,(R (R Z5083 u84 84) u90 90),Z971,Z971⟩,⟨Z2058,(R (R Z5621 u32 32) u96 96),Z2058,Z2058⟩,⟨Z2914,Z6931,Z2914,Z2914⟩⟩,⟨⟨Z456,(R (R (R Z4263 u32 32) u90 90) u96 96),Z456,Z456⟩,⟨(R u57 Z1239 57),(R Z5251 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5740,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u128 Z3246 128),(R Z7147 u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u108 Z590 108),Z4635,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1566,(R Z5370 u90 90),Z1566,Z1566⟩,⟨(R u128 Z2488 128),Z5871,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3472,(R Z7437 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3757,(R (R Z7745 u28 28) u98 98),(R Z87 u98 98)⟩,⟨Z811,(R Z4945 u90 90),Z811,Z811⟩,⟨(R Z1922 u69 69),Z5541,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,(R Z6849 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u57 Z2095 57),(R (R Z5637 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z6995 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4421 u32 32) u96 96) u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),Z5778,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3319,(R Z7195 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u69 69),Z4745,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1603 u96 96),(R Z5387 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2525 57),Z6732,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,(R Z7468 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3801,(R Z7776 u99 99),Z163⟩,⟨Z871,(R (R Z4982 u32 32) u96 96),Z871,Z871⟩,⟨Z1977,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1977,Z1977⟩,⟨Z2852,(R Z6872 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4069 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5191 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5655 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3046 121),Z7030,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,(R (R Z4450 u32 32) u96 96),Z525,Z525⟩,⟨Z1378,(R Z5324 u90 90),Z1378,Z1378⟩,⟨Z2420,Z5817,Z2420,Z2420⟩,⟨Z3359,(R Z7267 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z689,(R (R (R Z4826 u32 32) u96 96) u100 100),Z689,Z689⟩,⟨Z1725,(R Z5404 u90 90),Z1725,Z1725⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6762 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7610 u52 52) u98 98),(R u65 Z19 65)⟩,⟨(R u71 Z740 71),Z4863,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,(R (R Z5436 u32 32) u96 96),Z1825,Z1825⟩,⟨(R Z2660 u99 99),Z6800,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z288,Z3839,(R Z7826 u99 99),Z288⟩,⟨Z928,Z5046,Z928,Z928⟩,⟨Z2036,(R (R Z5609 u32 32) u96 96),Z2036,Z2036⟩,⟨Z2878,(R Z6899 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),(R (R Z5236 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2271 108),(R Z5704 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u128 Z3115 128),(R Z7120 u98 98),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u108 Z576 108),Z4570,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u85 Z1484 85),(R (R Z5356 u90 90) u100 100),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2451,Z5850,Z2451,Z2451⟩,⟨Z3428,(R (R Z7370 u98 98) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7712 u99 99),(R u1 Z40 1)⟩,⟨(R Z783 u32 32),(R Z4910 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1899,(R (R Z5510 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2719,(R Z6832 u99 99),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2072,(R (R Z5625 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u128 Z2924 128),(R Z6939 u99 99),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z462,(R Z4302 u90 90),Z462,Z462⟩,⟨(R u57 Z1251 57),Z5261,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2306,Z5747,Z2306,Z2306⟩,⟨Z3256,(R Z7153 u99 99),Z3256,Z3256⟩⟩,⟨⟨Z599,Z4659,Z599,Z599⟩,⟨(R Z1577 u32 32),(R Z5374 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u108 Z2498 108),Z6716,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3500,(R Z7448 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3761,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),(R Z4949 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨Z2829,(R (R Z6856 u98 98) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3997 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5146 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u121 Z2115 121),(R (R Z5641 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7002 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z496,(R (R Z4426 u32 32) u96 96),Z496,Z496⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z5790,Z2401,Z2401⟩,⟨Z3327,(R Z7238 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z653,(R (R (R Z4755 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5391 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7473 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3808,(R (R Z7800 u98 98) u99 99),(R Z188 u84 84)⟩,⟨Z878,(R (R Z4986 u32 32) u96 96),Z878,Z878⟩,⟨(R u7 Z1987 7),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z6877,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z367 71),Z4086,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5199 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5670 u100 100),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u121 Z3056 121),(R Z7046 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z540,(R (R Z4458 u32 32) u96 96),Z540,Z540⟩,⟨Z1385,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),Z1385,Z1385⟩,⟨Z2427,Z5827,Z2427,Z2427⟩,⟨Z3376,(R Z7275 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4831 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,(R Z5408 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6772 u99 99),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3641,(R (R Z7539 u98 98) u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z4869,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5440 u32 32) u96 96),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2664 u99 99),(R Z6808 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z292,Z3859,(R Z7846 u52 52),Z292⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨Z2045,(R (R Z5613 u32 32) u96 96),Z2045,Z2045⟩,⟨(R (R Z2902 u54 54) u64 64),Z6911,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R (R Z5240 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u108 Z2278 108),Z5711,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3231,(R Z7128 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z580,Z4606,Z580,Z580⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5360 u90 90) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,Z5858,Z2463,Z2463⟩,⟨Z3441,(R Z7404 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R (R Z7734 u28 28) u99 99),(R u1 Z44 1)⟩,⟨Z797,(R Z4917 u84 84),Z797,Z797⟩,⟨Z1905,(R (R Z5514 u32 32) u96 96),Z1905,Z1905⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z6839 u28 28),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u85 Z1051 85),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z2079 u100 100),(R (R Z5629 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2941 57),Z6965,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,(R Z4322 u100 100),Z473,Z473⟩,⟨(R u121 Z1279 121),Z5284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5754,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7158,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z628,Z4670,Z628,Z628⟩,⟨Z1592,(R Z5378 u90 90),Z1592,Z1592⟩,⟨(R u57 Z2509 57),(R Z6723 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7453 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R u65 Z849 65) 85),Z4959,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5571,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,(R (R Z6861 u52 52) u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),Z4014,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1090 30),(R Z5172 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2123 121),(R (R Z5645 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z7016 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z512,(R (R Z4431 u32 32) u96 96),Z512,Z512⟩,⟨Z1369,Z5311,Z1369,Z1369⟩,⟨Z2406,Z5799,Z2406,Z2406⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z658 30),Z4783,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1675 1),(R Z5396 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),Z6745,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3598,(R Z7494 u99 99),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3823,(R (R Z7806 u52 52) u98 98),(R (R Z192 u84 84) u100 100)⟩,⟨Z897,(R (R Z4990 u32 32) u96 96),Z897,Z897⟩,⟨(R u7 Z1995 7),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6885,Z2862,Z2862⟩⟩,⟨⟨Z386,(R (R Z4125 u84 84) u90 90),Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5204 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z5680 u100 100),Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z7072 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R (R Z4467 u32 32) u96 96),Z545,Z545⟩,⟨Z1390,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2431,Z5835,Z2431,Z2431⟩,⟨Z3385,Z7286,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4835 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,(R Z5412 u90 90),Z1767,Z1767⟩,⟨Z2632,Z6780,Z2632,Z2632⟩,⟨Z3647,(R Z7581 u99 99),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43082 ok43082)
