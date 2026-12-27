import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 855780691592855600) (lf 90117)) (node (lf 7046832167) (lf 7822194192156302082076) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 6493929530858903093260) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 981879285827190828) (lf 8781650096957661364312) (lf 1155085)) (node (lf 7583703087) (lf 9150638988642703196188) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262711230532) (lf 9150666042126304673878) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1080995317645164718) (lf 720658409120333846) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295474309) (lf 14362402902) (lf 14295474309) (lf 14295474309)) (node (lf 35738221944865) (lf 9150638997438796218412) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117015867454570708) (lf 96764875636784) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260675) (lf 747685501624156192) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 963875879145439256) (lf 6375858207) (lf 6375858207)) (node (lf 118211393167559) (lf 119859653066816) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778806307) (lf 74772159692808) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 1044939574134423588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1071953475720052784) (lf 1335435)) (node (lf 129204227498147) (lf 7896071240443822080028) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 8855491109851092566092) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388489) (lf 6493974566855176880140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 647179) (lf 1116992772475125814) (lf 647179) (lf 647179)) (node (lf 864788446912544912) (lf 8486367059599694495788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881991) (lf 8855473106447699329120) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124957360) (lf 8191102048734865047574) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 118209782210711) (lf 15301959780) (lf 118209782210711) (lf 118209782210711)) (node (lf 6644359235) (lf 9150503894947532996662) (lf 6644359235) (lf 6644359235)) (node (lf 122060489179290) (lf 6272523563778688778248) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 1080973869248479256) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 8265060189303468556360) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604255219359170596) (lf 7305676339897124077576) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391821) (lf 999917870841004068) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155205) (lf 100064618266648) (lf 891820483728162884) (lf 1155205)) (node (lf 11068316686594672508964) (lf 7822338307344378200092) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62127843418185) (lf 9150566961834990714964) (lf 62127843418185) (lf 62127843418185)) (node (lf 15772442795) (lf 7305676342096147333132) (lf 15772442795) (lf 15772442795))) (node (node (lf 1187857) (lf 1026930672914726923) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 8633995055385167888428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348821) (lf 128658296356966) (lf 53332287348821) (lf 53332287348821)) (node (lf 958565) (lf 882787995705966614) (lf 958565) (lf 958565))) (node (node (lf 10671595675) (lf 819740897712504856) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 9150611981338590085174) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913148743045081579550) (lf 7305586267904576503816) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 8560199065293870940192) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079184) (lf 1117009263874179096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485861384) (lf 9150548940839411433544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407277777123) (lf 8191210127429340741640) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 855775194034716710) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 774704906874748956) (lf 8191327255104513048646) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 8855401011470265925660) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 131955623329876) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8560172032700990390284) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1008922873824018516) (lf 11879587985) (lf 11879587985)) (node (lf 1392794) (lf 117659287601196) (lf 1392794) (lf 1392794)) (node (lf 66526963769417) (lf 882782501033508876) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 8781650060673777647638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020239958028) (lf 954857684640038936) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125908377182341) (lf 8486421113790339317824) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 6125039683181291503624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 1044926379994693668) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8855491107652069310536) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 909801896888844296) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 8191327237512327004198) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 7305793455477668479024) (lf 286739)) (node (lf 7046733833) (lf 8486276978811053899804) (lf 7046733833) (lf 7046733833)) (node (lf 44535388872717) (lf 8855419052257054507084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 675616915288408076) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000834017446539126980612) (lf 1053936879865249836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 136349911810076) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551708356) (lf 9150593986731289870426) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856913457) (lf 747680004066017302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 136350985551916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 1044931878828441648) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 999887084515000352) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 1053947873035026456) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 8855446067257749012544) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789635) (lf 1071931485487136776) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 1044942872669356068) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3375485) (lf 8560289146082511536176) (lf 1597603)) (node (lf 15771984035) (lf 8855301932278463594524) (lf 15771984035) (lf 15771984035)) (node (lf 6375989319) (lf 131955086458956) (lf 6375989319) (lf 6375989319)) (node (lf 1117024664621465828) (lf 747674506507878412) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1302673) (lf 954868683179196480) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880016) (lf 7527172396562072010796) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415255) (lf 9150666047623862812768) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 15435874315) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 6241869909) (lf 7453115184498247565320) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 855771895499833376) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 981896874993221656) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241507) (lf 7010555456314998652936) (lf 15638241507) (lf 15638241507)) (node (lf 3244369) (lf 1071978764487606308) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 112159246352408) (lf 8560199085085080240196) (lf 73735)) (node (lf 97318390292621) (lf 8855355975473992138780) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 8855446078252865290324) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071985919098699946) (lf 8191120057635816423436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 954875280248963148) (lf 5435957261) (lf 5435957261)) (node (lf 12282290327) (lf 8043735273822407524396) (lf 12282290327) (lf 12282290327)) (node (lf 53332287348809) (lf 9150666053121420951658) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698143899) (lf 954848888546885656) (lf 14698143899) (lf 14698143899)) (node (lf 97926090784102505085681668) (lf 128655075131446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025162959) (lf 8191029983444245594120) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 8191327234213792120864) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 1053959967663112216) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906183) (lf 8412724213885960978504) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805324288199) (lf 7453367386077380771848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 882796791798988838) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 1026906486007955484) (lf 8781650087062056714310) (lf 900799099506311300)) (node (lf 11879702699) (lf 8855419025868775440412) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 119861129461846) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 8191327223218675843084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 14227767303) (lf 5570224147) (lf 5570224147)) (node (lf 1423172670715166748) (lf 8412724198492798189612) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 103972048137830297584074776) (lf 999876091345354764) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130793) (lf 972862187813240858) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805813389) (lf 1053936877918584856) (lf 10805813389) (lf 10805813389)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 7305631303900850290696) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359031) (lf 972870983906312228) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 1053968763756265496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 131954818023496) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 999873890375827464) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 8781695105466144456742) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 891809488611885104) (lf 1138821)) (node (lf 1333122667527847944) (lf 94568469331996) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12249052440094493409292) (lf 8634085144969901506636) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8121032777) (lf 6125012663782550487052) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446929) (lf 9150404810258172526636) (lf 62126769446929) (lf 62126769446929)) (node (lf 47834326425623) (lf 8855491117547673960538) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662138928) (lf 82468741087254) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 47830836387863) (lf 1035951068658057312) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691323553) (lf 105565330604086) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584816600607743361050) (lf 118755510911056) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 747685504442744864) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 918844280247222296) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489772093574) (lf 8855473088855513284672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 1044943972181000228) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 8560172060188781084734) (lf 2483101701)) (node (lf 33538393350187) (lf 7822320292945868685340) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 8634040113371674230868) (lf 14966972619) (lf 14966972619)) (node (lf 1117024664621449416) (lf 891789696731217932) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1695883) (lf 12885426187) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 8412616112101741101100) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 9150621013826612281444) (lf 135804653068487) (lf 135804653068487)) (node (lf 811059) (lf 8781442895090918227990) (lf 811059) (lf 811059))) (node (node (lf 48930482233353) (lf 1117024658043895920) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161633475) (lf 117659958689846) (lf 14161633475) (lf 14161633475)) (node (lf 6510321741) (lf 8781280757807751200776) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7305793446681575456800) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 1117004865827602456) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745221) (lf 8412670170690432434248) (lf 57730333745221) (lf 57730333745221)) (node (lf 127558718603460) (lf 7969786148149640167432) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424597) (lf 7305703377987562766374) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 125353386082328) (lf 1071964470836330564) (lf 1122439)) (node (lf 96768634470540) (lf 8265096193911231774748) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 1925293) (lf 792710505600253964) (lf 1925293) (lf 1925293))) (node (node (lf 3288604689) (lf 981896878013235276) (lf 3288604689) (lf 3288604689)) (node (lf 2039991) (lf 8634031084182186917932) (lf 2039991) (lf 2039991)) (node (lf 48934106505241) (lf 720650715424620552) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130791) (lf 7969903249436533407766) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1035913683047514136) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 7822320312737077985344) (lf 125907571876035) (lf 125907571876035)) (node (lf 1008928926708973774) (lf 6272586614173472079880) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309863) (lf 8781695102167609573408) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1117012562409111576) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 8560172030501967134728) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375457) (lf 7969885243834116915238) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 1116978478555529244) (lf 8781650089261079969866) (lf 106507)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 8634103164865969160278) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 6272586621870053474326) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1728659) (lf 981902375571374166) (lf 1728659) (lf 1728659)) (node (lf 12953575607) (lf 123156845821996) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509769) (lf 747685507328426016) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007723) (lf 7453250302382673575962) (lf 1007723) (lf 1007723))) (node (node (lf 2214846487) (lf 864791188308672536) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 9150539929242110165056) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958062240) (lf 8191075019440519381000) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244351) (lf 96762392346660) (lf 3244351) (lf 3244351))) (node (node (lf 819750800901554310) (lf 1117021358502264856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439491) (lf 8412670172889455689804) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047274597) (lf 8560262102494514708488) (lf 7047274597) (lf 7047274597)) (node (lf 3359083) (lf 7231979454286396899370) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 8781560002974881234992) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713499443340) (lf 9150611993433217990732) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905372803303) (lf 7453178237092054122508) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046286980976582794) (lf 954863185621057590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 7822284272944942678060) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 136354072559706) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194345) (lf 7010510428015306260502) (lf 16175194345) (lf 16175194345))) (node (node (lf 84023517438318590189256710) (lf 1080989263955099748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 109963377180726) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 5534653800828964536328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7010555469509138186272) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1008916274136809496) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9150666030031676768320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 118753162035236) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 9059893259) (lf 972881979022901310) (lf 4630814725)) (node (lf 33538393350181) (lf 8486403079600620503068) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 8265123246295321624660) (lf 16040845519) (lf 16040845519)) (node (lf 13355992209000575549482) (lf 7969741114352389636108) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1433759) (lf 954873077803057163) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 7822338316140471222316) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 9150666049822886068324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 7969849206241004863510) (lf 2023635) (lf 2023635))) (node (node (lf 1261056276323049480) (lf 16644104312) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 55530505150531) (lf 9150593966940080570422) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241755165) (lf 6124994647185017716744) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 891800692518862880) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454609) (lf 1026937269984591896) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 116561655005256) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 7231979435594699227144) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 8560081975002093977638) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 136348502523928) (lf 7969903275824812474438) (lf 1122313)) (node (lf 4228259887) (lf 8855392004271011168284) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 8855491114249139077204) (lf 5704933395) (lf 5704933395)) (node (lf 1876173) (lf 7231979437793722482700) (lf 1876173) (lf 1876173))) (node (node (lf 10805715085) (lf 13690830855) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 8265105209906579554348) (lf 12819194011) (lf 12819194011)) (node (lf 53332287332377) (lf 675616918174089228) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 8191327228716233981974) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521677) (lf 10469212184) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377215173) (lf 8633977051981774651456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926440472734) (lf 7453178234893030866952) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 891803990382395428) (lf 3195179) (lf 3195179))) (node (node (lf 6778298403) (lf 1053965465221333016) (lf 6778298403) (lf 6778298403)) (node (lf 972888033719779464) (lf 125357748158536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 7969885227341442498568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7969903258232626429990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155211) (lf 900814492534374444) (lf 1071975465952673872) (lf 1155211)) (node (lf 16040452263) (lf 123155772080156) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 126458199326806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 720658406167543830) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1286291) (lf 1035945571099918422) (lf 1286291) (lf 1286291)) (node (lf 12819292319) (lf 125355869110316) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930389) (lf 87969185267744) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 7969786158045244817434) (lf 761917) (lf 761917))) (node (node (lf 4228112411) (lf 1116992771199516696) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 8855401031261475225664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 792708304429416456) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 882809985133166628) (lf 3440961) (lf 3440961))) (node (node (lf 3288653861) (lf 16643981336) (lf 3288653861) (lf 3288653861)) (node (lf 8634004080183119200394) (lf 116561923440716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755017) (lf 5682272791614206427148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 882798990822244394) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 7969849220534656024624) (lf 548869)) (node (lf 7046750217) (lf 8043555121041219354652) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 8265123241897275113548) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161893) (lf 7010438364923710062604) (lf 7584161893) (lf 7584161893))) (node (node (lf 42334217805837) (lf 1026915282100977708) (lf 8781695132953935151192) (lf 42334217805837)) (node (lf 4362477613) (lf 128653330300956) (lf 4362477613) (lf 4362477613)) (node (lf 14564368595) (lf 131955757547606) (lf 14564368595) (lf 14564368595)) (node (lf 1076488969238724782) (lf 7969714098252183502870) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1745053) (lf 14362001419) (lf 1745053) (lf 1745053)) (node (lf 1441187619047702576) (lf 128654404042796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117012018962530504) (lf 96765278289968) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3318163) (lf 792721498568949792) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1008911876090232856) (lf 10805829787) (lf 10805829787)) (node (lf 127007486189767) (lf 8412724209487914467392) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181492323) (lf 972852292208590856) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 1071961172301299748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3539321) (lf 8191327243009885143088) (lf 1597579)) (node (lf 15772000427) (lf 8412580074508629049372) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 9150639015030982262860) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 7010483400919983849484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564880044) (lf 8633941012189639344172) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653084887) (lf 126458870415456) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007735) (lf 8560036930209727168534) (lf 1007735) (lf 1007735))) (node (node (lf 819742003734659206) (lf 1080990363466727526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 112162400469046) (lf 13356277955) (lf 13356277955)) (node (lf 120410617757850) (lf 6493884492663606050824) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 8191147090228696973344) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 1117002666804314136) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 8412634141893413404744) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678058756990325784612) (lf 765686708812726280) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457357) (lf 1044953867785797668) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 105562176487448) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 11068316686594672508940) (lf 8265060165114212745244) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192781) (lf 119860995244116) (lf 62128917192781) (lf 62128917192781)) (node (lf 15772246187) (lf 7453250294686092181516) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 9150503889449974857772) (lf 12819292327) (lf 12819292327)) (node (lf 48934106603593) (lf 9150666050922397696102) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 7969876227838769135638) (lf 958549) (lf 958549))) (node (node (lf 10537361555) (lf 864776894657298456) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 125356540198966) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 7453160220494521352200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473693) (lf 972865486348484640) (lf 3473693) (lf 3473693))) (node (node (lf 1008911880453062800) (lf 14227767320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125765) (lf 117661166649416) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608643271) (lf 8560145008904202862600) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 7969849215037097885734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110510650499205) (lf 819740903148535836) (lf 8560262136579375169606) (lf 110510650499205)) (node (lf 4228243495) (lf 9150548916650155622428) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 136353669906516) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929895) (lf 891789697402585100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 792721505079361672) (lf 1026937272333533268) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362575917) (lf 8265123224305089069100) (lf 4362575917) (lf 4362575917)) (node (lf 53332287234073) (lf 891789700288266252) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693419988264583272) (lf 8781695096670051434518) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805813403) (lf 963864884028997656) (lf 10805813403) (lf 10805813403)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 6493974564656153624584) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 1071947978161569828) (lf 3457325) (lf 3457325))) (node (node (lf 3691307043) (lf 1080989262411497496) (lf 3691307043) (lf 3691307043)) (node (lf 58829174317131) (lf 9150639012831959007304) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076843046387410583718) (lf 7969903241739952013320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 8560262118987189125158) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 882802289357127728) (lf 548883)) (node (lf 7046832137) (lf 8633850931400998748188) (lf 7046832137) (lf 7046832137)) (node (lf 12249052440094493458500) (lf 9150566957436944203852) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 7969669056758351577100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 1080958477629521964) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477585) (lf 7527091331768779194412) (lf 4362477585) (lf 4362477585)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 765694402843934742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238247673875) (lf 14630838362) (lf 30238247673875) (lf 30238247673875)) (node (lf 1441187618913386528) (lf 7379562420672666271798) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 52232909840411) (lf 1071953476190060592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1044923081459793952) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 1080969471201902616) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 123158187999296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 108857020432420) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 8781695110963702595632) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 9150449837458353291292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 136353133035596) (lf 7449731143) (lf 7449731143)) (node (lf 1080992019110461640) (lf 792710503452672012) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1433745) (lf 963875882433953856) (lf 1433745) (lf 1433745)) (node (lf 1080969475564863632) (lf 7822320301741961707564) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 131956428636256) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 792716003158392854) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768329) (lf 1080992562489983082) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 630578719991365640) (lf 6241869901) (lf 6241869901)) (node (lf 3391763) (lf 7969849211738563002400) (lf 3391763) (lf 3391763))) (node (node (lf 87046200935750735069642768) (lf 1008918473160097816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 112163608428616) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425541) (lf 7231916385199915925512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342673) (lf 1071984262045827108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 116557292929048) (lf 972885277557784644) (lf 188423)) (node (lf 11879686315) (lf 9150503880653881835548) (lf 11879686315) (lf 11879686315)) (node (lf 101553310987325458780586000) (lf 9150593983432754987092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974507) (lf 8560054939110678544396) (lf 1974507) (lf 1974507))) (node (node (lf 2214731785) (lf 954875280517398604) (lf 2214731785) (lf 2214731785)) (node (lf 16577388711) (lf 8265096202707324796972) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769431) (lf 131957099724906) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 963856087935844376) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 9150666024534118629430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162911) (lf 8559964864919107715080) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 8560262115688654241824) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 1080981565829988376) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 8486511190180933402696) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805324288167) (lf 882780299124572168) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162463) (lf 7969876236634862157862) (lf 3162463) (lf 3162463)))) (node (node (node (lf 109960357789828) (lf 1026906486276390940) (lf 8781695123058330501190) (lf 109960357789828)) (node (lf 11879702695) (lf 9150566931048665137180) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 13503521126143398363182) (lf 8560262104693537964044) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10109185075051814371347) (lf 14228185172) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564735) (lf 8634085127377715462188) (lf 1564735) (lf 1564735)) (node (lf 123709622509781) (lf 1044912087619141644) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130777) (lf 7969741122048971030554) (lf 16712130777) (lf 16712130777))) (node (node (lf 87971467575436) (lf 1080958476085461016) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670172895966150788) (lf 8412670166292385923136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944727638820388896) (lf 7453205256490795139080) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 1044928579017981988) (lf 3424567) (lf 3424567))) (node (node (lf 127005338427555) (lf 1080990361923141656) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 136352864600136) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 1044909887320621064) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408231) (lf 7010555475006696325162) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 7969885249331675054128) (lf 1204357)) (node (lf 1333122667527831560) (lf 7379517370382741323804) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13758980293) (lf 8855446073854818779212) (lf 13758980293) (lf 13758980293)) (node (lf 132506789404901) (lf 6272586616372495335436) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 9150639022727563657306) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488242360368) (lf 972859988789985302) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47832447000599) (lf 15033171975) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460897) (lf 7822320307239519846454) (lf 12953460897) (lf 12953460897)) (node (lf 104576584825607806998102042) (lf 122054045843536) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 7969741125347505913888) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 954873077803057176) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 126456722931776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442819) (lf 747672310303211528) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 1071965570347876388) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 891817185193279550) (lf 4630585349)) (node (lf 26941055131661) (lf 7896107269240841109532) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 1925227) (lf 972854491231846412) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 918844284206678088) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 8633977040986658373676) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 126459138850916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 7231979443291280621590) (lf 679987) (lf 679987))) (node (node (lf 1261056276323049494) (lf 16107233392) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 15235375299) (lf 8634058111277509328950) (lf 15235375299) (lf 15235375299)) (node (lf 6510321693) (lf 5682272789415183171592) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 882793493264105504) (lf 3424537) (lf 3424537))) (node (node (lf 106113677893777) (lf 13690830872) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 8486457146985404858440) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 8191147077034557440008) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 792724799251415078) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 126452897726488) (lf 8560262135479863541828) (lf 1237127)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 125358553464916) (lf 5839167571) (lf 5839167571)) (node (lf 1974501) (lf 7969786150348663422988) (lf 1974501) (lf 1974501))) (node (node (lf 5436088337) (lf 981896878281670732) (lf 5436088337) (lf 5436088337)) (node (lf 16711688375) (lf 8855392013067104190508) (lf 16711688375) (lf 16711688375)) (node (lf 66526426882073) (lf 747672313188892680) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 972859988790345750) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477275) (lf 1053928081825431576) (lf 33537319477275) (lf 33537319477275)) (node (lf 117111747289283) (lf 7896107289032050409536) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 6493947543058389352456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408169) (lf 792724797103849508) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 14630469656) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 8486529204579442917448) (lf 128106595131529) (lf 128106595131529)) (node (lf 127008828350631) (lf 8781532959386884407304) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 8191246172719034187814) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 10469212167) (lf 8781695125257353756746) (lf 221195)) (node (lf 12819226795) (lf 8634085118581622439964) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 8855464093750886432854) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 7010456384819777716246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 8486529189186280128556) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930391) (lf 792721503199559712) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 765696604417376282) (lf 1007707) (lf 1007707))) (node (node (lf 4228128799) (lf 918834384642424856) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 116561118134336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101313184) (lf 8560009900915381501960) (lf 15101313184) (lf 15101313184)) (node (lf 3309887) (lf 972874282441244708) (lf 3309887) (lf 3309887))) (node (node (lf 1035923583015338118) (lf 15704342552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 8634031101774372962380) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 8781623031379431981064) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391851) (lf 7305766430581369323562) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 972874282441506864) (lf 1335431)) (node (lf 10994736874783047434250) (lf 7379562406379015110684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 7969687071156861091852) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 7896071249239915102252) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 8855464099248444571744) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175194289) (lf 7231871356900223533078) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279848181766) (lf 1117018060974129252) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5570601027) (lf 7896125297933001785398) (lf 5570601027) (lf 5570601027)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 7231916398394055458848) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 1026930672914726936) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 55531981545509) (lf 8781397851398063046664) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 122052099571748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 117656804573195) (lf 999903577189777470) (lf 9463472261)) (node (lf 26941055082509) (lf 8633977032190565351452) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 8412697198885266473044) (lf 53331750412365) (lf 53331750412365)) (node (lf 13355992207350703931434) (lf 8781397853597086302220) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695903) (lf 963880280480464968) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 7896125292435443646508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798002144061472918) (lf 131956697071716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 8560145016600784257046) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 123157516910646) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7969885240535582031904) (lf 3277083) (lf 3277083))) (node (node (lf 864779649745649808) (lf 1035944469373550616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874249) (lf 8265105225299742343240) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8781442903887011250214) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677795333) (lf 196615) (lf 972886377069412422) (lf 1677795333)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 9150639019429028773972) (lf 6107619411) (lf 6107619411)) (node (lf 1876141) (lf 7969849200743446724620) (lf 1876141) (lf 1876141))) (node (node (lf 11879456909) (lf 13690830859) (lf 11879456909) (lf 11879456909)) (node (lf 1556650) (lf 8634040091381441675308) (lf 1556650) (lf 1556650)) (node (lf 66526426865737) (lf 720652914045222924) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 8560262110191096102934) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239958042) (lf 819749693805658136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1004422578034032798) (lf 693629114774667272) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244331) (lf 91264834125860) (lf 3244331) (lf 3244331))) (node (node (lf 6778363941) (lf 1080987063388209176) (lf 6778363941) (lf 6778363941)) (node (lf 1044945627757707400) (lf 8855473093253559795784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 135805189808295) (lf 8191246156226359771144) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539297) (lf 972868784883367974) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1269899) (lf 918828891043889196) (lf 1071978764487606352) (lf 1269899)) (node (lf 16040583343) (lf 125354795368476) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262711230546) (lf 8855491115348650704982) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1080995317913796782) (lf 6125039690877872898070) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295474323) (lf 1053959969609433174) (lf 14295474323) (lf 14295474323)) (node (lf 864796144030826654) (lf 8855473077860397006892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136903762026697) (lf 972865488697360416) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711434936395464764) (lf 7305793443383040573466) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 6375596059) (lf 12214255640) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 9150548936441364922432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 855758700152127496) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 891817184522125348) (lf 3473729) (lf 3473729))) (node (node (lf 2617548809) (lf 7084324429206577840156) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478226456714) (lf 8043744298613848326220) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121032807) (lf 5903633720499123699724) (lf 8121032807) (lf 8121032807)) (node (lf 3539307) (lf 8560172049193664806954) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 8560145030894435418160) (lf 155659)) (node (lf 3288637449) (lf 8264916049926136627228) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 7231799293808627335180) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 1035922481355735084) (lf 8781695136252470034526) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 9150666010240467468316) (lf 3288702993) (lf 3288702993)) (node (lf 14295916741) (lf 136353804124246) (lf 14295916741) (lf 14295916741)) (node (lf 1974385) (lf 8191075027137100775446) (lf 1974385) (lf 1974385))) (node (node (lf 1745029) (lf 14362435670) (lf 1745029) (lf 1745029)) (node (lf 1441187619047702560) (lf 9150666019036560490540) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1117015867454570696) (lf 972874284387729456) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326211) (lf 87966299226144) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 1026926274868150296) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 8486511185782886891584) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 999873890375467016) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 891820483057057828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3187075) (lf 8560262124484747264048) (lf 1335443)) (node (lf 11745452195) (lf 8486367050803601473564) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 128656551526476) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803273) (lf 7969714092754625363980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187979) (lf 12214255627) (lf 1187979) (lf 1187979)) (node (lf 1080961229026328720) (lf 9150449846254446313516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415303) (lf 8855491120846208843872) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 1117019160485757030) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 7896161326730020814902) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 7231754255613330292744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 8560081971703559094304) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 13422362648) (lf 35736342700049) (lf 35736342700049)) (node (lf 57730333745223) (lf 8486421118188385828936) (lf 57730333745223) (lf 57730333745223)) (node (lf 13134604253569890156580) (lf 7969759126551875895304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 1071975465952673828) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 109960223064088) (lf 8191246189211708604484) (lf 1613957)) (node (lf 11068316684945203691532) (lf 8412634117704157593628) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843418129) (lf 8412724220483030745172) (lf 62127843418129) (lf 62127843418129)) (node (lf 131407411962027) (lf 765688907835981836) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 13422878792) (lf 2214731789) (lf 2214731789)) (node (lf 12819292311) (lf 112161729380396) (lf 12819292311) (lf 12819292311)) (node (lf 66526426882133) (lf 131956831289446) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 8560172038198548529174) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 900805692213133336) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150469) (lf 8855473083357955145782) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025195727) (lf 675614716265152520) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 1044923081460154400) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1008923970718318616) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 8265123239698251857992) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726957799) (lf 8781505937789120135176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440987) (lf 8560145025396877279270) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79174032212100) (lf 918820094950866972) (lf 8781623065464292442182) (lf 79174032212100)) (node (lf 7449468967) (lf 117658213859356) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 8265123247394833252438) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929871) (lf 7969885229540465754124) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 1812127763) (lf 1812127763)) (node (lf 4362575901) (lf 8855419034664868462636) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769369) (lf 76974068989964) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264583256) (lf 7010483408616565243930) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88521223397517) (lf 1008900880973791256) (lf 88521223397517) (lf 88521223397517)) (node (lf 7822338331541218279556) (lf 7896161332227578953792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 7010483398720960593928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 792726996127137828) (lf 3506477) (lf 3506477))) (node (node (lf 3691372583) (lf 1117018059967332376) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 128656283091016) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 8560199052099731406856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506533) (lf 8560289140584953397286) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 7969876242132420296752) (lf 77978150488493595035746308)) (node (lf 1333122667527847972) (lf 8855211860285916020764) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249052440094493458444) (lf 119860458373196) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121098345) (lf 8559964867118130970636) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 1116987274648551468) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834161) (lf 8412535047308448284716) (lf 7583834161) (lf 7583834161)) (node (lf 52232775720983) (lf 125358956118106) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 792716001010810902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830433718291) (lf 14630469643) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575601) (lf 8265006136212335362102) (lf 12953575601) (lf 12953575601)) (node (lf 104576584825608357357961290) (lf 107760394567748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 6494001599448057430048) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1116998268757737496) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 8855464081656258527296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 7010510420318724866056) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 972886377069330468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7305793463174249873470) (lf 1089541)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129425608) (lf 855760899175383052) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 12885426183) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 7896107278036934131756) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631447) (lf 136354475212896) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007699) (lf 7969786155846221561878) (lf 1007699) (lf 1007699))) (node (node (lf 48930482233367) (lf 15704580202) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 8486466144289054965814) (lf 14161600707) (lf 14161600707)) (node (lf 6241869853) (lf 7969624018563054534664) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 8191210140623480274976) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1026932871938015256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874309) (lf 7896161336625625464904) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369789637) (lf 7305703361494888349704) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 7010555472807673069606) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 117656804573208) (lf 999906875724660804) (lf 319495)) (node (lf 11611234445) (lf 112160655638556) (lf 11611234445) (lf 11611234445)) (node (lf 101553901283135817486237712) (lf 123159530176596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1925349) (lf 7010555458514021908492) (lf 1925349) (lf 1925349))) (node (node (lf 3288473609) (lf 963882479503720524) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 8412670155297269645356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348761) (lf 136355146301546) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 8560181045397803286550) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1008892084880637976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115941660810297348) (lf 131953610063926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099727) (lf 693629111821877256) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227943) (lf 8560289137286418513952) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 1117010363385823256) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147913) (lf 8634085142770878251080) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608413863) (lf 7969876220142187741192) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 8560172046994641551398) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109960827576454) (lf 1053928083772227612) (lf 972888576092667978) (lf 109960827576454)) (node (lf 12819243183) (lf 119857237147676) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 8781650055176219508748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 14227767307) (lf 1237139) (lf 1237139)) (node (lf 11732417495893667069982) (lf 8855446056262632734764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 119311441764553) (lf 792716006044074006) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712016089) (lf 7231889373497756303386) (lf 16712016089) (lf 16712016089))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 8634031095177303195712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025179297) (lf 720650712538939400) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 855780690384781348) (lf 3522871) (lf 3522871))) (node (node (lf 127005875298467) (lf 15435874328) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 8043735291414593568844) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 1071931485487497224) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424615) (lf 7969786166841337839658) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 909823887121399856) (lf 1335429)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9150593979034708475980) (lf 13758980237) (lf 13758980237)) (node (lf 136904835916005) (lf 6493947545257412608012) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7526974222789667537028) (lf 864791193073483830) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030849709) (lf 7379562415175108132908) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 128657491050586) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792661942320) (lf 1044917583901655062) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832446984211) (lf 15033491552) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624206496) (lf 8633977046484216512566) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245066955) (lf 127551604064336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 8191102054232423186464) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 963880277192015896) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 9150639008433912496192) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 7969741112153366380552) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 111056043720740) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7969885257028256448574) (lf 2483134469)) (node (lf 33538124898341) (lf 8265042150715703230492) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 61030076604459) (lf 1044912086343516172) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 918844280247222283) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8855491123045232099428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 7305766419586253045782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261056275853262856) (lf 16107044875) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8338874188302428700867) (lf 119858981978166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820749) (lf 5903633718300100444168) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 7969876233336327274528) (lf 3490073) (lf 3490073))) (node (node (lf 123705863938193) (lf 963886874261880856) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259970569) (lf 8634031099575349706824) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616135) (lf 8560081958509419560968) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 7969786164642314584102) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 128651921014808) (lf 8781623064364780814404) (lf 1368199)) (node (lf 3288719403) (lf 8486457122796149047324) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 8855473099850629562452) (lf 6107603027) (lf 6107603027)) (node (lf 1974477) (lf 8560081960708442816524) (lf 1974477) (lf 1974477))) (node (node (lf 5436219409) (lf 1026932874287022156) (lf 5436219409) (lf 5436219409)) (node (lf 2040001) (lf 9150539918246993887276) (lf 2040001) (lf 2040001)) (node (lf 53332287332425) (lf 74774643081224) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130743) (lf 999881586957221910) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 1080949679992307736) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182403) (lf 8265042170506912530496) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708973726) (lf 7231817306008113594376) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3457321) (lf 855775192826560548) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 1026943867054456856) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 8855464086054305038408) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805726941383) (lf 7453376393276635529224) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 8560181054193896308774) (lf 3440993) (lf 3440993)))) (node (node (node (lf 352267) (lf 10469212171) (lf 999917870841004112) (lf 352267)) (node (lf 16040452267) (lf 8855446047466539712540) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 9150611998930776129622) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 7453178242589612261398) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 8634103141776224976940) (lf 12953575583) (lf 12953575583)) (node (lf 136903762043081) (lf 792721503602212896) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007709) (lf 7969759136447480545306) (lf 1007709) (lf 1007709))) (node (node (lf 6375612447) (lf 954863182198259736) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 8265105220901695832128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958062240) (lf 747672307484622856) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 1044931877552914468) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 8855392030659290234956) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243913) (lf 8560289124092278980616) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441003) (lf 855777393057972266) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 999895880608383024) (lf 1597575)) (node (lf 11745468587) (lf 7527136358968959959068) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 8855473095452583051340) (lf 5436465227) (lf 5436465227)) (node (lf 136904835915977) (lf 6125039685380314759180) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139275) (lf 1008906381149601846) (lf 139275) (lf 139275)) (node (lf 132503030833297) (lf 8265006130714777223212) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 125359358771296) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 747680006884605974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 8412634131997808754742) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244874) (lf 630578717038575624) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221))) (node (node (lf 18143888220177) (lf 1035937872303685656) (lf 18143888220177) (lf 18143888220177)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139018789) (lf 6494019600652427411464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 127550328799268) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122437) (lf 126452897726475) (lf 1044939574134571070) (lf 1122437)) (node (lf 33538393350157) (lf 9150485866255372320796) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 8634058127770183745620) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 7010528436916257636364) (lf 16040943819) (lf 16040943819))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 8265060173910305767468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 136354743648356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16510632146) (lf 7305793441184017317910) (lf 16510632146) (lf 16510632146))) (node (node (lf 10404098780955983101962) (lf 16644137080) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 8486529194683838267446) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 7010438362724686807048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 8560181050895361425440) (lf 3326235) (lf 3326235))) (node (node (lf 1008894837821505680) (lf 1053958868151468056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745161) (lf 8412679177889687191624) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 855758701360300040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7231979452087373643814) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899086345) (lf 1105944) (lf 999907975236288582) (lf 4899086345)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 128657088397396) (lf 5839151123) (lf 5839151123)) (node (lf 1679533) (lf 8560145011103226118156) (lf 1679533) (lf 1679533))) (node (node (lf 10805715081) (lf 963886877550231636) (lf 10805715081) (lf 10805715081)) (node (lf 1556634) (lf 8855401020266358947884) (lf 1556634) (lf 1556634)) (node (lf 48933972287513) (lf 720652914447876108) (lf 48933972287513) (lf 48933972287513)) (node (lf 1117028512710705334) (lf 8781623039076013375510) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85837127663781805736280076) (lf 864785690750451736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 7969687068957837836296) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 972868784883023908) (lf 3326251) (lf 3326251))) (node (node (lf 6778298373) (lf 1117015860944044056) (lf 6778298373) (lf 6778298373)) (node (lf 1044953874296258696) (lf 9150620998433449492552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9076870068535266394310) (lf 8560181037701221892104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 999890383050244134) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1400971) (lf 954857688062918700) (lf 1071984262045827152) (lf 1400971)) (node (lf 1450033) (lf 126454307012636) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 9150639020528540401750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8855513644349823500462) (lf 6493974572352735019030) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1745043) (lf 1053959967663112203) (lf 1745043) (lf 1745043)) (node (lf 1581121) (lf 126455380754476) (lf 1581121) (lf 1581121)) (node (lf 136904298930377) (lf 1044923082735419424) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 891797393983979546) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 900825483422728216) (lf 4228112407) (lf 4228112407)) (node (lf 118210990497987) (lf 117660629778496) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181475939) (lf 882780298319003656) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 104458973855780) (lf 3506497) (lf 3506497))) (node (node (lf 7046750245) (lf 7379472334386467536924) (lf 7046750245) (lf 7046750245)) (node (lf 8634058123378647646346) (lf 8855401037858544992332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7047274569) (lf 675616912335618060) (lf 7047274569) (lf 7047274569)) (node (lf 3285391) (lf 7231979457584931782704) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286731) (lf 3441009) (lf 8781505959779352690736) (lf 286731)) (node (lf 7046832165) (lf 8412490002516081475612) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 8634058123372137234508) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032805) (lf 7453160222693544607756) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000833945388945089052676) (lf 1053936877918584839) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 131951865233436) (lf 7583703085) (lf 7583703085)) (node (lf 14564368581) (lf 8855446081551400173658) (lf 14564368581) (lf 14564368581)) (node (lf 62129856913489) (lf 8560009908611962896406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558702723204) (lf 1026940571136852058) (lf 116558702723204) (lf 116558702723204)) (node (lf 11806208975238779502624) (lf 131952938975276) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1117015867454554312) (lf 972874284790382640) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 972865486348124192) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1035933474257109016) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 8634085138372831739968) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 1044909887320260616) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 107757508788260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8781623053369664536624) (lf 1597587)) (node (lf 15772016811) (lf 8633941003393546321948) (lf 15772016811) (lf 15772016811)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 9150666052579048063176) (lf 8560009903114404757516) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187975) (lf 900825487650652224) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 105564659515436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 128657893703776) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 7010555464011580047382) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 15436144742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 8412670160794827784246) (lf 14161584323) (lf 14161584323)) (node (lf 6510321755) (lf 7305541231908302716936) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455))) (node (node (lf 53328528744465) (lf 954875276826345496) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933166964745) (lf 8633995070778330677320) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604255219358924836) (lf 8560054936911655288840) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211601) (lf 1044957166320730148) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 109955994812427) (lf 8560181070686570725444) (lf 1105927)) (node (lf 11068316686594672459788) (lf 8633995046589074866204) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192777) (lf 8486511196778003169364) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411765419) (lf 7969759128750899150860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 13422911560) (lf 3288473613) (lf 3288473613)) (node (lf 16577454263) (lf 7896161321232462676012) (lf 16577454263) (lf 16577454263)) (node (lf 48934106603545) (lf 136354877866086) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147495) (lf 891795194960723990) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 918820090991050776) (lf 14698127515) (lf 14698127515)) (node (lf 55531042021381) (lf 126456051843126) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195679) (lf 7969669054559328321544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 1071944679627030560) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 1026938369496236056) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 119860189937736) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777063) (lf 7305793433487435923464) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7305793449980110340134) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 963856091224653852) (lf 8560289158177139441734) (lf 900799099506311300)) (node (lf 7449600047) (lf 8412697168098940895260) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8855419057754612645974) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 1044912086343876620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3422740499) (lf 1117009264881107028) (lf 3422740499) (lf 3422740499)) (node (lf 4094009373) (lf 119858310889516) (lf 4094009373) (lf 4094009373)) (node (lf 66526426767385) (lf 972854493581082636) (lf 66526426767385) (lf 66526426767385)) (node (lf 1693419988130267224) (lf 7453205266386399789082) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537361549) (lf 1026915279751708696) (lf 10537361549) (lf 10537361549)) (node (lf 8412634141899923931268) (lf 8043735284817523802176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 7231844327605877866504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 855777391849848868) (lf 3522861) (lf 3522861))) (node (node (lf 6912663591) (lf 15301640216) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 9150666034429723279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 972852292208951304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 8781650069469870669862) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 8560172052492199690288) (lf 1106053)) (node (lf 1333122666856742920) (lf 9150359765465805717532) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12249052438445024641036) (lf 8412724216084984234060) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584161865) (lf 5903651734897633214476) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479126669) (lf 11543085063) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 8855256905078282829868) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 126458467762266) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138960) (lf 855766396733521942) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30238650343447) (lf 14630871130) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575585) (lf 8855301946572114755638) (lf 12953575585) (lf 12953575585)) (node (lf 104576584825608357357961242) (lf 108859906195526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 7010510433512864399392) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 12885426200) (lf 14966579355) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 125357211287616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007363) (lf 7231871349203642138632) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 999907975236206628) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3441021) (lf 7969876249829001691198) (lf 872488965)) (node (lf 26941055131685) (lf 7527172387765978988572) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 1117024664621465800) (lf 882782497342259212) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1433739) (lf 12886007872) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 8855473108646722584676) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 8560081966206000955414) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 15704342539) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 9150548930943806783542) (lf 15235342531) (lf 15235342531)) (node (lf 6510321749) (lf 8559919828922833928200) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 8560145022098342395936) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 1080976068271767576) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 792708306576998408) (lf 15638241477) (lf 15638241477)) (node (lf 3391829) (lf 7231916401692590342182) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 123154362794008) (lf 1044942872669454404) (lf 581639)) (node (lf 11879686285) (lf 7896161312436369653788) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461298487312) (lf 8855464092651374805076) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1925325) (lf 7305703363693911605260) (lf 1925325) (lf 1925325))) (node (node (lf 5435957257) (lf 963882476215304203) (lf 5435957257) (lf 5435957257)) (node (lf 1581239) (lf 8486457131592242069548) (lf 1581239) (lf 1581239)) (node (lf 66526426882121) (lf 136355548954736) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 909809593470238742) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1026906483658555416) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 136351656640566) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610245099679) (lf 6125012661583527231496) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260711) (lf 8781650066171335786528) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 14362001432) (lf 6644097059) (lf 6644097059)) (node (lf 128107668906181) (lf 9150593976835685220424) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143526599) (lf 8191237149027105013768) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 891803991053746214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 1080949681536499740) (lf 999910174259544138) (lf 1138699)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 123159664394326) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090855) (lf 5903651740395191353366) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269907) (lf 14228217940) (lf 1269907) (lf 1269907)) (node (lf 1432179319744348190) (lf 9150593961442522431532) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 136903762043093) (lf 82471627128854) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905708339416) (lf 7305676349792728727578) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 2214846491) (lf 11543085080) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8855392024062220468288) (lf 1630279) (lf 1630279)) (node (lf 15101313240) (lf 7969714090555602108424) (lf 15101313240) (lf 15101313240)) (node (lf 3178813) (lf 891809487940616228) (lf 3178813) (lf 3178813))) (node (node (lf 127005875364007) (lf 1080992560946429976) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 8265096220299510841420) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273498697) (lf 8191327221019652587528) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 8560081977201117233194) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 7969903263730184568880) (lf 1597573)) (node (lf 10994466657705893576714) (lf 9150404801462079504412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758931085) (lf 123158993305676) (lf 13758931085) (lf 13758931085)) (node (lf 128108608659657) (lf 7305604284502109274124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 900819990092513334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 7527136367765052981292) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 131956025983066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792259289136) (lf 6494001593950499291158) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84022336846697872777953286) (lf 15033171979) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 1071978764957499486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 8560036935707285307424) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 981894675969933336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 128655746220096) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 8191102041038283653128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 972888576092618788) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 8560181067388035842110) (lf 4630618117)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 117661971955796) (lf 16040714439) (lf 16040714439)) (node (lf 13355992209000575549514) (lf 7010510422517748121612) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1695879) (lf 954873081225707592) (lf 1695879) (lf 1695879)) (node (lf 65425170161687) (lf 109962706092076) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571222) (lf 128658162139236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 855766397941694486) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454856) (lf 16643981319) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 675614713312362504) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 8560172043696106668064) (lf 3522841) (lf 3522841))) (node (node (lf 123708011454621) (lf 1008922871206674456) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333810761) (lf 9150539933640156676168) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 8781442887394336833544) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 8191147093527231856678) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 131950455947288) (lf 8781695121958818873412) (lf 1630343)) (node (lf 3288719399) (lf 8634031075386093895708) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 126458065109076) (lf 5704933443) (lf 5704933443)) (node (lf 1974445) (lf 8781442889593360089100) (lf 1974445) (lf 1974445))) (node (node (lf 9731940489) (lf 1080976069815566412) (lf 9731940489) (lf 9731940489)) (node (lf 16644571318) (lf 116559775957036) (lf 16644571318) (lf 16644571318)) (node (lf 66526963769429) (lf 74775045734408) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 1044917583902015510) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477261) (lf 1116978477548142616) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747322053) (lf 8486403099391829803072) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926708908190) (lf 7305604282303086018568) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 882796790993436708) (lf 3522857) (lf 3522857))) (node (node (lf 124256223805603) (lf 1035951066443415576) (lf 124256223805603) (lf 124256223805603)) (node (lf 1044953874296258756) (lf 9150611991234194735176) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135805726941351) (lf 891787498379329544) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 909818389563260966) (lf 3490145) (lf 3490145)))) (node (node (node (lf 614411) (lf 819749699241558060) (lf 1044953867785797712) (lf 614411)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 125358687682646) (lf 48933972369477) (lf 48933972369477)) (node (lf 131407411994799) (lf 7969687076654419230742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 1026938369496236043) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 8855464070661142249516) (lf 12819292335) (lf 12819292335)) (node (lf 123709622493385) (lf 882793496149786656) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007677) (lf 8781415875692177211418) (lf 1007677) (lf 1007677))) (node (node (lf 2080595991) (lf 963870381587218456) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 8634040102376557953088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101264032) (lf 765686706262540296) (lf 15101264032) (lf 15101264032)) (node (lf 3408193) (lf 1071953475719790628) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981531652230) (lf 16107044888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161895) (lf 8781695088973470040072) (lf 7584161895) (lf 7584161895)) (node (lf 3457387) (lf 8781505956480817807402) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1044931877553176624) (lf 1204363)) (node (lf 11611234467) (lf 7822284264148849655836) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803301) (lf 6272613637970259607564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 253963) (lf 1035927978913873974) (lf 253963) (lf 253963)) (node (lf 132504104607889) (lf 8412580083304722071596) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 8634112177562782056544) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145137) (lf 7969741119849947774998) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782145171) (lf 15301640203) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570617411) (lf 8633995060882726027318) (lf 5570617411) (lf 5570617411)) (node (lf 122060489244826) (lf 6124949611188743929864) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 792721500716531744) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 1053952271081603096) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 7822338331533634011208) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604255219359170628) (lf 7231889363602151653384) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375437) (lf 130849266335780) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 94567060045848) (lf 8560262132181328658494) (lf 13221568645)) (node (lf 33538124849165) (lf 109961632350236) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 8855419056655101018196) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 7231889365801174908940) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581133446) (lf 1026930675263766600) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 8486421102795223040044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8855491124144743727206) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 7453367393773962166294) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 8855464076158700388406) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690001951) (lf 7231799291609604079624) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 7969903254934091546656) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453079196) (lf 1080980466318344216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99135754527523827993837576) (lf 8634040106774604464200) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214755541699262988326) (lf 7969849198544423469064) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178841) (lf 7305766428382346068006) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4899151881) (lf 196619) (lf 1044943972181082182) (lf 4899151881)) (node (lf 4228243499) (lf 8634040082585348653084) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 9150666041026793046100) (lf 6107586579) (lf 6107586579)) (node (lf 1080992568731861164) (lf 882782498147827724) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 11879456905) (lf 981901276328181844) (lf 11879456905) (lf 11879456905)) (node (lf 12752076954) (lf 9150548925446248644652) (lf 12752076954) (lf 12752076954)) (node (lf 66526426865689) (lf 792710508485935116) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 8560289131788860375062) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606860) (lf 900814488306286616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018385) (lf 720650709586149384) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 999890383049900068) (lf 3375405) (lf 3375405))) (node (node (lf 55528357404677) (lf 15033171992) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874296242312) (lf 126457259802696) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266394278) (lf 8781541966586139164680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 1044926379995037734) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1663115) (lf 963864887317676076) (lf 8560289168072744091736) (lf 1663115)) (node (lf 4362477615) (lf 8855491083462813499420) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879364) (lf 128657222615126) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1080995317913600174) (lf 7010483406417541988374) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1286277) (lf 1117010364392734806) (lf 1286277) (lf 1286277)) (node (lf 35738356162593) (lf 8855491092258906521644) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008925627905638600) (lf 792724802137096230) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227907) (lf 8191264180520473935898) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 954868679756480536) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 8265123235300205346880) (lf 127007083520195) (lf 127007083520195)) (node (lf 6778806339) (lf 891787497707962376) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 972881979022753828) (lf 3522881) (lf 3522881))) (node (node (lf 3288653833) (lf 7527046286976412385308) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 9150548943038434689100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 6272568601973985820684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309935) (lf 7305766433879904206896) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8239fc82d0e7d1bfe40a86fe8e3f209438f477f8f021dfa3b3c7810ecd1d5e3c087568e8f1e043a347378f021cda3ebc7d90fad1f263ec87c88f7b1f643de47b58fb21ed23d2c7d90f491e663ec87988e8b1f643a247f790161fda3f7c80b0fdd1e8e40587a28f2f202c3cb47e390161f8a382c8370e091fc641b87f08fd320dc3f447758eea20023d5c7750f551e263ba87888f9f1f3c3ff47cd8ffa1f323a5c7fd0e951bf641386fc8f0b209c3c246fb906a1bea414c8330df5204e41586fa901f20a437d476f90621bea395c82f0df51ad640986b48e0b203c35a42e98ede0ba2075c72b01d50036382800c8e031c0400646ff8dfe003237ec6fd0019045e072804b022d450e02a9142a29f1bcc8a751158da24452877c07d21dd43ae03e90ea87ef01fc1fb409b80f2026a04bc079012d07c602a81f087f301fc1fc43fd80fe0ff20fac05503e907ce02a81f283ef01540fb422b80fa08aa1c6c0570719048e02981228253014c094406d80a201b204ac0790129024e03c8092813301e404c412780a6049a092c053024901a60288068a12f01ec84b414d80f605321c7c057071d0e4602b83908717015c1c550fd8da243f2860c32b218145d60c2874f80a61d3a8b9c59300551d8e4058762a2e3036403c80950cba024a8b7c4f50da61bba8b6c77305dd0e4e02b8392a2d706242ad51698aae15648b3c4690a451dce3e787728f3b1dd43ce408580e2031c11d803501094596013836a8eb30e1425c421b8eb2086a8b1c6890b6e33128b0c2750d051c9621a85e681471c94051406580760144032515f89262fea896d12d011145762b781c0a2b715b425c51598f161c3a406c80d0f021dfc185515780fa09a405f43fb80fe0fea8aac05f13a50a7614e80be87ff01fc1ff511d80aa09ac05f50a782f201cc07282b522491dc605682a88e531ca405142b7890e141a158c2b70562429a3a6c28317351c7e38f80a285db1d3440a877105d9204641688110d691ce6051911d03591cbe3978738a247003405191230df91e1e40a8786a2a703b489047938eea1e4a896d12d01451c8639080a2a2a3451418547118092030c04280610e221c628a7c52708b614f4287514d8a7a327210bc075042d452e3aa881ea2930b8c141830aa233014401e9118a273014489c51478f561dd438e514590361de2383c7070f55450e13581f0a2831b8c89fc6fb103220b4415475590161d52894c0a9016644a2372c6bf08aa137c29486e48e171c2c3da513da1ca15a23e1c82d0f8544ee14683029037207440d47278e4e028a3d7c82d0f5d44e606f9128a26f06dc18a51358bda429288dc0d9223544ce21c8556a257035c895512180a6064489047598146448c3ac5131902a1d32388c8150e21019606b8064a24b012c05191250239019e01e80668e2f209c38b50a78d6a1bec853880ea25f209c3ac512d8e3e209438a512b80f200ec049470781461c1c39447238e46028a3c7c8150f1d44a601e8064a24f4494051472f902a1cba892c72f102a1c8a88dc07902d2446a396c8250e591cee3fe873a822f05dc08b478b904a1e2a891c8270e4106ae3a481aaa23b44743a450bf81520a823a7c0ed02451cc639887fd0e9d1d4603f90be8e071c0c3a847f3905a1fca890c2c50245447e1e8806aa23b209438f511b8082024a035c05100d5202634887098e12202288cc0dd00c9445e21a855a8edb0d5c244470d8e1a1db20e9c1d30d79445627d91138c3a1bba372c47b0f6a1b94385c70b1041444629981a10ad1443e0d48966a21b0a3457b4769906e1da2885c56722131ebc41687d2a20f1afc372510582260afa3d8c81d0f61440e08981328e6b1c2c39a510180be13446a350ff8f5a1f0641b87c0a1fb186437750fb81c20a8287cc6250ddd43de0db8576a1eb1eb43dcc8370f7143c687886bca1e70a7c14b80bea1e300940138596811f023c0da816aa1df075413a822a836706cc047816aa1db1b3c26682918226125a0d2c291034a0c2a875c271045543a627c86eea1cf159c872c81b103a1f52871c6c30986114c23c50e18026009c1b250df80a2037c03245558656155286ec07f085e0cac1ff50db8b861af286ccbf70c0e2fc286bd0d71bce0e846ec50d7a1a237ac1d28dd6a1ab02a40568556a1a702b405d81bca1a30edc1cf8ddca19f015c1c686d70715019e02880dd00cd43363c887fd0e61432e1c690c98b86172435e50c7816202dc01550c58d82169c861c6fb0fc2207441744b58dae12d402b842f0719430602b842f071542fe21883fea17b015c37786d10da60e4a85dc6ed0a0d42e621c80bea16f03c423950b58d6e1aec25b50b381ba1f2e0288064838720943e541bf838602a40df50b181c20c4c15450af84de1a022aac07f085e0fda25dc4bb0d7212d22a8c55501761542856c6fb060620ac41687769cb71b2c27286e49c07380c0968e5aa15714ac37983e52153143437d87c1214f20dc41450a58d7e1b8c2d090a390321f7e41687dea143090484fc6fb0ec6202c418509d8de614ac1f28510a137149c28750998d7e1b2426986e4a12f03dc0a650958d761ae42f185dd04f207c2849c6bf0c22138437350918d7e1b2c372446788ca119c015508f85121a5a846c5270de614f422d850ca1170a24120508983ce0832370c6bf0dc1421e22084471829) (ReplayFast.packedGroup 6 0x1f3e18782da8ebb11ac390c3330d7919a6022836706d6121c1ee428587d2469a034c0d700d1072e02785bb00ee18d40e5828504321d7489787750e420a3c3344285850e0a143e78668a55f06a48e1d1c30dcd4ab6278856ea55747042b952a98fee1f1a4adc125059925064ad808312814a9e40c87df0b3d4a9623092a38db61af2950c03d00d54a7e27d876ca53b0d0494dc57d0b3d4a661a091e6a5270b9c949529782d6010404b52958f4a1f92949c0830ede1e8c20852918db612ca947c6630b0618da946c35106ba00aa8b2c01322c94a2e17181db0506091a021c04301354a263f3875704194a1e3ec88068f5b1eb4942c7b9092d4a0e05880af00fe01f435b86d124e94a0629b925ca4ff076c2d34e0980fe01ec2904e05a4fe38242018e04a4ff10142038ec0a3c70cdc8f1527d8686076c717527ba42e15a293cc7b508f149de1f2908ca4eb19243258680a4e713dc24452718c6a1a423acc6d70eb13fae7f5823b1c7919ae33587cf8f9e1c9a008c0a5002149be8d8872aa4db49b411b822f1c9949b671682331ed944fe35f913ea4d715f42d0513fa27e49a630686e2a4cf180c2d0526587ca1432931c4d924c3115423d525f80fe01ec92b51058d9e441292ec453098e11ea92dc5370d9e044c2639259892e43d423d463b87ca18ea92bc4630a4517062e086bc901320243b752558ede1f8c2cf470d8ede1c2434a42bf8d960afc883870d1045459e03f807b22cd494e385847aa4a31c243b7524fa39a1caa926d1ef08f1492e35f86e1103249263ef87a10d561682923c27103a207ca922c043012d490e35286af0929204e21a8812a483075435e523f8d7a0754170523d884e0c742dd837aa47715842b28de8a47303840c380bea46f062405f5235886e0e42919c0272422119c08352318c0a17fc5ed522f8be617e42f68bd4a45b17fc2d3922ba1461b8a914c2e30609489e23584b1065e1af2160c0530581489623491d4a44715f42d248d5a42a02fc45fc07b05c122ce45f88b30682235245fc343067a22fa910c2e3051242b290fd1b30c714876348921b8e12207a8fcc7b10fe91aa68fc81870376058c170400d8f3a0032160c05709750aee15d86a9058104f60bb80e50279486613682faa42f1f5c414521580fa09cc05f521384ee07c2908c58f241f1b6435e42ed856a0bb40f4520d815a02ac33f520b8cb2196c04d5209886a0e428f9c42f23e5449e0b8912702351d0e29c82e7010610443a1815ea40f0bac155c21505b5093e12780db012d0a8e15580ab0545481621c90aea40715ec2d0520188a6130423d51ff8fd21f728fec4690a3d47ee231876ca3f3061c8fbc27305f547d62318488a3e70cac1c6436d8fb21fd21b1c363002e0db28f8c76f0e121a5a8f7c7b5105147b62938568a3d70fbc8cf51e9828e0b828f3c7af0fbe167c3578478a3cb1b6c25e51e38f6211e28f0c76f0fee18ea3afc7f10ebd477e11182e0a3bb474423d51db87de14728ecc7451051475e3e98566a3ab051c28f51d386b212228e8c7b5239f208488351cd8f6211ea3d3c7850f4d472e0d4856aa3930cdc2cf51c78b16162401551c58fe2203a14ec4630a390a5614a829ca35b14a48d651c3a28a0c128e0c1b5035e02fa8dfc7410e8e206c37d86a3220d46f689f86e0a377088c16d51b989f643e28dbc07700e210328dac07700ea46ba8d9c81b0fe91036221840c82bb068c0ae51b19036441a8d7c57d0c7546b622a85108e871e8c3a151ab80ee109c38f5159836602fc03c816a9ca30c8c1e1838a8e2f010c04a40cd8e2e1e32061c0cf01860334728437780660e741bb915900c146a601d8094a34f1534234851ca34b145c84b509b815a02ac84d91a38b1a19fa8d0c18b0245467e23485430a3946760648037081202228cdc187038146660ca8558a2e716548b95197804e03c41c991958b9e175435e51938a12156a8c8c32f065a1af210dc07504be086a8c7c82b06c946362308488a31710d41c951898326048a0d5c72d0355004600887caa30f149c3955185817206ea8c1c1790279460617a80bea173065485c517f89da11843b6517d8aca112a8bdc31906e945e64158368a2ef14d437d51718872426a85cc27b217144b621a838aa1af102404350d187a601aa865c32306c9429e0148366a13709ec340508b86460e4a41bc323071920d618c8376906706443a748318efe1bea417d0c30b4920b637d877f060920ae19483270d79209e13d82fa904b00f43e541178256045a40ec04102d245c240ac0712259204e02b90ca896b12d425b480b84c6429a388c0710e2120062f490d68fff0ee486840618092018231dc6f10c7518e637886388c6f1bc431b45138de6144a286c6f30a19168e36085a28b4b1b042d2413d80e604f2044c0710111086603a8218827f01cc09f4379809e0de21bbc04f06ed0dd6027837486f7013c1bd41e9809a07a208ec04b0239046602581188237012c08d43e780ee0f9a043c071010d11f6361847c89031b0c240447f8d8611fa23dc6c308f51b8e35f86e28a231bcc288450f8de6143a3fec6f321351b9e35f86e688f31b0c23c47ed85c6422a2d3c6c10b4d167e360859e8b431b042d047e1903a1fb23ddc81d0f751dae40e876a8e67207439947d9903a1f823d0c82d102503ae41680ea8f0320b43d04761905a)) (q (ReplayFast.packedGroup 6 0x14444a8dcd1b9e225c2ab80511b9e209c231850509161e6c2918899816e0074421479b8a12014402a8d8f0a32372418e83e70f361e3c91e86991ba5225e028839707460e7c6e683950a0d22561ca801d001e19542d783669087195432583f8904f210c37682d51086230c42e882709ea13bc46280b3014e070447c800f016a029c02b805500a2007444a8ddd1b32361c1cb81f91ba236d41b286550551225602b805500a20e846bf81fd1b21209e42e88431256225444f8113104e13ec44b4827912a217444f8113104e04ac42184bf00ae014427f83db066e227445382d11131229e229847d0f5e1f4c453489d85a22272453c52f0ad1227e413885d112a04ac4958843097e015c02888bb11e613ec1ed88dd066e14bc2b491090901225649580b305aa029c42e81c1108612fc02b8051112a227c45384fb07b622a419b92d30f5b1b3c22987ad08f9227e05b80b300a6227a44ac0b305aa029c42e81c1016e014c44a889f8ab23a12413c82700a6014405980b70ab23522413c92b01660b54053885d0382210c25f805700aa01446ed82af022622ec45588f325a613ec1ed92c91ae635846b48337259e16e415a82b9113e209c6b24ddb81660b5405381c1016e01446ed85591ae1376e16a885d112b0b4444a492b8166230c05b85591bb523e602b805307760e8c766812b1e79239632a864f1255225e16888968217043c0859122913f227c472891111f214bc229811321e9376e02b805120d2419c1dd8ddaa0d30e8c1d08df490870b544214fe783f607fc96e83131ee5210e7f382d10166029c0e092e52582210c02a80531db23f847a482030256229c83f861d20d14b9642180511fce37ba960c84311863f9c79d506180ae01541d1884f1fa2212c87e90689e77015c0288def07464182427c05700a60e8c764812b1e75212e427844710ad2116229847890870b5442192c103fe230c1dc82d100ae0144972884b025e21149739068909702cc05381c1016a014c7428e7d259e0aa487c884aa5cb1594098884ea583210c46180b3014e015c029805105a207049728d411a6a0e7c2b288a725824b9e30e83dca5cb230c05980a700a20704972884f0aca3f9c6b852e58166029c0e08843016a015c028812d1ae24b3c6af884b03f20f7431282a91ac5210e46180b3014e015c02a805300a2070497292cf10960f74312884325ce34e40968d60a5cf0154029812f026239ea421c0a7016a0aa405981c100aa210c42788570aca0a3478652e580aa014c0288d971d423c540978565109d4b8e146830aa5c3123c744437786320dda7d8c05700aa01446c88f599eb208147d852df8da62382765c05700aa01441cf83b91b21370602a80511b263d6c1028fb2916f07e40fd8db09097212c45e88e1116d230e6e092cf11863b2a425c84f117a211447084d510953b2e05b80b300ae014c2ac8ecb0aad209e41385e4a5bb014c02892db9d26360c0958f06a5b3015402980511b2a4b5674f812b1e254b4602a805300a235d40978e88917b4b4445e88f309c622ea45ec4cd09a222f2968c84f108a132442648e180ae014c23084b8916f22dc26e84d9117922de47084e3116d4b3e05b80b30da615626e0c8c320ea014c6e08ed4a58322740f38910a0d34b3c4204dc180ae3704247905c9b83014c4618057097601444799069258237bc6e088ab109a4b2605980a700a206a40e08d709b83014c0288d4905a6213444d812d1b820c3c6b852c1918641a40298057097602dc05a805525820b4c426889b00be079c45d88f921fa1b4430e91a38bc6468c2f252c180a6230c02b84bb11e622ac960884d0166029c02981a903823a12960c0531186015c25d88ab11e602cc05381c1109a06a40978f48a0d3014c02b84bb00aa01447f08d971d4204bc4264fe7816e02cc02b80530ab2155c3698ecb88d212e2461c85d20d2230c765473183d21cc408e48c3816e02cc2ac84ef0946126c7f386ed05aa4b6402b8055003a003c1b292c925a23d1479c8f331e224b542dc88b711864b0445952d180ae014c09592d1114d4b2602b805125914b6605b80b500ae015400e801b0caa1964327867f0bca165c35e52c99ada37ac6eb8dcb0736229a765d06910ba01443768fe71bd20b54765812b25913b2e02b80531dbe3b2c74283a9114d3f9e05980a71fcd41a642e80b70166029c27a85590dda41a47f392daa0d30b5416880b3016e156483480b505f6225496c8dc180a601446a482b51b814b66834805325b2080c76f52db80a601446b88e8525b302cc053812b05aa070496450698166029c02a805300a2365c750812b1e2a3f9e16a81c08b6f16dc7f28fd30b6a3f9a2dbd2d920ce16dc83452d98b7216ec8424895913a06a444a48a7917a21140d488a6a5af0ad479752d59e660ed47a252d391e606a445552d19d8e0ea476b52cf83ce214a966cd610402358a965c20304163c32964c05500a23c546b882031e994b1e1028d729153212c47081a9115143d624b90f508f14b167ad82031b014b0e0fd8deaa583015c02a92bf8b0a178a3e8c7b90fa14af635d81d6a5770c641cc837480d300ec034511f807e447a95cc43707194ade79281ff1e2d4ad605d80ad03814ace05680ab0d05086601a8261039208dc37f875b04314ac60e981f0a34f08b4119822b1b4544be0bb80e50239) (q (ReplayFast.packedGroup 6 0x22f4382c53b0582014c0288d6f1bce351c2b1849311e51a4e214853b05820154029804707460e9c7a18fdb1da640e4065812b092620ec44f42d3872a14ec1608057091a073c45582d3117a418482d448d8a760b0402b805300a235a46ec923b1a821234479432187460ea483b40318166029c189915c801b0e5405a8321001a1a4c01883a3073a0e9c382904b0aee225485847058d2600c400680a3874e0e8c02a8fdb03fe406a018c321001a1a4c02b82b900620ee40fd8f8a80630ae402b81cf072a02d40298047003a003c764905b075e033c82185771f1a00c438288950b5e42c41b380a320261004209865d082e095c82c8e65083a1d2a349c00d06420e5402b805110021a4c6ec82b91bae37741d58dc700a2015c6bf80531a82375c05a8047003a003c2bb8705112a16bc8588367014636b42008413082e197406a82571baa349c20e80350e9708ec42588148d2701441ca80b500aa1a4c6ca8de7072e37346c18577112a42c43a5484b907e044443f474b83f236c2349c05700a220041ca8053073e0e646a28deb1b96123c02880b5003a003c00d85770e0a22542d790b106ce028c6d784170cba193c43f91a71a5518f602b8051087b37741cc8dd081471e6c96f8626801b028c1ca8051087a00346f483970bc2373a0e5c0b5014e0aa2006c321014610f434983950ada00341cb81cb00aa014400e800f0e96363a0e5c84b083e029c0298051001e17846e88d3f1ace1bb40b8863d1b3e072c31886590cb6025c6be80351a49072e12e80510395212e02980510bc2374469f8d6702e2034c3768839883e0144023863d1b3e01d412e871f0e2a20e4425863103971a6444c869f1ba637240e58daa909702dc0538051003a003c32c865b012e0fe46be8d251b9208dc20280888c7b02d400d863d045620e632587038c9a18c231ec65b0433195c318400d887a028c02886931bd61bb41ca800d0cb21c0a006c43d0146014419086931bd620e42438dcb063213ac0298d4500aa364c05b80a7008e0074007884b0a12040c04a8d811a5600e40e38071001a378428c83f91ab618cc31e864301ca37b410c8da2801b01c418c8047084a101c42488cd07ce043400648c99bc2101c69548b3828e0b72425c0a300a20c8421e86931bd620e427580b70166156a41cc0510dda0e5428184a309361c1435e8dcb0b5220e445988c9067e238a41cc5a90e0719543184693872a01441d0839b1b9617862438704887b028c1ca805700a200740078dd7087a0eb43a58dc6887b028c02880571bba0e5421e44918a52498221ec05100ae1bb46bf805700a201546c888ab06e307e46d640a38642015c02980a3075e0e7482e8ec70ada178479c40a3864210f4425856d11c21c0c25f88f909d613e4243884d10b21afc36488390196015c02a8053008e23948208ec11f9234341d4837306e2124482786e1103e205c38481cd0146099412b90510d261a6442b48e58d920e8c1dd86e11032205c3ef87b92486167c472885091f30e5402b80550e0a23e41d18fc703f63e1247cc0551f9207ec7c348e5816a029c007801b0cb2194c32d864d1092215c04b883f0456110472f8ff9046e3e1a382c01d001e1c12470c39500ae0074007874b114f3cc41d18f329097015c02a884b1fa607ec7c7484b874601547ee81fb1f351c0e1ca801d001e1c0c3a5c4870e0b0da432c83648e07015c02987030746411475e856d114d1c0e8268ec10ada04ac7994321887a245215cc05700aa3f447658fce839f073c1dc83bb20c5073e82d83bd20bd028e0b880a30e4e1d2c381817103d20abc08982d705fa06b20e6c1cf039a1c12159c5bb04ca1c8c3c7837b00160c8418f912505720acc3708705102d202e096848f109910f62ae884b087a015c028880b1bad235e1cd8dca901710f4425880b00a23602405c84b101522a635d86b70971209e3cc8820901710f441380b7016a015c02a80511b2622a44008de71bd613844058925118716ec6f688bb8d321a02454c051087a0e5441382b71b960e6c6f588a91b5e22ae05a80a70d3e18c432d82a49153014402a889d83f2364a425c43d072a209c02a884b056e2274454839d03f63f22454c05700aa07ec7e7489d887a22741ce80571f1522764258395104e0adc21e8f86909f15ec2cf484b90960e9c21e80551f3207ec7ed484b904e227421e805720b5202e27084d5099223fc473879b8dae23822f2c39d209d1786095885c8893179435b85e0887b10f442583b9072a209c05b80b30a0a156479d443d90960ebc1dd83b90f3610f421f8449088e0e54413805700a6122c42e880b109e0adc75e88a782563cc2405c8270166029c02b805500a6007400781bd0382058c18788a9114e0d9c75e8fc7205a202c77d48a98cb2194c46b48a78caa239449889190afa4a9c373489f856a098c893484b904e212c44ec4e109c6216244bc5190aad212e02b879b00a2376402a8d9100a6350421e8449072a209c05980a70a0a122c4258d69037a07041878dbb1016058c6ab484b80a21e6c02b88271bb20e54283843f1096195442481a102062192425c395104e015c3cd80511bb2141c223884b0342040c437479b888e24cc3cd83a1074601444138395073e37c41cb82b71ba1225600e800f0caa194c1b3479b872e0e8c1cf843d087e0e5441380b70166) (ReplayFast.packedGroup 6 0x31ae26284d718d50bc617882dca637114423d5319a13e0912521ca43263229042988a50a63314cc29c8bee948714d4297853714854c5e52d853917ed4c563da8480a6271b245be53118666165a987c2eb06054c36238814b0a3d4c2e0cc8132a3df47bc24053098dae1772983c32b085e0fe2982c3d7007e0f72981c14d05c14c0617c82daa5ff1bc42be92fda186168277dcefb09754bee36885e6a5f3068c0cf89d4a5ef1b5c2f34985930a288a97ac4e109ca266a979c0bb05f5254e0d18952a5e3003446251d78f86475a977c4d70dcd4bb6223860f0d1d4bae235802aa2a3454488352e98fe2200a973c33307fd4b9627986d309654b7e23f92dd8f6a1f926f4c6c71bd24a3a969c5e90dcd4b3e262926ea59717fc34852c9886619fa960c5ff25771e8495bc8190dcd47e68fc847aa3b347640b052af8f6a11fa953c447104d4a4e3f988050d1d445e26c9116a4c700ac190c46d0d79073e0e78320a4c311548d690ffa1fe11e292dc46d023e4792921d1e7103145168a286e2a47b1f048d6523ba3a2120291cc0b9038148c62b590e5a1ca1b9a917c66318ad485e665844717c9480627e856ea3c3208484951cf8c3a177a8dfc183017d46ce37891e086db0db42d051a989aa135c5f151a7851a47c28d2c2690551468640c86e0930b06844c2519784ea1a828aec6c121dd449e300929ca22f13542608994a1eb132c4da50ef8de215f48f050eb8a724a4a86bc4e5255d42ee35f91be843705e410d41178196045a45ec5ed117941fe96592b6909710dc8cb4089806a0222246c3a910950b4e169848ca0d314a493150678bda48c2831c0c921ad41861369238a0b3114c92d4711805e1c4244bc18f112d1e4e0c78792a0a314bc900504d81e6468272dc6bf1cb541160c791a48c8b1914877502d8c8610541268ff99f1e3f4c04b4fdd87f60fe419891d49fa7005400b822b017a0fe27cdc1470a413e3e05580ad045600a41fc4e51886a12847284f8d8886159a7acc4f70add3cee40d86e2918306dc2b948b989fa13e4460834311713cc684f82429df74a448ba4ecd89da1222765c4f723e93b262f881db24053a2613581f69ccb17c40ed820f24061f7c3a94de9a366441a6f0c69724361b9a354c30f0d51377e18987a69bb710e46eac1950aad368e3d7847a9b430d0c9114d5b8db61b641c74d578c0217d43058cb09a930e8c2144cd797be198c5f24cd58db216142ee48018c1a17dc5ee41cf839e20023ffc0df05510c860e78deb0ffe37c20e7c321039d24c6307860d17ad24ae2f586010bfe2f7248ccbd7245e2f4a488c4ab222d23e606b91a891e7017c4fc48e588c6147a471c6bd105623862c8802a8567074487541ab9eb207fc159411782ee04ac0d58116912f10c444b47a781c21e16150867b8cae0aa233cc679017a19ea1a4c3ab081200dc064841f06321e9c95d878d0f1e1e143d4834909b2112a3d3c3ab081200dc06484c7099a0d243d3844a91bb131c26684d31895235e18c841f081200dc8ce88150e3204443c78374918701b403580ad002e0e2a45ec6c70af64a9c37148bb83f234da44cc1ff040a3a2241ec52908aa11e241dc1f91ac120e66cc8db503f2361a413d2170ad51e4e28c814c84b7096c38f4705861615ac3eb877c8bc31ae416644958e2a021a227c28905c60c2a214c429075e0ed482f4429a0820eec823437b8d9212543de91ce856707ec7b7425786e235fa0d3c6db059905d63708031904e0efa006c5e10e0a113c12b800d00ae01441bd87930062375c2b1891480631784382844f00621bb41ca800d0a76015c02982570a0a141c24184bd0dae20e41bd8793091605d42f484bf00aa01442148899034e0e5c2b18d8f1ba616ec48841a780aa01440238d9319aa335c6f685bb1222214c492883d034e0aca41cc0b7016a22ea3c9c05700a21d2e6b38d6d072e35a2227c05700a2113c6e38dd7075a3772227c84b1ba20e5c6f5437b806202cc12b80a7037a0e5408190ba84af1c142f08031001a02d402b805300a2011c00d855d0e9622f41bd8dc71ad235040bf8dd7103a10841d68d271bba01c401b80c9081223746d68257089e2054345822d0466377c6d0863f04550dee1ca805300a20dec69f8d6702fe124c4258dcb103a20ec6e88d25019220e401a8d7c86f70e6c18c8397085202dc05a8051008e22646b68deb02fe124c40e8d2b11ba36bc46b879306f616cc46148dd8d3e42c246bc07104ae031c39448cd875a375a45ec00d1157066429d8572913f015c02a86d70bc5226602980511a7e22561cb8d4490970e8446b483b80a21bb427984f91ba223741a0833d11ea1964466474b8e0a178402b805500a21c2e6c88d8f072e364a044c23b01111c1e40f86e682eb014c028817502fe34d2382c05f10b9113e383844e8bc300c41ca85e08d271c2c373463d80ae014c35d86b709790ae629e890081471b248834031801a0154028803101460ae46d88d9503f2360a15cc53b05820e542b788bc8147015c05182b90c7a0ee40ff90108c7b015c15c81ff20250e961d283b11b8d00c6018800c891b123482183bd208d12361d983b520c50b4e1ce83a9074e414a018c53b072a015c018857105a6072c44a869f0c7a073c246463d8c7a0c861d383208c7b015c02888010c7a1c12169c3950a760b0418682d30d26)))) (q (q (ReplayFast.packedGroup 6 0x453c0818bed0bea1b0c554940f0276305c4ef93d917a20f9426e92609553187c5c38aeb05c630422fad14f0c3e040c30a85f518ba502c974940c8beb040ca07813b17da453c30f86150bd21b0c55492ed27c617d2554c6c3271e504ca0a8c29158a30945b182e31551504e3618be5282e4f8aa07c2dd05a250228a7c659229e305c081914f17f2453c606938f05aa453c0818bed17561354361940f158a2d8c60089b305c614f48d3c1a924f5453e16a81030802504409d940f229e3134200810317da4e3ca098bc515c62dfc19e93e705c6469aa09c45517a20cf49f39261249a0f945c382e315d54f9e26184dd1389453e2008103281e504409d8bed27ce50645dc843f229d503e07f810328224ef4a09940ea29f506c8a78c36a837132427189b4a8334e3c16a810308022fb4a08813b27ce505436190ed282f2d741718ab6a82711aca0950eda1da203c3e093e0a82b1154361833d09aa11e493087b507ca20a45cb82e316054f9e0818c4327ce2f1aa09c6d3277a1af29f3c40102060b545f6833d09aa469c976cb8105c62b9a8d3c6c3271e47ba885c33d087e1354885883ca1db4f9c5f24ba588b614f48764abf887e209a554c6f10f4220145548443234d2aa65d28aa925da2afa5d2c289211e1a442238663174950469e79377002a00a4a07c3650b61502e62b8b7315ae3184a058bb8a42f0b0c16d45f5a7124e3c3d0880519962f9466085f5242d502e2fa940aa81b2fe46218c5718c20f949475409a3ee02a40c39296a7c71bc441487c90f422014a04940d281e502c9f1540f96c64f845c0540d98524f8464b5409a8122b5a8fbc2e123ee0b72976c66325d9502e144908f0d22111c66b54098de21e844028c5716e63184a03c663280b0a2434852179606485c5cb908f1995200e1ae85b08fd31fa44014c1195d6304465282870bd2188c8f884411799500e60b93e1191550069c9816b252e02b41708ff922d1439e22190e6a7ff0bec16e53fd8de233329fdc4690db64e7a9fcc43107f1438e19e90e2a7ef1bc43d053f5870a198498453f38b0a4fba3adc27903e11bfe1c283dc842f072437f875b042d49be353926ea7e316142d853ef870a4c22967c6c9259d4cf60d4830a97db4cf45f653ed88aa0f949f5c4d5067a10fc23c840b0f461eca9f4c28906154f9e26a833d26891c0639d8700a1cf439c88347fd88aa1ff29f2d1ad18560f9466653e3958a2b9c9f0c455213930e600a802906c92fb661c85310a4e2fb261ccbef0a5630e29efc6a724994bbe99e938f25dd4f762c2920ea5df1e849ed881925dd4e3e378938ea7b74cf45e88c8b27b2136c9a253d9982e0cf45e853b38b1616249d953d785c61caa9eac4d709b6137c4cc521fa43e1b8a61ec6f30de230f29e9cc4d09c22ee29e8cc4d09ca270a349c69308f94ef60a18141028e01ec2c58589218e4ef49d953cf8b164dda9e6c28306054f2e16193c4a79310c42ac53c7851247c2930c52924c14f1615982daa787006c0eb8225017d4f0603d802126ed475e36586c7168d453e8a7853d23ad4efe35f926ea77b155c31e53bb84d2036c15253b992da133456f53b780f601f416f53b589ca132c2708994a76700ac9d8c14326ed40ee81d84d309ce2eea81dc999099e271280ec0ad0aa53cb617f901c9e533ca481d85651e593ca62b0855f1e514ebe2b1901aa75b162c0eb53ab838205aa9d4c0bd015a0a924d4c5310a4e26a29d3c6f30de2324a9d2c53d21554e8e1448302a74309a4115464585b6191435e539f8b161af2846c53d23ae42329ced385220d209e2718826a73704ec84e539988c213bc244539783da4e562f185df086e0e2a9c9c19505b94e46352863692b71b5416d82dd056605040a1895aa71f1bcc64a538d996e0d0c61253458de64d129c5c7a10eee0c2a9c4c52f0a4e30f29c3c32507f91eee3dd87c4a70b1b2c5a440938082024a9c1c7e70b414e0622d850ca6ff1b642c886bca6fb01049bdc0db012532269bd8c890a5a29da9bdc5270a6629aa9b9c6bb0d724dca980d30101de0b829bcc2e3104d4dde17082dd04e608aa9bad3750a4e14c46065375982e14ac645537383da179a8dec6bf23794dc689e9106a6df428c370536d88c61224192936b808a0d9a0aec08302b94da65b18083154d4d9e3638c1ea6cb1b5c35e536385ee0b6a60acc15149614c453b4c158a7214cc60a4c0f981e14c42998a44981f303c29c8a6ea6c31b64471535fa6be305c29c8a78a6bf14c42998a4ca6bb310c2958bf8948314ac520535b8f0a1a829acc60726af48ac94d53538a524d4a9aad29b24f349e43f25353868649829a8c5290a6a30129a7c34306822e9a9a6c34324994d2e294853518194d263ec8778a68f0854170534588aa49329a1c34323cd4d060ed90a4a67f0b8c414533d8a5214d42978c028ebb1b6c3ae533b95262b84089896ea6030b84980814ca6731d8c3fb82470c6e09f433086a0a66f1f649015335842a46ba98ad3150fc94cce3f48816a26b15ec3639134904f06a441353318efe4522948c46925214cbe28d86bca65b03848c282a0a49b1b0c926532b8f6e1cdc09c427584ea0b6a994c2eb05b54c9e08993258f6e1cdc09953238dae0e1425953218c0a4a7298fc4fd21f143be1a186c310521cac87787a50fb2103c11b8da0a63b0fe4390c3310e41) (ReplayFast.packedGroup 6 0x3e3c32a9267283a4e3c08187fd12de2b5c0d484d9283e058c151828d0c063c843768f24a83f25bc0d482dd05d641a43db877f051a0c223fec5270d820b8c14487a1101e1ddc3e093e9033206a44e1941f0ffa04ec170816b042a0204798541f8d82158c30191f0a83b1b049c7941b95ce274c0d482e30206310c29787a10eee4fa2a0cc6c10c064bfa933c98f1f1e2e045cb857d154e040c5b990690f661f8c0ed9266a82f040c62154158afa18e29fdcb8f13ce2be49fd8c8ca823504c935523fa47e4dda7c7d4111f1d4f260a391d50a464e4c9e44f8f828e0b847c7939305a247da861c6f121864a6aa09c7670fcd3cc617182891e6150461688415828e0b748fb9393030e148420a816a901b203434b41378226017c09b856b0fb71cdc3ed540da50e1a5aa05c1131d5d50061a09344a7f7149c8a753f5851a3c929f6c5830d9a198c9f5c1e70b794f9e3e493308f771eec24b53e5a55218da9f1c02908e54f8623f92dd2535495e0a39256a7bf0f9420553db8fca1e641e053d983b64e9299ac2e324f549861f28343107a49843d9813b0fee4cd417053cf90560d9a34ac45b0d294f1e1a19344964f2c9c4dc8113185d4ece9bb82e1004a4eca9ded19107254ece014847324814eae36092fea74b0d0c41e92dd0b4d4e8e1a19354a72312dc25c84350aad4e264d993ed13492eb6a0d8bad099a264a5ddd3e71776131c4cc45f58cb217d40a382e126ee0b749478f8f272650048fb81c127f64de605685589f1f14847ee8ff91f1e02ec9d5532583524c9299fc53b092d4cc6378933ea51f051c17a830f252e02b47c791691f354786384877aa39b1b0c29792ba85570b8c14186fb215a1d9c120c2eb05560902609c2891825469e306828d1bc12bb65768c48a11b1b0c8a74de9851a2a52386c77722911a5617193a48beb196432985f51916040c5f685f50d2a3134655845513be183426f8bc48beb196434a85f50ca62c0c6128ccb180627ca2fac6530d2a17d464b8ae7181a300c4e945f582062fb434a85f5271e1c345fc8ad718c2270c601c4e5190d1c3622a84d70e1a300c22a8c2913ee37a43e293e102760bc45a686cb0dc937a626b91cc8e1b135c35f91a725de135c35f83e5088637a484691e10e1a185c4f68b9326f22bf2386c4d71bd21b7c35f928f0e1a25bc5708afd03520e142b593090fa61f5433087f3272246c2386c70d26f219844e793ef13d94a3e5c98b7d0dae0e142f193cb05ad469e22a8b0717360b8c92750ab8f6a11ea34ac695194e196434a8ccd0ca6040c9c4938f18ba2c0c6128ccb13e61b0c22184d926f20b545cb46958d2a322c32c869521563262386c28905c61c32855c10317da194c9c78c4315ce30344e98c970d86110c26c937905aa2e0234ac6590d2a32b40818c4d02062fb49c78af1182e194c655828721560b545c550ab8d86304e17190aa95db1b0c6098b8915da0b8c14190ab901e42b43e082eb15524f8234ac659020642ac63190ab01fe4f042fa8c2b12722c244fc93b309b2469c34a8653199d1a5638483e50a4e110c143908d190a1a542f48696a34f1ecc83446958fee1c24947869527ea331a855c2d50cb2149c9c7810321562e745848c6305c61b0c40786fb0f821dfc9f2813b05ba194c17593a3199d42ae293938f020642ac5fc8b7315ae0b8c32989c318c20a8c0d48443051245243bb8d010f4142ae329938f0a4e1b0c97785f5054646a485591a70a7a4782977cb63158a453c4d951a7a71e42ac29e86c30c46149c1f28443234e13648b789cea3c303fc9e093cf277a24049d951a7a3c22a9c570828d234d47869c78287234e2df49bc89cea34f1b4c27a86bd202e11ac1fe50ab8d86149c8558b63158a26cc17184d9234d42ae22a86c30a4e0f9422190ab0a1a1f0c3e9856709b2263c171896ea3532e6c58389f7229f0b8c0d49093a6621bea305c43107f517d63058c952126182c2fa8103194e31745f286592352309419e883d0f6a4782849c60b0bea3332305c1030c16453c6458659178e424c40c87af188614bc2708c0d067a1202974c2870d21453e30585f51931182e32c860aa21711ac35e4c038c1a2f1692986e68c1717d43058bc50206300c60b8bd1189a0f9419e84db107a49843da813b10420bc48488b3a9807040c5f685f5178a442c32984e118064fb456b8c8718c1300e2708ac5185218442238c02a2172ee455b8bab09ae321c876c65317d1321e2218c118c1a300e1438de0978b040c6568beb18c6149c9f6865918552aa609d82dc8c171964305482782760bac16e460b8206182c626860b0bea32b45788b8b05c64f6a305c10317da17d49c7882702062fb49c7860b192a11546128be5282a4fac285910a8c17182c2f4810317da17d49c78aa9181a32645c08bc715ce0cf427082e327be46f2554c6c30c1617a40818bed0bea2aa49f68b6318562b1417192ee95531b0c5f5941725dd182e0818bed0bea4e3c305882797f2318c56b8bb916e610fc35f82e3104e270a305c1030bea194c361941102762fb49c78aa9181a32645c08bc715ce325c21f860b17892aa63618aa9282a2d8c6158c29158a182c2238bc585120b8c8f84aa98d86505c8768baa8beb0b5432c81030bea31342fa914f0c3e040c5f685e9271e1b0c5548bc515c62dfc6018c8705c611049e34aa9a71e)) (q (ReplayFast.packedGroup 6 0x4f040d9814726ee023c00d80bf07d215147cd5403882a310a620cc410a5214ac5fb4c41988214d460552a986822ea2611c33f0c1249fa3fecc5b172a308c171934c8beb115422d8c34846317ac3318230892b4aa484e41b38bea06cc64e85f5036632dc08181b30bea500c3fe82cf036617d424a8b42a83312f41c28506a4ef4c6c91f4495892a1b2c2fa81b30ffa49dc2f6941198a6323437289e6a4ef17d40d9849518ee314c4f391a9a35242623fec7fd092a06cc2fa84170de249da9fdc4d709ca26e293bc6bf27f5105e0a38469082d1ff60d985f50ffa149ca0892771919504629781b30bea314a3fec4950de206cc2fa86bf0ffa1e8440c8c772132279aa01c52f18a54f0e2658c2e892b06cc24a85f519794ec69038302a73b12fc84853418dae1af4470c58f11c14bbe9bf802aa4ef118c0a38417050947e626989de8367040c93b91f903663134947c4df13bd49de0d98ca702064a3c379850923f206cc93b8af125de2e2c1678b3b26431b2c83452ef8d820b8c3d088190c0e1b9a947c1b325de4a3c65352ef8366322c0a384690bda105e16e923f058e105a947d1f903662bc463792858d924a3a8fcc1b3092a32b28e6c6d711c546a640c87af24b941a62be91cc8e0f1c1c2d047f7a50a205a20bc147082e48922f6d3c1028e4ddc17082b320d1105e2a791f6850b118c9e441b3820606ca11ac61b235106ce99087f7050a06cc1678235192a4e1437289f2846b0b3c2be860725de2b9c59a86cb268106ce99087f727820a140a3841705ba0b849bb865503660bd4159801b20d248549e483e908a21ae47cd8235217217a42f685ff23f23312990c7f7050a317456b82cf13862cac27292ed8d964a3e30381db1f1d473630393408fef0a143fb928f25da135c9c7860723994bb694792ed08aa4c829c4c2fb04f609dc224528f96e61afc9c78c1315ae453c4e147f7850a4a3c29784d70fee051c9bb82e105ba0b1c92084512643181c11a47f7828e0b8410a828523ee4e4c8ea852108a20f8423d87b30f6a1fdc41091af27394a3e0a382dd05d62dcc56b82e31386181c86b42858bea12541428cbca0d3051c17081d500520b7417a922508d2153429193c303660fe23f8c38507ad105e0a382dd251e0b82142c495195a125458487f120d20a1424a8416a2b30a1c1094f3188d6163c9b2456986864c546d04417999a32644fc9423185619546678f3103b6180c2b487b2850b4f0424a85f5028e0b74170937705ea0bcc159801b03aa0c3c947816b0caa45640d9806507d20a1420b85231f36140435c90b9086a179c1ec8629039e2faa834c7f1092a2c2424a86c120d1430e2359210a0d314bc9fe8b9d229e27e2798d06913f11fc624a8c6283bf0b8c8ae857d0d82203c3f88639084e1cac3ec93210f4220142ff8289266a3cc4861869703be03248318343228f451c22553758d8242b299ac5ff28221fb297fd2dd10794bbe22a82348e0f1f8c383527b868612028fcd23f05c21aec15985dea3570b8410a91f8846b135c2978bc484631b0411887a1101e4bfc40287f10d2208bca0a4231846220143ef87f324d608d4a0a4b7f83b62dfc3734f8f8dc22dfe851926a96eb137c26289c496bf494c37047bb8d9e044c3dd4aeda5ba36823ddc7bb0a1d1a563f38757211115a63f1926a892b15a42fa8c9d092a15a4653449596fe12547c7856902060b545788b5f17da322c6268b7515da1a544d58ba1068213749a246958de21a52576c6f1284a2bb28d4c38508912dfe7c7856905aa2d7c57881030caa1bc43608c8b23522e24624852904831dbc3b181db050609045bf51a9820649dc5bac1db28312d7e57882e31715125616a849495c700949d849138d82488224ac103092a3e3c2b48ae305a2244a571cae3157a2dd456549138ad23e3c24a891317da1b0499887c916be04eca0482dc96bf500c626491396be2da224ac1030ad22bc42b48f8f0caa2e2c93d82db042a49dc17184010afa1bc4360814f0ede1e848d491b30ec61fdc3bb941519564fa433387ed1e6205cc48981df018a46ac24a527b85d646a493bcc8b0a5231328d4c6f10d822dfa5bacad912ca131c9304b5f96ea2d7c2638982a1df10d42244b7f85c60a0c8564b5f96fe49845af4f8f85aa3e3a609c52f0a4e310a55fc61d22dd15a616a85f51f1e15a4a1047fd971e0b8c57c456998261ff47c7938f28364dd42b481030a4e1b049778abf13ee27cc4e1942527112afe0818abf284e2c0a55fc1030a4e1b0417191a9284a2afc5f28bb90d2b0f9487745698d824cd42b489f312de1a544e745698a4e1b040d494290a7a133493d856905c61f4c58187c324ed50a629386c1229e2b8299ac52718022b144d9853d26694dd6a0d86c10ffa3e3c9ba53358352133499a5375a71e4dd4573914f13a5509636984f521f1506e3fe8f8f2849304e3fe8f8f284a040c5f681030d824e3ca0d8c13158a2c0c4b79427a8462b5a609c2e30f421ddc9f481a9136627cc60989c2a84b040c5b18b81172e263c5b9942389b249823fec7fd0bea3e3ca10d38f0206314c36193fa8ffb3e3c32a87fd0d824e3c64b91a98a4e46a21b6c28d284108c62be8691046208e41b69414a843180c34851f9a3f25052a0fc3e105120b8c36086fb0ece091c040876f0fc6488ca0ec3370831499e171933c8ffb) (q (ReplayFast.packedGroup 6 0x49bc2884a8b9516494c8484ae389e21fc23ddc6d90bbd0fa63788c5c854f08c41f482a71b424d2c8138b010f76308457f8ae319211eee3dd926118511eee3608c0915ca1eec9984b01a71e06cc2ae8b01029e077c8d6cae724c22b12813cb81172e393e9308b629b434e3c153935d1b410a9e8d68e4f0a52325c1538529204e2b9a727d22924b2332c9149259160e48a492c938f0d8206cc99882e30f6a1f243958c97268a46c419b86c50d9249dc9f38c8309e2393a92cd25916032c0c9c78b00a4b317fc9c781b30aba053c0ef8ae708aa508c8f193550d8a1b2419b8ab715c213c437388190f5e1f0c7279276a4532e6c5cb9027154d0a46229829083bf0b8c0ef8289042a4ca49ba51e38bfe2d7a8d6cc5d15ae3184813c57d0bfe076c3834da195ae2dcc6308b0185c6144e36092c087d308c40a382dd05c209cc1f48da127fe0b1c91f84510a262c04813506d83b61fb2813cccb271a17fc3494b01828e0b7417082731b424ffc163923f08a206cc41e87fd160e2b142ff895b8a6a4e8a3fec6c10ffa14d49428c008ffb49dc3da882126624c4c883451398ba105e0d9883d186e2b5c364906887d3051c16e82e104e61b7c04782f905ad0ac61a192a8846306cc11883e9082e20f44ad85131602324c22a82b10ff9310627885768ffb20f49d38c410ff9144e11883e9082e256c0d9883d0a253f7639587b124f5256e11883e9082e318a41ec5432449105e0d984f30aee06dc0b1940e87d308c44ad83e8856317b464984550a5206cc0db88c10aee14ec24d84a309e248fc5f1813b05610fa61f48c630bda326422a8529036606dc46085770a76126c25184f1247e04ec28787c50f6220f41a08bea87d34ff4360841718c60fa45808b9519260b8c2948455249d393e22a85290276143c8d6853b07c215d40b2841887d319546318417193211541f4495b85aa0b444ad82dd02c606cc279857692b706cc2798e4f12b647dc76ec1630aed393e2798571036a1aa2289cc9924c230aa118cedd0462144c7ee8e4f19993f7629a8c2a9c9f2c247278c2a9dbb08c42898c629c9f076c2b44da1836602ec2a38b679fba3e6a289c2d50a252b8e17193c68a27144ca078147028206cc32f8ae316ce04941b182d118ba4d3c63f89f316922f940898ec30dda18247624b6789fa189490085770ab606d405e843926b51eee3da927a8a27503c16881470a261eec61b926118011eeea078147027606cc32f845b16ce4d2c93089b31646116c09d87bb0a76058c2b94b678afa2dcc56b8bf905c6076c1f2909d0f8a1f1c3ec922324d60cdc19f85e917724ce427e840907ae43748364513981a31a45738c430686114c9a584790f661f8c0ed8da0846308c4289495b82824e4a289c513122606cc6428c631932230429d89f90fba0b3c5a747dd8a52114c367811324b1144e2898ccc8ebf504c1234513990a318c229865507d32c245ce82e30d82333c1448307193214a45b343078366051c16e82e1042a09cc0478547035e3e6c0b583e1010246bc3af824284630b5411842a7992a14a462e423184623b742948c5d0a521be40d983e90caa2dcc56b8c3718c20a2422d902717721804153830716561b549d9813b0ae614ec0ed926b0fba1f9c3ef87c10ece201428992710fd90c1e30086cf1386044c0ed926b0fba1f943ef87b90e6a201424c908f074604d2153c1b30caa31843008b7315ae0a241f48199036a06bc87f86d512b60bdc9d982eb054e059418387770ef61f7c3f9870924d6423c94d833708320f8486e91af046e0e5c72750ff82c647da813cc6116e62b5c14490270cc6105462b502789fa4804a018189036a156c05e8439054e409a76ec1b307d219546348c951886325c2298edd178e0d0489387e50f6a11f276ecc9715ce2e0414484fd2402500c0c481b50ab602f421c82a7204e198c3decc8f082b1b44a0f43e9828e105416e82f705f2023a118c2d507d208c40d98c5d21fe1b543de8b9716063b745f250ff8366317428493b30276115437986c1172e2c0c171880f268a1f041a0850f27822f92158c34121fe143a118c1b30caa0fa4a0d823128021b1436a82b08f7b11542849201280614ec0c491f70ab604ec0b284310a1e10648f187c4856311542be86f30d822e6c6418b0727ce2d3417193312402500c3d087bd0a7606643bb8497056248a2a00c1b30caa0fa4118941b08aa14249d98141283a4f9e5cd8b0717d23b7617194008463506c22a86f303661954571942327ce1b4436a867904622adc57e84fd2402500c3318189024a4cec76e42318d8208c45ef8b9328060a24171819927154f9ea0d84550a1206cc9d9813b0282507422a942327ce2adaa0ec4fd2402500c377855b02ca17a4218941d26a94f9e22a94230de61b0411894212402507c29d8b9327ce143aa11c3410c024d52a10c4550d822d9c5ae541f89fa444aa0dc65518c21bcca0d86d115ae08c462b541b8a124ecc09d86f30d822b5c5b98c372662116c3e4851103b6507a1f4c2d507d1500e27e8576a15702b42ad4913828e0b7417982f5011d0fa632a83e912b60bac17b82f9011e4e3c5c08ae71226325a1f4c415192a10541f48b812156114c63450aba1562b9a9e0c53b240142ae3608b67a1564cc21f4c6550d82500c4ad82eb05ee0be4047938f187e2b249108b66811f) (ReplayFast.packedGroup 6 0x12e295dc6bf0a720b9495d5293a52618daa15c4fd0ddd50a632a865d0545509e0b3814ca843074c0fa541f87264ef401482cb03e95076212831d06e91e563d78794a83704ac749540f8dda3a1aa04c5310f413e362988f8ca80302dc05a86510cae19f29ffc65703654fa645e8850a6e314bc26b9370a437486c37151ffa3fe16fa9f3c45316bd4f660898ea2a7ab120c35e53b58bb246ca063c6d3276902260638088a36f14c48db5233805248ca46bc04b11ad042e025810aa7a71b043d052498d8249229e6c299052602fa9e3c52b0e554f0602290e1020d4ee62c7838aa76b13cc37753b38d92134c37050e38a6a438a9d7c04506c94e9e2018f42a74717cc8de538d817202ec33f51f185a637348f88df0a6eb12e492c84b6a6cf0b1c35e535d8ce24c229acc6730d41035e06b809691a714a429a88d28baf175c35e535588aa11fa9a7c6d90bc548e60559238a68b12948c853398056050c16e510b8db6442a99acfa31be207ec7f1533182c6061e16e818723ed47f62a191fca6534ee45774feda4f61a82190c6d706413da603d807d05c12dee5bd8c4d0a6a305a723ce471fda394c11b8f729c8f3da4117823b1c8d3da671982331ed139a67d08e690476408a987c52f0ad54bb605280af05414b4e07081c0a58311a4951527b817a49ea954c03f00d5062e0c58124a50b4ebc79050bf817242fa93dc0ad0541418e01b9062a4ef0c3c16e527186620fda937c2e3279942ae05490aaa4c309dc0f9468384f61a0a92cc4350719478e07f91e2a4a71afc95d50119b5e402c1ce9010a3e30e6c6ec414588e205148f89229a7f2148a8f8c51d0a3e0fe40a290c6a0774ed481d51e581ea1af28f1c0f9005512a605d838c893f12a424f86bca3bb2bc4573853d15c13ede34186a09b6736cc7db820b1b2d36ce10082031b6546ce13c81f2a35b3e8481181f91fc12dee297853117f10ae648a82b9121526365bd898ca3571b6c190518981f600aa88bd11727aa4f4a0d3cddb0aae15440c981a6a22f2fac63184d519592eb688b8baca303274c29e89cea04f01148c74ff9824247927eec0f10d7939ae0c485588e2337c43888e6a9d7b24e42fd89269a0334048f8408d811a05aa6d0c6e319271b243638c7898fb09bc1544c0985e646025b2c9d309ba2f1a261cb6518121374261898096cb2d945a884d112fd2dc69a5935c931b26345b84b7b96f613145bd84df130130264be84c716a50c1e007801d00a2015c1b583d8811f08c404781b303bf12fc87b408f8caa040c118808f1d7a0c1a047cc0904620c1c7d28c7d09be12fc047938f036615740a789f709be263c0ef852913a531f66308b7303b60a2417185ff24d64cd43f382150efe4c3c16d430798120c1c1184c67833215da62dc43507b92e5626989be96f72d94269897e860f0b4458484bf011e06cc16893fd0d820c1c62d8cc9172a27c464982e309ba131c2948be31fba31f24c6cb7b098e2632047c14705ba368417b808e860f06cc16893fd0d822e746678c6313f20b8c1448c67098e0c1c6428c990a523f7637d877f27d206646204fa595ae137c4b74ec19d82136c26f89a49d832ee427389c29d7b317426f89f2936b3af476084db09ce26d2760cebd1772137c4ca4ebd898a133c5dc4e4f89a6257a563cac7098a137c4b14ac7958e134c4b04da183664e4c0d785748ea347ec3a84c6793f213745f54c318dae177a610cc671b4230825dacbb513e613742638bbe976b30c44de84d1176932466488da1134a130c4e74da189ba131c5e14c91977230dc26889c298cf30d44e084d1176d30864d184c31399302611884bf151706cc2bb8a8b0365301e56a8adf098e25b2599cec11a7e0e8c75e4b01897246242594aff87ba4c143e5476d8d962d323a8c3570eda11942bb856f02d21d4420c4879801a21e2572c1470a452a2e0d790fe922744641ec47fd815602a417d45ef9ed23e5c31a8fa48bdb0c8c1c744178afa18da118c10304610a9e2f78cc284630a9c2f6841704620b3c32a87fd18ba244c5818c250c0e4f62489cc0716660d0c29a8607248642423fec41704620a9c2f681b30caa06dc0a382e102d63fe429184510ffa31722f6c2a7059e105c15382310cbe244c9c28c5d192a14a422a91dc8a2311542298c66882f0a9c11882cf082e17b432a851115ca2b9c930852908aa2a2a572c65515ca49849768b2295cb4bb459a45ed882e0a9c16782310a2217b45738a9308aa14a436591e3160d17b628882cf036606dc9768b350a5211545a691e328461b2458c8c411661144656b82cf25da2caa20bc2a7036606dc1188147122617b416e82e102d6197c186902d082e148c22886b90a2214d460086c920d22b12288d1ab24ee19843da86a110424b4a153c231054e144462e865516062e5c1718ae5269632549c6934495cb051c16e937705c25024163924108a21ff69c686070d25144615382310a2206cc32a8ae50ffa46b437886c105c62bfc5808529268a1cac19b834123621b249b38bab18022b8e30d8ae296030b8c6068aff8de21b0429a8fdc8ffb06cc0a3883d05ba502416387fd158a2b841a186c926b12b9632a8ae51c9e2e02572c1b3107a2df45b184530a6a181c9d14511854e08c45b9841718862b5c32a935d05c619542be86f10d824cc43e48bf907ca46cc10a82e10276))))) (q (q (q (ReplayFast.packedGroup 6 0x322a91bc385257d47668ec92370c1a325a91bd1d90c0e4c628ecc90f0d8e323c3648c6912161b148ec8c970cde32544e992371886137c37388190fbe194c646929b253a0cdc5718bc6a633194c646528780ce15da91bc4eb08c251bc24480fd11c5476633091d90d962cd43648c690d8e323c2c692a518861b2c59a82cf1702274c14684df243a1b9a8ecc6cb166a19843528c9513a60b3c5c0828d0d22201440387f3103618e4373821509be310c0819300a2f70b3c1468b809cab1a8c9294e4b8a6e493a71ac28928e92bbe1c284f109752b0e5828aef08862b0a46ec8dd22f6137c2728c2c937752344dd423380fe10c491b422f8466395471a822f1c9545ee46e8c6d11ba136461a50f58a7a320a5bacb7513ba270426089cc96eb43d45ba89b6a1eb135c87a515f934e26ac26b89b0a263434c2ac4dd99f460ebc6ec4cdb99b633748ec50678bd615ec34792870b3d3fbe17380830a724c627b5c64d28951e76262873d88a60d0c29a84788e770b8c9e9471b8c0e32721f3d4a50a6e14cc625413f8c9e19740d9408781de509a001c42101921014285813f0e7a1cec3ce871b07ce000c043492b8a16457a119c2331fde08dc7ba4233847608cc7b549199232419c4958be6a1a30c8c1c54c7d8f1e1c8a34ec69d18f943361678e88906b074c0f947cd807e1f2a398c03f21a11c8e20f83971069191e3e685408bb7174c2ed86bc823b0474866941c8baf17442eb41e9a6e64dfa004c39722f5001e2c686470bbd00160be804b056a00143919125226200240f44005800a001c398515b80a2037c05f512f887219fa340c0ab015a1a02397c43128f917168ad84bc827b44bc397813c8b8317142e04fa39f4637341d1904a9f470e5c1ce8de6929b25244a684d712ad3d9626f84e518893a1610582051f453a06252849d0d79157e740855f1d09301e6038237045e3802603cdfd04663a3212fcacb180d095612a8f6504b23d9a12ac25504be3db29aec38326b9176621b93b50bb200a41c9470585ca14cc38254338cde50ca966c2e1031a0b6a83fd07f259a35caa5fc1fd0406362296bd2d7297b348ca5dcf010406357a96bce8725ae3c5a691c20903fa358241cc839297a348ca5d8839297a348c6bc4a4f83e60b32519d4bf149e137451954bf89a2131c51854bd9072081c10481fd1b1552ee1008d74a9733e4c2ac415982b24a2a4fec2e305ca27f2a5bcfdf03f63e72a5ac3a3072e3742a59c0df00d952c62309364a95f110c2b554ad88a6131423d53e58d7e067c93ac8290e8a056a7a9c3e522b9237e27b857691a70d64a3348cb91a6237c29588ca8a1b0f949f2850c8823020c20844298bd20ea42144d238406082c1048f529a43348493a8d1d045e348a93ac233046e35e26cec0b1015e01fc03e92749aef118427584b89a4334846bb823b1b3952ae6988db704763622215c42b07b514962348524a9531bc429c87a0a81f503c74154a78c0a1b249b7d36f2535529652d852f14ed528e299852f14a55286536853319155276a4e949f843e0b6aa4ec02b02960b7206dc0db0129526e37893bea9330b9c29987a0a827091ca0985a4a92f13c4a4ac5430add4a5620892950b4d524e31483dc85e3051c1785491836e15c2a47c78b0f05311e2bd92549377311c27289baa91b135c26f89d6a917135c26f89daa913137c4e35181a302277aa43c3890975521636c82cca90730c497b83850c614fae36693eaa43f160c33185f3243d52060ed926aa8ff09dc958547d866214541ff547b9fba00aa8f3d1e7234151e610f82e0a14f005485354778082026aa3ac2e3060551ce2208696a81b0ebc8065393a35600aa7cfd40d0b4d3e4e0c793929ec311a4938483990723d840ff81fb1ee93d867b082051f7110ae1b584f706cd013e024804b009e350206bc0d71f26108c7c540d7883e10ac7cf403b8076035aa38c24b054551be275946d808a1222932c45b24c94cbe99782e0a8d71b2c9345469887209eaa33c4611d991ca60b980d30e51519619f859e89331acc24c54638d8614dc3d04cc3a8c6330a90dd21b0d2d518e2fd86070c1a32ba661ccc3197217dc6584cc38be2180c66154618c1232e213dc27b0cfd517ea2f813102563ab2a2fd4611a75506ea2f8131283551860968db0a8bf360c0968d36a8bb07dc0f982cb03a539de284814c9abb1b7c3184d339a6635740958e769ce705cc7394d33826204b4699545b87c21472a2cc6570caa2ad40418ba8a8af009c009864f0c9a0d9aa2ac1930251514e03a80731c2529c699d8083164626cc0898c0092a329c44a881a9144909c60e8827103e1062e0769129024503d6a1081f701ea02e409140f381e6062aa28c42f06560e4a4c0c9810352068c4a5498193020684510544fa89e2e2c4c781a11459513ea278a79033e277aa27c1a903462562a26c26f0ee242ba8bec39f22f9512e19985230a3e16c4a24c32527f1159e21684230acd0fbe1f78522a88f03b4093544584f207daa21c191025151062a2856ea87f137c29b93bea3db14f48f6543d8a6e1202a1dc5ff24971b0492586a50d464bf2a1cd04d09790cce35d851f0a460ccc9fc5437a6561202a1ac43107ed2b2e565896509ae2582603cad515de13644b64acb89ca137c5654ac7958e301aa19c58d0bbd50c62338488a85f0fd428e542d88da) (ReplayFast.packedGroup 6 0x39cc7374b95898a2e528a0c6bf2281539630b8cd4a9c70024066c0cd2339415e29e8bc2a093100c31b4ffba0ae3fec31a904894e729cc85a54e180960134751547b80a200f4a3d54df8a7214d45184ba3974614e451b54dd807e0daaa6dc469096d4c5e98b85370a6a292a597c59307ea1922592c0831c1925e65928b2f12f213144bb4b2f898e137c5974b2592ea2c942698b28a9b3118c2388106a9af318c26c8cac9c8301d40388e40a9ab0b8c14181db0ebd534e29a8343262a4732a68c2e524e9533e9f085e68d2f110c34b4f47805616549524bef94f2135c52e426b8c0e29ea0f9c1f3248e09ac128411782a2045a539d25911511076202841d10292766667828d1739269e15482508d1329742998c4c89bb137478f86891e8d137634686871e4d135626a8bef173e138c4d344d589aa2e8426c899089ab135426e89aa8e2f1c5c128495392a62e1c539819f13b152d64ed898b03462552a37c6cb1661514e3648c68a6bb186c9ae53bb874252d2932c52b24c905160128144811f166404742318b3208c23a8c4f70ea1002620f8008a7471574018424984924eea65cc1691971355e0b18d56a59f01c4a29523388c251ba821c02324651f7626387dc9f471b1c9d14c218d864b3a46bc39711ad069e21c81a682bb0b8c0ae4145802605122b4c5350ad126d64da8c20881b14c420640d981b21c5a335c1810cd537666ec839f9f460e9c1cf83991b9537666ec904307660eac6eb5043a0820ee46e34dd99bb2410aa66c4f90add490e35b8918a46309dc0fb495392a606840d48a2692a7254c4c451e78a620d0c26b91e6a1cb1394872911086030c049184cfda4861b9a668ccd119fa0f5467d470583461c12a57c531295d532e2778192a9934a7c35c91b8a98f044c8bd54c582263b4aa32c5990c5144f621f93da814744f405153dba8ca0cfc9ed509f8a66427aa61c6c909ae14bc88388190f5e52b2845c3df21160f72a60c4fb23f54d267649349229152fe82284b8a977161495f85dd04f244ba927c6c3249d03b60768124a6c309bc89747f78fee1b8290ed21d0dc54d0e29a93429c971b0c72544b3870a1b5c23084b2822304440869122a3530b9c395509f85ca1caa77dc1db1a393a2e29b91a89bb3376482d4c2d998e333c3318ccc97770b9c0418539213e091a5d8c6c10d862ec25d7cc3709be273a5d6cbad17762ebc4db84d11859301e7458c071bfd0b06231925f09d6150c8fe919f28de03bc1608325096a15d48ba8efb26c247caa52c58526c92c0625c80ed1601523613881f704ee0b6a9f6c5f727d951f611481d6831b09c416d82e104ee063417d54758b5e18aa24ac3e5092a18da0c9c461091201141b3802706520c8c25984b903264a94091513395ae13644b7480d83462032226c41f0899426e2658f8ea02b064c2ac4fd789821cf27e6cbeb17a2132c5e14f95a02a3e540fc8fd6917f07ec1048fcc8d0744cc45f819502d603bc03d8439028e156c6ed86830dae426c35e944b893615daa22c6010bfe2faaa13c4530d922d7a899c16b032a509c0a39132a84f065421c92f11882051c2ad4683887245c43258682a137238484d803d0d36038a696c12b025a34b285cc1ed03ad22fe0ca84392172485445f45c78b8e51129f3c2e705ca2a728f7c6c323dd3afe6e584051b913a967028ebe9d1702046038e8b04763a92017c02f006a00dc6be53e1a3220e2a9dac015004a041a8c2c0ab23094dce01492ef987219641b452eb81fe03e44705179808a45e28c1c41525411c0606c8098839301cc0e4870123054b1639586ab0b3d4b0e1a193e0a2c303c49754fa7a2c21a0c16d4f63a4224bba713c0ef0299357e71384071e6d355e0778183029932e606c8caf8082025248cd191071d17e63038bd8854f24646ab82a70c0a17e465742a79aae32e42cc8d57054d20ee6af883b1ac607ec786483b840a20ea6afcf031abe07fc780475f8ebe16827afd1c70b61366e221868e9b0b36147f48fab03f637da6c2d4bf1b3608247b14d239f4e348ca5d8d850ac64b126c2cf5f04063612691cd23041207f46cbcd970ac6364a7d3d2c31e163e9c2b18f9ca5874b0c9b981fb1e2e158c7f253739ae6158c6fa52c3a5863f7a8ecc6cf0c0e13149f351cd8686167a8e1c6ab2149200e2c286171005452e0cf83050efe14e437d4d778d4e1a8c7254031a3b2322c0188c8d0d8e323c3658b350d9231a436286a513a60b3c5c0860718622b9c8a58a6d033e0b948e182c91aee1b9c41088230e6a1dfc09c830b040a1c1a6bbc6c7191e1b2463486c51aed470e8e6948505d6470c6bbc4e709be2f1c62183851aed4736487890b0212047c8bd84bf09be310c2308489020a47328bdc6e702661cd4410514b8d4e040c62184df0d260d0c32e8c0c9863181c0ed82830b421c1c3f3877f0eae452409882128dff13c437f40318d8e323c3658b350d9231a4362803103c2274c61885e90c26185c64b8bc709ce017c373881f0eaa45ec1084c318b0a274c2ee865b070a2b9c5e3861109ce017c3298c97050e1b9c8a5821080631b1c64785850d9231a436285e718620dbc1c285e9178e4dcc19b89d309ce017c01886e6a6e71b1c6478613192e2f1c3658b350d9231a49b98659181a110416791a717014dce26d937308c2310a9b9c4bf09b6122462151d9a3b2)) (q (ReplayFast.packedGroup 6 0x4f600c8291008e140405b80b30aae126c0a38ae505c240b40b54009801253bc18f8478808f217400c8915008e139426c88e6808f22bc44c88a28033011c32b8018803721c4430886910c64c844364019808e02d4053805700a6014400e800f003619543258653012e08ac21585e90c361a7c2cb813d00320c1c1ec8337090a1af4362827f1a42301c723848f025e2134429885884ff223444193571111006602386550ca610ac34f864b052213c427b800f003602d411580a7012e003402a80510032041c0db883b10ee09fc42c884110a24c8442a4877911a21dc43f887d110621ec29a91d88857015c028801d001e10aca474291859e0032023c00d059e011c451425789be534a09ec05700aa01440d582571f61011e42e80470a7604f425f84f109ee24e43659091102e1ee4480829111d504f62bb813d001a015c02881b707ba0f642f483370b5e05dc44088ff11ea1b2c37190a3110922be02a805300a220eca2f94ed28352266006805300a20c4c18692d91fce351c15a8dbe827b003409e888b862615da09ec11300aa014c09e889929f504f602a805300a204f2023c04709ee003400c800f1182041a442d29b24fe23ec328887e9103015c02888d30f36524a43cc53b0fb9211622994228e2b1f643a043038be2213a145c4c7108905de00c800f020d011e00694910032003c7ac8106801b53c402386ed127253c402386ed02ee518417584bf0bd2003445786e710461dfc1458309118a22bc14694f102ee186c499428b915e53c402386ed02ee518417585e9097e1b9c411877f24de21740d48915051621e430d84f109ee222c43f887d051a1b2422983030df22d7a145c8af10ba06a448a80470032003c32b828b09ee041c00e94f1008e22bc42e86570516197405b81770bd212fc373881f0e121c542c683f90d7606a448a84f709e220643d78ae511d612444684715915e011c32b828b02ee53c430b86ed05ae1b6402b80550bce1984499891d05430a34965428ba9e2011c37681cb8cb618c20bbc1770cae53c402386ed039618b40bb885d016e02d405980a700aa014400e801b05420a2c41d81c1037615b427884f70c96210c2cb81630a4242dc35e86c50e2a223443e86e511011c5600d801d039605dca7880470dda015402880a7016a0a84145883b016606ec0e0864b0b2e18b427b84f102c615b405b88430a4242dc35e86c5097e22bc171828322a2246c9a48924851705dc457885d03522454a7880470dda072c31684f7001e006c05380b5054212fc2f4864b0caa08ac04b827f110621f443d94d30af6221213fc05300a2301c0958d208397194c0bbc92729e2011c3768629126622bc14694f1008e1bb42f4864d127253ac4964047808e02d402881771b0653b40e58db082ef05dc05a81ff29fa072e6ef81ca82ef011c42e80b500aa4b647ae87a729da3ed2023c85d016a072c3d3804729fa07fc10292d0808f02d40e587a700aa014c0288047027b34ec042c8bb1a71011e05a81cb01661e9c05381bb02d2058c0a7885d115e015c02a8051008e04f46c58d911a9e347c968828b04fe01cc0bb80850e2a1c7c20f8dc0827b02d40e580b30f4e029c0dd8163029e015c028892303f236b46a9848f027a0abc15a86a91b51248e05a81cb01661e9c05381bb02c64bc4a7888af00ae01446bf8d791a9a123c146828b04fe0a0c039817701ca248c16b82af224a107c6c0492380a2015c6bf86250c3a222c49194010b763622a7fc83b28be04c4096941b03f234e20e5c57729e2217445780b3014e01540288915038206a441d869f0395358e6b18e7d025e3c82a7ec85d00aa53ec0978f7303f63ed2a7dc05500a63a34a7cc1fb1d2d53de6908e47025e301aa78c0b5014e015402894f1054220e2a7ad4bd1e1653ce6b981fb1e2d53c632b80b5014e015402882a910713eee7dd81fb1b6d53be20f83748be717cca7554ed80aa014410281f91b2953ae363866324394f1e37993c6a9d30cdc8fa53e98df61aac2d2485389ee46343cd88d3066e4fa4429548f80ae01441ee48f191364dc2468c8f111a214d4a56546180aa014ca4282d6a77708146ca539f9d4a352611482e09963118c84b489b8d921b2c44d4bdd9a9232c43048bdc9a9317f42f88bd68bcb35246f585e520bd49c632b89309a9335249dd8ddca3a7188c27d86eea11317c484447e9a7da1fa434850498dde1adc2d8468f8cc6412434751bf8d7213ec8e9506f8a6e52b27b0d39f24c52f5603d91be92633d8430389310c222f527b0cf6128c22f9a7b0c60312613be62178f612181109e211842d084e41ba495c92b1d5900de2048037072e0c64391948f0695033606687229c3301c403b8e188a2b145421892708e9b1d34583492ba0264034811901720363be4201892aa6a722a45ba505ba0b61a2c8094f4187ca4d4a6afcd5f1e81539e141828d160951be36086c318a14e4e03284189d071b24a374e4380ea01c403b8e4296eb442c9c948dd91ba2dd22afc53b1d0615842af4e839d063b4a84dc6c921353a0e2b18e829d9f1af4752c47108de00aa198c3312421381e7028ea51c0e1024767521f9ea23cf42dd8f169dcb15dc0c4856e9ce713cc2b7450d8a56160c331850c9227244c2bb4e6f8d8e487a0bcc12f1e2505be0b7817702e205f4772416f9cde05bc0bc8e7e9cdf) (q (ReplayFast.packedGroup 6 0xa56004829490a700248e04851801243ca05fc009017d00ae004802a88cf0024233484d80124252181c73d25ba0c0a424c6570c9608c2420c2e5033e0c2a41fc2e52295028e29e80a28e2b2f9c5d482b10e2a2f3a405c9fd14360b9c54a47d58cba193c04747b5868628ba145c7e50f6a0a2a3ddc5370a6a28ba3cdc2c528851d0e2ff86f906861d0c38047918a6a0d0c8f387438d4a1a9c93c859e8e2b110c8254701a68646821fbc4df07ed191e26f8e4a8b7f1f6435785a08acf1b2c8a0455f804a4f8a1fbd343256d09fe3788be50c961bc45f2864d04fd0fce11482da84ff1bc45f2864f17d22eac1f98bd108860fdc5d5827f0de22f948dd8a3f156e020ca3b8ce487ef1bcc5e3827f11650fce0048bab0de62f1c1f9846304fe1bc45f288c707ee151c2a18bc3116646ec51f8ab70106157c27c80ed26da122429190a7008601140a58ce719b200ac247832319c5157e5d586f3178e1bc45f2827f116628fc8dd8ab701062f645548be9288a1bcc5e383f308c61bd435586f70abe12fc244833702be1c542cf455fa88a2fac37a86a30dee1b8440c873f02bd0fde3798bc707e609fc3788be5118e4c3416d81050abd0fce3788be50c9a1bc45f2864f17b21bcc5e38bb904fe2eac1b1834311662eac3788be5237628fc55b808328ee338213fc6f117ca193c32686f3178e09fc23185bf032a0fdc5e8856717d21bc45f28bab08860fcc9b6848924ae148c19b8a3f02761d0c32343f397a21bc45f286f3178e13bc2ac89a507e6495c51f9131034233e22dfc3f717a2159c5f486f117ca1bcc5e3864f1756110c689827f11ca0a7498681490b7e19349b645bf89de2f0c86081251a1e124c677427f87ee1bc45f2864f0b7e09fa323c651156d16fe378864d17c909fe5ec8bb917a22fa45d5836304fd0fde2b386f117ca1bcc5e385bf0c8e118c27c8489008a19341fb83250a460b644158b2f0da245c2323c6f3178e16fc2a18be919222ee43798bc70a862f0c3788be50d56193c3268bab17b21cf43d987e30c7b180c8e645bf8ace53345dc86f3178e1bc45f2842b147e193c326865117562f641b18ab70686020c67087010ae5159e5f585670c7a16fc2b38beb0de62f1c2a18bc309a626922dfc56717d616fc31ecbd109ca26922dfc567097e15ba2b3c56717d216fc29d8bd117d61bc45f286a323621f547c6864f175516fe2b38bd117d21bc45f286f3178e231c2df8bb908c6239414e810523b64c3416c8bab06224cbc2218d110c9a2fa45ec94451a2a189c36b85048b7f1bc45f2856717a22fa423a864f1756110c2838d108acf1bcc5e385670a862f0c29d8be90de22f942df8bb90c7a1bcc5e3810508c62fac3788be5118e1ab435194450dc2205c07e87b90622125c4d286bd02260b1c58c45bf97d62fa437885bf17c9159e3798bc7261a2fa43788be5118e159c51f86471772118c472829d020a476c16c83f307ea0c445d5864d265e19449b690cf156e026c275808301e62f0c6748ce309263362323c6f117ca2fac2dfc5bf0c7b19345ec45bf8dea511400d45678012051c8ea80ff273d09fe221827e85632edc1588bd68abf08a40048ea5285e00aa215cf9b0c8647a21fbc64f06cd0c7e35e8311801245ca09ec0ff02790c1e8e692dd0e790ae61a18b508523113c8f0940484ff0d0c686413d801247a48ea821f1d4902de37990a8816b0d4c24440b386221e9a053c00923c5015e07091a480ab07b43dd4053a3ca0492028cebf1a4900361ce8fc88013002416a800c808f14cca1d401d89a6531a00dc6a30d5a2d7a00cc6ad1b45003e229924e80134bc4004805700a2003c1ac83d900120034007813d0c2e09fc14882cf09061b742d486bc801f002409e827f0522006405980a7008e0f3c00781030379003e25f800d059e245405b80b50166029c02a8051003a156400d800f053a0fe40818651054a20ec02981a110b2215c4248c87107d014e438886f10ca321c430400f816602dc2ac8915014e014c00e800f05720fdc18f83070342040c433886310ca02540898e06860f216442b88491352226c873401b922a0034167864f0206197405a80a700aa0144152801a808f029c00c80b30012040c0de813d04fe0a4448a80b70ab200341678053060e228c42e855f0226011c27288fe860f0154028831f060e3e846f781fb1fc10c7e02a80511e1235c40fd8f14860f015c02985651daa202c82e429189da234c3cd862884ff0034167813d0012006448a80b3014e015402886210cae192c34f8103037a006e00d883b034221720bbc2e7228104f6004801900aa0144a4784ed107200341898915016e02cc02a80510ab2348a004c00902ed043e0de83148013002414888a2801300240cc8019122a04f408782af127223c4475410f8012006409e810f057104f642e80090332006448a89390d9623ac9b8853b244a1b94485410f801a051c93b4047913222ba004c0190522011c280848b097e24541ca805700aa014c42e813d0c7a24e445188eb21221b2c2978819103e20843d787ef0fae0c7c18386610ace4bdc49381e704fe16fc2158e7b1e2a15ac08780090f221b94323442b80aa0144215812b1b2d10ae02a80531d42158c74e431f8bd2227c75e4307a122207c3f788190a5e1ebc02b805304fe4fac49386d7263612f213fc6af08f5) (ReplayFast.packedGroup 6 0x153e23186bc8a2f119c907429586b600f41ef41a78c0e314a0c7c18f0c0e4f0c622418f8c0e31aa07bc5f90db2353c36f85e90a2e03dc0c78671070635ac0f485dd0b1e3af4280854d058602ec7b482dd1d72389a0c7c5170dbe063c28081a703da03dc2fc86d91a9e3da42f48ebd1d7e17642a893051175063e2fc838501ee145c36c85e9052a17749608ddb031e155a14ac1a7058617a46a781a70ba21a8407b858d1ed23e4c16d82950565069e07b8517034e466436c90150599069e2f48d4f0db250cc2fc8f69070a11249a78673034e153c2c880bf0d0622140a5865726ed35e633483da8d0717a434145cfa60a221207bc5170bf21b646a786df0bd2173c28080f70ce20e0c6b58ebd0bb903de28b86df0b9e14046a785f901ee35e275fc5f90db23da42f485dd06fe3f74a3d8ebf00553b467ee802a81ef17a475e81ed0db23da407b85d907ba0f5c415947a81ef17a475e86d91ed21774350837f0c961af416182dd05b603dc159847302920a526bccd4f0a2e17a436c94330b9e3b0c32b81b31af13afe02283de9d7b174c2e883dd1cfb4c1468ad0df0d41215617b88549113052417c82dc90ab0be405f45cf8bf2173c6a745d78c0e2be22e7c6d90bd2173c9ae88891ad5173e1c2925b1ed2430c42a81ed005634542e885d725823da42f482c31d720b7484b80a9104a173a68ac3850db217a49848889859239f242ac38524b63da42f48449269e19cc35d88851ff202fc341c0630b9f01141ed45178bf2353c75e88551112145c0f6866f0ce23e4c32b8ebf0bad145e4448d4f10aa17e475e86d90bd2345434d85170ada3b4434180651071145e3388ebd1f26156c3398f690cde1b646cb8ed30b9e4ed428b485d802e2172444cd4f0bf23af442a8f690ce219cc4448ed09dab03cc16e45178cae08ac35e851705c13b4e2f4865507ba0f5ca6e8327242121566a7864b10aa0b0c75248558bf2353c2f48f690db23af432a86a10cae42fc93d88550ae6192c22485df260e1aec2ad8ae51da33b0c6bcc6071af1215642a80e1223a06ec16680f902493b3e3648ec38c0e31da75fc55b0a2e4dda75ecf690bd20e1427883dd07ae4c1432a94dd22ca302275cc0ff10d93a9632b93c49a8704146a14ea1815a4d6a745c4490bbe10d49dc4785815a1e122fcc6110bf135de1728d769cfb1aec2e984bc9bdf48cc6f74e4fa46613ac6f7c3672319153e2a5854f034d37062738bc2975f2ebc26284d31385365e42985769af3279c6298e8b14f535ae33883830891357e6af8c6f09ca273a6afc4cb23f1354e1a7802a91d723ac05f40a38a4e028a6a7c60719f1231608f88c49a9b150c9484d4381fa00aa694c4531c95347e26984c51371345616e80f30599344e0f6934e9a230424a424d0f8de232da686d34f070619fa67cc60d1975338ea51853714dd33861729462911b22349b24c0988d6220a5d3c0ef020d2e7e6f893351d0a450c81247bb8f76537c5cf48c7974e14e451d47ef89ca0684a57474390d20b6a358c4df16bd19de3a18a3f17b22c643658c0904fe19dc8a08539175619743278ab726422f9233bcbe9181219dc40c87df0e8628fc5ec8b19118e0b9c55b8ce1020a26943f78bdf0d620bac16e82db209a087c111846717ca49ac07e92a1110618c41388bc30226352c0fd8ea28d632f6458c8be9181219dc3a18a3f05ce2adc67087ef17be269408288170ed21b2c67190a50af21ac4a5891051785338e4d28c091632231c07e92a1110a18c4a588bc3288e044c15d81fb1a951fbe40f87ef27da19445f24ce18e8628fc5f48bd9134a2ee41738ab709be33823a1cbd916321b2c604827f0e86450467181031771338e29a87d517551d0e0818be9134a2f645dc84df0e862eac671864f045a023a677c147116604f40ca91f699d313ac8c64ce789d615ba672c6311071338e5ec8be917722adc670c7430cba2eaa604cbd9288a2fa233bc6e30d962c6233ac6750cee02fa5eaceb91b7e04ac795418f831e0b725e9c08319b52ef636092548d2b1a547644ba183b644d25bac5332281028e26580a2965f17ec5e94aad82262c5a554c2eb21ad28be603812f1a4127f6230888293532f5c97a8bc89267120c07e89329273067c2274933910a1af2496c92d0a7214cc5d0492d946a14c451749278622197a492c1850251248e05680bb03752476097812b1e4208147834915922a246e48d812f025a35ac6b384031ad9246e48d812b1b9a379c2018de292373cd49d38f3e922b245448d8d3f1a8a100c6a1491b826239f41028e78922b3b4c76184031da12326a5e8d5e80a301444648403081234a2485ce4f155924065eb899b09a62ef247fd45f1e4123ee9b6829c895312a43a748f580a60b32478c6bb299d23ae0dc857691cf06e405f48e38d924502470c08329a923560ed8ec905061f9c3ab908891a3067c9a4400980122f52462c00926a522ee0048ece915f002475248a380122dd244fc0091ec1226e0048f46913300247af4233801208ca446c00922c1222600492aa910b0024470488380124d02440c00925d521fe0048f6290fb0024a4e487b8012471a43bc00924c521c6004943090df00249e6486d80124ce2434c0091811219e004918890cb0024471486380124a32430c00922ad2176004904290b3002490a48578012235242ac00920c1)))) (q (q (ReplayFast.packedGroup 6 0x4efc29a865918392136014832d109930762fd8c1c8033433c00c85f914930d6468f49cb807617ec65f4019a19e00ec029876d0032255452c8a7f09be1bc432c8a49277d0066029803b0eda272c6108c550a6e137ca1f8019220d3086867803b0bf2014c2f48659184243645ca4c2180762924029876d1969272e867803b0bf2014c2f489ef137e410c37885371842272c86ccce327e609e49da81f08033006440c50d78c0e31ca867c03b0c0e32ea259c4ed096542ee30389e2989f181c6274cb590024efa64dc60719352a3e01d86071969299e5338539151d410e2fd89ea9d8711a42a19322972b2e5461984df139514962348524948f3b0c52b8535148d3b0e29b853917e529265248ec29e43014c790502780a6181c59f4f65834215aa292c3850dae50e42924f218bf62d12761cbf50a72296217dc2db259a0bea61dc491295a31a201dc65700752fc67c991f6878712dc1e184bc94a74d445f8852b187525064a08a52965b1b1c5964ea198a6137c4f34ddb98ae137c4f64a539bb6294a01dc6530075301664e84e513cd26b64d68c051445289637883e909ae329a504cea114120b8c5124ea185ca0b9c550497382964dda3a8cf651d4100ee01d8d6a8707009c00b8106831f4c1c25d403b80a617e40c7803b14a217a44b98f5909ee237c3a88ee5036a058c27b8aff22320e0c98383df0ab612142914a518dae0e14276837b88c22c020d3cb230a6a2caa01dc653031e25cc01d84bf0aee06d425f85f90bd242ea01dc0530dbe0b5c0c789730bf206dc4608c410a76195411885e9034e0dec76190430fba32344598147061a05ac170803b056620e2522cb3b09ae2caa4b9c1b3031d163e2c78a5d0a6a29322c7c5370a722fe20c7ca51031e17e44b986530caa291446f932d0b1d29462fc818f1ed217a44b986530caa29142c784f7052e0a7c473838315fd29163038c0e92e7063c36f86550c0e194c4a090d90a72294a4a0c5370a6a291238dc1b11e41063e329818e8d070b941718a108cd725044b945d7885a19aa0c7c18f00a6175636f82d68b1f3da42f484f711be1a8414a911901fa0f741ef85d50b1d09ae26f8a50831f09ac2eb818f0bf217a4867871b09ee237c7ac81b103721a8457f86831222465238dd02720861b2c38d50cf8bf2063c81390430d960c4c46f871b8e364efa0c7c18f0baf0b9c2eb410f81560bcc08750c3817208ac84a418fa04e410c2fc86bf1ed217a43d08819031e430c35086710ce64e74473c5771dca239a861c6cb053e17a49df84bf21772bfc1c28607140d063e81390430d9617e402985e9277e12fc0c786d7070a2c049da884ca1531b5c1c288a90bc5425617a82daa087014c821508986862d8a830c6f1169141763788a8299c71b5c91b4c45a946338c62250438c0e2d0a813c6071a1d2cb636486cb1659339e2a18ce6a02b0d841aa802a9ff328fc29c8baa9bdf19c435048cd903209fc5e88a3f29322ada246c54b19cd10a6214848d119a371a1c3cdef070e2c02533ca670a562912602c2e7153d2a3e2968c048bf317e4308860d17d1285654782e71429292629b853514913f9e29b852f14f10d961b28fc98646073a2fcc6530bf13d8644285de9e5719c41c484489a9b3f740834c558bf6315266ac02b10f6442a624d19f260e353245dc6f1198120063788cca81ef522c62484e5137d014e79580f70bd2335445d805310020d6427b83df1e8f44642bb405381ee193407b8f2b11763d1c2c28f690bd2041428b81ed00a63d827a3c0f711a611849ee88009e0f14eca2d48bb9e562f6c79580f70bd21b6432693dd1e8e3c1c02981ed0b0a3da42f493f1100620ac45d90b69f6312ac2b84f6389e2467ca2083f880a7161436c92bf0bbe0e0c0294ed1898a137c7684e51a7e219342bb8e510ae5347e7b485e90b62162468f4f5f817202a41524cd599aa3cac5edc60d0bf63312400c6110dbe20042fd8bda99ab03dc2f485851ebe33541ac85b09da318344e54cd59ebe3cac07b85e91ec60d7476887cb078e02ac0568cd50c9a19fa768c6df01ee3cac7af8f070a02161436c85e907ba0e0c76885df0c9a014e36c938d04f6014ca424ed18db203dc2c28f5f1ec60d747b4835103da3b427b1c0f70b0a17a42d84f078b0a1b647b485e9070a4afc0f685b110c63c1ca5d925a9ca33944a5d4f5f81ee3d7c7b08f4701ed3d862c286d91ed217a49f8836106aa4e5c28b4f5f81ee16149528f478bd21b649f88f3f8cb2409a0f7c1ef0cfd3cae32980f69e43151c2b94f1581de0b72783c58723553b4e1158269232d3b3ea2794bc9d7f514420c49d792a2067c0d189d69a3f162c6a14c2f8b1229ca503cd1f291230ba4d6c2e305ca281a4b3c94f135a020c4b34ebda176058275cc2e702b53a864ea84d71371219e1a788669bb714e45f840f781ee35ae30385fb19651c6e38d84e506f52cbe3038611165d03de16780f698d729ec57c808318351a0e7b485e90ade3b942bb8545037202fc42893588bb302a49bc437b8c0e279a07bc0f70bf2353c1bd85e91ed2041407e88850db2153ca58855111be45ac05e86711d410dee36c80f71ed2041407e88850a9e17e42e881031eb217a495286bd08a2120c1eb83df06de01646af8ecf220e2084761944f0e6a0dec09c91808ba31b647b4810501fa163e44284850d79) (ReplayFast.packedGroup 6 0x22766ec8585059e196432d80fd024e0414241809b27aa172c49289cd113a15cc9fc8c2b11e601424e6c029066a22742b9860b0a324dda44ec3131856110480888f3113a3602492c9f5150a32045828b4b184e017c04181131a31211642284c9924a138c26489cc924b27742688c6c908b141416792a1108a249430788f31be1249628288450c62196484388f31bcd211665489f5150a32045a581a10226017c88089251add1e5666b8be887cf2e946554137992204dc16a850307ce2f0451e8bb713464a043db8737059e285c58b8113026a4ed474981fb040a3a7c8a18eac87cf04dc16a850314ee0b3c1f389f918c6285c64287950226211250bc12928aa06c42ba4845a54244023cac6590f290f9e281860f0c622ce4a2383e68f2b183c3ca43e78c1e211476d83e7022630ba1f3ca1707ce2d023caca170f2a2c82617ca6307ce31d2422c957139a279429b88449673140c4e08c35185e2ca253bc2d513ea2a146408c5f25021edc39b82cf1696044c62447db88824f6a3cac05f0f290f9e29b8341262a4a7209bcbad059e0b548f08a77026e478c1f389f90fb62a2253bcbad178228f45db8bcf13462c5c0d0932725010f9e4ee8a77167246ac940413787ce296c4e08c4b034227046258c351652111c09b51e3939a31b43ed8a62a3c32eb45f38ca913ea2a146408c5f00be06849959280a3b727e48eaccad03422a2259cc9dd02262ce28e3d4690ae943d621f8c26974b43d464b467d84de19f23e8c7d11749470e1ac91c18c2e4fc28d8cb9705aa3332725d4472542352a3cac53708821e52664cbe30c1e3322499c105126516fe36182e703b646a42df8e4a8fb7111c0d0805f261e1f6c09c51ab8f6e1cdc624c05f026917ae2f5857b29a51e5619e83c10f2a120261fc4f11891296661f852d14b1438e99986e292271224488cf5912263b9448842c1989247ec1604adb98ee134c4f34907945a14dc5b9486ba4be21ac2968906864b118c47283250a45260e4c184e509be2da2568c1e719fd2b065608ad115b6438c55951058dc6206440d87df220946963ef87af0b3e1abc23f51a189ae4c3a8cbd17f05830b046744417a3fa467c2a181de85730cfc15c4261a7da2e1210bd1b5082e46bc1308216881f0f942075189843e45f617092cd1c4d2396231922911c91db63b68c60a2e70b94171893e92972524262894a930725fc26b8982a2e3137c5b94a9d83422a728b5c5852961459e0cf898495bb0a0c56e4a9b850e2a6a8b0c10b040a04d28abc53324a545461028840a29701045d351318a6e006ca314e0995ae501c62b43878dae11842758386985f044c53a4b8385ca0b8c5004a75a88e3b6a514c467043e4af24c2ca29035229d24a7c94f25f226145c14bdd8b0a30ba33bc6df0ced04f6704813c8f23135c3c84b2f965e2f72892c6a32385107e069841ea23b185c9f94ce38c2e338a02ac59100a9051601381449c3301cc70c51078d7e51ba088c04b0221441636092c4a1e70b949f24a6f8da6532a180c6f90601235e06488d682f700549b9400584c60012001c17b0005288e26794a6883f107c8be415d8a66057243ed3b710f9253e511894f035229ba847c441211d2dae5b584df09b625f25b5c97f09ce2d42566cacd05c62daa4a1c94305ce2572510ca9b05ce288252fc1a10039295e52b94ad14bd2a5e54c82e7143d28768798a1d05ce2a5a879c2e305ca27fa341c683145a0b9c5534a27a1e62a8c1738a26a1e70b8c1728a0aa1cf1ae447850d994f60b945c750b5a83242d286bc12b230130f600c9253003630f282ad04b201a1a2c82a50cf90562726022836a938f139c26789c726ae272285dc105279d17162e29307233d424635e882b090a4eba821c60d24e5409e7fc84e7099e273a790c461246603f44414ed1945a14e45b14ec3803a320a65ad16708d2220a62acc530a6e29ea5edd09723ed2e567b488649003006440086a314931ab437883e90d6227ca506d4a10a4e14b453c4939897e15dc46e4801a37a1a9c365897b1656191c50c476d94ba24e456b449982261264882460d869e350a2fcc03b0911125e1c286d706f500ee2328d428033315432d803b17b6183402985f918aa006401d85e9092e2834081876d10022e549f883371aee3182506c1b3092f183402985f918aa006401d85e9142a125c5248801196a3b4484888190f5e3b0c506906f15b93b0e01d801905ce2a1a24bc03b0032183462a85f900a628544018f690bd21b7c52480f7276a32d4848849726ee206428087af1d861be4288847a9d87052c431802b06fe0f5a6bbc6f924752636171898c997f218416d4cb594b20b9c5694c9b82ce094262ac03b1a9d313e98d86bc98431afc6bb943e983b306c29c8a7a951f13c4761449799c61d6c9f940198c1a00620efd04d031d006600c81030076077c6279027151e42ec36586f109be125c64d852f277d125e00c803b0dbe330c2fc8f690bd2125c86b84f1070a2bfc90688812611125e01d90bb09be409c00c9091102e1ee436586df00a6114c08984970a76230416b41df8032077c4e5c65b0365200627893f3070a483457f41df80a61b7c16b801903be00640db803b0bd2014c4e588010eda19649f88e51066e1b5c88393bf10321ebc630847d0a6a114c5fe49cb807631544e586f100763c8482186cb09be)) (q (ReplayFast.packedGroup 6 0x45c8a1830d020a22141278d1f0d8a071c1e0c24b05b50de65a5834d917e3e220e3d3f1126209f40e38b4f04a623cc12e42ed83b62eea0e3c6e11032071c176825304ba2edc02f81ad062f3b5c1d78ec485db1f7c5498c231645094e7c08fc503f6370a0e3c1c704a609745db805f12cd09766a582b51b31094e58e8b3f151a110460841c798d639720b7c489021d045e0878f690076045a0a6ca471071045e019804f8852176c41c4033821e03f47b482d5059e17a4318862f0b321964326865b0b5204146a184671a4a026c18b86bd066a1b142e5804f0066032e18680c3a7420b6a019c4890b662fac58c8505024e00cc18a857301c606542188859134a2adc5e18d21180e04ac00e403397d62c6425f8127061e032c0cc8b1908ea1b844108735006604e44d24033818600cc1a687830f121e2c3898061035600741bc40cb8196363c6dc82b51a7d032e06581171d5207fc74d4117856a3d5c1028fae819705bc7de404f85aa18bc0878f690c6216a408284670d7a172c36284890a0a12fc07e8d251a860cd42e083170cb2196c04d85b30c9a16642f482cf024e2114370881f10421e5c39a800d112a045c0658199061e15b40278be11892072409c82b50cd5013e0d881b9061e049c44a804f24ee05345d18253038e31246dc8dcf0782374c0388b410192175a0e3c16f056a017c0ff81fb0cd638aa0b7c1ff1ff9054615a897a8197049c44a800d0aba013c17e83150ae6038c0ca8793086202fc42c825326764b3c6908be1019605c44534117912a00342ae804f05fa0c4c18693a10ae609743c9816f02a2045c66b81c705da07266dd83971b7906b65388946822f0e741d790331cc63bf479c82b5022d0546967800d04ba032c6248db91aaa367c66b874b005e03940a881c88197229c065812b035a1d2438f81fb01ad2f861ce81aa908b0bf442291b0935709fc33b8ab517ae2ea451e86c11fdd10fe21f89db088226aa5d1c71b07e202fa599c6530d3218b42f387398e7215da558ca3715622e8c75c4895966630bc44a4b419b561a2c6e94895912a3502223c447168113262648fcc976b36b480883971b55111e8608428887f10fc22389ae899340ec264450b9e263a7c7e88fd91fc23bac2b184930a163192596cba705c12c9e33b89a2962b3b5c76284091c19043e950810e9577394c80680372025043e087864b021e0b3c9da82d50a0626d455d864d158324c45cf4abb85aa1c0c08749558b9622da4a3c95512ae251c2208de08f371e6c76a410fa542043a52bcf4b1be204ac76d4801a0a6412c1dd8dcc821f4ed4087880114ae1f3c24c82d505662ace28189b5116d295e40093b5059e043c16a8503136a291c45b8499852e0c3424c4a47a286484c18a48b7948e22dc6c181ff1ee5291e7da93bb1eb928ee0228d4c924b01141c18368919b01141b448018cae043a39cc38b124a434a385d40d2035099613f894512be268c1739252818b031439c425d84ba09941318ff6821f4a84087400d801a1c2a0e5cb2d2379043e08788cd176a0b5416793b514762e7c08782d514760b3c17e86312362072c32c8a47176a1b9c40c87af1582295c173880083970b540e54a4385ce2a0a51dc01919911b3e13f8a3b17c22efc5598b1517c60b9c367913e919b0b54281410fa542043a09bc6592781043e09b80190dbe140c4da810f119a4ed41678a430cb60e7a521d3f103ea4cd2466ca43021e04dc36f8503059e19dc50b88cc948704dc36f89b50032140c08782cf0cee3a0c48a86e110321ebc19b936f188a511c2408b271db5233609b86df136a0064281810f1be2414c16788cd0ced24566f89053119b0ebc83b410f826e357436f8503136a043c32c82cf276a006435f86f11d061b8440d93c10cb64ddc0778107002e15dc3e7822b017a0e2c6ec87bb0e562adc1738a3e821f043c18781371aba196c9da81bd093308ac16d410f826e357432d93b5021e0e7e9bb8045174d043e09b86df1aba1964317865b0b0a4ed44da850300321afc37886e710324ddc86180ef020e0104521839f045609a4087439f859e511c37388170f721da440c8e8305b60bac18688cd1a4e391c1cf8dd90932430448a8aba94871ebc5218d2b1bb217249f086bd017a02b4228822b054a11ec72389609a5725144af9499133106f605580b90379349e35f86f116762a4ca4c8a18919b1afc46686e09a3f347c2f14d258b92347e8c890c727c1335e6bf8d891a3a35d46c08d7d0b7600da636cd7f1b020e5c6be4c4b978e415c5e8400d801a0ebc1d18fc6801b00347e74c499a4a34ac1cb8d268c6b36946f986351bc517966d583971b5906b606581ac885310a42f24c2f875e0e747634bb7976e0ebc1dd8e60976f399c1da8e5e974b37946d386351bed10f6169843c939b122435d86b9254227346ec4b3992da134456f4a178ade073c21a90d093eb16bc318489d985a3612422c13705aa211495082cf113a27d450b85e5020a29dc9f885e521822ce42bb8483232a176c6c288391682092c7fd8b4b1bca18d46d34b4b875e52da5a0c65f26f6106259cc313103a106432f8251150b09c441c4a77859e4824921856f0dba4f5250bcd1f126127d64fa8323071610d4243856e93eb4a8424381ce93bb0e8c83e489d8c5e18c42c288450b5e22742e489cda7aa4f84492c4350add) (q (ReplayFast.packedGroup 6 0x110c5e741ad82060d8a060c0c105aa0034087c1030a050306325800d0067195c017d0f7036500369508033021e121c01781ad006600347b482cf0cae15dc77283132236071406081c983ea20e20d6c10f059e00cc006802f1ed20b5428286550182192c32986571a860c8c41580d71da6425436e8111089223ec338855881af291c0de81f08067003401782d5021e035c25f84c90912192c32b80330566222c41c40d7821e00bc00682d5059e192c08280d70a0a120c32a8657013606b438d81c90dba508441c830d0932490416d41c98c963da40e28313061a1a6c42885731d4a43ba0e2c6a10ce219cc05f81b901c506b601786570c96003416a82cf022200a40e886dd038a06b40e441d18222490491f90951c4d072632581c5061a1a6c7528448838b05bc350830f05ea19c42ad8572835b0e2c18984350ae505d6129837904ba01445d28b1e81af043c017864b0ca6003416a84890cae1ae435d846500660acc9ca8b2f26690036017800d01ae05d4329810f05aa121408282cf01fa049c2f48f690c5a240444286550cae1af402186c5035a072458b41ad866e242c915927e82eb035c08780fd005e3da40ba836106aa0304015417581ae043c07e802f1ed20b543168105090a121c34f895510c9035e01782d5021e035c25f84c923ea1a7c2bb830f02dd035e16a810f1ed200bc329862d01fa00341678105110a195409385e90c96195c04d869f01ae141424193d50d8a172c2e481c502ea06b43708b1717ae07264d18a3d17822ad4a2c811303b637f20d6c81910421cfc3f987350359071607e8f6903ae0b843e78d430ae61e4c19a41ad8a0a08540e288e502760b6418a81990ada2ac414e83e1035a2c620e2c029066a4ddc1f0851902762c642b98199156206b68d7899f22062efa0bac10f059e00bc32a86570c96041404d80fd024e044401483fd02de0c3c5d5883b1c0e014409589a482df0c546ab82dc82234ddc8618e2681af122445b827100670b8484a8cb0801b043c07e802f1ed20b540068033020a121432b864b0bd2194c31683370caa219402186c5138e2ce406b89e512ae26c40ed8539010634741dc929481af017c2688bff14c631d40418efa806700340878487001a00bc01980c18caa194c8534033801a043c07e8f69202a043c7b4803b005e003407e82d50c5a51b4015869f12aa20aa006c02f05aa043c01980290ca618b42c8800d097e132424486b901822cca006c02f0066043c06b82d50ca618b42c893d50d3e172c2e4800c81af00bc329802f05aa18b434f8dd90b9a22da019c2d5021e3da401786530c5a00ec07e8105110a18b434f8d250d7a172c006c00d006606ac0ff83a3202100ce63681f9176900be0ba8111005e043c1678033004a049c16a848701ae24c45938677162e2f040898e951c9629d410281310bad035e2438485004a049c00a865b06be19342c5809b0d7a1b1406b816f00322faa0b7cb1902de268c51e8bc117522ad40898b2482df09fc35f86e31036242c813816e81af035c00c89a3147a2f045d48ab501062ab470540d79be23b6c06b83131e9615dc095892d04c905d60278111805e00cc08882cf004a049c01480151ed20b5444c8931164e19dc58b8bd71782044c74a8e4b040a076c7578ab5061a21f48c4411182ea044416a810f035a1322088c0330052043c16a86310cb219340ba91f507fa00bc24482cf0c5e196c0888015241616640e2830d05b609a416e82a5015232c20e2c5b3116e07442e685c70bde18d41028abb203506b6244856f0aee411493b417580660b54318858b021e4f5432d802f0d8a19642f484bf04fe2fac35f86e110362adc7fc816fa35228fa088c8c70d9d035e8128e851be100be06b810f005e121c24282d5142e073c26485ed0bb604444989334822300cc017810f0052121c06b81cf0bda12142ed838b015a02f432d82a51071035e017804f85aa27d2017c0330052009400a8f6905aa00bc44c8931009e24542648739039d013e01782d50a0a111c017810f09061104019802f0b2200a40eb8839049609a415280ad071610a2017c2d50c5e00bc02780c18b9a3762027c2d5021e00bc01980290c62196c6ec838b139a02f405682a5099222da017c2d50c621934422810f0cb200cc00a862f0cb6026c2d985a90b3217a41678025024e071425f850509064f542e086c50b9617240eb804f04fa0c4c18682690ae60b740068895054a1e4c06080d718920144038802f035a04440e482b5164504466dc8dc902ea098c15a8425063a044458d40d780be07ec0d680d71c620ddc717404f801a013c0d58be103fe0e8c805404f801a312466b81f9202236ac01b8dac806700cc0b7804e8baf3a1c1898eae838f26844c884431331013e087804f1ed20b5416780fd024e40540e3416f821e04140b7810f1ed203f4019804f1f9200aa0b7c10f090e00ca027cf6905aa18c41aa8d4280673da416a82cf021e03f40938033022e071c01982d5021e3da4027803b02de1414223c10f05aa29dc2144117820a2262027c10f1ed200ec01982cf01fa049c16a93f1038e045c02744418bb610a208bc10f059e0b5407e812700664fc40e38117020a193c32e8446838f24c45938677162e2f040898e951c9608140fd8eaf22863a8a08bc03305aa043c7b4803b059e03f4093816f097e) (ReplayFast.packedGroup 6 0x1964027800705aa003415b84eb1249013e002865d009e001400380c31ed20b3c0068045124a03f432a835313fa193c9d48e89071a073c069c7950cf23612003c0050cb2001432e800d009e0c340618007000a0c4c7b482d5059e4df420c80d308520b6c16e827104d203bc0b693b50c9e4e820b6c655020a193c964867713fa2272069c419094a127425384a123e63a0425a8573216903164f18341137d001e027830d059e001c82682dc800f013c9be80c3000a03141868313059e003420c82db05ba09c42bb91f30656225c21786d7000e536c1ff40c5861a0c4c167800d05b60b7482684bb0aee225c20c86550491001613b80050133121c9e04005800a196c06180050c9a09dc02783131ed20b5416785b10ca64fc42c5858927523a246a1838d0a0e10a42b98795240a3612002c277000a121c1b1405d81061d7a002c04f01320a6465780c3059e0b540278313061a026414d829924e205d4214800504ee0034149849d094a4ac421491f3094e538413284a5045a464495c82531b0a05f413383791b0e35cc6f58d2f1ba2379401c80d308390016167804f013209dc06182d506260c3414d829924e205d4657800d0852129c250830d06263da41c4886f032e05b416a9271059e0a4c24e84a525625384132822d05fa12d4283855d0e36155412985b30852122c0779195110600b46c28267084e00145db805f00ba01c440a80c5119100166cc8d731bd6034c0024175964e19dc16d82dd17522c5c6578271209a2c5496b82530256097204cc00d009e030c13b831304fa0b54167809902ea10a425082970ae6141a14bc0c3059e0b54027827d001a09dc04c8175085203f47b48105124e3a020bac27f0cee2f5c51e8ba9156a1b041764099801a013c06182770626126421484a10ae6030c24c842904ee013c00684a5093a129c1678297256216b48f982d5165e141c07e82cf052e4ac4214829f01320c347b481052322192c34d802b248205d22d6c04f1ed20034795943310a212d49da90c2896b03f408288828933013c006830d018609dc18982d5059e0b6c13884b509d64ed43258498896b141c230864b2742490436284a31a462f245e78aaf20d22f3213bc277096a030c0278f69059e00342d686530cb619349e0916b06aa3a2433c8d4303ae09a415280ad071a073c3ca8d8484ef12d406182cf001a16c49f88276896b030c027830d06263da416a82cf001a12d41b190a7074a291c6a18b2f064615dc0e782db042a092c9d0864b266a19dc4d589a903b62ad225ac0c3009e0c4c16a82cf03a215dc25a8931164e19dc0e28bcf147a06847a244b5801a013c189830d059e0b542bb82db04e212d45979335231a445a2e2cd2317a112d614d82cf061a0b6c1388f69001a1b5ca1983a5276a1262254c2e7091b020c12343bd8a96152442840c3877a003416a804f091a19349da830d0cb6030a246d16b021d10f696d81fb25a90ef602782d50d3e18c21dbc5c31d010ec636b90db16010e9607e8387820a27f218bc1cf219607462e381d1077a0ec41db8dca85a747c416983a50879099618b8d4a84c71634446416f9d02178a0a6c97b03ce27b2088c36304c9035e1d783a32011013e0a68659029a013c06b82cf001a044427593b527824fc40e4411181ae00342e2800d01ae05340278f69062a454c5ee85b1278211847908262809f053416a80d7009e194c3178585001a1b5c27593b50c9a196c35e84690221013e06b800d059e0534329804f276a193432d84a8809f00340278ce8829b0b541c38631059e172c00680d702de13ac9da82d5070e18c4167814c82df035c167800d091a0e0c2bb830f22ea05bc2348543096a467a246c00d19ce123471392770aed172e54287ce8b8f07442e383b3075637aa2e3cdd10772413a2e2c1b9061e0b3c0b782dd0f9e105ca20822700110e1e32a8387276a035c00685c50cae192c76981110f9e171a2e2c387276a035c16a800d0c5a1b5c16785cb061e45d40b7864b08d217122e5c64b0cae04442e3c5430ae517066e88f89040a403a254c41702210e1e32a80d7001a33a416782d5070e429c31681c884ef1aec35b858917ba12a458040d79ed20b54167800d04ee06f406b8507056e03f408285c1022e194c4fe862e8b8303f42e040d7859e0b5406b8277037a3da4006846101fa04142e38489110651742d788388b8f041407e800d1ed20b5416785c193fa18b4220c1f710710d963258fb684cb0744132427785aa0d94283810501fa003423083151ed209da212cf371ba204ac762436585aa0b3c1b280d7a22e4ed406b88b686cb041407e800d08c20c547b482d504ef220c0878263907209dca2e410f8c5e0306329862c801b4a8416a800d021e0b541b28659001a040c4da82630b8205ec16780c115810d9600690f7001a098c0d681030b82196c4da80c10882109407f836488830034131810321c20b3c09389b50b8203040d6864d020630e407f8365088200645cf45c184c603044fa45a99c1634b4712456d8b62111e2c58589014d11065e08b17038a5312212c9911342268c4cc8c8712bd098e131800d21ee0dde32689ca84cb19dc38a4263801a43dc131813f0019098e00690f7001a040c4da80c104c6074438a82cf0ced098e060863083a320040e883ad075e37c20e8cde7076a41da0e2cbe71752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29242fd8269295a06747b182a5057a0a7c29d81e31aed0af635b86bb0c9a12f4983851c854b2c1c54394991955078e0f18a4d14fa1a3c54141e385ce25bc8888af0833b2b848d48a6482ab179436f85d5000a000c9da81550c9a4ddc5d3880323ae1b8c40b876910321ebc2c781f511160e0c3298a490bf609a40ce84bf175e105c14f419d8dbe475c01e8c4f08f61b7435984571ec6078c0ce8a1516462a4c6438b3a83c71ae428e84a309620f620cec03d005a0fe47e9841b2752434c16d883b05d60afc15e81e503c6079c4f68a7d12520674085426984d2072e5958c6111e631720aad3b50c9a0e7a001cf690dbe179416b865901fa0414002835310f60d6432991c30c9a045c46986dd27aa1af42a7884f08ca45f41fe822504e20a94187830d05b215dc9c794771abe4d7c0e588b71e8e142c2a88f991dd23e5c7498e331f42055400142a5854a0b72488c91126bd27a656b926f16e5277659583f712f5249e36581f513a2376c0218a5d09be2562021c57b008625bc12b8ad68087079c2bd81db0106249c7328e2906de016402183d893a31c0437090a313551cfe39f87af02be124409d91fd191927364018d4c939713c420b45fba2824efc2fd8dda938f1b8440c87af0e0229346009281136527067648ac49357315c4d58c529373020c6fe49b1997a076c58449ab9d922b5a4d4c2031f691fde36487f69153170c45449a7a54612ac97b49a3a54a16546a149878c0649aa03ec07d00f2029405789a692cf019489c82508997132c9944963815240724abc03f216615da4aac9d107ca26c212ec25d1b850dc60d583711b210a967138d5701520a92485d4e71732539c485494da6ee1ce484b49479d120c524a1c9bb1742097a495c4e524a5249e36681e70be247fc76441bda23206f2135c94d09ca09aa48ac44309ca3d92485c287154924064808a6b0a56292a480c5390a5a302a47dd25f0c1a47d2404c6bf10110ef60ed83bc91e751ac99993ec9193114c260895a901b0a3440648c7872a001245fc343188d229e0f393d88aa72b7c0418bfe8997154c27284cb12c5154e4b284d315b1142e45b91190f960f341e99129015a0fec2a9892b03f2142c7ed48999e163a540958d86837b0c4c0de8440912f0a1c90e42a5854a0c522f2c64d003103660dd80e101b2094206bd01101ae179244ac22322f90cf662d908a85630cf4158482f8d8220ba445d3b50e9521be56a8bf70106296a21fccb90aed071e21f81c690d320cc2b748658af2472242cd2c12622467a428c3d30911213e07e8105005620ac2fc4845a2e2263a419d0ab0c691e260d487888e93497c3a4481589222b32400c6a507791a267f386888f6b296429b852914d11e4e3c985370a5a2b223cbc6cb0e011e4e500852914051e260cf8a048cdf19bc2c693ee896b1bcc64c4427884e12d4552475fa3e60a7492c922724111d2e9bb87391c4d1d26188854e896b109c25a4739817208ac96646778cee268a38fc34325be4732215c14717e210aa38dc9b313861e444ef4191a09a47dc0c882dc8e2b14d49a64713897e08c2385c70b026204b469e470b9aca04bc73f46cf890e2492212c42513f11a6e64289f902262d3a2d4c5a925b608ec47f467793ca0d044e046719e6a3d0c1d78d6e8cd728c43da8a368c6b3b940dd85768bdf041420e427ba536213c4f440e5a322431c9de400381ca000a11bcff11ef208dc72c4275817a09ec13a45d78dca315a2e5c14708de0fd429145c7817a4bca2d6c6b90d6e0cd22c4ce5d207a1024818456798c248bc62e44b585ca283a19ec4b5067a31422aac56716850cf619e8341183112d619f834117ed071684381c4894b2e0c54b4499a07e400c1008fc2885f1b0436189b8884f0b9c1718a2a883b119c82143c18b3a00da1dec6c125f90de68b9894286a7413441982dc8657275c4c342ed87260f6215bd3bd07b10a7e12f82e717dd0a6e8a68c8c853310dc2178648852f367445142938cc632ca13bd4d713f109a652a82e7159d099654491db18560b9c5e9425382820bd416e4249985a42140cbccad193214f46424005a54200120bad01f1fbe07e47ce416da32212e2088c4eb0325030e83589dd1bed00ce1ce8f8a801b0b9c8ab4007800e00341d983b9201500366d783ab1b55001e3858db0800b001416a82cf001a001c32a80330206196431880c321ee230425084a322f210a2061c6770faa2f5a019c007027e0012003c00d1ed20014003803321ee230424d84a301f203fc045c87b0d7900ce0028377000f00347b48005000e00cc06183130aee0c3407c80ff0782197c46083110115030e1de88c080670b3c16a80050206141c88b80330c620442019c005000e0a6c0274007800a00cc003800d020606dc07f918f0aee128c46040078066001c0028f6905aa0b3c00681030a0e445c0818c3921c203fc43d888d03ea22da045c49b09461af2019c005000e194c7b482d5001a03e407f88990cb619343178883036643dc24d88c0800f001416a82cf001a001c0818507036e44dc2b9849b094651fc6728005000e0b5400681030a0e44dc0db85730936128c2a4864b0cae00147b482d5001a0bcc434923f01c6050c04588830c5a0d92003c00505aa0b3c08190f7222e001c0198110809f192c0d940338c964ffa003c2d50c62192c0198005800a) (ReplayFast.packedGroup 6 0x1c6c0ed81e517f2313460184e516fe31843258c5c83cb137c0bb8c171646396c38388190d5e368a0bbc7910e021b2c59d401b96f6000c64e8b4315f2306c3a886cb0035042e36f84df22bd033e5788ac50f222b5a021c8430006010c00281770e7e076c23e86b71032207c40b87df0eaa1ee493f85a10d4a1abc2bf8581019e270c5fc8b2b11da31841a28287112e486c1068423088a079408b88c102162ebc99f8c36819f076c1a1834713662c8c46d8c2909be0a1c44b8de1041a084c21181e5019e045c460810b267e300235bc6b70dce137c595946b18c11ade4bd946b13ed11f60ed80050c96045c7418baf0dc220643ef926b24fe30941a18c5c82ef2d0c62989e71d4223c2021c003001a163c00286b728ee010c39f81db02ee26cc5268bf909be0b9c9254177a24a163c4ee86cb08fa0d0c0bb8a5c88fb3e24717922d0c3611f239fc96f15262b1456b84df0f2d010e2c78b4315f2314c53d8c6b1d421b2c17386e110321ebc39f906f18ed003600186df001a00643258cc2801b218c0218003000a040c43b88eb03b644945d08ca313da29f4272800c91d725bc5088af115262bf40d088bd003a0cdca338ae090ef4d7c64e8af913ce29ec63584e503420b9c75e48638086210e0028f6909ee17bc46f8ee50f9e49dc1128d57288223aa2a6d1f51225010e0018d6b0006010c36f854d12861d422a6c04316f6000c8eb8877193a2be460d801b990e32ec37088190f5e314c57c8c9d0d7e504400d905108f6526463b845114f6489457281b30a9a0fd4421404390c612fc87b8863000a4ed40fa8ddb00063a8425f891109be29745fc804316552446001897b124e26ca431c003000a475c37088190fbe26ac43188771686279c478c117118231dc3fbc53b0226114c3fb48778dc220643ef89d11382307a431c00323ae1b8440c87df13561ebc2c78491295a11ec3578257292e271c63b425793a6323412b8c0c8d6f000c1c189c88d6702b490688f08d1f1b6c08f846d272117ee2bb85e5a55a1524429455b8ab6134c26789a48ab737044e74517805608a496693028a171bc463f44bd83560dc46bf44b1836e4a5a240c55907f20a7223ec083150d106ea258572873f09fc5f48fa317bd0a961e7857684eb185c728426b83ce315a0f1c27f125a494a0e5c6d710ed069e3518f3a805f135c94740038cb6000c08186df0bca3da407f84470ca600bc2d88659034e185c00282d71d821b7c00286e7103e1c2440c87af05464a8407c81cb083609d20e5cb7318c22b5c5fc908f1771069e0018f69088e00bc32c864d03661b7c32981030bca078c0d384bf21ee179400181031ed2111c36f8653005e193432c81e3034e0b5c20b8f69088e194c07f8103175e12f445141a784d60b3c8eb86e110321ebc0d981cb0922069c64b8c2913ee20f429a925d1905069e36f82cf23ae1b8440c87af0366045c36e8c4f034e14d460f88f31849072e0e58c5684d71b7c16b86e7103e1c2425886e7103e1c2440c87af04ea14d41358c2884eb313c36d827484d709ac5624275989e30ec16388b2805f000c7b484470ca6040c152864d073e12fc01786d91056029c760861704e90e7e00182a50c9a06cc19b8f69088e194c07c81030bca0e7c30b865910c609d42ea802f04a606dc46084f11ca2512474186b90dc22b9440c855b21561ebc9d49245252e44dc16c822f16e2120456b427580aa07b413a8d0c873f1b7c00182a5066e040c2f2800505ae1b649ee86e71056114441088230d261cd43bf839e854b1b7c0018f69088e194c07c810308fa12fc01782cf082e19341528863097b075c10a84bd09be376c4f98e6f13ed12f66ed8c5d1cde3182017c0030baa193401744a3844a1d0a23ec33700063da422385e50cb2128c16786e710321ebc32684bd0902124423e853508a2114c951936711662fea25ec0030bca1b9c40f8709020612c662e8b731c123182152d2a10549128e0018659066e040c2f291d70baa0d4c370800510321ebc32681b3118251242d784a3090211f42288ae516e1128e33c856721063b8c2788b2b1386044c61b441b8a6a2eac56289b316c630a45b8805f051232d42818db0873f2ee447789c313d2017c053813505d607b4688426b96c6307ca038c24822f13c487b400384d6161400186d9022e273400182cf04d6194c15186df0b0a045c9ee93b50c9a4a844a692c10a0626d49e588b684d7045c001864d1116106c25186590dbe2ebc61f8a25159609ac173839e8947045c001864d059e179432c858f0d0639543418a490bf5106e0018417059e1b7c95086530549105e9239216873f163c6ed86c70bf50af626f8c20854b0a8c0cec62f1071045e00182cf1ed203f4082887b254a194c15181170db2145c8e181ed27aa153c035819c822f000c16781051ed203f443d82a50ca60a8c36f8117254a196432686830bca078c649839f271e0af48a084bf122212221cfc46323ea153c93983d505960afe0df944f10750af6341938f24a64d7c27b891124e50a960828f6901fa21ec32c8003059e0d649549091059616bc3298269854620e20f1c5b10ca618ba0cec869207622da0aacb63033e26ca001c6590baa00140018653276a19349bb8ba71006222c1c1835302aa15e42f291d70dc620843eb881f0e1220643f987af103619342c786df0d7e)) (q (ReplayFast.packedGroup 6 0x684a799134868b22f45c942b9801a0c6c0aa81bf0df2014c00186df05720d8c5b5850719fa3cd44bf8b690342287a15ec31b0db6000c088831b02aa1be4029800d05722dac67e8b7283c733a443292a482c30d0c23f41558636014c0b08155068a29346128c1713661bc4272915682ab078c18d816100a600341a28f6916c6293461289b302aa0af4562865718524b8c14687790be6206c60f90991e4230021a2c31b02c2014c006865116c629344d98155158a0af661891490d4a45120d3c6bf0eee1de40d387a083c7058400681e3149a2d8c5fc8c2513661bc415e41e382c20c6c02986510b1e0d120b0c34726be003418d8403068e06fc02986bf00360ba4a278337067e0e7c7b480fd020a10b40f1938f22fa450437d9253042a1b1c3a38d5f02c20e1c203915d1981078e029846323ea21fc25f841724a6078c67881fb19a110b653c8a8312b21bc4495439f8636014c174833f068e0034201944f003606fc7b4865101fa041422e94770622336c952808308124da46af8ab715e21c1495d820519a10d1e18d8403001a0d1c1cf85390a5629b423183e3066e0cfc9398ff8873f014c1748337067e33a41cf842d271e4c048a082150d92514c7a98c7e873f2a0c53286f111c50d1e18d8403001a0e7c29c852b0ca23b444ac8a6d08ba284489a8c31068e29f21cfc4030636014c006801b05d20cdc19f8ce91ed2194407e864b020a1174216917d0a2e08a442e85ef0ab60e7a22ec1db1421116e041928a885b118c8fa9273097e09fc95d8b5c8807100c18d8053001a163c35f82e9068629745b983e9138620fc41390f288070c6c029800d0ca2163c00d82e90b360d0c52e8b7311c22b5a1f1c05304b62a0c9ab86c914c90d1e2bc86d90a9d0d160758ac4863700342ea42e98d7e441435286a324a90b063288a82848f1d9c123428f88b6143213dc59528f9096e27582c084af164485c41d98c3619ba05ac465016906f68df91d283371f9c9f441779ed233ba0a9c4c71a51045629b86b082170bf44eb40b384da02ca07bc535258503ae0ed801a819f0a1c5dd401d8806085a006c00d0006199c38080cf003a040c5bd82cf001a000c7b480ff0ca216b407c8215043e00ac075871b01ee2c8c6148bf9184a47644798c011812307a07bc0f711da31346308b2b18ba1394365817681d72d0c65d8c530ea232dc365942711e6504463b8cb51965007608580fd019e1c04167800d1ed219440758b23182e30a44d98a4d184a0684479801d183e0e1c60040eb819e1c04167800502161cfc37188210fae03ac50c8b3b12f61fbc5a640eb80061c0400686510216033c7b482cf000a1cfc37188210fae095c40c87df01fa03ac08a8d5f09ca294413d81bd11e6328a08ac0cf0e02042c07e82cf000a1cfc00186e310421f5c12b8f69001a1944075881f0e1220643c087df26be08b417e811502a6366c8db86971f1a52bc216819b034221cc541949b05d2034412d41538ca22a1c0de81a11d8504567b486e310421cd440b876910321f7c48b8ca719564d5c479926b19460f8c1c3821518de0b6c08982eb026a07ec15d40eb8dc620843eb881f0e1220643ef86bf10b6217c4ac89df13ee27cc34b8d9b26ae198ca54926b05020a3c3328339068a27b40ec83871abe273c7c694af0a7e054c89182ad08ba04540754257a6be306c53d8cbb193a24544f3410b819e1c049af8005059e003411680030f721c6c0f28651042a200459188d9182e30a45fc810b149a30943658e5b21ca1ac44e386e519fa15f47378f8f103214ec18d845904ae0d1c60f87f3042e0f84292480193ba0fdc36588ed189a318462e84e502ef4d5c1f18f8e81ef05dc1a180f7148a469440c946a8f73033c16780031686306c53d8cbb193a314c221946b10421f5c8d081a113cd033e00680030cce033c3cbc1b70b5a092c126913705b205aa333c6571a9d033e002800d019e199a39fd1d714a23a0a333c00d0e7e195c00282cf0b1e19443cb8bf911da270c6308c5d165651ac2be86cb103242949ab87f303ca08548d783e307ca2ebc4e58c4283cb0b6c18681e487c70ce40ec81dd28d6208439a88190fe646bca0a83e30806199c6f0828f22c11e5e3cb86a50d4e1b2c38f8b228f2f1b8c40c87af234a52b41a18c011366272c3728c0c8e7f003400282cf00062d0c3658701197649a440c87af0ca2033c5a186cb14f6314ca08906f139631da380c65700191ade19f8a228b5b0b6c170830d193509ee36f80031ed200141678a5109da18a413d91890aff18342fc427b859e0d4c00291f511f60cdc10f88bd04f61f3c4b38c9f09ca295a23ecf69042a087c8d78d4307c20dfc2d641bd800a0b3c00186df08c229442768629037a4a6c19b8488837b329453f89ef034213940de8f4a819f13dc21f80ce83cb09448a582e0819f00140828f690bde00a48c4821f10fa0c3412840439aae49da00dd12510024502006c2cf001a181c00680190006192c67c400d801a010c00d800501fa040c52881271d0651dc0678d5f0dc220643ef844508fa15fc0f28b231366297c52641e58fbe4d7c35b8a1903ca256235bc2e703b649222bfc6bf14ca076c892949888fb305c59d89df18de079608981e4888b2bc45498a1112de297c57041e583b649fc6fe84091d21033e00188768037010c5bd801b019e) (q (ReplayFast.packedGroup 6 0x2464a10831f08520d7a09bc0e10551034e04d862b254204dc1478383276a0e3c0fa82d30ca2034a240c65106bf18ac069428f813618ac00282d703931bbc35c8488826f4a84a23862b000a0b5c0e491f509121ae448c90e905a606fc6258551156e04dc4a789a503b6506a0e4c2a3254218ac9da81c8826f3c246b882091e99026e32981370206026c00282d706be196c147435f808a1ba432c918e826f026c04c8136851f0a8c954817b0391026632c8098826f193432d809b288e04dc00282a30bda4aa41aa835f090a51dca3a81cf156e1e5433c94ab0c6a0a3c7b58149090202f4220428f8f2a19e42a88c4b1cd20a3c0978ee08c6b18d405584408adb07446ec86e91231026e00282d70c9a026c2b686ed0cb62a2a30fc5771dca43fa04dd2a1000a0b5c04d86ed0dd616c4329865b0d760a8ca10883881371c149509447000a0b5c82486e91232376432d90490c3e4a840028ab701364ed45d681f50e01026e00282a30c9a1e5433c81bf2542041432c91f5013615446258e69051e1b947a74705800a1934382865b000a4ed42bb918504560bea382d1f510d11c0615188b68dcb04c4096941b28be08ec68c428f933e26744ca899713420a3c4c846b786e23dba358c28d15b91a2e0d0819f16a919be54f910f15d1199e1ea88508c8f10e439245df8c36178a2d6c2832219137626e8f451ea21a2c79245a5843e095a2cdc64f0579163e6818d008b0f12d49fe85872581153692892e88a7f0cdc417452f90ba350a28bccc30a2d149622980f68a2f18a448582a30a1b19e4616902a89d74a8c24f84af07b1133e22a80f6899324c43188f74894b1b04a04447fa5ba4a02233c72107f907162a88197038a1324282907488b30d8c21444458c9e4ff2216d1ef0d561ab493c85a4880f15ec360859f188e1f9435692ae880730ac1a18c6287e73e147c383a318d907160e28ca921ea2f9a1f6ccad0a6230aa1f1caf10a5e2b5a176c0ad05d90f2632e801c873f48347b0438788d600aa1a2c86710e10cee36f829f05ad0b061f6802a853f0a7c006402f805e4f4214fc7d5008505562f383c90bbd036682684b68147119c18f404787e621b2021c5d50c0e007432e80430146011c002801d01b245fc834844481b31b8c40c87f326ae15f4852803908ba1bc431986df05821be406c829f05ce0cec5af888f15e2222c228845912de085c78390e481471a9435186cb15262cec50c80a30a660ef2023c043000a00741a2917f1abe0ae40aa864f16062a0c6538ccb03b6011a1a2c34502ab05541a3c64f00390d16021801d05821bd43278a48858345047f38a5d16ea313215cc6550039010e002801d0c9e010c3788655057a0ae435386cb1432028c595864712f50af61ab8f5909ee49cc2bb872f2236106215cc57d214a0ae422e86f905ce028c06c93b512de2c1c26f91d916be4ddc4798ae108a22e9c57e84f1076200f437f42b98afa1bc437190a52282206422e85370fbe520456b4043800a00743278b0315064e1417381db224a0ae462e84f70aee47ec02142b9a87e27ca12dc357022107765c982e514f9064e5c582e514f105565218b02822313dc2a640d994ba0b9c56b40a394320b9c549401d81460034001801d21b1028e001801d183a007400180a31a1e003406c85d48147000c00e8c1d0636014c0068003003a028c63b86c922821944325947715f231ac1518cbb050e337a06cc05311c6028c00e800318ed028e05180d90006007400685d50222343c00c815521b230149294155801a175400186db09d60e1c0c9411194ce096c60740d9803a000c4a0800d0146343c00c90d90219028e051801d001a000c18d811101b24a942c9886b1345044600e800312820c6c00680d98ca20362086cea124a5036602989ad034e29ec57c82831082279a051c00d00062e3c00ec155001a00745b182e5149900760aa86f90636014c006811101460b8c17280d905721a0c53282c110e6256436484d31f1e4d5c84c81dd067e0ce440c8821147e1fcc3eb82bd14f2513c8bd856b021a007215ecf6909ee17bc8c494e907c503660aa82bd014704440aa831b00a600341a382b901b21a0c1168b97131e2e2c5be8a2d115a357ca2793b321361b2487280a322f620640ee93570a762e0408687f306720a741f0821681b30d147b4815506360d1c00684f70bde1a0c8c4821f111247d406c8576868b055418d83470222014c006800305720d1432b86df0c620e7c5ae833f14462df21cfd2a116ee2d644c4833f099e017c6e884871be10d16513880b0d6e288215cc155001a1944341411182aa0c6c15c82e5068a118407e81051ed221fc0889467066e22f453e4387a54a3da4082841d04b607548be4111801a0c6c02986df05720d147b480fd020a118443f86db0006044431681bf21760e1c19f88bd02163cda1c3c15505720b9451f434582aa0ae415ec2e50636014c00682bd0ca22a0c1cf8a5c8573003415c840301fa3da41c38345066e519a201c4030636014c00689830dce20649a18b7288070c6c36d800d068e118407e810519d20cdc5ca8344868f055418d8053001a0af4328834716e60e7e1a180f70d4e4d5a1a3cb6d07ee262215ec37907ee129215cc31b0dbe014c006800325420af40df82b908c203f40828f6910fe105c3168345067e286c5ab8b5512fa) (ReplayFast.packedGroup 6 0xdc427e92a086e33d1c15fc2d5289d09567be8f671ef638b47478f7904aa49b446b412386e23dfa085c951021606845c2406b857e13d4036806b0152004c0914525a07e04c40968dc303163aea288c9850342459c5c444cd9e3208047874481a2420b7222cc05300350a6e14d8c76889b15f484e84950f8a1f1c3ec87a30b3e1a1c9ef436185ce15321aac60f28e5091e230835506c2227a0cdc6c10512091c0cd443d870a1b5c5804371825a04c4747818b1af50d9e1cb844c857f049c094801301521f2a0f5c56d057e25720d5c525035607ac0fc8371091e34e20f5cd7f091e34da0d5c1ab040a07fc97040d3817207aa052c6ed01321894311861d05aa17a4a2380d3227220941e683d301490afe146828312d50ade15b828d050e2a6215bcad305062dba052c0ab03ee00f488c912900ca016434091f705f62e9c0a38f470aa204fc0529181139e46b44ef84c1138502965f68551014a0a4c8d683e7056e49743db8737026a124c82d9064856f310c29e8c4c852713342638c4c814b15446378c010526194432180a51c0e0adc9429022856f04b421e429388b230dc26c90550686110c638829320f1034ea2386ed0dd2026431286230c3a0b540c685c5057e03e407f8481027e433c15b82fb0c3e17a445b80d303660d9c13d80e50bd9034e4e78651043e144407280d30a49187e24093310c3d0afe0c68481057d187e0c681c88b8b1bb416a861f0dda1ba404c86230c3a17122f6c8b7139e15b429245c589864ed41c190cf1476193c2cb45a9843a0b6a2b6c2870506262a2acc4d90bd5149635b848f1d1a53e469d451193de26fc4d7852513c513fe3858bd4856f02f415b44c387b215bc21a93bc89030a8c0bd865d277a433c1ec445998e631ec5fe8c330a2203da21ecf1f1c423c6c1a48f1c86cf44cc4b242d3930227120f5c0a905510726a7f88b682a74e24322844881a70a344c740a58d622a6c5bc409ba8aa15ba04cc00505ae026c04c80d30dda001436892a1031a00140a98881014a20e20a9c6bd109a4e52069c00505ae026c36886ef0132034c002818d254222dc0818c9081a7026404d8005014a220416b90fd01a609c48a181eb05f5034e36886bd000a05ec9f082a325f61a7432886b281333da400282d701361b4406986ed013224cc0a941ad817a1e1204cc09927e1054e0a993b5254200140d681c90cba09a4138921305b507261c193b525421b4441c827103e209e405580bd195e0e2c12885dd0b1a197a0d6c15309fe0e0c9da92a10da200148a1939505a616342b993611d15054e9da92a102a620e43ad86a082a7001432b81c881a7001416b809b0da21bbc00282d70136034c36880fd020a221435e854f007643f4002917d17b609c411480bb271a439a069c00505ae026c30a90fd25421b441c1917901a62eb40d68bad000a06fc04d82d70c2a1b448bc93b521fa4a84a2389a506ce1974151880b156e23fc141815286cf2eb40df89a525b60d9c21e8205228623fa1b3cdcd1ade1a2c33540d3800a0b5c04d80d30c2a1b448bc8383254237642e685c30716191c2b740d3800a4ed42bb918505f6034c32e864f0455034e002809b05ae18542bb818702764ed48c281f103322ec487e92a10f760d9c45b84c301a609fca684367800a15dc1afd185216106b66ec85cd071622dc0bdc0bd0ee1054e13f897d16a2286c0a98b52814b02bc052867b25d9026e7b4809a81a728cc4a2409b835a040c950800505ae034c37586ed02f6026c367848081a700140d6817b05ae034c04d81050ada19541b385ed10561ba40e741ad8136034c00282d70caa0d8c950817b0cae15b43768459072248d47f6417b81a6195c0bd80d301360d7c32a81ac86bf05ec04d800505ae034c36789250caa429c0fa884f0dd200149548839217e49ec99685770ab217120bdc00505ae05ec37586ed097e026c069835f10922f621afcab7254200141af81bf09fe120ca108839217e49ec2ac8d2316aa2f2451a8bcb11a226621afd0e9276a07d400292a11072072632593a104d905ee0bd80d3009e05ec002861e82f7001416b92a102f607249da81f506be2eb40df8ecf26690d7e04d80d30caa001416b92a1156e05ec0e487bb276a07d45d8880b04fe16a42bb417b956e511c04d80d306be4ed40fa92a10caa51dc3dd8bb10bd20014405827f0b521a7c5d8827f02f6266c4c9899d117e26422d4c199230a43ec45b909309850d7e55b92a1000a19548fa947710d206fc4d2835f04e23a24a7b435fa54226940bd90bf1c4e47da0bdc83b0dca16a2069c0d301360d7c954862b000a040c1b1817b03ea50a441c435f81360d7a09bd2d3017204da382c2011b610d7e1af92a10c56001416b856d0dd612021afd2a106be4a8431586510cf21e54380d48d1b0918d61388e8904a10d7e00282a30c56523441c428f9f06081c80340d381360a3c06985ed255218ac36781ce851f034c04d89250136034c954862b0d9e0a3c32e8651214e19e43ca81f51b090a3e0698485288e026c954862b000a0a8c4d28ab7051e20e4138945d0156024c51785a8851f18ac8c2844084db0b6c13682fa81a7034c147809b06bd120648c842886bf001416b86eb0c564a849da891903ea10a43158005090209a2169d185026e20e2147c00505ae034c375809b0c564a84082848301fa)))) (q (q (ReplayFast.packedGroup 6 0x3dd46da8eaf1e4a403c095867707660ebc6f080c48cef266c0ed895e8b63193449880370d1e1b642c686bd062e19449508f69000a242c6da883905920b0c0f685b105ba00ec6ab91791e4a403c09586768d1f00dc95083170c5e105c41c419d862e06721e4c679185a14347d581f91fd10c5e00282a31ed2034c0bd80370aa61a5432d863105b60b0c16382e1015652cc32880ef0cfe0c5c081810507923d8444e4317800a05ec7b480d3006e154c05582a30ca219fc34a865d05c203bc32d89310c620b6c16282c3058e0384a598363084a007407f868f1ec210a418b838c884b0d8c15884248d2b0014a38468f9b0a1e5436c8f60862f005c18b8429268a140a2a9c855197d10262a98a6281930324204468b901e1f0464c8c851856499466644a58fa247b214ec57d105d08f611e84fb13f108f611e829d13ed0c06200801c853b1954140423d89ee08f44ef42818206007211ec23d09ee12fc00189e70d0a11344c791a70c9e0a0211ec4ed139e12fc00c86c90dc220843eb881f0e1220643c084f709da1a2c29886971f1a14ec4f9918106021bc414e865b237a0f844b7823d08190c062218019097e27cc4f386f1094a0cec18082cf131d1a2e25f80190d921b8440d86bf0d1627cc4f386f106760b3c081898f213e2562345c65913651a269bf8d428d0f188c8b743658c2a0d92340ca8114d60f94525467d92aa27c233dc4fd01a119be0018bea85eb0bd418a466b90fe0b5a30fc22526c5171601289728b732e7465681a3151112361738083091a057c3a287648b633a541028eae8b5b00649ab458ba86e534c10485688b1349ec85f8860880b1b1c87185bc86bb2d345a38663169109e6331828d0fd105e60bc8d6080c3194c03086d7223a1614671827906ba11a432680610dae1614671911d04f20d7432d82b303164e3437f82e10366425a1aed20f256101861ae864d22de01821aec64d03160d7433c835086bb193432d818b05464ea433e90cd1b090d461a8835d1bee08147d5435d8416081c6c44351a05636dc1048f7683173da4032858b0f9a037c32d83510c9a196405683f907a20d641ae83c70ca6000c8b7920d223a101448582cf031612ec3e680ad0152255c86a9169028e2e9a202cc2d198e143472b9021203210142c4458b91a6196c2d8864d104a162c05580630456111c596428f8d8e0a3a2cec01f004a23122c4c5f7184d15ae1358b2a8a9b36543828df0899b133479745258d1e375405c8a4e80c3000c616400b874e123c030800b0e1d0dd628483fe80171e2c396837500160462288c4190cba44aa204c409228e418a1e0c9b7034625221b3cb7b078208b41b38688889b0b3c14f441f850e076c34a43eba5123b221f1c3eb014d0f061e08b7a87ab088c8f443c18cba0f8a1b3c64f03650d9636886ee86571444a5a410b82160caa1a4d221240e428218cc21f0452023a15fc11700090a3e3668b4e835706ac45b4281936627dc22189de84ef031c27e833d240109560d085330ad508ee2848550846f00142ea41238cae2ada068c2d1013102262d68088819b14ac2264089971a0a1c54f403f805e09da01bc00505ad00d601f828f00ca4a841ea83cd0a9a4a8401b81f9007e0f341ea8395051e00dc29280cd00ca08dc11d808901a2102401a40d19f8240e4164812d1d6d02268178fbd025a0b247594035806a0344044871d02461eac20f902e8477171470142379f7e40d4164812d1d69048e38e87ab0e321e1c3c783190e460d9c1a585b30d0a519201fc28f006e03442928065007e40c472e92a1207a162411b8f8102463f1411d808907960b2438e90371d761eac46b828106cd00fe01b8201040e0a3c068827d0a4a01949508f7d0d1a38b47bc803f1eaa10241e582c91ef609541b392470f5216cc63e428fa23e00dc1478207040200fa147d2a907a6447c01b8f8103f2048a11bc1f9051d048e15f8fc4807f048c7aa40378a4a00dc11b803f25520f4c3e580df0782401416485ec846f44e401b852500ca39347fe83c120060b247d692a120020d247ff83cd06c900de950803722723db201bc0372272400201bc3cb07aa0e5488f852500ca187c89c8e4d1ffa3ffc01a859d08120c6401b834b0b6616e43c38fad0e320b2492382372339187e89c90048b8b0b2471b4525819a066416b913906290f06801812d1d4d0d967b681fd20090a3e1008f80846f49b47f58254819b0b441b2806b051e03342f4911f1ed21b44950803d22720f2c11b85e31e2a221211bc5e923064fc42d98065033209c41288255062a08dc337859d040e3ff211bd26d046e3fd47f983c11c790d96066913922520d9429281239efe048c09682c91d1d14961039003025a3a9c168874e86cb033489c82d106ca048a066c28f019a187495040cd851e16cc0328e5d1f0244e4802823b03f23f1415f80cd206e0f2c95042bfa07e149409682c91d7503360328e5d223e40f40669030851f0afc37682d1104a44e4147436583fa081c7d6428f815607dc05683650d0215b414785c50bdb3db40fe8fac8b8b458c1038f548adb3f147c081f920090afe16882be8a9b3df47bd8e2d1ef20d247bf42bf8316209489c80ab03ee0afc374854c857f0afc9508f47020620940c586ef079a0dc4052454d8a4a12640968e9904023a9a1b8c4b9097611a486a42bf857e) (ReplayFast.packedGroup 6 0xb3c5c942198c0a136a0acc6c90f3a13148e840eb82b20cec0758149045a076c89a8a7d0db20b3c516868308b228342a78579186225620e9c01d02b3040c075c44d02b203ac1718b7d16e6530c5c540eb81d60cea0acc33b059e0cec11680eb0d060cec07582e31306014c0ed87070af24b045c08b73274a04fc5b140eb80a60d9c075414983b6053c021805305ce006c29982cf02b22064411877f02922e2a0acc6e30d4a2e2c61889de829305648a4401f803e19c41d5864681b732840f38b36803f007c6b340c39ed2519c1a78d430ca2040ca33835b22fe052447c80db195e46240098a51015607dc959810322fe0074a33835b069e0d6443e87fd05aa195c3148cc301850526009810328ce0d6c1a7917f2312239443e821f0292094418681d283e751e401541d38ffa486438b40c3985a14346fb81ff1fd1004e08180c3059e13b48bf86db08c20074244946d069e004c5ca82d10ca245fc32d92a50b2e195c33c8c2d0c52330c8c48c3f037e16e47a840c38cb60b4432886db08c2195c95282c10186074c10c86270b2e005c41586570cba4a840f991b30852093c3ca83508433001432b807d0749030e16086570cba196c168865108c2030c9088e4f04321124906806d107209bc154912f1bbe00346918cac8433196c16882188187194432d82d10cba195c16082a70c4e040c9508679003a30b40618bea85834a9432b865d0cb60b4432886db08c2464408282c1020603f40028f6910fe2cbc316801d071a05ec1e442c1a322074c2ed859680670fcc63683af0065047e03f82c0803f19c41dc864680270b3c38e811f0db60f3ca1683c5002603bc8fe846d078e007c0128759004e350c03089c905ba498432a90f11072225415140138e3a047c36d83cf285a0f1400f8013004a0e1c2368759078603bc0138d4300c2459487883ef0a490f3e38e80ef079e0f4427882cf037e0b74161871fa89e53d238ec0270e3603f4466471b85a21c6632980c48e23527c0d9470f8c2e0182385c57b0be20ef21c3c381285a0e1c25c47058e0a17c42fb89e28e0b278430189ea8e0718941ef46af83ee02f4a0f4161a39a1abc0b046ffa09a52fc25d46e588d2425a367c4691df250d425d42f59ebe0bd235bd231128d15fe7e58fdb1c72538c7e8455b860e26ca192c003064a2b6a269c57f02064622192cd5f06762ebc19284bf02060b3c4344325975e156c25f91f506b22b6c25f91f50d6e0c940778337008a118c92f84d300320cec94d887f0fc6207c6d044d393e6134c63f46b7975e12fc8fd855a8d67298429b8c328d6328349c7801923ba494c173869d94f2299429e8a6c82eb3dc47d981fd02e91a5e5f482871bd11a5627784fb01a11a4e30193f485a70b94418884082f305e473d4261970e098458641ab907606ac169468f8cb60a8a323c6711ada0ecc79945bf8b7e191a33ec67d0d1e3c341038f168d1f07f40fc8f248cfb3c0c78082011e1519de16891b909de0262335c2d1263e13cc04c4647927e25740d189648b7f1e2454e89fa87830f044bf43b18da620ac168917926d619542df83b10c55001e1ca80d109e6001a0acc2e30ec20564924460f8da2444a2e2c0530dc51706146869684f317dc13c43eb8be20a0c0ed83ea8b7f118406844db89b633f22d8cf690e851676009859c84ef105413b41618a6a05822afc7312725104629c84108a93164468943ed8a524d52132c3ed04c914be29b85be8947137c89840af815e128a0b6c46b02d909d63298274899318043ed449f8a6a1c7a212c4d9239a0d0c97f431785a210540638098859318549f842918faa19645ec41c58a9239ca0ced0450d79031618b8005254203140ce810301f203fc459868f05ae0b0c65a8ab2833b4a8418b819d020a01140e2865d0cb600741588631126217020e2c19d018a041401b81c525420c5c9e5829108d22aca148c1c5006e4f2c34792a1062e0a420cec1c5018a53640ce85c51ed20014335868e833b0314a6c80370d1e484401b80c529b24a8418b887d05860674148d3dd19c9071632881c50006071406283170c624a8401b8839058622cc1a341c5a5420c5c002890b038a25b455a8b0500be183c3818db4838b001448583170c9a071212bc22904ad07169508631126236d426481db17ae017c4f240c5818a18c42d781c5018a18c4001868f006e4f7436c92a1062e001432d86590c9a242c2338291136a157c3cd850326ee3ab46d890171aae247433e4291800a031431880030d1e196c485864d006e1b640e282c90366196407f93dd01e216142f492a1062e3da466a81ed0c3e095c21283b7093e07a41668661241a0b6494b80d703322fa45ad82911569109621282c5095a0b746ab8570884b1b647b482cd084a214c3239486884b471c4d385708593196c326888a838b031431880030d1e00dc9ee8005020619648b5848310d20712062c68f006e4a8418b8f69107207b406281030a5d03163478317254220e4062803705860b6c159865b126208b416e8d570db207b41648f690cba45e4212814f01fe22040b3888d136a140c2d88a570e2110966ab801d084916c628181d0818b00dc34786d9062e163432686510d7a24c42d884510db24a847b4800510720b2416181ed05ba00ec6ab9179018a0adc0f5808909be1a4c44c81db06822a541468be8818b)) (q (ReplayFast.packedGroup 6 0x4e8c934921b243a2064411842313a61f7c3bf81a525c644ec13387290f561dd42258341224e22f433641a7992e0a341098c990bfe090c606823f14da0b940d382328487325c1098c990bfe1e441a1803105d24d5c1718c950ca22b9a11fc14f192e0a341098c990bfe274c26f86e719fa469c40c881f10460d043b087090efe19741508ae70846499c064928a8427084c11f864f271d08fe64b828d048608fc53642438faa084a11fc2e528c61ddc119c84113a5084e606934b192e084c5e38601051a0d544028b652531084e17e8213000e2b9a109cc970c0630341a1934b05a22cd432891a500ea32543f58c8b27da1ef20b4c2d11669001e5c0822d0546325c0038c8b0506274c0d48169141a06fc6798cf5229d05a61718283000e322c99e877d0fae1ddc0d4810318860d9c36184d90f4252bc9c7864f1819001e14182d1166a001c64785f7083e09e4646864d1929001e4e98415062e2f1c2f486ed0c2a017c64681db04261d4c3ef92870b4e0cdc00341679702186432590fd062e1a544e9938f19160d9c8468c4282cb059416a8c9882cb0abc14f8149800632320a2c14503fe082c7f1414593524092092c0ff0375047ea2384f505ad027e0f3897a811706a4626407186b2040c32d81050ca601c435c846308c2120c32686592386482c33c8c2d1202022c7a384c2811712d40cb855121023ea47368d17099608fc345407186b249cc08f80711d9a065a038c11f0a7614741f088d306b2194c081865b0c9a19648e193fd199a01c46638c2d0b06022c31b8427013e471208fc65306b249cc081865b023e234c32691c30cf230b4045868f0b7206fc4858f26823f0d64766835924e6040c64484b50ca6196c2a8811f0c9a19648e183fd0cf230b48388d1720f61a0434582e71585047e081865b005219343a5409f8cb6193432991c30cf2242c1518c2d1a15022e167800508c6497c8e186dd020a03f4045409d8eee113a048c6c322ed021e171870a80ef0b9c38540758c060d0c8d288050b8101c698b8ecb1829013618781be809301340248210800301d404e80010122206403b80870b8a1a94029807129aa247a04ec09d1121021e0488819010e000445286cb0dc6181c326891e8123024404ec651010d024603a891f0ec201dc038928b1121021e0438001003224bc8da87f510361f64373929b097e0c9419b918d11da137c42f408780ea247a03bc8b100ee000414f8003123d01de16788b080eb000c000c1491162000403b889080030004172807100ea0a0c04380910485021e043800081231d8c3bd91488003000443a4087833e217a03bc00110ea052445882e500ee01d432e865b0ca2236c48f892f0a724572039c6c10df501be27b83448017051c8f480ff01f2087c45781f315ca1d749e440019276052400082d1001605040c8818d012222c4998808700e201d448b885f0352387c70e8dfb05b2388c15a88a480170644048800b036601bc039807700e20b740c382e123ee171c6ea87fd045203e407f80a72252027442f809f1dce383c08f8096813f01cc3758d32813b01bc0398077063e1c842358e751ab23b9c86b8efe8123002c0d982d1085501a636891ce801704fc005865700d1002e005814707aa05ac95a806f028e3864039807500e2384c10f83e316ce05ac735814706661b4c23486bc8017195c0054069926a01cc03b8917121a236c8db81030f3e48f4476400b82ce245c49a80910016110c46d400b80e601d41268ef2800301cc03b80750002002c126806902ce3bc2034c651049a197432d807300ea4c1c04e860b270e0fec1fe8573017639cc2b7802702ca049427e8eef1dda01a4738409d8ca21974983824d0cae196c0398075028a027428a85192892151c2a181251ce23bbc03a80731dda01a420a84fd24e624a433c8ef51dee123c2b385b511ee233c47e847701ed01a603980751de601a41cb8d51108e22d409788b91de9027640e85728017194432e865b00e201d400592cf1c864c1c720809d0a3614649728e4901e637fc2498902813b390c9838e4100e201d430593871c7e39142b7839709fa22e445a400b801613f40b4400b8016093c2bb400b801605ac0da821d046615bc739867a8017194432e81470c16119c375856e80030524005809f09fa000404e85770826093e0b18e18813f002c081824f013e0d8a127c5af0143031c068400b801602840b181690aed028600592a100e601c403a80a102d6384c70c8d1b036a190c15985891c2207fc70a40a18142002c21f816989e60342050c659013f1f5448f409d82d215da005c41509fa3d1c00085772402193c1ec8163103a3afc21a8e19292a0df41ff400189fa0b447a3843f1dba027400080a1013e01cc038807502d6384c70c8e1b1a3645d43218df9260e04bc0058e1682930b5449d401b80360b44663401b849e006c15388230efe09bc57e89ed24de0bac4598c8f0292040c2eb414984de2bf412789ed0d4a30c40a442a780a61b9c0818dda8037006c0a4c0031965006e167826f1412093c02986bf14fa2bf414181db0292449400d8bbb0a5a14dc60f8c8f18ae465c649864f20d23302137c26f003a09bc53e82cf03ba093c4f6819f054e208c3bf92e30caa3312153c9ed00a642643738c790026376a137c65d00a6000c65989ed183e0fdc0818c56849f) (q (ReplayFast.packedGroup 6 0x2bf40758cb2838332740758af082431184259861b070a1d642a4859d02420704058925f0aad070630d82951aa61fc2017c053005e1b9a0ddc655219e2b8a000c0010df9069e000872682cb1d34143828d154d032621180c8816707b441d40558046069c02a832505a2007c06280b30caa194c5ec82310039043e35885511e910156168816480470b4400f8beb003e008c08782d1018a184c5ec8f311ed2069c0028055037603fc2d281cb01f222120ddc2b90189015602a89a4834f0b4432580c4821f0b44087802282cf00145ae4165803e2faa070c6c1051a0b4a06bc16517b1015655b8be50afa30c45ae402385a2031432b8167003e4a8406b8839000a42fc011927b0aa6038402a82d10ca619545f58ab717b200740e987130aed059e325805481af035c02a416581d62ada06bc64b27950156168801f000a0a8c34b8beb00a6000c7ba8bd903b62ada019c6d9269e07bc2ee401f85a24a8402a801f0852059c329862d0caa00cc0b284bf0d32195c325869f03d2035c0d3801d020603fc07c8503196a3cc405388cb187a08e444941a780aa007c95082d102ce195c32989b1006505a60ed8cbc82cf10a400286310006196c48582a301ad059602a801f2542376202ac2d100aa043c0b281030db20b4438c917882cb011436c85d1124a041c2c28fdc81db16e4060c5bf01d6253a02ac055090e015416885030db63cfc8bc4055a552007c0e74023a5da20e200fc023003d0096a2f8d62804700940118595018208a414c4023804a0c8ca2b8022804b0c8c0598025004603bc9bb40258646005402a8165004a03b41c792a50ca60da2012c025002a3da42c8887b05a218b202ac0c1086e0c8c02a838f02ce1d7c95281d5020645f20b3c01525dd059616880c481db184c32a90a681830054191838d07164dfc230871b06d102ce16886570189008e7b480450055007e00f8029004e008c196801710fe0cbc4518391017602b4036920923221b5400280b303a2140c2828103037615ca059c01f004e005c011832d10fe464436a80c102c9007e00f80ed1ed20b440b380ad071a0e2c24e84a1076e465405983a50a0d02ce16880c50d4202cc2b94167803e03b47b482d11ab621540b3820f071e140c2e193d482cf03b47b48855086e0bdc168800526b6031200fc0ed05f2069c07682c51ab6059c00f8813096d007e0b384ab05a203142b780ed254211a423082c3000a3da40b4827b014e06fca27801e82d34ffc32b888a82cf069c00282d121820e2c1c7912d118602b486480c50ade070400f8167216e040ca2741679f36195400e85b881db356c0b3838b071e230c05d80ed03a217342e188f481db059c1c580bb01da0b440b38503071602c41c78d5b059a176c0f6803a82cf356c0b384a7093a0b340b4838d017a20d20b3c2d1034e059c107c389021d059e0b3838c834f4a840e84169894e3a042e9948482cf43242e684af2909059636a85c90c5d05665c7908916e505265768fd680bf17dc97440318e2221b2003c03119320b440038ae7166a05945c080311932017c5e3890f029232340d38c430d2a134a0a4c0070cb62b9a003cb3502ca2e040188c99000e059c64781e707d64c62018c15900622b9c0758148806300c43658b3500a6514c35381591916017c5e380c318860d9c26b8bc48063056464586df02d2000c646860706761b8c167882110462e0439a877f0062274c62184e50352040c09c915114d905a60018c8d0c0e1b8c0b4881883b307b411092bc82d3056464680eb15ce181c3ef926b0ca232520acc003191a05642268b8082b3000c6468159192e4e8c36f8031051a49a4621882302061dfc10c4159a7461b7c02f8bc70ca632340ac81db15ce194464a833b0b5a0b3c19b8b81022200c462141598ca6323430393a30dc620643ef926b02b1017e0b48395000a2e0464c8611041e1b9c410873513a6017c0ec8a6d033e04e20ecc16903b232341ca8005170200c4a0b41d982d2000c64c4169872a00140b481d90cb62b9c0b3800683b3083c1ca8c8d0d82084c64b88c71702069c62180d10d2a040c0ec8a6d141a06fca278c8b05ca33ec9534213872a084c0b490fd0da2069c33b8c4282d345540b44219846629b20b4cc8f02d232342bd823f04322b9a11fc20f0cae197464b84c9181908666478169191a15ec2fe820f072a3b243f287990432325c32a8c0d067e44f41df8c8b06de0dcc6348a6f09e60d8c9438dd884333b243f3875703b645620b4c653192e05a464783950c9a325413c8213800a2e02107c4bf072a243c4e98b6509ce138c2688c431932322c63486d3018e33a40ec8c8d0b56091a0ecc0c719d216641d841a7849e07620acc64b192900c610981a7193208fc606834302b2086445e803083b3084c0d3820f193208fc606834302b2086489a803198d22f1c64781d9192a00642d687910061083e0d384750b32090c5e383410c12083c376865506c63e22121c243068608fc6064243834e50946348213048643f4647857b0be2274c14585a28487069ca128c6908a6084c25f84fd08f2322c4e987b703521dfc8a48242841f182487e82d1191e2cd42bd81e70b461f9c3ab9155041d093e0d381db0487195c573423f8caa069a109c1a708ea19545b841a7800211d44848c97042632642ff828d034e1be41b38c130a6a) (ReplayFast.packedGroup 6 0x2a22038d17f0c9e19644fc8cbd0d820044016819705ae0d5ca238c890cba001c379848908a245f4159804b016e20a41f087c90a1e04ec16e9277061a14440e4405990421f5c1928c9d14f644444f3402d8caa00b48fd84f70c9e19640818cbd0cba11140258b09195a01642998a8880b31b0439587d903b6333c4c38ccc80972a241738b08805b193c32c865d23f613dc08184bf0022006419d8d0f00961be40168a7a8097006468781c122ae29ea016c555004f0b9c57c4017800601c2008c65d0caa0d5c00b864f0b365304231925f0cb2040c167810501fa0a8c0df80ed10fe18a466185171e163c9400892c6802f195432c8017005a0b44025864f06ae009c03f90dd07b618a40f48d42804f005c01682d103a6009c03c859b059e0a8c08181bf01da02cc02c407980f21a2202cc0790075009e1ab81d3002e00b4168917f0c520f6c1c980ad00b1005e32a865908ca005c0138029005a0b441ab917f242218a41ed80e505960b3c134402d85a2012c327859b046645fc1ab806508320ffc00b87cb12c602d411e84650cce4b9c86e86590caa00cc661802d0491012e327804b299213ec307867880971954025864f06ae034432c84190c5210cc19883fe81a3483402cc1030125012e327835722fe012c1ef83db0906437432a81d300f20104425887f0cf1012e01e87cb0caa4832016c01b10421cd48bf864f064a0d5c02c80d100231b7c16794670022196432e82bd005a47ec08180ed021d00b632e82bd0cb20b3c00880590036208439a823d0272040c060401180020044001864f003a040c3288122802312fc7a34001864a12fc36f822f08c20004255882501ba15d401f4001864a08bc2308001097e1b7c2b7803e80030044192822f08c211a49c786bb08a208e425f84ad0e5e00042a48aff00c6228a000c4bf00024acc57f40019bb61b1c00d88190d7e0c940c58ea10af6204424584bf102e014c15783951cfa08fc771906b20e6101402580e7283a0c740f081cd023a1e340b88001243e00b4859423f9bb6159c26f89f30cc627da117c239064a062c121837d070a0f1ca3392a300ca014c2cb823f03aa437c11782511f49090e0088239064a062c25f859d2546173c2bc823f07ae0cdc194859703aa437c0328053045e09443e5801b10321f7c02982cf256634542cf808915e62bdc2f98af4847f005400b859684730c941e99467097e1b7c7a3803e846702b4412416f800a05ba110d26f15f105be0b78b4281431054050406f820201ba10cc337067e0444036409980aa026200fc06d000a007c16b4213868201b20f7c301143905be15785d482cf01c402a4153868610b2091c75101d62b2a039d2e30efe01ca068c199027101b60368be90caa048c0688baa8247054c5ef812300da2fa40f782d10ca62f64002827f02ce021c585412380da048c5f440d180da2fa432b81ef0caa194c29a853902de084c0b38aab14de03420b3c06d17d2194c5ec88d502cd084e0a98bb3020628e20b7c1ef05a22c4c0818a1282a707bc0368be90ca62f6400290fd097e2124168818d0da243f430c86570c96195416880d11e563cc41fc816f0d76164491f87391c4e1474250815280db07bc10982190c2a2f642f486d1000a2d7402a827f01a21bb44d2819111521af403694b108a211a45f28bb9000e14a40708a3f052203dc5d5421983de084c0028b5d00aa063413f821904422f6434a8317177226941b38bd101c201d451f82911755084e0028b5d051a015458c818d0d0a2f7c13c81e704262f94328864d054618ac7dc42218dde1b4c068406d83de1b4435e800500aa063434286510c9e0a8c34b80d10dda3cc44d281910d9e088416e806d0c7e0b6a036c4691ed2192497b822704520e24446806d015203fc84b406d801201b2110c0550ffa1aa4036c06d004908661b286d10b0a4afc74080d0842717c42fb90ed17b1083e192823083df19bc5f5805506762f620f6c57b0be20c1a0ecc6f30a5a1e820e9c3570831072e0df8cdc834f1bcc8c3412181aa10840d340a18c2a028206bc1450a9900be2c184948047006c40c86bf0f421bcc003401b80a61b9c00d8baf00a61b9c00d83250b8a1b1c3648c790b1a241436286a50c9a1af463b82cf2626008c5708c31139d008e0ec803a8037006c011810322fe007200dc1d30046000c00d805301ae1b9c2e286a70d4a197426f8ea1093e26ca00dc003005e072c06b801b0cba2dc200dc053059e006c6308c53138623bc5b9838501ae1b9c25f85c50d4616740708a5d01fe22142d2888c81af014c37385c50d8e1b7c06b82cf0b8a1a9402986e70242074c0e5800716e214a45b98ad7138619646188ea08397014c3738a8f1d81048602986e70242137c0f7412183a604840f6801b039631820f7c1d3024207b400d81cb13ed07b616780530dce0484171884483a7171436380531bb61b9a0e7c2ef0ee6069a0e5c2cf0036171435186a500a61b9c0118165070a202433094e5077a3a82090c0531f4a1b9a06bd1171376097c38780eb27f6070200dc0530dce006c32583248037008c06b80530dce12fc2e286c70d8a006c3298ae30caa186c1c2930510560dac230859d1729035e02986e71abe171436380530dce035c65184e513d9035e06b870f0045035e017801300a61b9c25f85c50d8e070427080d70242))))) (q (q (q (ReplayFast.packedGroup 6 0xc02c80190016043a00cc0390016000400c802714f5006600c80010092343c000810c8093002c0008c548073002c00c800114f601246298039064a31dc36486e110321ebc94089e68073002c02480590072014c00d88190f5e00046298ea10922001c54793b510b1014e000804918a6002c01c801902de2d0c3658ea10dc220643d78491000e19744e540498016047201cc0190072000464e8a7b13ce068427286e710421f5c0008c9d00b200440248c1a8073000453d8c9d0032314c26b86e710421f5c01c8c1b13ce0684024d4af0cae32ea01cc019000232746298059072a29ec20089e709ae1b9c41087d70e6a20643d78533000243940d08491287a4a0412a813922f611ec210805b02fe115c1a5854103861e0a005c00b0072012432e831a80930b3c0054039800200644f381b3059e0afc0818b43064a31dc46087f718a5002e000803900321754157801b103e208c3aa87090efe002c0448049196e2be45c782211976279c97482e32292099c33281a502e6073a005c053000224840054053800e040c2ea801b10321ebc0008c531d42124201cd3ff0caa195c00c800115f200e4003883d064a31dc36486e110461dfc18d800111660bc4175926f171d00e632a80011836195c57c8d0f0d7e14ac01c801b103600349eb8b8e80734ffc000816f0baa2d0c08b81031182279c63b887918a5000606482810676000406480e70036206401c844d003a014c3d7807d1366137c248800b000d014e00d88190f5e1f7c0298160807303245fc80eb00023da401c800705e2002a01cc0c1003620643f987c30fbe014c000822d01da23a462e857d25360f9431d80390672085410b82e108be4e6a076c0c1003620643ef805324d63172075c0c90039039e32b800081a32a3c00340c98cba0002060c6510001010e28e800680031134021833b01d60304064836701a20004502853902462af2000c043067603ac06080c906ce006c40d80010d7e03b4003812301cd03461b385310a4e14cc00380d101db0a1407d81010db61d22068c12313fd032606080430676006c40c805301d6000435f87a10de6001c1a388b312de2bc45548aa68183010c19d801b10461dfc41087d71032014c157859901d6000435f80c927ee06cc0608a0b12d22a8c4438aeb060a0c2c27290e5239609640c0916d0241032602181b3023a0d9a021c0010d7e010c064883d000e03b400c85d5011e006c40c881b0fbe078c06893c717e6520455c40ed8c0e193c02180c9107a192c09e833b003620643ef81e3000e14a429580ec827b010c064883d000e1bcc000813d0bfe4f4c28982e92282206419b86cb003633a44bd84df165504f619d80c90086192c081883d000e1bcc000801b027a206439d8b068193010c10780011ed20cec00d8819022a001c37993d3008603247b4820f0c960cec08a80070a5214ac32780ed957203b45fa413d81a22dca08ac1470b96352405340c98206010e021801b10321f7c02980c903c6045400386f30086006c40c80010d7e04f404987a0827b045432a80070086000401180d10f2603b43da41158192010c00d88190fbe014c9608579027a007432a91eb0b421174000804300a6006c40c81150fbe14dc0b88961290226f20b8c0010086014c00d8819022a14dc5b980430036208c3bf876c822b1afc3d086a30d5a1bc482e83e9022a27ca09ed1970039048e00880588193032408ec059021f004400e40c9803a195406480430036208c3bf800112de28440878b73056e2102087c01b1032014c25140c98caa010c2ae80010192076c22c40c98086006c40c87af0fbe014c06486b32902193c53f8c59250227ba064c6f50002010c00d881901da518c06484df129503b600d88230efe20643b08b731c6a0bac16d821520d9032637a800100b20e54021801b103e1c2440c87610fbe014ca318165120e3044965927f01924a2a073c1a7278e2af2068c5090a52008a000c6831ed2175406880ff01f2000401580e722a60b1c07688a302da164c38940ed8baa039c16380f901a203fc7b4801b10321ebc37c86df01da08c41888c4f021d039e07c8f6901fe03442ea80010056006c40c87af00b21b7c16e88b302c6001c07380ed0922043e5b982e315ad03b64c68ac681cf228c2c98c41036500067b480590b3200a407382db008e0c6415982310002272419281d509d6178495140e78c3e00a47b480590b320b0c13d82310366023c00084bf064a272403c83811b2d034602c8011020607ba057c463000a410c27b944111ce02ac05740b7a502131c993400b828e47a44598177027a0874005854510a6023442a40b5849a05aa059c4851199024e2968529148101e66ec83d900d901c620a8c7880b3015411b402d8d82453a008c02d09f6183c01694c909f60b5402c920100220d5c8bf81032982001c94f84650d7211440de865d0c9e50a43778a0d00e201e43608683016e0f842af82ed0126074a03cc1bf129e02247914071800e1bcc8c0869d05360f9c360807127ce1cac3f080e104c101c6379853d03421a0c0398b7c80b300b408184fb05aa53048bf88330aa1012e11385b0805b040c12d802d002245fc32c864f00960cec741832500320a6c02c86e08097197432c802d22fe001c644819713f232f4360804b00f212fc03840798de61e843e98cad2222) (ReplayFast.packedGroup 6 0xb848ef821500a615f40b987f50ff61fe43ec87b10efe1e9494d83ed02462dcc02c852b07ca102c346830882b705ac0ad80810cb60234000865105c2014c10a857d02e61fd43fc87b10f4a0fb4091852b081d05ce31d80c882b7196c0e78000811b02d47b482dd01fe03e417081f3043a092412f800704b20654429808d10ad02d632b865d02b605cc0c78651016a090c12f80071e624fe205ac18f02e606e412f80070862466473580b505bd06e60b88249048e03fc0f9418f8cba032407380af0cb600040c780530afa196c00081e30c061094081808e831f477c0b9c651028e04ec32e80c90cb600040b98052819b032404781cf019905ce081808f007e3d020adc18f02e6051c0e8865b0002100432b80e702ae1944029818102b6419c1f082b9039d05ce0b981b18ca2014a0b9c173031f197406441738cb60f9432b815b8c6600040e8857b01ce055c0c08cc32525055e0738443015d054e0a38260821f4b3417080f181de39da017c02f0191016e32d805b0cba330c314805b0c9e060433c8fab01c705a4005405b819218a402d80e30ca2060433c8005059e13dc7a3870081c700043148cc300b61e5c00293b501c619440c08679059e3da41c181150e02165c36e947a81c707442bd808f0197115424f405b8002055c0e88cc30002480c3f3875701ce002c143820d03ce0b3c006402b859e0014015884300b6194c326805300fa06dc0a3816b05c240b410a825f0d7209d40e881810b0618e43fa87e1001a4fb4073405b800a032c7b4802b00fa00040db8147127205ac1708231205a08a4053824904bd00ae0f1802b00a60b3c32580051ed2053c07180cb05b608a42f780f105ce0224087805b02a622ac05b40f18056014c325864d029e0004078815783b6002a0a7c1b105e903c60158053059e193c325864d00963da400281e301c60b7416d813b04e2190c31f82290c8217bc06580f10a7609540a980bf03720c5413e8237019103c6000814f044e15cc2b7804303321ae40ad81550e820744661933681c700ac029864f000a012c7b4814f28ee0c34187857311be095405f80e300c62e9c08382e101e2190c12f402b859e001401580cb849e4ab2015c02b000a00440f180cb0a76023c06090590019054e044810f20b2016a065c02b000a004432c800103c615cc0cc92770276032c173810f00b602dc04440cb8d821bc40a7822724e900ae3788633029e089c0f180cb058a00147b4802b03d204540f080b708a6131c0ab924e822b093c12184f10086077c00340cb8de218cc0a7822701960484044817305ce00ac08a93b526ee04ec0af87470121032e31982cb000a0d4c065824309e2063c02140cb829e51dc7b4802b276a4ddc5d3803d008a032c1a981e3059a00040a981131c0237f41028d18859b00f4002865305990b2e0a781e30a76093ca2a80051ed251dc0158383276a4fe40659377174e011401e82cb0cbe0b3640181810cf2523472b8d3103fe38ea165c6530002054c82c81131c0e048a0a9c11d00b649f40a942c58112020c09042c38f364134190848085830b0479c8f45052a35b2160c2c105420aa46b942c19ad20a6479e42bd819201f4041800a8573000c12f42b78bd2330ca1586d5056e2d143018b3c856f17dc2f88b3e856302bc29e80c0819b11540664161872a0582036c39700d90aa61d0806c854f0e7403642a1874601b214fc3a700d90a6e1d7806c85330eec0364295875201b2148c3b300d90a2e304806c850b0eb40364281873601b213fc3b500d909be1cc806c84d30ee403642678a1211ca132c5090aad001e28f800684c31484003425f8a46001a12dc3f5000d09661f8800684ab1514003424f8a86001a0a5c14b000d051e0a38006849311bc003424788e2001a121c469000d029616880a4847f1bac335423d8f2e12c2059c3270165012e055804a802f06f400b42398c0614ba0cdc2e3033508de29c848c846717dc20f422f84aa4424a1e4227845e089c0088655018908be03e85390191089e03e8537011d088600281d280330f7c00c421781c2078a107c84103c500060008cbc83df00048ea41678002059a0b4c00102d107a6000886e83c700044fc41e1800210220e9c0010b7107460008cc6839f000420141cd8002161a0e1c001084d070600082b0834f000413241a580021a6a0cbc0011215062e00089d883030004616417f800217d20bbc00127f905ce00088a082e3000449e416f800224da0b0c00109d1054e0008c34827b0004640413980022e62091c00117ed04860008b20823b00045ff41178002283a08ac0011651043e0008ad4821b000458240ed80022a92075c0011739039e0008cce8193000461540c180023212057c0011959023e0008c6281130004548407d80022a2202dc00115bd01660008c5e80a7000466640398a6213640a9402b800a02bc27b88df1dca389c93b401d8002023c32c8cbc801b00045a7400b80022c22001c463000d000600180010016193c00640018baa002c328803900163da416780010452029c2c9864f2216007200dc0ff0055000616782db05d6006c411877f000208845c7404b817a012a024c04915f60a34550404985060a1c5c84039868e002a011c8b3000d007600d88190f5e000400e8103022a281c0038a53102a008a013c1b30d0500660e8806c8017)) (q (ReplayFast.packedGroup 6 0x3b62ae80c5000a004408280fd0006004c32b865100a6078c167805900fa00340c081a1110a1af407682db0f9e0c341288065012a02b42ec804307f200a40f8883a81db004c10f860d0bf211f425f87f50ff21ccc3eb8133295e044c09e40cd8002031416783530ca2014c0f18059044e0e0c0f280cd00fa023c0d084d90cba03242be83430b15033610a8059018a014c000857d0cae078c0028227015e197408a89c9049a03b4066808e81db1fd48d780c9034a3812066c7d90f62497409e863d0239031632b80978ca2196c02c8227000203ac03e809701cd02fe03e82e501d5025e0bb8216805f00bc02fc04b0ca6013600e80c4806f090c1278147000d00be009802f006e074402682cf01ce025c0c0805e812f00bc01b804d00c6039a02fc28f044e023c03e800b001a1b0c02f85f703ce201c1b087e10d5616f2031c2cf03a2002c00682330c9a0002026c02f01ce00bc01b81970546018c361804d03a217dc6848629039a0634568800c80c7004c047404d832e089c0e187a10eee01f410780ea806f00dc326802f006e161419094a5048602341598ce3018900de017822700260004883806300a605dc01b81c30ede01343f1800b0c06520201bc0631ed200dc05f8097001500de0098037048502fe36b8013110648fc01b814a812f004c0178063000200141c286d7059e05dc00a93770dfe13c40664063805e004c88380010dae3da42c683210d7a090c3798097011a08541148263017e0b3c16182712906018c00580cd811e039c03e803f0471018e36b858d0d7a3cc4009814f0c9e2bbc33a89c900c600aa05fc2270386065c02680bf022e085c07640bf844e070c0ed90a0812f1b5c35e82430de600bc00991070002089c02a8931000a06340e1819729061dbc33087090d2201360868241027100be3258013005e194c32a804d012e03cc0e8404d80a600042be8177044e00140e081c305162ef2017c01f019a04047b4802f00261b5c30d83850bbe3cac11a86bb0b2219cc322923f0e7202fc0268ba703a6018ca7a4101a796063207dc7391ced00be066801303a203cc01781c302ee0884047807d001603aca31870c81e705dc03bc077000103360bb8005005e0004066807703a10336002802f00263cc430d83850caa4ed49bb8ba7007a35e204bc6d7002606ea01bd3b526ee430c078403380a605dc14e4013812e00cc00980368187060c73b4097802e033401980c30002074408180970dee01da04bc0330186038c019809701e6040c113800103a215ec29f946681e7192c0bb40cd89da004c24b409789da004c230843d012d02d69d58052812f00cc061801103a2005c00086291986040ca3b809700ef089c005807700f9025e15e8cea811b4b3473b82e080c3062413240338da613bc16a801308c20dec030803301865094151942127320f141e388388067018427780130da60dec2309399064600cc41b4061a7321b4c23080fd020a2e52019c0bb0e9e4dd2009c013006606f402a403382ce004e16882cf0002004c02a810305a2070c0089477006615740df81a7001500ce00982d101c6015408184610db60b4411380fd2546519c2bc8337105620bc0bb80af02e203ea017c62100c100ae255849b00f1007602c801d009619340d981410ca63da407f802b059e065c15193cb005e051c16e80f905ee0b1c43d80330f9602fc12a8153260e4b242f38181011900ce329864d036a483413a816b03020194046402f8096193402c8f690056005c07f81b3005e0b7407c937705ee0b1c43d80290d7a099c2f2841a805f00ac02580ff1ed2016432681b3028600bc66a84f10c3e17ea017c0f3012e012c00b817f1ed203fc0a1887b0276194c015864d003a00bc9ee86d90c2e00cc8c88266805f014c0e88181005d025e025864d0056016432982cf032e0a8c9e581e301fe02b43e588390c2e19e40c081631b6e3ac40958f268057012c00b80ff00b2007432681b30282194c05a82d7036e0afc09481e30056230429d80cd015a4ea421c823d012e1f2c89b82d9180e3484095883b0d6e185c26e808f001a1f7409e407f85121dfc3b38122809703fc7b4807f0096016408081b30c9601bc0cb82a302060b5c12b826304760ac428088dd204501fe0258059020206cc7b482d701f2105c188827b052e192c0378cc30c52065c151823b056240a2025c1030095013e03f825e8097013c0808059059e06cc025850111ba04fc6a482dd03e20c34037823b056246b209fc101009e23741678253025214040a3823b0562069476c404f820204fc08082cf016a056c0808059009d056e00080af001a032407381db0c0608cc221828703a200147cf8a51039d050605481af02824a5a080c01d016a0004360805902d203240c78177046212fc08090f70a56056a0c7c06f031e0afc1678103118203040f1800d10f2023a0c7c01d019201bc29586f3016a05a400086c102b70aac0754123a7621fb2037c14700de35247b480a68203051c7b482dd05c209cc21f816b10a609542b740fba466226a00ec0590c9e0072066cf93232502d602c800a811b3eec7bb406f8492096c12f40598362196c0008059028e04ec32b865d02060334073405985ba02d47b4865700b2040407d81f3005201bc06240598cba196c00081cf016a1e5c0ad81990cb60bac04686570002) (q (ReplayFast.packedGroup 6 0x13ca7a805101162dca027c0010132013c24e8e810da646447b4800500aa029c440924105b6171c1c6405984964e82029c0010132013c740802b018e4a840028055031a3da4223801e807f000404c804f1d02013436991910056031c00992a1000a01540c68f69107253d413681d5014e0f040288653007e05ec1c64051a2f2253c1458213069a3742027c00101321b4c01586ee809b00040158099018e001402a81870083058c0df402b80021bb40028055032200040028055031a3da495080990dd2004c0b6802b008218ac5399375009e029c07f8659275a09ec32d918f044a06cc15181c5071a214c02681eb116e12f414f826f1b55013e1218fdd0026001402a93b5011a016c32680b90cb608aa020c00100560264374816d00264a840028055031a22a400e824300a6016c05d8f930082034c328865d06ea15bc0df81c9037e071c41d88b71f2a254c1f284d48083000404c86e902da015400288a9003a0634015805300b63e4c1908013276a090c95085e90546016402081870c9e15c4049804d038e0de40f5883b0b1e0caa026c2a302ca0092020c001013222a4190801d0486001402a818d0dd205b4015805300264ed402c805b020e0104046861522f2030c00282a31f264a8432785710c86013402784d5052209a4703891b00a1016e37291f680b303ec9bb405380023da405381d704f6089410f81b3038a19fc4298fb125f501460f5900a809f013c806829b2035013e0028164809b001402884d502ca36c2015c65700021ba404c80130ca605b430c93750166090c23692a10c9601e40158e73071a06cc05e93b504560232021c00109ea1874854403f80021b442c282c90d7a121451d403b80020b540b2403380020b540df81aa805f0b44000401f837e1c7a00ec0010dd21af2006c6e9000300040068167003a0b5a005c07b009d000600e8001018a002a000c05f003a007c0e9807d009a03241168083005e08b4071805f003a007c0e980af00fa02fc1138001009a03240b780430d8220a441687450f4a00ec0ae8411087600fa00fc01f001a044402f807d009a032400e80c50016020c07180bf044e000402183370066066c32580e6809b0034008804b80260262021c01d01d500fe360876f0fc643ac7f78bbb105e488c06a8581043500ee03e800b0192020c071801d01d60004360800d0432074c0178283177500be00e94770395000e0018042803b0b3c0068005002e004c00e81d11ed21b74017803b0cae016c314948d020a1944040803f0cf20ac411d80e50b6d00ee017800d0026007436e8f69000a0414a46803b04f6028a01dc05f001a05dc00b807703a100be07e800c803b0074328800d020601f4006801d000a0044a3b803b0026005c07e81270c96000436081a50192002c07180e719b2033a00ec005003a00bc0068017000205dc02580910016089c36082e70ede20a43b1874502be076c09d93470489012e002802f003a00ee03e800d000a00440058083019100be002802f1ed2020401f800d00260ac402c8227020a3da401d80170002014c2be801101fa18346a1810f110a0dfc19a821507c205cc3fc87c92702030201fc00d0042040c01f402f801a004c00284f70136040c0b881a50bde00bc01fc21f021e0202017c00d020601f400280110192005ca3b800b01c626e2006c04b009a00fc00280890016023c143800d0bee180c0e880010cb203240f182cf0e1e03040d2925d098e1ecc3db87630e6e04d410484a901210036047803f0016012c002804d001a078c01780c125d220143d79281012100be01f802e801b01fc025800500ba018c38780c10c2e0034026803f00160a1c04791c1066e078ca2381a5098e1eb47578edb0a760c4c2b9850080c701343428181009600fc031405d807e038c000800b0112012c002801d00fa0b9c05a803f0016012c002801d00fa0b9c0718001009a0a1c327809701921aac02e4097807e038c00080890c9e073c86240898096001400e8226807f0134044865b0002180c047804b0cb6000432e8005007e025c22a845301a2030204bc0c901ee06c201fc65d0192196c00081cf009a1a140ab80af011e078c01f822f00b201f2044c65d0096013434281d100b617dc32d80010af6023c064803f29a501fe167804a809b023c073807f009a02bc0f180890caa032432980010a6a0d0c0608113098e49743d687b70a761cdc98585728113012c32580530ca6000416786570112076c4bc85690caa048203fc0e700fe012c0028091803a01f203fc04b03c60b3c32b81a1005e003405b80c0809b195c017404b8096039c047804d00fa03ac3618091009a089c02582e5012e065c326800b0002038c301834900fe1aac9c14091811e012c02682270d86014c05f93f70eee01f4075818b041d0136026804b818a195402581c3001601f432980c9010603ac141808f000205a40e7845b28261d9c35580908097194c0254081818a020417985a8812b097c9fc80068103196c0628001019a02040578105000a107446f821f0f9d020606280050022032406282cf00261944029857d03c6001402c80ed0102085410f94150c1a1fd42fc8733097e02540d28132812b15740f781e28103031432b855d00260014008810500061944029805905b60c341288081012a176402183e10c6e1fe43d2840d01cd) (ReplayFast.packedGroup 6 0x1041c9918b02fe057a020d119009600441a78017090a011403b8669002204440578095008200bc03140af801a002c07e831e80ef040c00980f500ee05fa004c00901d60012004c02f0011023e08e91a28013025c047800101ea06ac00480ae816b36cc6fa40af823a06cc00281950b1a18fc0aa40098002057c0d580f5023a00bc7b480b50ca203fc0c380090286195c1cf409d82d237ba049cd051a0e4e2a048c1db0c063dd2047c11d024d00ce0e48032811304e408b8c4c80f3067c670809c80ab06a467a401f80f2037c02a801e810701e406f83da80c3034c0ce405f824212e425d80610485016e0b280a28043008416d822510a5011e02f8a5c804300a40108015008d007e041801f00b5020e6e5904f052a410203fc00500fe045c0098097012200bc081808922323d1c0b780828113364c6c0809303f2003408880eb1b5e05ec05790af277a15dc6b68ded1bae16ec085407f812e0244017835300fe364c6c0809303f2037c0068111014a36bc069816d033a007203fc089005e025c0489119104a44e4894803d010600ac0568165007e01fc0478265025a277c07985611e5901760d484d90201014602e8050804f0174013404980ba0122000c31700010286050800082170174085406980d200020acc05d02b1047e02e811e8357017491c41a78e0600020d2c60f0001068e11f8000834301740f5419d80ba48620cdc6870001065e13b8000832b017417d413780ba04da035c06b000105ee02e817a81a70174069418780ba061a052c0a50001064e02e826c832301740c9418f80ba07720c6c05d0b8d015e02e8056831739cc000418180ba0caa0bfd4cd000105de8c1800082eb01743ff417380ba51320b8c05d28e105be02e944e818f031c000416980ba49ea0b3c05d217d059602e87fc82bf017495a415d882a00020add4030001055e55f800082a746e40004151a84a00020a7c05d23ed052e900800082834a0c000413fa2de000209ed115000104ee87c8000827313f4000412b89ea0002093c6ef00010496375800082471b5400041218da6000208ec6d10001045e27d800082231894000410f80ba2d8a086c05d1459041e02e8b7c820301745b940fb80ba2d8207ac05d037d03ce02e898e81db01745c840eb8c3a0002073c05d161d039602e82a281c7188c00040df8dda000206ec05d154d035602e8b1081a301745cd40cf80ba2e3a066c05d172d032602e8b92818b01745c540c189f20002048c091012e024c7ad82031f3902fe000805d035a42f205ac05d0319024605a809100ba00bc05f818d1f6502fe000805d005e1894151824b04d90246000805d0c4a1bb405a81fb005e3dc47cc80d324321d3c0488e91025e054205ec00122de0cf205ac1ff00020174017820b040a3e747ad86ed0dd2189430e80f51f3201440978e90816717dc038c001018e01c2057c05d06bd011e02387108063011c018407fa27201fa01fc03f05b901fe03f809302ea3e741008f5a8083017402040a985ba0b6c7b491bb043e165c053819c803b000402e80050c46189430e82dd05b63da406982a32376087c2cb80a70dca0072047c0011efa00bc0478004814701748cd409780ba00bc0c6409381263f7c10482071b2644e40ba409383fa07ec0fc8deb2272407a03fc0010bd21bb47cc8fdb03f607e403f91392035023e89c8825200202ac10381f9207a023c7e0409180023df410281fb041240047e0903d0c3a3a22041c00101063c146b680ab01be3c7c10381f91e8a3c44047c61d03ed022e02e802f056a0bfc4b8408980ba00bc7b4818d06a63a74748808903f207ec05580a9015a3aac8ad8d448113209474881fb1a89020e4128d6c8103017485980dd024901fe0008deb0dda379a03ec96f03b6279a03dc695000101de02e89230312464a031c00100ba13ec0de80111ed217bc32f821f087e09b4128405f80ba00040178b2b16e6018c62681a300be122c0df89c30526044c0c6879b1cf6503c0fe8e7880c70174000802f1656017c2458b7305ca02644e18415033e044c2b5806305761dac3bc913b06123184141865715ad018e02e8001013210542b584fd16e60bac16e818d0f3639ec8c2892300121e9c06e8e9721160a343128c6080bf017c1b3852d00da30da02fc05f18a6000461b86870009017e02e8b7300be018c6268c37138601b437980e080db0004279824f0add018e02f805d16e6068c17280730c0620341f484430c9e2fe202fc001186e3184a12800480bb0b54000401f84fe007a02ac05505320a141548dc680ab01546e8806d1bb9016e82f82a71bd5015614d82a1208d014e4ea860313b501464c7828d13ed013e60f81e71645013676487e70efe319c971403f828e2e9a015c0012806001200fc2811bad001604c8001003e040c01f802b0da6031c002837722f2013402781fb1f220a9c7c4404f80020134369801f020600ac063837722f24a8401f8ddd1ba201b46f5404d800a007c950803f03fa080c6bf8281000200ac06386d32542040c1bb91791af90016000802b018e1b4c00f92a1020600fc0028055031a01340278d9105020ddc8bc8d8e809f00fc0028055031a0a5414c8fce809b36647ea82a11fbd007e000802b000a01540c692a10132031c00f403f800200ac0028055031a026495080130da6031c026803f00a6)))) (q (q (ReplayFast.packedGroup 6 0x2ae0178b4c805300a4002405d9ba2037c6e6400380060172053c00305250296001856a8143000c0ac409b8006313204cc00306cd024e00180a48123000c867408f800610ba046c00307d1022e00193b48107000c899407f8006040203dc003138501c6001897480cf000c56b40638006315a02ac0031655014e0018c5c8097000c6294043800630da01fc00318c100f60a88c768057067c05b40298ca6038c000401f81ca3ed200cc003014a001400680df079a4464412802b06e10056001883903ea0054014836b003100060238097005e005c000802f107220940b2803d007e196c0d0801e807f00f40178001107220940b2803f0e0a15b201fc03d005e000441c882502ca02b40559119000a05dc021808f0ada17641e580531e52126201ec003000220e4412807f223219f40178165015a02ac01e9129000a00fc0a7802b01e209944ef83770ac615948d6804b0796023c382404ba0523f9476f808b1e99011e0178352806b04e407a401f8bda4012009c003008d003e0018101098e041a000c0130002196c067800f000200d4009801f005e196c3288b4304f232da00fc65b1965004e0018035001e000400f855d06ce004c0648c5700ea197460f4013812e007c2ae800f0002012c07f865d00aa004c09b90b31071015600181010ab2043a025c02f0aba180c0b780f51e2e004c022c1e701a9007e0078035000200bc00f80c719462cec062827900831944653401f805e0d4c04b80050c06010409c865d0096041c0388b31051a09e400f804518fd012e001860300962d1c5958b23098e17aa025c00302263b6c75184c704d501066518b3b114e31ba01ac0030002003c002815d005e025c32d83530ca2010c0198603006a31346378ca708a603dc32e8c16806b000c000800f000a057432d802f0ca2025c1a980430066180c0048013020e033432e81011192043a019c00306ce2d0c63b8c9d019e314c08984c7264a4972009c1a90d2644e4a7a400f8002034400982eb05b608740198175012e4464007867c8067004c17582db012e034441c805729ea003e015800e802700bc04b80131072005e0b881928027025c017801302ca2092009c00105b600d410e817522321332007c1a91955000601d80e5000200bc002800f0272031c00f400f802e03940008f69012e00bc0078f25030203fc07c8013023a06cc440827b063e178c19680a68027005c0728001005e025c001800f1e4a3ee441c80db254206a402e804101cd003e00481ab22321102000c017001e32ec00b8001005e039414585f1012e0d4c019801301ce03b40898043020d004e001836701ca32ac0d48b07198a00b40048cf48003031c00b800f0132000415b804b0025005e0078005005e039400b80c70272057401d801f056e02cc025c11301ca00bca238e8d005644641048d3a803f4094a238eaf025a04bc79291191b69005e0078017003d0106812812b023e502c083401f81ca0374067803b0121005e0728005001e00ec0018017003e314a00bc00306ce00bc00f8c9d15f22d0c26c81a905c6005c049812b18ed007e0018367005e180c68480e11eea076c5788a1103521a4c008c163030d003e002800301ca00bc008819b001e040408384c700760354089801f24ba1edc39b813300820ddc0b74041814204e406485f72049007e001810103360d9c29a8659014204e407d809b0bee3b6a007c01f00220394017803b0006066c04b879b00664cec0078c37008201e4532883906ee446401540418c9a142a007c003012e066c3cd803302262cac263800f168e17dc684902500f204e41bb8a18801f000c263800902ba0d9c59d8055001d00ce74b8eaf03fa3a3200fc0030336039401786f905c62b5c01d933b15c2131c92e80970f361edc74b8eaf0e6e080c09a40178226114c263924f1a0e047c67640118022025c072837701ea060433e4011805e2d3406380990006031c09c80e5012e1e6c00981130022131c6304013818e320a008cedb1d5a080474f400b828e05aa003c12101b2001a001c003002604f404c40038006007c05740038082000c01981170912002c05687cc8017012c08b8033000612241a78011002e018c0058f691a86527c32f400b822e00cc005812709120d3c0a0809704f6350a031c1170066002ca368d150c963e9a025c003022e00cc00581270246018c2444041a542000e0098099000600cc0058013022e049c244946d02460d3c84580b10176063401880f10016045c0938123031a0b72001c00b0026010400194510096045c1ee40418206007c0058041086a019c0b782c080cf002c00981170679010600994b8803f004c00480670082030408b815f0722121c00f404180661224020804a80cf00cc033811700821222019c00b0d7201ec093400b817a121406f808d0016040c006804b01060a94398834f078a004c01780970f36350c92081930065023602580bd001a040c242834f1ed2350c07e9241011902f606f8489001a012c0a98011002e025c7b481050bf228a413d865e8107012c09e80df001a004c020848908ca446404184c302be0e4a057c0c10aed02060a5815b015e062404040af8222068c034c0bd029501660028111012e192c03485910d4201640c94095864602fa03bc1650d51018e0b287cc808b46ec11192cd033901061a780130012) (ReplayFast.packedGroup 6 0x8cc06e804d0025001e00a802f000600840208007001a01fc06a823301ba013632e85eb021d0036342800101be0a3400680e51a0e013c1718087009a0262027c02f1526079c04b8fb4801b1a142f8802f0cba003402a8b2326862014328835d06d90036014865d0d0a000400680df03ce09e43288053184a025c1a180911f95010601780f312f6235413c896f0ca227ca003c02f026200dc26380071662003c46a827915c2194463f4037805e01fc02a934904f2019c3288052800f00bc26c8007018a2cec9a4827900822bc2003c6850002037c2f8857b005e001c24f8037021e035432e823301b900de9a487d5005e2b14591865104f23092003c02f08a2115412780068043001400a85f10af600bc0108037008e00fc5a689f711aa13642638b071956320c32e8651022a01260658c28808f001425f815100d2011400ec01d00f613044e74037800a03cc0688151001d008600280150be215ec01b802100fe03440a88655020e0c1c0874037800a27dc03d81510caa156c4e74021800a005401080370332012402386550be215ec01794d3002e013c1f54049800a056c6554037802a008400285f10af64d2401b8655002e011e0448069013500de01f8b07195619743288c2919960c1c4ad8c8308aa00da010c5f10af606a49a48021007e2c1c018c65d29a630a2010c005005e04440a88655002e010c05280550226025c3cd8ea2802f00140a8865715c20c1c56240158052000c659801b002e331400a8848802f03244f68685051a000406f8017004200c43bb92e3267a319c6514031805232cc301801b00c64d0c011c7d5183d008601480171966180c064806305c62bf4328865d1982307c2be94d2802f00a465986030036032403189ed002e04c42638ca318f200841718afd0ca2197401b8cc1099e307a010c18b049e1bcc2948072803700a40028063019232cc4f6802f168e063c53e8537033e02dc63c813f02a217a466280e125c61bcc35688bb0eee01b43d792490ca2328c23d81db0105005600284bf02a201a400a8c78802f001425f81a513da13640314015800a12fc0d280630982328a001c0050052008c25f81a5005e00c400181110caa0052001c097000a008c25f81a5000627b4001809f008e000c0588031005e01444bd82b51b15000e000800d009200c402380170aba008c25f80031076057c07a801d1ed20b740a1802102da006a024c0050062005c2ae802f004612fc0d2923102ca028c0248003107501260028049004612fc0d2802f24620bac0594049800a00bc0b280170aba028c0c68023097e0694918803102220544a5c907f0ac202d2018c005005e008c25f8031015a0182018c005004612fc0d2802f1d12064c0b880050052011c00b802f004612fc0d2811102a200744f389ed0be209744bb84c100e100762ae80a709b2010a00bc005004612fc04a8017005e007402d815f01ea011c02f837d1ed203fc018401d800a02540178023097e054409f81210092015c0b6807700c2007203bc01713be012402b80768093001401184bf034a02540a8801713be00bc05c80d303ee011c0e44017812a008c25f808f002e012403b80570a9615d203bc023097e025c0e44049812a023c00b804900ee34ec04b808480ef061402bc02f0e9d005e0028151005e005a024c005005205440908023097e0694084804905d601dc07280570aea05b40544057800a05440178057032501de011804900ee0bac16e80ef02c6030c0364077825a025c41d4049800a008c096810902a200bc25f81a5009202ec05e923100ee20ea05ec00502a202ec05e8d7b03f2025c6c640bb800a00bc01184bf034a039403081731d1237146c681e70ca20d72024c005004604b40848151005e12fc0d28097017602f4024865d0ca2045441d81870306058c0784077805e01da05ec02f004612fc6d48077004902ee01780610326015c27f408f800a02540a8848b005e008c25f81a502c21efc396809706a602c404780b393da027e017809f1b1a01840288d8a811f0014014808f02a204fc2f4848b004612fc0d289e702fa27b408c811b0af60ab407481e70d9a334c35a875500a20842058c005005e008c25f81a5029a34e204ac023008a008c25f806901260002034c005034a04440344045813631bc26389de804700140148095008a04e40958023005e00ca011c005008a037c00081390256008c08380c5015701fc32b86550c96037408780cd03b6052202ec655021d008e02e802f000a02540228089035204ac02180130272015408984a50f3634d402d802280bb00140148095008a04e40958125016231bc0d480ab18020d0c048805d1ace17c40048c78816300140228139012a00bc06f8001015602bc1a1873d0f6e1dfc0588b3b0352452432b8a92816300140148095008a04ac09281130f36024469f40af9646305c0d480b710922932055c04501be195400040958052001402280df000204e409589cf00f6114c4f3864b13e61bc432a89b30e2a009e32b8026808b025c0028095034a03246ca8095005e011204ac005034a02ac08881510276048c05786af01ae02540d340af800a02ac08883dc815b04440a881a5031a422a055c005034a02ac6df802f2462018445b40ab800a0bac0d2802f012e0d4c6ca8d47056a02ac1468db101ca05cc8dd835d1be5)) (q (ReplayFast.packedGroup 5 0x39401d804e802700a400080df005e32ec5a1828d04f2079c65b80970ca2007a007c00f0002122c049400f8052002c2608655001e043c0508303019d003e014800b098200bc00989e7001e2d0c0d4801514f5004e32a800b098200bc2ae857b0be20c1c0578030801700a40258005005e01fc00581a502ae12fc03d81a9002601540218015894a001a005c07b00fe06a403180372692008401f40078006019488c800a8007001400380eb0002192c0ab815d002a01fc08380cd018a000c02e4015800a00bc00a800701d6000432581a5097e055c0ae8025005a31bc65380590cc219cc0ca8215282a1fd43d8873d0caa305a001c0150066000a016c005004a001c00a80eb0002192c0ab8003005a273c4f98655136600ce4648209029100b6002800701d600240d4809729e900960028007002a03ac000864b02ba026403d808d013600b4010c65700cd00560038011805e0014014815d02ae00cc4f34007800a00a40018015005e001c5a181e7001e29ec008811102a200f402386550cae025c00280290096306c29a802f1686279c08986c3019e2be40108139193a06a48a784a500de343a010c1451d3e059c09440118052003c53d89e7005e2d0c06780011976037c1468279196e19441a980e500220092007c005005200bc5a181e713ce012c067819f016e00f465d828d04f232dc04b865115f2039467f8078800f001401780070026003c01080f301a20354086811102a2041c05b819702dd00860078015004227dc018c657005500860078015000e00bc010808b03ea00c432b8b4c8063001401085f10af6079c0188a870222011c01a8fe3027205ba018c013033e02dc01a8c8300621364655865d009201b2018c031002500d60028111008e3f8c01a8f1680430014009802111aa2844583819f02a202dc5704021800a004c0178b4d14322a4c0a88ec908fe2cc2007c007002a00bc00186850002037c007828d00420394015804d14322344549404d8056004c360802f11aa2844027853705a604bc1a98cec805700bc4bd88d512dd008600a8007001e0a3434280130d8200bc04581f5004225ec4ac81e704f214dc17289f323760bac0308cff2159008614680130d8200bc01080510bd61974009804d149a00ac59140518d0a000406f802f013205bc07a8f1319f6079c0708a1880430a34342800101be004c360802f000604c426c84c70042013407a8b3b03ce0d4c0bc404d8cba293460082e5108201b40ec87768043004c2f8857b0a6a0d0c24f840708aa0b940c8806d14c9003e00985f10af600bc07980d50466037401084d9001e031432e806d0196043a010c02f01aa) (q (ReplayFast.packedGroup 4 0x192c0ae83d102ae04744ef8c6f005e19540358b3b182e195c089809d263a381a004c0070052001400580090136003c0a88655001a327463781ed182d003e0018001005e0d4c00c4009800a0024001400d800e00140a880810089002e0038003000a328c004c1391e8d001e00280290aba0264005800d000e00040758009198a32cc00d8075004500260028007000203ac00680c8800f00140a88009003a001c0558106800f001c004c029001a00446594007800e00140a8800b0aba0264017865516622c8c325845306864184009924c800f000c002811100161b0c2ae8099055e001c00481a50c960f4432a800f0352004c00a834300723cdc67b8207271500560028151001615740578c0080271574013400f800a00a432a81510016273c4f989b30292195c03e4007801a27b40028151001a31e40d484a5000e006a006c029000a002c017800f001a054432a803d139e2cc4083857b0be2136446a8016801b000c014800f00ca00bc2d9800b0002003407980d101aa033c26c823303ce037431a801e801b00a4005800d09b2279c02089f6801b000c000800f00ca00bc2d98013001a00ac4bd822d0c6a079c00f400d8006004c000800f00ca00bc2d981a92692005431a801f03ce00345a6401f800600141e683d301be15fa00ac00101be) (ReplayFast.packedGroup 0 0x1400180070012069403280eb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35036 : (runProg 6 (evenMask 217) (s35036,get4 s35036 0) p35036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h93 h94 h104 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s35036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R Z7700 u104 104),(R u1 Z4 1)⟩,⟨(R u20 Z977 20),Z4927,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,(R (R Z5724 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2678,Z6906,Z2678,Z2678⟩⟩,⟨⟨Z247,Z4222,Z7850,Z247⟩,⟨(R u20 Z1189 20),Z5052,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2162 u10 10),Z5814,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2876 u127 127),(R Z7197 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4618 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1620,Z5308,Z1620,Z1620⟩,⟨(R Z2291 u76 76),(R Z6513 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3323,(R Z7398 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),(R Z4829 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1796,(R (R Z5631 u63 63) u127 127),Z1796,Z1796⟩,⟨(R u57 Z2516 57),(R (R Z6801 u82 82) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R Z7537 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7726 u104 104),(R u65 Z29 65)⟩,⟨Z1056,Z4982,Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z5747,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2704,Z6935,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z310 7),Z4364,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1229 u84 84),Z5242,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2220,Z5844,Z2220,Z2220⟩,⟨(R (R Z2929 u104 104) u128 128),Z7224,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z538,(R (R Z4692 u63 63) u127 127),Z538,Z538⟩,⟨(R u1 Z1675 1),Z5462,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6719,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,Z7440,Z3384,Z3384⟩⟩,⟨⟨Z771,(R Z4846 u76 76),Z771,Z771⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨(R Z2582 u54 54),Z6822,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3672,(R Z7561 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3990 u76 76),(R Z7798 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1098 u54 54),Z5002,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2042,Z5766,Z2042,Z2042⟩,⟨(R u118 Z2752 118),Z6975,(R u118 Z2752 118),(R u118 Z2752 118)⟩⟩,⟨⟨Z334,Z4491,Z334,Z334⟩,⟨(R Z1366 u28 28),Z5264,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2243,(R (R Z5865 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7267 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4736 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1726,Z5497,Z1726,Z1726⟩,⟨(R Z2427 u63 63),Z6757,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,Z7477,Z3454,Z3454⟩⟩,⟨⟨(R Z809 u76 76),(R Z4866 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1844,Z5678,Z1844,Z1844⟩,⟨Z2640,Z6853,Z2640,Z2640⟩,⟨Z3733,(R Z7600 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z4054,Z7827,Z163⟩,⟨(R u7 Z1145 7),Z5026,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2825,Z7014,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4562,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5284 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2259,Z6071,Z2259,Z2259⟩,⟨(R Z3092 u64 64),Z7291,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4774 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1758,Z5603,Z1758,Z1758⟩,⟨Z2461,Z6780,Z2461,Z2461⟩,⟨Z3528,(R Z7499 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨Z1871,Z5702,Z1871,Z1871⟩,⟨Z2662,(R Z6869 u104 104),Z2662,Z2662⟩,⟨Z3778,Z7627,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7705,(R u1 Z15 1)⟩,⟨(R u20 Z986 20),Z4932,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1937,Z5729,Z1937,Z1937⟩,⟨(R u20 Z2682 20),(R Z6912 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z270,Z4238,Z270,Z270⟩,⟨Z1197,(R (R Z5056 u63 63) u127 127),Z1197,Z1197⟩,⟨(R (R Z2183 u110 110) u122 122),Z5821,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2885,(R Z7202 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z493,(R (R Z4645 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5312 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2295,Z6527,Z2295,Z2295⟩,⟨Z3335,(R Z7408 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),(R Z4834 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,Z5635,Z1808,Z1808⟩,⟨(R u121 Z2541 121),(R Z6805 u82 82),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z7544 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,Z7730,(R u65 Z33 65)⟩,⟨(R u93 Z1067 93),Z4988,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1995 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2714 u84 84),(R Z6946 u82 82),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4430,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1233 u84 84),Z5247,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2225,Z5850,Z2225,Z2225⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4707 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2354 62),Z6725,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z7456 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z777,(R Z4851 u76 76),Z777,Z777⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u118 Z2587 118),Z6830,(R u118 Z2587 118),(R u118 Z2587 118)⟩,⟨Z3691,(R Z7565 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u76 76),Z7806,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5009,Z1105,Z1105⟩,⟨Z2048,Z5771,Z2048,Z2048⟩,⟨(R Z2771 u125 125),Z6979,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4514,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 Z1375 92),Z5269,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2247,Z5869,Z2247,Z2247⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4741 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1734,(R (R Z5505 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2432,Z6761,Z2432,Z2432⟩,⟨Z3469,Z7483,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),(R Z4872 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1852,Z5687,Z1852,Z1852⟩,⟨Z2647,Z6857,Z2647,Z2647⟩,⟨Z3739,(R Z7607 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4098,Z7831,(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),Z5033,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R (R Z5795 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2848,Z7031,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4585 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5292,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2267,Z6091,Z2267,Z2267⟩,⟨(R u92 Z3106 92),(R Z7316 u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4780 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R Z2477 u64 64),Z6786,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3572,(R Z7508 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z943,(R Z4894 u76 76),Z943,Z943⟩,⟨Z1899,(R (R Z5706 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2666,(R Z6875 u104 104),Z2666,Z2666⟩,⟨Z3784,Z7632,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7713 u104 104),(R u65 Z20 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4936 u63 63) u127 127),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1950 u54 54),Z5734,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u20 Z2686 20),Z6919,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z293,(R (R Z4251 u63 63) u127 127),Z293,Z293⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨Z2204,Z5832,Z2204,Z2204⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7210 u82 82) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z500,Z4654,Z500,Z500⟩,⟨Z1640,(R (R Z5442 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2320,(R Z6675 u104 104),Z2320,Z2320⟩,⟨Z3353,(R Z7418 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R Z4838 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1816,Z5644,Z1816,Z1816⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7550 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z7774,(R u1 Z38 1)⟩,⟨Z1078,Z4992,Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z5757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2718 u84 84),(R Z6952 u82 82),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4467 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5252,Z1353,Z1353⟩,⟨Z2232,Z5855,Z2232,Z2232⟩,⟨(R u57 Z2946 57),Z7247,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z564,Z4722,Z564,Z564⟩,⟨(R u65 Z1703 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2362 62),Z6730,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z7461,Z3427,Z3427⟩⟩,⟨⟨Z794,(R Z4857 u76 76),Z794,Z794⟩,⟨Z1832,Z5666,Z1832,Z1832⟩,⟨(R (R Z2610 u82 82) u122 122),Z6835,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3710,Z7581,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u76 76),(R Z7811 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5014,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z6987 u104 104),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4522,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5273,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2251,Z5971,Z2251,Z2251⟩,⟨(R u121 Z3046 121),Z7279,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z4746 u76 76),Z654,Z654⟩,⟨Z1741,Z5588,Z1741,Z1741⟩,⟨(R Z2448 u127 127),Z6767,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3505,Z7488,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4881 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,(R (R Z5692 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2652,Z6861,Z2652,Z2652⟩,⟨Z3758,Z7614,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4114,Z7841,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z5803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2857,Z7176,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4590,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u93 Z1580 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2273,Z6299,Z2273,Z2273⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7337,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4800 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z5615,Z1770,Z1770⟩,⟨(R (R Z2503 u110 110) u128 128),Z6790,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3609,(R (R Z7517 u82 82) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R Z964 u84 84),(R Z4899 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1908,Z5711,Z1908,Z1908⟩,⟨(R u20 Z2670 20),Z6879,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3801,Z7652,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,Z7722,(R u65 Z25 65)⟩,⟨Z1046,(R (R Z4965 u63 63) u127 127),Z1046,Z1046⟩,⟨(R (R Z1972 u104 104) u110 110),Z5741,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2697,Z6926,Z2697,Z2697⟩⟩,⟨⟨Z297,Z4330,Z297,Z297⟩,⟨Z1222,Z5237,Z1222,Z1222⟩,⟨Z2213,(R (R Z5837 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u118 Z2905 118),Z7218,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨Z515,Z4682,Z515,Z515⟩,⟨(R u1 Z1663 1),(R (R Z5453 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6714,Z2336,Z2336⟩,⟨Z3375,Z7435,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4842 u76 76),Z758,Z758⟩,⟨Z1820,Z5650,Z1820,Z1820⟩,⟨Z2560,Z6816,Z2560,Z2560⟩,⟨Z3658,(R (R Z7557 u82 82) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3895 u76 76),(R Z7787 u104 104),(R u1 Z45 1)⟩,⟨Z1087,Z4997,Z1087,Z1087⟩,⟨(R u71 Z2023 71),Z5761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2741 u54 54),Z6967,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4475,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z5258,Z1361,Z1361⟩,⟨Z2239,Z5860,Z2239,Z2239⟩,⟨(R u121 Z2956 121),Z7261,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4730 u63 63) u127 127),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1718,Z5492,Z1718,Z1718⟩,⟨(R u62 Z2368 62),Z6751,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,(R Z7469 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z804,(R Z4862 u76 76),Z804,Z804⟩,⟨Z1836,(R (R Z5671 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2623,Z6848,Z2623,Z2623⟩,⟨Z3716,Z7586,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4042 u76 76),Z7819,Z141⟩,⟨(R u7 Z1137 7),Z5018,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),Z5783,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7001,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4549 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1487 93),Z5278,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2255,Z6035,Z2255,Z2255⟩,⟨(R u121 Z3059 121),Z7287,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z667,(R (R (R Z4750 u63 63) u76 76) u127 127),Z667,Z667⟩,⟨Z1752,Z5594,Z1752,Z1752⟩,⟨(R Z2452 u127 127),Z6773,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3519,(R Z7494 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z868 20),(R Z4885 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1866 u104 104),(R (R Z5697 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2658,Z6865,Z2658,Z2658⟩,⟨Z3763,Z7619,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R Z7845 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5041 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,(R (R Z5810 u63 63) u127 127),Z2157,Z2157⟩,⟨(R Z2872 u127 127),(R Z7188 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4602,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u93 Z1591 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2280,(R Z6331 u104 104),Z2280,Z2280⟩,⟨(R u62 Z3193 62),Z7349,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4811 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1789,Z5622,Z1789,Z1789⟩,⟨Z2507,(R Z6795 u82 82),Z2507,Z2507⟩,⟨Z3616,(R Z7531 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1920,(R (R Z5716 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2674,Z6901,Z2674,Z2674⟩,⟨Z3808,(R Z7662 u104 104),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7701,(R u1 Z7 1)⟩,⟨(R u20 Z980 20),Z4929,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,Z5725,Z1925,Z1925⟩,⟨(R u20 Z2679 20),Z6908,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z267,Z4230,Z7851,Z267⟩,⟨(R u20 Z1193 20),(R (R Z5053 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u74 Z2166 74),(R (R Z5815 u63 63) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2877 u127 127),Z7198,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4619 u63 63) u127 127),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5309 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2292 u76 76),(R Z6515 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3326,(R Z7400 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z4831 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1797,Z5632,Z1797,Z1797⟩,⟨(R u57 Z2518 57),(R Z6802 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7538 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7727,(R u65 Z30 65)⟩,⟨(R u93 Z1058 93),Z4985,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),Z5748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2706,Z6937,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4366 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1230 u84 84),Z5243,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2221,(R (R Z5846 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u57 Z2938 57),Z7225,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4698,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1689 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6720,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩,⟨⟨Z774,(R Z4847 u76 76),Z774,Z774⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨Z2584,(R Z6824 u104 104),Z2584,Z2584⟩,⟨Z3675,(R Z7562 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u76 76),Z7799,(R u65 Z68 65)⟩,⟨(R Z1100 u54 54),Z5005,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2044,(R (R Z5767 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u118 Z2755 118),Z6976,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 Z1372 92),Z5266,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2244,Z5866,Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7268,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4738 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1729,(R (R Z5498 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2428,Z6758,Z2428,Z2428⟩,⟨Z3455,(R Z7479 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1846,(R (R Z5679 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2642,Z6854,Z2642,Z2642⟩,⟨Z3735,Z7601,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z180,Z4062,Z7828,Z180⟩,⟨(R u7 Z1146 7),Z5027,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2826,(R Z7017 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R Z386 u104 104),Z4566,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 Z1515 62),Z5285,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2260,Z6075,Z2260,Z2260⟩,⟨(R (R Z3093 u28 28) u64 64),Z7292,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4775 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1759,(R (R Z5607 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2463,Z6782,Z2463,Z2463⟩,⟨Z3531,(R Z7500 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z919 20),(R Z4891 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1874,Z5703,Z1874,Z1874⟩,⟨Z2663,Z6870,Z2663,Z2663⟩,⟨Z3780,Z7628,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7707 u104 104),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),Z4933,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1945 u54 54),Z5730,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2683,Z6913,Z2683,Z2683⟩⟩,⟨⟨Z284,Z4242,Z284,Z284⟩,⟨(R u20 Z1199 20),Z5211,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2189,(R (R Z5822 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2888,(R Z7203 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z496,(R (R Z4646 u63 63) u127 127),Z496,Z496⟩,⟨(R (R Z1632 u28 28) u64 64),Z5431,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2310,Z6529,Z2310,Z2310⟩,⟨Z3337,(R Z7409 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R Z4835 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1813,(R (R Z5637 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R Z7547 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7732,(R u65 Z34 65)⟩,⟨Z1072,Z4989,Z1072,Z1072⟩,⟨(R u7 Z1996 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2715 u84 84),(R Z6948 u82 82),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z321 71),Z4434,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1234 u84 84),Z5248,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2226,(R (R Z5851 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z2942 57),(R Z7243 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z551,Z4710,Z551,Z551⟩,⟨(R u65 Z1698 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2356 62),(R Z6726 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3403,Z7457,Z3403,Z3403⟩⟩,⟨⟨Z780,(R Z4852 u76 76),Z780,Z780⟩,⟨Z1829,(R (R Z5662 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2589,Z6831,Z2589,Z2589⟩,⟨Z3696,(R Z7566 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4010 u76 76),(R Z7808 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u118 Z1106 118),Z5010,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2052,Z5772,Z2052,Z2052⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6980,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4516,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1376 92),Z5270,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2248,(R (R Z5870 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4742 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨Z2434,Z6762,Z2434,Z2434⟩,⟨Z3472,Z7484,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R Z4873 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,Z5688,Z1853,Z1853⟩,⟨Z2648,(R Z6858 u104 104),Z2648,Z2648⟩,⟨Z3750,Z7608,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4100,Z7832,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5034,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2850 u63 63),Z7032,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z410 u10 10),(R (R Z4586 u63 63) u127 127),(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨Z2269,Z6095,Z2269,Z2269⟩,⟨(R u92 Z3107 92),Z7328,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4781 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1763,Z5611,Z1763,Z1763⟩,⟨(R Z2480 u64 64),Z6787,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7510 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z956,(R Z4895 u76 76),Z956,Z956⟩,⟨Z1902,(R (R Z5707 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2667,(R Z6876 u104 104),Z2667,Z2667⟩,⟨Z3786,Z7634,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,Z7714,(R u65 Z21 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4954,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u118 Z1956 118),Z5735,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2693,Z6920,Z2693,Z2693⟩⟩,⟨⟨Z294,(R (R Z4252 u63 63) u127 127),Z294,Z294⟩,⟨Z1210,(R (R Z5221 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2207,Z5833,Z2207,Z2207⟩,⟨(R Z2901 u54 54),(R Z7211 u82 82),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z503,(R (R Z4669 u63 63) u127 127),Z503,Z503⟩,⟨(R u92 Z1649 92),Z5444,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2321,(R Z6679 u104 104),Z2321,Z2321⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R Z4839 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,(R (R Z5646 u63 63) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2550 121),(R Z6813 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,(R Z7551 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7777 u104 104),(R u1 Z39 1)⟩,⟨Z1079,Z4993,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2719,(R Z6955 u82 82),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),Z4470,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5254,Z1355,Z1355⟩,⟨Z2236,(R (R Z5856 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7257,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4726 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u65 Z1704 65),Z5484,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2364 62),Z6748,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3434,(R Z7463 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z798,(R (R (R Z4858 u63 63) u76 76) u127 127),Z798,Z798⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨Z2613,Z6836,Z2613,Z2613⟩,⟨Z3712,(R Z7583 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u76 76),Z7813,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z5778 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6988,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4524,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1427 92),Z5274,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2252,Z5979,Z2252,Z2252⟩,⟨(R u121 Z3047 121),(R Z7283 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z655,(R Z4747 u76 76),Z655,Z655⟩,⟨Z1743,Z5589,Z1743,Z1743⟩,⟨Z2449,Z6768,Z2449,Z2449⟩,⟨Z3509,(R Z7490 u82 82),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨Z2655,Z6862,Z2655,Z2655⟩,⟨Z3759,Z7615,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4117 u63 63) u127 127),Z7842,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5038,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z5804,Z2131,Z2131⟩,⟨Z2858,Z7179,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1581 93),Z5298,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2274,Z6305,Z2274,Z2274⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7338 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4802 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R (R Z5616 u63 63) u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6791,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3611,(R Z7518 u82 82),Z3611,Z3611⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4900 u63 63) u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5713,Z1911,Z1911⟩,⟨Z2671,Z6880,Z2671,Z2671⟩,⟨Z3803,Z7653,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R Z7723 u104 104),(R u65 Z26 65)⟩,⟨(R Z1049 u29 29),Z4979,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1977,(R (R Z5742 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2698,Z6928,Z2698,Z2698⟩⟩,⟨⟨Z298,Z4334,Z298,Z298⟩,⟨Z1223,Z5238,Z1223,Z1223⟩,⟨Z2216,Z5840,Z2216,Z2216⟩,⟨(R u118 Z2908 118),Z7219,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z518,Z4686,Z518,Z518⟩,⟨(R u1 Z1668 1),Z5455,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨Z3376,Z7436,Z3376,Z3376⟩⟩,⟨⟨Z765,(R Z4843 u76 76),Z765,Z765⟩,⟨Z1821,(R (R Z5651 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2570,Z6817,Z2570,Z2570⟩,⟨Z3665,(R (R Z7558 u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3939,(R Z7788 u104 104),(R u65 Z62 65)⟩,⟨Z1088,Z4998,Z1088,Z1088⟩,⟨Z2032,Z5762,Z2032,Z2032⟩,⟨(R Z2744 u54 54),Z6970,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z331 71),Z4478,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),Z5259,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2240,(R (R Z5861 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u121 Z2961 121),Z7263,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R (R Z4731 u63 63) u127 127),Z599,Z599⟩,⟨Z1720,(R (R Z5493 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3446,Z7470,Z3446,Z3446⟩⟩,⟨⟨(R Z805 u76 76),(R Z4863 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1837,Z5673,Z1837,Z1837⟩,⟨Z2632,Z6849,Z2632,Z2632⟩,⟨Z3719,Z7587,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4045 u63 63) u76 76) u127 127),(R Z7823 u104 104),(R u20 Z155 20)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7005,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4551 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5281,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2256,Z6041,Z2256,Z2256⟩,⟨(R u121 Z3060 121),Z7288,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4769 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R Z2453 u127 127),(R Z6774 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3521,(R (R Z7496 u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z877 20),(R Z4886 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1867 u104 104),Z5699,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2659,Z6866,Z2659,Z2659⟩,⟨Z3764,(R Z7623 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4210,(R Z7847 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u10 10),Z5811,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2873 u127 127),Z7189,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u74 Z473 74),Z4606,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1604 u127 127),Z5304,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2282,Z6335,Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7370,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z5623,Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R Z6797 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R Z7532 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z973 20),Z4924,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1921,Z5717,Z1921,Z1921⟩,⟨(R u20 Z2675 20),Z6902,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3809,Z7665,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7703,(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z4930,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨Z2680,Z6909,Z2680,Z2680⟩⟩,⟨⟨Z268,Z4234,Z7852,Z268⟩,⟨(R u20 Z1194 20),Z5054,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u74 Z2171 74),(R (R Z5816 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2878,Z7199,Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4620 u63 63) u127 127),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5310,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2293 u76 76),Z6517,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3327,(R (R Z7406 u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),(R Z4832 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨(R u121 Z2535 121),(R Z6803 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7539 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7728,(R u65 Z31 65)⟩,⟨(R u93 Z1060 93),Z4986,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1990 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2709,Z6942,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4367 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1231 u84 84),Z5245,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2223,Z5847,Z2223,Z2223⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4702,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1692 65),Z5464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z6723,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,Z7442,Z3386,Z3386⟩⟩,⟨⟨Z775,(R (R (R Z4848 u63 63) u76 76) u127 127),Z775,Z775⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R Z2585 u54 54),Z6825,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3677,(R Z7563 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4002 u76 76),Z7800,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1101 u54 54),Z5006,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2046,Z5768,Z2046,Z2046⟩,⟨Z2758,(R Z6977 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4510 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1373 92),(R (R Z5267 u63 63) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2245,(R (R Z5867 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨Z632,(R Z4739 u76 76),Z632,Z632⟩,⟨Z1731,Z5500,Z1731,Z1731⟩,⟨Z2429,(R Z6759 u104 104),Z2429,Z2429⟩,⟨Z3456,(R Z7481 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z4869 u76 76),Z811,Z811⟩,⟨Z1847,Z5680,Z1847,Z1847⟩,⟨Z2644,Z6855,Z2644,Z2644⟩,⟨Z3737,Z7603,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4078,Z7829,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5789,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2828,Z7018,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1516 62),Z5289,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2261,(R Z6083 u104 104),Z2261,Z2261⟩,⟨(R (R Z3094 u28 28) u64 64),Z7298,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z680,(R Z4777 u76 76),Z680,Z680⟩,⟨Z1760,Z5608,Z1760,Z1760⟩,⟨Z2472,Z6784,Z2472,Z2472⟩,⟨Z3533,(R Z7501 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R u20 Z922 20),(R Z4892 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,(R (R Z5704 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2664,Z6872,Z2664,Z2664⟩,⟨Z3782,Z7630,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,Z7708,(R u1 Z18 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z4934,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1948 u54 54),(R (R Z5731 u63 63) u127 127),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u20 Z2684 20),Z6915,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z287,Z4246,Z287,Z287⟩,⟨(R u20 Z1200 20),Z5216,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2196,(R (R Z5827 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2897,(R Z7204 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z497,(R (R Z4647 u63 63) u127 127),Z497,Z497⟩,⟨(R u92 Z1637 92),Z5436,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2316,(R Z6611 u104 104),Z2316,Z2316⟩,⟨Z3339,Z7412,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4836 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,Z5640,Z1814,Z1814⟩,⟨(R u121 Z2544 121),Z6809,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z7548 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7769,Z35⟩,⟨Z1076,(R (R Z4990 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2716 u84 84),(R Z6950 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4465 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),Z5249,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2228,(R (R Z5852 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u57 Z2943 57),Z7244,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z553,(R (R Z4718 u63 63) u127 127),Z553,Z553⟩,⟨(R u65 Z1700 65),Z5476,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2358 62),Z6727,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z7458,Z3422,Z3422⟩⟩,⟨⟨Z783,(R Z4853 u76 76),Z783,Z783⟩,⟨Z1830,Z5663,Z1830,Z1830⟩,⟨(R u118 Z2592 118),Z6832,(R u118 Z2592 118),(R u118 Z2592 118)⟩,⟨Z3707,Z7579,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4014 u76 76),(R Z7809 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u118 Z1112 118),(R (R Z5011 u63 63) u127 127),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2053,(R (R Z5773 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6983,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4518,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1393 u89 89),Z5271,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2249,(R (R Z5871 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u57 Z3033 57),Z7276,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R Z4744 u76 76),Z647,Z647⟩,⟨Z1736,(R (R Z5507 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2438,(R Z6765 u82 82),Z2438,Z2438⟩,⟨Z3501,Z7486,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R Z4874 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1854,Z5689,Z1854,Z1854⟩,⟨Z2649,Z6859,Z2649,Z2649⟩,⟨Z3754,Z7610,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4106,(R Z7833 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z5800,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2851 u63 63),Z7035,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4587 u63 63) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1578 u63 63),Z5295,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2270,Z6191,Z2270,Z2270⟩,⟨(R u92 Z3117 92),Z7335,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨Z1764,Z5613,Z1764,Z1764⟩,⟨Z2487,(R Z6788 u104 104),Z2487,Z2487⟩,⟨Z3579,(R Z7513 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z958,(R (R (R Z4897 u63 63) u76 76) u127 127),Z958,Z958⟩,⟨Z1903,Z5709,Z1903,Z1903⟩,⟨Z2668,(R Z6877 u104 104),Z2668,Z2668⟩,⟨Z3787,Z7639,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7718 u104 104),(R u65 Z22 65)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R u118 Z1960 118),Z5736,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2694,Z6921,Z2694,Z2694⟩⟩,⟨⟨Z295,Z4318,Z295,Z295⟩,⟨Z1212,Z5235,Z1212,Z1212⟩,⟨Z2210,(R (R Z5834 u63 63) u127 127),Z2210,Z2210⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7213 u82 82),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4670 u63 63) u127 127),Z509,Z509⟩,⟨(R (R Z1656 u94 94) u128 128),Z5450,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2332,(R Z6683 u104 104),Z2332,Z2332⟩,⟨Z3372,Z7420,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4840 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z6814,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,(R (R Z7552 u82 82) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7778,(R u1 Z41 1)⟩,⟨Z1081,Z4995,Z1081,Z1081⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2735,(R Z6957 u82 82),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z4471,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2237,Z5857,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7258,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4727 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1706,(R (R Z5487 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u62 Z2365 62),Z6749,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3437,Z7464,Z3437,Z3437⟩⟩,⟨⟨Z799,(R Z4859 u76 76),Z799,Z799⟩,⟨Z1834,Z5668,Z1834,Z1834⟩,⟨Z2619,Z6837,Z2619,Z2619⟩,⟨Z3713,Z7584,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4034 u76 76),Z7814,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5016,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6990,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4530,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5275,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2253,(R Z6009 u104 104),Z2253,Z2253⟩,⟨(R u121 Z3048 121),(R Z7284 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z660,(R Z4748 u76 76),Z660,Z660⟩,⟨Z1746,Z5591,Z1746,Z1746⟩,⟨(R Z2450 u127 127),Z6771,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3512,(R Z7492 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R Z4883 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,Z5695,Z1864,Z1864⟩,⟨Z2656,Z6863,Z2656,Z2656⟩,⟨Z3760,Z7616,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4119 u63 63) u127 127),(R Z7843 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5039,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5805,Z2136,Z2136⟩,⟨Z2863,Z7182,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),Z5299,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2276,Z6307,Z2276,Z2276⟩,⟨(R u62 Z3182 62),Z7339,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4803 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,Z5618,Z1787,Z1787⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6793 u82 82),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3613,(R Z7520 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z967 u84 84),(R Z4901 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,Z5714,Z1914,Z1914⟩,⟨Z2672,Z6881,Z2672,Z2672⟩,⟨Z3805,(R Z7655 u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7724 u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1051 93),Z4980,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1981 7),Z5744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2700,Z6933,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z302 7),Z4342,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1224,Z5240,Z1224,Z1224⟩,⟨Z2217,(R (R Z5842 u63 63) u127 127),Z2217,Z2217⟩,⟨Z2911,(R Z7222 u104 104),Z2911,Z2911⟩⟩,⟨⟨Z519,(R (R Z4690 u63 63) u127 127),Z519,Z519⟩,⟨(R u1 Z1672 1),Z5458,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6717 u82 82),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩,⟨⟨Z769,(R Z4844 u76 76),Z769,Z769⟩,⟨Z1822,(R (R Z5652 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2576,Z6818,Z2576,Z2576⟩,⟨Z3670,(R (R Z7559 u82 82) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3955,(R Z7789 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1090,Z5000,Z1090,Z1090⟩,⟨Z2035,Z5764,Z2035,Z2035⟩,⟨(R u118 Z2748 118),Z6973,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5261,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,(R (R Z5862 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7265,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4732 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨Z2402,Z6755,Z2402,Z2402⟩,⟨Z3449,Z7472,Z3449,Z3449⟩⟩,⟨⟨(R Z806 u76 76),(R Z4864 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨Z2635,(R Z6851 u104 104),Z2635,Z2635⟩,⟨Z3722,Z7597,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7824 u104 104),(R u20 Z160 20)⟩,⟨(R u7 Z1141 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R (R Z5785 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7007,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4554,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5282,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2257,Z6043,Z2257,Z2257⟩,⟨(R Z3069 u127 127),Z7289,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z676,(R Z4771 u76 76),Z676,Z676⟩,⟨Z1754,(R (R Z5597 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2454,Z6775,Z2454,Z2454⟩,⟨Z3525,(R Z7497 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z880 20),(R Z4887 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1869 u104 104),Z5700,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,Z6867,Z2660,Z2660⟩,⟨Z3775,(R Z7624 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4214,(R Z7848 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5050 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2160 u10 10),Z5812,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z2874,Z7191,Z2874,Z2874⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4607,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1606,(R (R Z5306 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2285,Z6343,Z2285,Z2285⟩,⟨Z3319,(R Z7378 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z4826 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1793,(R (R Z5624 u63 63) u127 127),Z1793,Z1793⟩,⟨(R u57 Z2512 57),(R Z6798 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R (R Z7534 u82 82) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u20 Z974 20),Z4925,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1922,Z5722,Z1922,Z1922⟩,⟨(R u20 Z2676 20),(R Z6903 u82 82),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3823,Z7697,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3828,Z7704,(R u1 Z13 1)⟩,⟨(R u20 Z983 20),Z4931,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,Z5728,Z1931,Z1931⟩,⟨(R u20 Z2681 20),Z6911,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z269,Z4237,Z269,Z269⟩,⟨(R u20 Z1195 20),(R (R Z5055 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u74 Z2177 74),Z5820,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2884,Z7200,Z2884,Z2884⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4628,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1630 u64 64),(R (R Z5311 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2294 u76 76),Z6519,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3328,(R Z7407 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R Z4833 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,Z5634,Z1805,Z1805⟩,⟨(R u121 Z2538 121),(R Z6804 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R (R Z7541 u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z7729,(R u65 Z32 65)⟩,⟨(R u93 Z1064 93),Z4987,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2713,Z6944,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z319 71),Z4422,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R (R Z5246 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2224,(R (R Z5849 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u57 Z2940 57),Z7239,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4706 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1694 65),Z5467,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2351 62),Z6724,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩,⟨⟨Z776,(R Z4849 u76 76),Z776,Z776⟩,⟨Z1827,Z5659,Z1827,Z1827⟩,⟨(R Z2586 u54 54),Z6827,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3690,(R Z7564 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z4003 u76 76),Z7801,Z88⟩,⟨(R Z1102 u54 54),Z5008,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨Z2761,Z6978,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4512 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 Z1374 92),Z5268,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2246,(R (R Z5868 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u57 Z3020 57),(R Z7273 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4740 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1732,(R (R Z5502 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2431,Z6760,Z2431,Z2431⟩,⟨Z3458,(R Z7482 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),(R Z4870 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R (R Z5686 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2646,Z6856,Z2646,Z2646⟩,⟨Z3738,Z7605,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4086,Z7830,(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),Z5030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2829,(R Z7029 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z401 1),Z4582,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 Z1520 62),(R (R Z5291 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2262,Z6087,Z2262,Z2262⟩,⟨(R (R Z3097 u28 28) u64 64),Z7301,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4778 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1761,Z5609,Z1761,Z1761⟩,⟨(R Z2475 u64 64),Z6785,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R Z7503 u82 82),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,Z5705,Z1893,Z1893⟩,⟨Z2665,(R Z6874 u104 104),Z2665,Z2665⟩,⟨Z3783,Z7631,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z7710,(R u65 Z19 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4935,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1949 u54 54),Z5732,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u20 Z2685 20),Z6917,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z288,(R (R Z4249 u63 63) u127 127),Z288,Z288⟩,⟨(R u20 Z1201 20),Z5219,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2198,(R (R Z5831 u63 63) u127 127),Z2198,Z2198⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7206 u82 82),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4648 u63 63) u127 127),Z499,Z499⟩,⟨(R u92 Z1638 92),Z5440,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2318,(R Z6635 u104 104),Z2318,Z2318⟩,⟨Z3351,Z7414,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1815,(R (R Z5642 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u121 Z2547 121),Z6810,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7549 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7772,(R u1 Z36 1)⟩,⟨Z1077,Z4991,Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2717 u84 84),(R Z6951 u82 82),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4466 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2230,Z5854,Z2230,Z2230⟩,⟨(R u57 Z2945 57),Z7246,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,(R (R Z4719 u63 63) u127 127),Z555,Z555⟩,⟨(R u65 Z1701 65),Z5479,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2360 62),Z6729,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7459,Z3425,Z3425⟩⟩,⟨⟨Z788,(R Z4856 u76 76),Z788,Z788⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨(R u118 Z2598 118),(R Z6834 u104 104),(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3708,Z7580,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R Z7810 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u118 Z1118 118),Z5012,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2054,Z5776,Z2054,Z2054⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6985,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4519,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5272,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2250,(R (R Z5872 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u57 Z3034 57),(R Z7278 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4745 u76 76),Z652,Z652⟩,⟨Z1740,(R (R Z5508 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2440,Z6766,Z2440,Z2440⟩,⟨Z3503,Z7487,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1858,Z5691,Z1858,Z1858⟩,⟨Z2651,Z6860,Z2651,Z2651⟩,⟨Z3756,(R Z7613 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4110,(R Z7834 u104 104),Z194⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2852,Z7173,Z2852,Z2852⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4588 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5296,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2271,(R Z6215 u104 104),Z2271,Z2271⟩,⟨(R (R Z3118 u122 122) u128 128),Z7336,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5614,Z1765,Z1765⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6789,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3598,(R Z7515 u82 82),Z3598,Z3598⟩⟩,⟨⟨Z961,(R Z4898 u76 76),Z961,Z961⟩,⟨Z1905,Z5710,Z1905,Z1905⟩,⟨Z2669,Z6878,Z2669,Z2669⟩,⟨Z3789,Z7641,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7719,(R u65 Z23 65)⟩,⟨(R Z1044 u29 29),Z4964,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u118 Z1969 118),(R (R Z5737 u63 63) u127 127),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2695,Z6925,Z2695,Z2695⟩⟩,⟨⟨Z296,Z4322,Z296,Z296⟩,⟨Z1217,Z5236,Z1217,Z1217⟩,⟨Z2212,(R (R Z5836 u63 63) u127 127),Z2212,Z2212⟩,⟨(R (R Z2904 u54 54) u64 64),Z7216,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4671 u63 63) u127 127),Z514,Z514⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨Z2334,Z6705,Z2334,Z2334⟩,⟨Z3373,Z7421,Z3373,Z3373⟩⟩,⟨⟨Z754,(R Z4841 u76 76),Z754,Z754⟩,⟨Z1819,(R (R Z5649 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2556,Z6815,Z2556,Z2556⟩,⟨Z3656,(R Z7553 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7780,(R u1 Z42 1)⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5760 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2740 u54 54),Z6962,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4474,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1360,(R (R Z5257 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2238,(R (R Z5859 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u121 Z2955 121),(R Z7260 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4729 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R u62 Z2367 62),(R Z6750 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3439,Z7466,Z3439,Z3439⟩⟩,⟨⟨Z800,(R Z4861 u76 76),Z800,Z800⟩,⟨Z1835,Z5670,Z1835,Z1835⟩,⟨Z2620,Z6838,Z2620,Z2620⟩,⟨Z3715,Z7585,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u76 76),Z7817,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5017,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R (R Z5782 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6991,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4542,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R Z5276 u63 63) u127 127),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2254,(R Z6011 u104 104),Z2254,Z2254⟩,⟨(R u121 Z3058 121),(R Z7285 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z666,(R Z4749 u76 76),Z666,Z666⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨(R Z2451 u127 127),Z6772,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,(R Z7493 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z4884 u76 76),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R Z1865 u104 104),Z5696,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2657,(R Z6864 u104 104),Z2657,Z2657⟩,⟨Z3762,(R Z7618 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4194,(R Z7844 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5040,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,(R (R Z5806 u63 63) u127 127),Z2138,Z2138⟩,⟨Z2864,Z7184,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),Z4599,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1590 93),Z5300,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2279,Z6319,Z2279,Z2279⟩,⟨(R u62 Z3183 62),Z7342,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4804 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z5621,Z1788,Z1788⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6794 u82 82),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3615,(R Z7521 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨(R u20 Z2673 20),Z6883,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3806,Z7659,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R Z7725 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),Z4981,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2703,Z6934,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z308 7),Z4350,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1228,Z5241,Z1228,Z1228⟩,⟨Z2219,Z5843,Z2219,Z2219⟩,⟨(R u118 Z2917 118),Z7223,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨Z535,(R (R Z4691 u63 63) u127 127),Z535,Z535⟩,⟨(R u1 Z1674 1),Z5460,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6718,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,(R Z7439 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z770,(R Z4845 u76 76),Z770,Z770⟩,⟨Z1823,Z5653,Z1823,Z1823⟩,⟨(R Z2581 u54 54),Z6821,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3671,(R (R Z7560 u82 82) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u76 76),Z7792,(R u65 Z65 65)⟩,⟨Z1093,(R (R Z5001 u63 63) u127 127),Z1093,Z1093⟩,⟨Z2041,Z5765,Z2041,Z2041⟩,⟨(R u118 Z2749 118),Z6974,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u71 Z333 71),Z4490,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5263,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5863,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7266,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨Z1724,Z5496,Z1724,Z1724⟩,⟨Z2408,Z6756,Z2408,Z2408⟩,⟨Z3452,Z7475,Z3452,Z3452⟩⟩,⟨⟨(R Z807 u76 76),(R Z4865 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1842,Z5676,Z1842,Z1842⟩,⟨Z2637,Z6852,Z2637,Z2637⟩,⟨Z3725,Z7598,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7825 u104 104),(R u20 Z161 20)⟩,⟨(R u7 Z1143 7),Z5025,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z5786,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u118 Z2821 118),(R Z7011 u104 104),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u71 Z366 71),Z4560,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5283,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2258,Z6059,Z2258,Z2258⟩,⟨Z3071,Z7290,Z3071,Z3071⟩⟩,⟨⟨(R Z677 u10 10),(R Z4772 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨Z2459,(R Z6779 u82 82),Z2459,Z2459⟩,⟨Z3527,(R Z7498 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z883,(R (R (R Z4888 u63 63) u76 76) u127 127),Z883,Z883⟩,⟨(R Z1870 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2661,Z6868,Z2661,Z2661⟩,⟨Z3776,(R Z7625 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4218,Z7849,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1187 20),Z5051,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2161 u10 10),(R (R Z5813 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R Z2875 u127 127),Z7193,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4614,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1614,Z5307,Z1614,Z1614⟩,⟨(R Z2290 u76 76),Z6407,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R Z4828 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,Z5625,Z1794,Z1794⟩,⟨(R u57 Z2515 57),(R Z6799 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,(R Z7535 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z976 20),Z4926,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,Z5723,Z1923,Z1923⟩,⟨Z2677,Z6905,Z2677,Z2677⟩,⟨Z3824,Z7698,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35036 ok35036)
