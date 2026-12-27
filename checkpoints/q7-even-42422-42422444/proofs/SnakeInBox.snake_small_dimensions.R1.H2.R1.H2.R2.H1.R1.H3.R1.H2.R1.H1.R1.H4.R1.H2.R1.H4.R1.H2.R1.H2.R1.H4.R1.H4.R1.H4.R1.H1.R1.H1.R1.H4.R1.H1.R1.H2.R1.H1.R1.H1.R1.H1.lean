import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 15637815463) (lf 9372063008604333998182) (lf 15637815463) (lf 15637815463)) (node (lf 14966989007) (lf 122058139484192) (lf 14966989007) (lf 14966989007)) (lf 132507192090855)) (node (node (lf 113261375897744) (lf 116558702215196) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228243495) (lf 855785093397463048) (lf 4228243495) (lf 4228243495)) (node (lf 5973385241) (lf 8781541996272953114686) (lf 5973385241) (lf 5973385241)) (lf 8121147447)) (node (node (lf 100066162565266) (lf 1884262) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653869361651925142) (lf 7674638245168773726220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457315872) (lf 3162383)) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8560181044298291658772) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266394278) (lf 3490125))) (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881714614408) (lf 6124985639985762959368) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123159329751184) (lf 828755801064947750) (lf 123159329751184) (lf 123159329751184)) (lf 9372026984762366017742)) (node (node (lf 14026940553) (lf 125355869110316) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 666609712812425228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1117015867454554264) (lf 206716307046488)) (node (node (lf 101715094462601) (lf 128657491050586) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819259547) (lf 8560289126291302236172) (lf 12819259547) (lf 12819259547)) (lf 6778806307) (lf 3162395)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 7305649325995941199894) (lf 125908377182403) (lf 125908377182403)) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438178) (lf 7010438362724686807048) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698569875) (lf 8560199068592405823526) (lf 14698569875) (lf 14698569875)) (lf 132507192074417)) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 6051207673089068548108) (lf 12953460881) (lf 12953460881)) (lf 15101305051) (lf 1720444884563509310)) (node (node (lf 1270064574955216914) (lf 139653412798566) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 11732696719620923834398) (lf 7969687075554907602964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1603338648727093284) (lf 3227943)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 8560081966206000955414) (lf 1663051) (lf 1663051)) (lf 131407546245323) (lf 3424613))) (node (node (node (lf 94567664820356) (lf 9371720694350722990108) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390243469) (lf 101164196823048) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 999907981276201030) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007251)) (node (node (lf 954848893111279762) (lf 136351656640566) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015777091763) (lf 6272631652368769122316) (lf 105015777091763) (lf 105015777091763)) (lf 140202833862863) (lf 3318163)) (node (node (lf 1946329101) (lf 139650191573046) (lf 1946329101) (lf 1946329101)) (node (lf 140200551833759) (lf 8781397857995132813332) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 3244351)) (node (node (lf 1324114369164140578) (lf 8265123246295321624660) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 182524299526156) (lf 101165404782618) (lf 182524299526156) (lf 182524299526156)) (lf 16175177901) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 12416589989) (lf 1103463281961631756) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 1044943972181000224) (lf 16040714443) (lf 16040714443)) (lf 140203907735783)) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 999900281473581064) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 8560199086184591867974) (lf 66526963769429) (lf 66526963769429)) (lf 974951)) (node (node (lf 48929945346069) (lf 2080894) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 891813890684928012) (lf 12953526455) (lf 12953526455)) (lf 123710025212113) (lf 3293455)) (node (node (lf 10671579287) (lf 128655746220096) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8781559987581718446100) (lf 15235326147) (lf 15235326147)) (lf 1908841) (lf 3293521))) (node (node (node (lf 2483134469) (lf 128653061865496) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 7453151213295266594824) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 882806693175001126) (lf 131956429430928) (lf 131956429430928)) (lf 9372026984762097385646)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 6493920523659648335884) (lf 11879702701) (lf 11879702701)) (lf 1558297154224275482) (lf 1121531563521933528)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (node (lf 12752142490) (lf 6051207677487115059220) (lf 12752142490) (lf 12752142490)) (lf 15369789635) (lf 3293467)) (node (node (lf 87046201075363972919820312) (lf 139652204838996) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 125357547602052) (lf 8781388851895389683734) (lf 125357547602052) (lf 125357547602052)) (lf 16175145189) (lf 3162463))) (node (node (node (lf 145136608681988) (lf 9150539907251877609496) (lf 145136608681988) (lf 145136608681988)) (node (lf 26941055131661) (lf 7969669054559328321544) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 936849888971980842) (lf 48933972254741) (lf 48933972254741)) (lf 1085498367919587536)) (node (node (lf 46731190542357) (lf 9371900847131911159852) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 7305586270103599759372) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101304989) (lf 140203773386943)) (node (node (lf 14698127515) (lf 136355548954736) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 891794094777696276) (lf 12953575599) (lf 12953575599)) (lf 128108474179749) (lf 3162411)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 1044936278686892054) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 131407411962027) (lf 3228009))) (node (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 999873890375434248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376071239) (lf 999910180299456586) (lf 6376071239) (lf 6376071239)) (lf 2023603)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 7674584201973245181964) (lf 135802505339063) (lf 135802505339063)) (lf 1144037465621479630) (lf 3383707)) (node (node (lf 86321998758028) (lf 8855392018564662329398) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592289) (lf 7674638249566820237332) (lf 4362592289) (lf 4362592289)) (lf 131407277777095) (lf 3162439)) (node (node (lf 15503515811) (lf 8486511196778003169364) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 891813891624452122) (lf 5436465227) (lf 5436465227)) (lf 62129856929895) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (node (lf 15637880997) (lf 1103492972534120516) (lf 15637880997) (lf 15637880997)) (node (lf 8781650092566125297862) (lf 828753601907441700) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735727)) (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 8191246156226359771144) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493337) (lf 8781695125257353756746) (lf 123709622493337) (lf 123709622493337)) (lf 16712130743)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 7674737324360576057356) (lf 16711622839) (lf 16711622839)) (lf 123709958095064) (lf 3227925)) (node (node (lf 14966579351) (lf 8634031095177303195712) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8560289130689348747284) (lf 14161633475) (lf 14161633475)) (lf 66528037642341) (lf 3424597))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966025822242) (lf 8559955857719852957704) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5704933443) (lf 972878685722574886) (lf 5704933443) (lf 5704933443)) (lf 62129856913457)) (node (node (lf 1812127763) (lf 9150404810258172526636) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 7305577262904345001996) (lf 16174686383) (lf 16174686383)) (lf 122610245066955) (lf 1121530463204868280)) (node (node (lf 972878684850667668) (lf 136354475212896) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532525) (lf 7305586274501646270484) (lf 532525) (lf 532525)) (lf 15504007331) (lf 3244321)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7305658333195195957270) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3375457))) (node (node (node (lf 83572548509828) (lf 9371927857734559154200) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288703013) (lf 6125012661583527231496) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522401300) (lf 8191327243009885143088) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1085497268139327664)) (node (node (lf 10182981046451145187332) (lf 1490998) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12282388643) (lf 828747003226963980) (lf 12282388643) (lf 12282388643)) (lf 69825498701915) (lf 140203706269886)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 6493992585651732906004) (lf 140200686117039) (lf 140200686117039)) (lf 9003056068993060733092) (lf 3178801)) (node (node (lf 125905692565667) (lf 136354877866086) (lf 125905692565667) (lf 125905692565667)) (node (lf 128657491869899) (lf 8191246163922941165590) (lf 128657491869899) (lf 128657491869899)) (lf 1071986469458690218) (lf 3391851))) (node (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 6272640657369000624136) (lf 1433647) (lf 1433647)) (node (lf 6375923735) (lf 999917876880851032) (lf 6375923735) (lf 6375923735)) (lf 1108019663920054450)) (node (node (lf 10256632915856673923090) (lf 128655746220096) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015642841239) (lf 828753600296828940) (lf 105015642841239) (lf 105015642841239)) (lf 1144037465621381278) (lf 3260681)) (node (node (lf 120956816359564) (lf 8855419040162426601526) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115624272048) (lf 972878684514615316) (lf 106115624272048) (lf 106115624272048)) (lf 131407143526599) (lf 3342663)) (node (node (lf 127005875298467) (lf 8486511200076538052698) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 101166210138144) (lf 5302214727) (lf 5302214727)) (lf 69826572574767) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 9150359763266782461976) (lf 1597603) (lf 1597603)) (node (lf 15637815433) (lf 7453115184498247565320) (lf 15637815433) (lf 15637815433)) (node (lf 12396716473473078771728) (lf 1044936279626416164) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203773485263)) (node (node (lf 9731940489) (lf 1409068) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8560262102494514708488) (lf 16040583343) (lf 16040583343)) (lf 123159866671256) (lf 2039929)) (node (node (lf 10330573015638421454868) (lf 139652204838996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184537) (lf 8191291194421656813580) (lf 136902151184537) (lf 136902151184537)) (lf 1859683) (lf 3227927)) (node (node (lf 53330676293663) (lf 9150639008433912496192) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 972859988789952534) (lf 55531042021443) (lf 55531042021443)) (lf 1621361844068098148) (lf 3408215))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 6124994647185017716744) (lf 15772000427) (lf 15772000427)) (node (lf 14698586323) (lf 7305766428382346068006) (lf 14698586323) (lf 14698586323)) (lf 1657386792662138928)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 8191020978444014092300) (lf 16174686381) (lf 16174686381)) (lf 999920078253867162) (lf 2089087)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 8191029990041315360788) (lf 69823350956087) (lf 69823350956087)) (lf 57731139018789) (lf 3195173)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250626) (lf 7969759134248457289750) (lf 126457663250626) (lf 126457663250626)) (lf 1630363545429098570) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 9371954879332323426328) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 7674539163777948139528) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 936856486981271620) (lf 121510599237829) (lf 121510599237829)) (lf 679987)) (node (node (lf 117108257235077) (lf 125356540198966) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 909804095509102604) (lf 1499191) (lf 1499191)) (lf 105785658228184424664121374) (lf 3227907)) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 8781388850795878055956) (lf 17114325175) (lf 17114325175)) (lf 61029942616135) (lf 3309873)) (node (node (lf 1026915284114751620) (lf 139653681234026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 8191264178321450680342) (lf 5436432397) (lf 5436432397)) (lf 16175177963) (lf 3162479))) (node (node (node (lf 1695889) (lf 139648446742556) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8781397851398063046664) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856315682838) (lf 1071978769453793374) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 2023543)) (node (node (lf 819742003801809042) (lf 1736788) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 135802505322647) (lf 7305676342096147333132) (lf 135802505322647) (lf 135802505322647)) (lf 53332690018337) (lf 3195149)) (node (node (lf 4228128799) (lf 8855491097756464660534) (lf 4228128799) (lf 4228128799)) (node (lf 12953518256) (lf 7674728321559367811092) (lf 12953518256) (lf 12953518256)) (lf 135805726941351) (lf 3375437)) (node (node (lf 11208532105) (lf 9371981942711529554020) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 108863999754272) (lf 7449731143) (lf 7449731143)) (lf 110620845065368920025317422) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 9372063010803357253738) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 127555697704992) (lf 16040730831) (lf 16040730831)) (lf 140203907735787)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 891813890416492552) (lf 7449468967) (lf 7449468967)) (node (lf 8120967257) (lf 8191291221909447508030) (lf 8120967257) (lf 8120967257)) (lf 8523800679)) (node (node (lf 1253401) (lf 1917034) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7969786150348663422988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457250336) (lf 3211535)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8781541973183208931348) (lf 13356277955) (lf 13356277955)) (lf 8781695141208057757862) (lf 3178833))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279761125512) (lf 6493920521460625080328) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131955422773392) (lf 828759099599880230) (lf 131955422773392) (lf 131955422773392)) (lf 9372026984762366017710)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 6051198665889813790732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 136905775456473)) (node (node (lf 119307280507017) (lf 131956025983066) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819194011) (lf 8781695091172493295628) (lf 12819194011) (lf 12819194011)) (lf 7181492323) (lf 3195163)) (node (node (lf 53330676293657) (lf 128657088397396) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 7674584207470803320854) (lf 125908377182341) (lf 125908377182341)) (lf 16175145191) (lf 3440987))) (node (node (node (lf 1122313) (lf 8412670144302153367576) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 7305586267904576503816) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 8781559997477323096102) (lf 981901281160872082) (lf 981901281160872082)) (lf 132507191877809)) (node (node (lf 14161240211) (lf 139649520484396) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 6124994649384040972300) (lf 16174817457) (lf 16174817457)) (lf 14832853205) (lf 1720444884026638398)) (node (node (lf 10671595675) (lf 131957099724906) (lf 10671595675) (lf 10671595675)) (node (lf 96114251527134608588390430) (lf 8191048004439824875540) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 130307497681093) (lf 3260711)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 8781442895090918227990) (lf 6107553867) (lf 6107553867)) (lf 131407546245291) (lf 3457381))) (node (node (node (lf 94568470151309) (lf 100066027552796) (lf 94568470151309) (lf 94568470151309)) (node (lf 130304007577741) (lf 891787497707929608) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 1044943977549987910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007219)) (node (node (lf 954846693886673028) (lf 139650191573046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 6493992581253686394892) (lf 101717107957911) (lf 101717107957911)) (lf 140202833862815) (lf 3350935)) (node (node (lf 86322065875085) (lf 8043735279319965663286) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 7453250299084138692628) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 108203214782563847118798886) (lf 3309887)) (node (node (lf 1324114369164197927) (lf 8486484175180238897236) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 182523896823820) (lf 972862187813208090) (lf 182523896823820) (lf 182523896823820)) (lf 15906676909) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 11879620745) (lf 1103489670241091596) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 999917870841004064) (lf 14966972615) (lf 14966972615)) (lf 132507192058063)) (node (node (lf 5435957261) (lf 128653330300956) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1044936277747367944) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 8781560015069509140550) (lf 66526426865689) (lf 66526426865689)) (lf 974903)) (node (node (lf 18143619768329) (lf 119860995244116) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 936849886958714892) (lf 106115288719513) (lf 106115288719513)) (lf 123710025179345) (lf 3326223)) (node (node (lf 12819095707) (lf 131954281152576) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8191291198819703324692) (lf 13624729795) (lf 13624729795)) (lf 62129454243941) (lf 3342673))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (node (lf 1342097980676988962) (lf 7674512142180183867400) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1728595) (lf 891813892429758502) (lf 1728595) (lf 1728595)) (lf 9372022478413690945710)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 828743704692031500) (lf 106114751783085) (lf 106114751783085)) (lf 1558295504352788506) (lf 1121531563521933496)) (node (node (lf 119309428007049) (lf 126458870415456) (lf 119309428007049) (lf 119309428007049)) (node (lf 12752076954) (lf 6124994653782087483412) (lf 12752076954) (lf 12752076954)) (lf 15369789603) (lf 3326235)) (node (node (lf 87046201075363972919820304) (lf 123159932829786) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276495052932) (lf 6272640665065582018582) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712016101) (lf 3244383))) (node (node (node (lf 145137145610249) (lf 9371900836136794882072) (lf 145137145610249) (lf 145137145610249)) (node (lf 3020251173) (lf 8191029983444245594120) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522516036) (lf 972878685991010346) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1085498367919587504)) (node (node (lf 10182728842672787832836) (lf 9150566939844758159404) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 7674521151578461880332) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 140204243271902)) (node (node (lf 14698143899) (lf 139654083887216) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 972858889278324756) (lf 12953575583) (lf 12953575583)) (lf 130307497435301) (lf 3195179)) (node (node (lf 1315075282931302404) (lf 139653278580836) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129207314768067) (lf 1071957876451164182) (lf 129207314768067) (lf 129207314768067)) (lf 131407411765419) (lf 3309929))) (node (node (node (lf 647185) (lf 119857237147676) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 1044909887320227848) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376071191) (lf 972891881070067792) (lf 6376071191) (lf 6376071191)) (lf 1859795)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 7969732107153134878732) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 3178761)) (node (node (lf 120956816408724) (lf 9371900852629469298742) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738356162593) (lf 8560081965106489327636) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777063) (lf 3211591)) (node (node (lf 12282355879) (lf 8855446078252865290324) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 972878684917268506) (lf 5436465223) (lf 5436465223)) (lf 69826572574827) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 9150287705672744402968) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 1103500669115629636) (lf 15637717129) (lf 15637717129)) (node (lf 1712209) (lf 7674593222366639472676) (lf 1712209) (lf 1712209)) (lf 140203773485287)) (node (node (lf 3288604689) (lf 8486484144393913319452) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8560181037701221892104) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026649) (lf 8191327260602071187536) (lf 136903762026649) (lf 136903762026649)) (lf 17114783975)) (node (node (lf 48930482233365) (lf 128657088397396) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 8560181039900245147660) (lf 136901614297241) (lf 136901614297241)) (lf 123709958095056) (lf 3277077)) (node (node (lf 14966841503) (lf 9150539929242110165056) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 7969687076654419230742) (lf 15235375299) (lf 15235375299)) (lf 1621357445551800420) (lf 3473749))) (node (node (node (lf 11074084997) (lf 119856968712216) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966160039970) (lf 5682272789415183171592) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 5704933395) (lf 999900283486847014) (lf 5704933395) (lf 5704933395)) (lf 62129856716849)) (node (node (lf 10134659219) (lf 9371765739143089799212) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 7453151215494289850380) (lf 132504104607919) (lf 132504104607919)) (lf 122610245066907) (lf 2007277)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532509) (lf 7453160227091591118868) (lf 532509) (lf 532509)) (lf 15772442819) (lf 3277089)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850871362) (lf 7969741119849947774998) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 61030076801099) (lf 3408225))) (node (node (node (lf 1155085) (lf 8412724187497681911832) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 828747002958528520) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 909831590682116158) (lf 119311307530437) (lf 119311307530437)) (lf 974947)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 7969687071156861091852) (lf 12282388627) (lf 12282388627)) (lf 8523620447) (lf 3162371)) (node (node (lf 18143888236565) (lf 119858981978166) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 7305649324896429572116) (lf 140200686117023) (lf 140200686117023)) (lf 9003074083391570215076) (lf 3211569)) (node (node (lf 11611185285) (lf 139653412798566) (lf 11611185285) (lf 11611185285)) (node (lf 128657491845314) (lf 8560181045397803286550) (lf 128657491845314) (lf 128657491845314)) (lf 1071986469458493610) (lf 3441003))) (node (node (node (lf 1216014783430770704) (lf 128653330300956) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3288719403) (lf 828753600028393480) (lf 3288719403) (lf 3288719403)) (node (lf 7986536471) (lf 1044953873154637912) (lf 7986536471) (lf 7986536471)) (lf 2040053)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 7674593209172499939340) (lf 100617327796375) (lf 100617327796375)) (lf 1144036915530023070) (lf 3293449)) (node (node (lf 1302559) (lf 8855446061760190873654) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 999900282278887444) (lf 106115624272048) (lf 106115624272048)) (lf 131407143526567) (lf 3162443)) (node (node (lf 1035927981531652258) (lf 9371981937213971415130) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 936839987327189024) (lf 6375989323) (lf 6375989323)) (lf 69826438324327) (lf 3408249)))) (node (node (node (node (lf 106663500726404) (lf 9371720692151699734552) (lf 106663500726404) (lf 106663500726404)) (node (lf 15637880969) (lf 5534689829625983565832) (lf 15637880969) (lf 15637880969)) (node (lf 132506252353743) (lf 8191237164420267802660) (lf 132506252353743) (lf 132506252353743)) (lf 140203773485231)) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8560289124092278980616) (lf 1450033) (lf 1450033)) (lf 1117015867454554264) (lf 1693419988264484952)) (node (node (lf 84122774184073) (lf 123159932829786) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 8560226075896518934540) (lf 16711622809) (lf 16711622809)) (lf 6913040483) (lf 3277079)) (node (node (lf 18143888220177) (lf 119860995244116) (lf 18143888220177) (lf 18143888220177)) (node (lf 6778691653) (lf 1044917583901622294) (lf 6778691653) (lf 6778691653)) (lf 132506789404901) (lf 3424599))) (node (node (node (lf 13221601413) (lf 128653061865496) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 6272568599774962565128) (lf 11745452195) (lf 11745452195)) (node (lf 14295916739) (lf 8560145025396877279270) (lf 14295916739) (lf 14295916739)) (lf 1657386792259289136)) (node (node (lf 10403111059) (lf 119858310889516) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8559955859918876213260) (lf 106114751766673) (lf 106114751766673)) (lf 999920078253801626) (lf 69826438225983)) (node (node (lf 1270031589472165906) (lf 139653278580836) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 69823350956079) (lf 8559964871516177481748) (lf 69823350956079) (lf 69823350956079)) (lf 1603338648727339076) (lf 3227941)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (node (lf 15436669122) (lf 7305703369191469744150) (lf 15436669122) (lf 15436669122)) (lf 1630363545429098538) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 8855473066865280729112) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 7969687068957837836296) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 972885284000301124) (lf 121510599237781) (lf 121510599237781)) (lf 1666396739890462770)) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 972854491231813644) (lf 34638307680295) (lf 34638307680295)) (lf 123710025195727) (lf 3252619)) (node (node (lf 18143888187405) (lf 128655075131446) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 6494001592850987663380) (lf 17114325167) (lf 17114325167)) (lf 61029942616103) (lf 3326257)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 8560199059796312801302) (lf 5033730061) (lf 5033730061)) (lf 15906726117) (lf 3285391))) (node (node (node (lf 1433759) (lf 100066027552796) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 828755799051681800) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1071984267011932264) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 86871620378770) (lf 1785946) (lf 86871620378770) (lf 86871620378770)) (node (lf 135801968320663) (lf 7674611223571009454092) (lf 135801968320663) (lf 135801968320663)) (lf 53332689952801) (lf 3244301)) (node (node (lf 6375612447) (lf 9371999931821271629878) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 7969876226739257507860) (lf 1597507) (lf 1597507)) (lf 131407143297191) (lf 3391821)) (node (node (lf 15637733541) (lf 9372026978707803340900) (lf 15637733541) (lf 15637733541)) (node (lf 7449862223) (lf 111063023042592) (lf 7449862223) (lf 7449862223)) (lf 110621361578709332567638062) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 15637880999) (lf 9372063014101892137072) (lf 15637880999) (lf 15637880999)) (node (lf 13893198023) (lf 130854232637472) (lf 13893198023) (lf 13893198023)) (lf 132507192090831)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 936849886690279432) (lf 7449600047) (lf 7449600047)) (node (lf 6510288921) (lf 8191327250706466537534) (lf 6510288921) (lf 6510288921)) (lf 1040503)) (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 8560081960708442816524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401054597152) (lf 3244303)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7674755343157132083220) (lf 13624713411) (lf 13624713411)) (lf 9076843046387410583718) (lf 3244369))) (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432230536) (lf 828743704423596040) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1080987069898670224) (lf 8781442903887011250214) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8855513644349823500462)) (node (node (lf 936845489248239752) (lf 128654404042796) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 91882494649641645491191824) (lf 6124985642184786214924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 52232909840411) (lf 136905775325369)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (node (lf 12013887643) (lf 5682272796012252938260) (lf 12013887643) (lf 12013887643)) (lf 15504023779) (lf 3244315)) (node (node (lf 87045020344130017658339344) (lf 131955623329876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125358554259650) (lf 7969732112650693017622) (lf 125358554259650) (lf 125358554259650)) (lf 16712016103) (lf 3473755))) (node (node (node (lf 1188963496839159812) (lf 8486457120597125791768) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 26941055131685) (lf 7453160220494521352200) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8560262118987189125158) (lf 1744981) (lf 1744981)) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 8634031084182186917932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 6272568601973985820684) (lf 16174686353) (lf 16174686353)) (lf 14832853149) (lf 140204310388927)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732696719070564040734) (lf 747678904554356756) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 125909316706469) (lf 3309863)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 7181295691) (lf 972878684648833046) (lf 7181295691) (lf 7181295691)) (lf 130307900137643) (lf 3506533))) (node (node (node (lf 94568470126724) (lf 105563585773596) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739076749) (lf 909801896485847048) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1071965575314260038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023651)) (node (node (lf 954848892909928580) (lf 1572928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 7231862344203410636812) (lf 105015777091751) (lf 105015777091751)) (lf 140202699612367) (lf 3482023)) (node (node (lf 121506572230797) (lf 8265096208204882935862) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 7674611227969055965204) (lf 1581121) (lf 1581121)) (lf 131407277777123) (lf 3350935)) (node (node (lf 10847144912193109418018) (lf 9150566961834990714964) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 182524299477004) (lf 828753601236353050) (lf 182524299477004) (lf 182524299477004)) (lf 1080994218402152620) (lf 3457393)))) (node (node (node (node (lf 1161964990027153412) (lf 3506559) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15637815461) (lf 134703328296992) (lf 15637815461) (lf 15637815461)) (node (lf 16040714439) (lf 1044953867785797664) (lf 16040714439) (lf 16040714439)) (lf 132507192058031)) (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1071957875511640072) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 8560262136579375169606) (lf 66526963769369) (lf 66526963769369)) (lf 17114800375)) (node (node (lf 48930482233367) (lf 123159530176596) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 972878683977744396) (lf 136902151184567) (lf 136902151184567)) (lf 123709890961617) (lf 3178773)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8781587009179482718228) (lf 14161600707) (lf 14161600707)) (lf 66527500755045) (lf 3375445))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616866) (lf 7969660047360073564168) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 696403) (lf 909828290939273254) (lf 696403) (lf 696403)) (lf 1974385)) (node (node (lf 3422724115) (lf 100067101294636) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849709) (lf 7010429357724455305228) (lf 132503030849709) (lf 132503030849709)) (lf 122610379350219) (lf 1121531563521802424)) (node (node (lf 828746454143238280) (lf 128657893703776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11946770586) (lf 6493929535256949604372) (lf 11946770586) (lf 11946770586)) (lf 15772475619) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 125358956118106) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276495052932) (lf 6494001593950499291158) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712081641) (lf 3277151))) (node (node (node (lf 10268778629) (lf 8265123213309972791320) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 8559964864919107715080) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 999900283755282474) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1085498367919390896)) (node (node (lf 83418980732527781374738436) (lf 9150638997438796218412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 8559964867118130970636) (lf 3691405347) (lf 3691405347)) (lf 1826911) (lf 140204243271870)) (node (node (lf 14698111123) (lf 139654620758136) (lf 14698111123) (lf 14698111123)) (node (lf 17114341567) (lf 1044916484389994516) (lf 17114341567) (lf 17114341567)) (lf 9003074085041039229124) (lf 3244331)) (node (node (lf 10773348923200854310916) (lf 128658296356966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516738) (lf 7969849206241004863510) (lf 119860593516738) (lf 119860593516738)) (lf 129207851638955) (lf 3342697))) (node (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (node (lf 1062944631225090188) (lf 1071931485487104008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973270551) (lf 999913478834339920) (lf 5973270551) (lf 5973270551)) (lf 1859763)) (node (node (lf 3691192343) (lf 125357211287616) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 6272640659568023879692) (lf 135802102669463) (lf 135802102669463)) (lf 1144037465621479582) (lf 3211529)) (node (node (lf 120956816408716) (lf 8265123229802647207990) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362477601) (lf 8781442893991406600212) (lf 4362477601) (lf 4362477601)) (lf 135805324288199) (lf 3227975)) (node (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1044936278955327514) (lf 6376005711) (lf 6376005711)) (lf 69826572574823) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 5460866824533992112136) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192783) (lf 7969759141945038684196) (lf 62128917192783) (lf 62128917192783)) (lf 131407411994831)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8781541966586139164680) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930329) (lf 8781650092559614853200) (lf 136904298930329) (lf 136904298930329)) (lf 17114783927)) (node (node (lf 48929945329673) (lf 131955623329876) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526425) (lf 8781541968785162420236) (lf 12953526425) (lf 12953526425)) (lf 123709958062288) (lf 3326229)) (node (node (lf 999903581552459926) (lf 9371900858127027437632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8338874188302428700867) (lf 101165136347158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1621361843598311524) (lf 3490133))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 675614713043927048) (lf 11745468587) (lf 11745468587)) (node (lf 745555) (lf 1044936279760633894) (lf 745555) (lf 745555)) (lf 62129454063665)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 7674512144379207122956) (lf 12953460909) (lf 12953460909)) (lf 122610245001371) (lf 1941725)) (node (node (lf 972878684850667656) (lf 128658162139236) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 368669) (lf 7674521155976508391444) (lf 368669) (lf 368669)) (lf 15772442787) (lf 3293473)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 8781397859094644441110) (lf 127007486173379) (lf 127007486173379)) (lf 61030076604459) (lf 3440993))) (node (node (node (lf 3020136461) (lf 8486511163792654336024) (lf 3020136461) (lf 3020136461)) (node (lf 3288702989) (lf 7010456377123196321800) (lf 3288702989) (lf 3288702989)) (node (lf 119311307530389) (lf 972881985465417790) (lf 119311307530389) (lf 119311307530389)) (lf 974931)) (node (node (lf 117108525670547) (lf 119858981978166) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 101164465258508) (lf 1466531) (lf 1466531)) (lf 69825498701855) (lf 3187075)) (node (node (lf 18143888236557) (lf 123157516910646) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 7453223277486374420500) (lf 12819292335) (lf 12819292335)) (lf 9003074085041038983332) (lf 3244337)) (node (node (lf 15369347237) (lf 131957099724906) (lf 15369347237) (lf 15369347237)) (node (lf 1053962173398212802) (lf 8781541974282720559126) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1062978719843958954) (lf 3457387))) (node (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 7305658325498614562824) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856315781190) (lf 1071975470918910040) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 2007269)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 8781397853597086302220) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3326217)) (node (node (lf 2214846491) (lf 9371954895824997842998) (lf 2214846491) (lf 2214846491)) (node (lf 12953567416) (lf 7453340371076686266388) (lf 12953567416) (lf 12953567416)) (lf 127008828350631) (lf 3195211)) (node (node (lf 11879637157) (lf 9150639022727563657306) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 101166478606368) (lf 7449731147) (lf 7449731147)) (lf 61030076833839) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 828759099600830600) (lf 5682263782215928414216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132506252353681) (lf 8560181053094384680996) (lf 132506252353681) (lf 132506252353681)) (lf 140203773452495)) (node (node (lf 14026940557) (lf 119858310889516) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 5534689831825006821388) (lf 62126769446959) (lf 62126769446959)) (lf 136354006204568) (lf 206716307161192)) (node (node (lf 101715094462613) (lf 125358956118106) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 8781587004781436207116) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7181475939) (lf 3293463)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 6272631657866327261206) (lf 55531042021381) (lf 55531042021381)) (lf 136904835916005) (lf 3490135))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 6493929528659879837704) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 7453376409769309945894) (lf 14295916691) (lf 14295916691)) (lf 132507192107185)) (node (node (lf 12013723795) (lf 125355869110316) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 8781316788803793485836) (lf 132504104607917) (lf 132504104607917)) (lf 990912328639266970) (lf 1720444884563640414)) (node (node (lf 10404368998033204142098) (lf 128658296356966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 69823350956063) (lf 8781325800401094754324) (lf 69823350956063) (lf 69823350956063)) (lf 1603338648727339044) (lf 3162407)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (node (lf 15436726471) (lf 7674638250666331865110) (lf 15436726471) (lf 15436726471)) (lf 1630361895557480490) (lf 3375461))) (node (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 8191047997842755108872) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 909835988728627270) (lf 119311307415701) (lf 119311307415701)) (lf 2023669)) (node (node (lf 702645114753925252) (lf 128655075131446) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 34638307581975) (lf 999876089398689804) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862875) (lf 3260675)) (node (node (lf 2214830101) (lf 131953610063926) (lf 2214830101) (lf 2214830101)) (node (lf 17114325151) (lf 828753600833699860) (lf 17114325151) (lf 17114325151)) (lf 57731273252903) (lf 3359031)) (node (node (lf 1324087980348203042) (lf 139654083887216) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436383245) (lf 8191327228716233981974) (lf 5436383245) (lf 5436383245)) (lf 15906726061) (lf 3309935))) (node (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 7969759126551875895304) (lf 4228243499) (lf 4228243499)) (node (lf 6510288981) (lf 8191246185913173721150) (lf 6510288981) (lf 6510288981)) (lf 8121147495)) (node (node (lf 100065759912082) (lf 1835104) (lf 100065759912082) (lf 100065759912082)) (node (lf 7010591510958326464662) (lf 7969759128750899150860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287299617) (lf 3260685)) (node (node (lf 2080595991) (lf 9372026953419035902006) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7453376399873705295892) (lf 4765294659) (lf 4765294659)) (lf 135805189808295) (lf 3440973)) (node (node (lf 12416589991) (lf 9372063007504822370404) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 114361557975072) (lf 14027448523) (lf 14027448523)) (lf 110621361578709332299202606) (lf 3187075))))) (node (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 15637733513) (lf 1103489669972656136) (lf 15637733513) (lf 15637733513)) (node (lf 14966972619) (lf 999907975236206624) (lf 14966972619) (lf 14966972619)) (lf 132507192090799)) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 972878683709308936) (lf 11879702699) (lf 11879702699)) (node (lf 8120901657) (lf 7969930296323065118788) (lf 8120901657) (lf 8120901657)) (lf 8523800631)) (node (node (lf 13745439023113) (lf 2031736) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8781442889593360089100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212121) (lf 3260687)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8191264177221939052564) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266164902) (lf 3260753))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432214152) (lf 7305577260705321746440) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1080987069898670224) (lf 855785095410728998) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9372026984762365821102)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 6272559594774731063308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1558297154224275530) (lf 136904835801273)) (node (node (lf 119307280490633) (lf 139652607492186) (lf 119307280490633) (lf 119307280490633)) (node (lf 12752142506) (lf 675621310113693716) (lf 12752142506) (lf 12752142506)) (lf 15772459235) (lf 3277083)) (node (node (lf 87046200935750735069642768) (lf 136353669906516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 116561454579844) (lf 8560027923010472411158) (lf 116561454579844) (lf 116561454579844)) (lf 136905372803301) (lf 3490139))) (node (node (node (lf 1188963496839159812) (lf 8855392002071987912728) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3288703019) (lf 7674521149379438624776) (lf 3288703019) (lf 3288703019)) (node (lf 46734814781461) (lf 7969786166841337839658) (lf 46734814781461) (lf 46734814781461)) (lf 132506789224625)) (node (node (lf 1220629) (lf 9150539918246993887276) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 6493929530858903093260) (lf 132504104607889) (lf 132504104607889)) (lf 15101305045) (lf 140204310257855)) (node (node (lf 10537361555) (lf 139653681234026) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 101165002129428) (lf 12953575607) (lf 12953575607)) (lf 130307766132933) (lf 3326247)) (node (node (lf 8338730055520019054755) (lf 131956697071716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7181393995) (lf 999900282413105174) (lf 7181393995) (lf 7181393995)) (lf 131407411962059) (lf 3457383))) (node (node (node (lf 253969) (lf 1277980) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 972852292208558088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 972888582535184458) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023635)) (node (node (lf 954848893111279748) (lf 116561118134336) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015777091735) (lf 7453223273088327909388) (lf 105015777091735) (lf 105015777091735)) (lf 140202699612319) (lf 3514795)) (node (node (lf 121506572181645) (lf 8486457137089800208438) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592305) (lf 7305703368091958116372) (lf 4362592305) (lf 4362592305)) (lf 135805726957799) (lf 3342661)) (node (node (lf 12282290339) (lf 8412724220483030745172) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 855785094605422618) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 134702523793446) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 1044957166320730144) (lf 16040845519) (lf 16040845519)) (lf 140203907735759)) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 7453376393276635529224) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 8560289160376162697290) (lf 136904298930389) (lf 136904298930389)) (lf 16712130791)) (node (node (lf 48929945346057) (lf 125358553464916) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 1044936278015803404) (lf 12416639129) (lf 12416639129)) (lf 1013431976714764496) (lf 3195157)) (node (node (lf 12819095703) (lf 139650862661696) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8560262109091584475156) (lf 15235342531) (lf 15235342531)) (lf 66528037642343) (lf 3391829))) (node (node (node (lf 9463472261) (lf 139648178307096) (lf 9463472261) (lf 9463472261)) (node (lf 1342130966160048171) (lf 8191020976244990836744) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 6107603027) (lf 936849888703545382) (lf 6107603027) (lf 6107603027)) (lf 62129856913489)) (node (node (lf 5570207763) (lf 7822239236948668891180) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 7231790286609372577804) (lf 12953460911) (lf 12953460911)) (lf 121510733373595) (lf 9187586568371679461560)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104465551409306) (lf 828744804740546580) (lf 104465551409306) (lf 104465551409306)) (lf 15504007363) (lf 3211553)) (node (node (lf 87046201075363972785569808) (lf 126458467762266) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125358554259588) (lf 828753600967917590) (lf 125358554259588) (lf 125358554259588)) (lf 1117024664621465828) (lf 3318163))) (node (node (node (lf 10268844169) (lf 8486484142194890063896) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 8781325793804024987656) (lf 3020251149) (lf 3020251149)) (node (lf 1531270608053633044) (lf 972878686393663536) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1085498367650955440)) (node (node (lf 10182981046450943836164) (lf 105565330604086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 8781325796003048243212) (lf 1499315) (lf 1499315)) (lf 6510338139) (lf 140204243140798)) (node (node (lf 981871590655615122) (lf 105565330604086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140200686117047) (lf 6125057704176870785044) (lf 140200686117047) (lf 140200686117047)) (lf 9003074085041039229092) (lf 3309867)) (node (node (lf 15369281699) (lf 131956831289446) (lf 15369281699) (lf 15369281699)) (node (lf 128656686538946) (lf 7453376400973216923670) (lf 128656686538946) (lf 128656686538946)) (lf 1071986469458690250) (lf 3359083))) (node (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 7969732104954111623176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5570617367) (lf 1071971072872398928) (lf 5570617367) (lf 5570617367)) (lf 1728691)) (node (node (lf 3691175955) (lf 126456722931776) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841255) (lf 6494001588452941152268) (lf 105015642841255) (lf 105015642841255)) (lf 9371954918371161129118) (lf 3227913)) (node (node (lf 990878240020267148) (lf 8412697182392592056374) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389105) (lf 855785094202769428) (lf 106115691389105) (lf 106115691389105)) (lf 128108608413863) (lf 3293511)) (node (node (lf 15503646887) (lf 9371981933915436531796) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 8191291202118238208026) (lf 7449747535) (lf 7449747535)) (lf 62129856897071) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (node (lf 15637881009) (lf 630578716770140168) (lf 15637881009) (lf 15637881009)) (node (lf 7584096337) (lf 7969786163542802956324) (lf 7584096337) (lf 7584096337)) (lf 131407411994799)) (node (node (lf 5436219409) (lf 105564659515436) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8191264170624869285896) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 8781695132953935151192) (lf 136354476007636) (lf 136354476007636)) (lf 16577781943)) (node (node (lf 48930482233353) (lf 136353669906516) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711688377) (lf 7969930265536739541004) (lf 16711688377) (lf 16711688377)) (lf 123709823844560) (lf 3162391)) (node (node (lf 35736342749213) (lf 9150566950839874437184) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 891795194289324054) (lf 1613893) (lf 1613893)) (lf 1621361844068098150) (lf 3359063))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 6051207670890045292552) (lf 11611234467) (lf 11611234467)) (node (lf 679955) (lf 1071957877524906022) (lf 679955) (lf 679955)) (lf 1657386792662138960)) (node (node (lf 12013707411) (lf 9371810775139363586092) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 7969660049559096819724) (lf 11879686289) (lf 11879686289)) (lf 999920078253867210) (lf 16376496348)) (node (node (lf 972878684850651272) (lf 131956697071716) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 7969669061156398088212) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3326241)) (node (node (lf 6644080675) (lf 139652607492186) (lf 6644080675) (lf 6644080675)) (node (lf 13826056386) (lf 6494019608349008805910) (lf 13826056386) (lf 13826056386)) (lf 58830516477995) (lf 3473761))) (node (node (node (lf 9887652997286160605188) (lf 8855446045267516456984) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3020201997) (lf 7305604282303086018568) (lf 3020201997) (lf 3020201997)) (node (lf 117112149942421) (lf 999903583229689918) (lf 117112149942421) (lf 117112149942421)) (lf 811091)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466515) (lf 891789696731185164) (lf 1466515) (lf 1466515)) (lf 8523604059) (lf 3195139)) (node (node (lf 2214830107) (lf 125356540198966) (lf 2214830107) (lf 2214830107)) (node (lf 12819292319) (lf 7674584206371291693076) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3260721)) (node (node (lf 15369281669) (lf 136355146301546) (lf 15369281669) (lf 15369281669)) (node (lf 5436432453) (lf 7674755344256643710998) (lf 5436432453) (lf 5436432453)) (lf 1071985919098699946) (lf 3506539))) (node (node (node (lf 1433745) (lf 136349911810076) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 8191102041038283653128) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856315781142) (lf 1044957171689521246) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 2007253)) (node (node (lf 100615985488019) (lf 139650862661696) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 6494019602851450667020) (lf 135802505322663) (lf 135802505322663)) (lf 53332690018385) (lf 3178765)) (node (node (lf 2214846487) (lf 9371981917422762115126) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 7453367392674450538516) (lf 12953567408) (lf 12953567408)) (lf 135805726941383) (lf 3342667)) (node (node (lf 12416508069) (lf 9371981940512506298464) (lf 12416508069) (lf 12416508069)) (node (lf 6375989319) (lf 104465953177632) (lf 6375989319) (lf 6375989319)) (lf 110621361578709332567834670) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 1245208) (lf 872488965) (lf 872488965)) (node (lf 1044936280432230564) (lf 666607513789169672) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 131956429430990) (lf 8560289139485441769508) (lf 131956429430990) (lf 131956429430990)) (lf 140203773452463)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 5682263784414951669772) (lf 62126769446957) (lf 62126769446957)) (lf 136354476007576) (lf 206716307161176)) (node (node (lf 119307280507029) (lf 126458467762266) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819259563) (lf 8560262104693537964044) (lf 12819259563) (lf 12819259563)) (lf 6778806339) (lf 3424537)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940565910645915652) (lf 6493992586751244533782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638257893) (lf 3359067))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 828744803935240200) (lf 15771984035) (lf 15771984035)) (node (lf 14698569923) (lf 8191246172719034187814) (lf 14698569923) (lf 14698569923)) (lf 132507192074449)) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 675616912067182604) (lf 132503030833297) (lf 132503030833297)) (lf 999919527894007962) (lf 1720444884563640382)) (node (node (lf 1270064574955225115) (lf 131956831289446) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 11732417495893667069982) (lf 828747003763834900) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1603336999258325028) (lf 3211559)) (node (node (lf 12013838499) (lf 131956428636256) (lf 12013838499) (lf 12013838499)) (node (lf 126457663250626) (lf 7969786155846221561878) (lf 126457663250626) (lf 126457663250626)) (lf 13355938164155175485482) (lf 3391845))) (node (node (node (lf 85771571798148) (lf 94568469331996) (lf 85771571798148) (lf 85771571798148)) (node (lf 130303739125925) (lf 747672307484590088) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406084) (lf 972886383511928902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007267)) (node (node (lf 7822122132367603810436) (lf 131953610063926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11437512784544503578662) (lf 6125057699778824273932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025195679) (lf 3293443)) (node (node (lf 2214830093) (lf 136351656640566) (lf 2214830093) (lf 2214830093)) (node (lf 140200551833775) (lf 7305658332095684329492) (lf 140200551833775) (lf 140200551833775)) (lf 61029808365639) (lf 3162431)) (node (node (lf 1324114368627269666) (lf 139654620758136) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 182524299526212) (lf 8560289131788860375062) (lf 182524299526212) (lf 182524299526212)) (lf 16175177957) (lf 3342703))) (node (node (node (lf 1695919) (lf 9371810766343270563868) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 7969786148149640167432) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 8560181067388035842110) (lf 8120901717) (lf 8120901717)) (lf 991351)) (node (node (lf 100066162573463) (lf 1867876) (lf 100066162573463) (lf 100066162573463)) (node (lf 9076653869361651925158) (lf 7305703363693911605260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457315920) (lf 3293453)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7674737328758622568468) (lf 5033730115) (lf 5033730115)) (lf 9076870068535266394310) (lf 3457357)) (node (node (lf 11879637129) (lf 9372026979807314968678) (lf 11879637129) (lf 11879637129)) (node (lf 14027448519) (lf 118759604551712) (lf 14027448519) (lf 14027448519)) (lf 110621361574202983892762670) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p31268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a3b3c7650ecd1ebe3d787dc8f5b1ebc3e547398fb61eb2399c7db0e651b5e3ff86d68dbb1ffc39c465b8fda196a006c6dd00191b6636c800c8daf1b5c00646d38da60032022c08d0089352e0588d4a9bef132c6874ded82ea37b2357c6730d5d153e33a854e8d5319cc35444618cee11822a6c6750a99155633a85548aa319d42a845538cea154a233c67708cd118e33b846288bf19dc22f44658cee1192355c6730d551ab633986ac9a071a3c6814df58716335a6f9c2991ae537c639881a49bdf04746f44d87822e069a022cd87008937b60558153027537ae299801a9bd302cc07e4de78bb219426acc27701260dac15047498e9208ca3a5cd590e9534960178d248773005c1dc4de58bba09aa3b1c6030da11d163d787628e531ca43a247778eca1dda390c7fd0e41378e04482530052015a36fc00d0dbe1d126f0c0a9020a03c26efc18d1ba90eb600c83ac9bbb03cc0624cbf806a32fa693c2930c5501ce03986331a4d34ae12980891a551c1e38380729bb70b7439e4dd98146375e1ff80809bab028c6e9c4010101374615780809b9f0ac404047138fb61c4a6e6c36b0349372e3b486ea9b931b846d74dc78e461daa6e2c30f05fd370e12182a08e331c640d64da78702369a39ec73d00e534b613d8d2c9b83028c6df47758ffe1dd26dfc28701011c0603987010ffa1bac02480031a5d0afe15f80809b7b0a240404dbb89ea10626dcc36b10f936de20084f29b6b0b7469e4db3881e13ca3a6c6ef0e9936c604783f10db536be1f48dad87020eca6d5c08f07ee157436d470b8e1601ca6d4c0730e021ff437580489b4f16d41e44da589f633326d1c6ef0f09368638080729a4f349c1534d9f85860dda697cd2f03bd1fa640087e90cb5367637787549b3702340254d99804601126cbc10b011a09d469e4d95804a011a6c9c36b054d357e27d84189a7b1c743d7874503ba001c0018d3c8e3b1bcc38e8d5e8e7b1cf40f14d3f80e634fc0d6474f8f5e1d3a6c8c0b31b15363e146862a9b1b01fc2134d8b832203ea3b8c7650ee136263b187298f5e1ca2381c70300e535160398d45027533360398419199a1c026c3cd6b034936160428057008e1bbc37d4d83886a133c25447198e321cc26c0c74f0f5e1bfa36fc7af0dbd35066a081aa8dcf1b9c3ca4d7f885214026bec67b0d3935ee40387a190021e823fac7f70fe91c2638480729af31e743dd880c8f1f20043c74cdd8b4619423a4c74919ba0a826bbc68509a61b026bac58d196d200e40288031a311c3e38787ff0dd935ce20180808dc702643714d71831e0b9c07c4d6f8ffa1d226b6c1b90ac207923a0c7ef0e8135ae39886ef8fde1bba6b4c74b1ab20a8a37cc7ff0df134a669482a29aab32a43de4d5183723584116873f0edb1ffc3a5473d9aaa1d02371c02f00b91b863b880730dc61c2a36ac73d0e8a1b5437086eb0ede3542382c70500e51b6e03987010e0a1b5436d86eb0eda35466a880489acf01cc1d987051acb1fbc3b64d638e8a1ebc3b74d618372077a6afc045000203c2152c2a500e5357602b82a11ab71be46acc7ff0ea5355e1fe80809aa7354c03947198fde1c626aac7ef0e09354e3838cd901e10a9638482a50eb31b843ac4d51800a0eca38bc7fd0e2d353e011808d0216353602287e580e61f9437547278fb61c9a69ccd390e79352e0be80f09a931ff439e4d4786120de2391c7ff0e451da63fe87689a8b1c8c3ff87029a871cb40d34d4180e634fe3f2872c8e371c6c3ed87429a7b03c40228d3b8e2e34e63fe86ea9a6f1cbc69ac7ff0e1d34ce37087449a63201c3e8c8010fa134be3a280730dc21c22696c1b903b934ae1508d2980e6349e3a887e58ffa1c02372c6e50fc9349604c80509a4719ec35f8d2199561a6a657c67b195d347e30486cc9a3b1e5434f86e78dce1fea374c6e91005346e0cf85009a3319ec36046e98dd21fc434f4d178d2219cc18686ac9a0719cc6814d158cf61a7a689c1bf0035344634386c08ebb20143ae4d0f81ae05aa686c673062e1ab23f5c7eb0cb51e463fb87909a171a343664d0989c233ea683c78d0f3f20143cf4d058f3e20143f84d038b421aa2680c78d0f2f20143cb4cff86520cac16a824099fb0ddc67dc2c70566020267cc68b090a33de076847699eb0a3c1204cf38cca197c24786a899e31af431b8803100a1f82677c69b19db13fc214c7f50fee1ed220fc41f00f210a216fc68706720b7a675c42d089533a60078017074d339e194832d037a3396148824099c70d341944cc987163322670c40507160f5266fc2a30e7a33763fe875099b701d403c84ea8ebf1ff43af4cd98fb61c6a0dfc1bf038219c266bc405076d33563248651051a334e20780808d5f1a3c357450389a2140a3d4c7fd0f511ac633986b099a319cc34686ac999f10042134ccd8ffa1e0a2d7c68d0d2616ba665c28d0c51332620283cc998f142435b4cc5870a32f2661c3ff09db0e0c1dc44e989da01f42744cc187fe0ee265fc0a100a132f61fe83cc99770ffc1db4cb98d02123434f4cb78d3a14f465ac7f30f7f20043df4cb3878e12aa658c57b193932be34e8cad8d7e32ae3f88ca9900a200a653c67f090e1a7a652c6670cc20c4c24a86ac9947030c0a74ca18d021a7a64fc43b087a006a64ec1c3051e07ca64dc4cf086a129a64cc4831305) (ReplayFast.packedGroup 6 0x1fec6504f8789a212a256dc15915b53e1601d80609f0719c40e2832c9f03326c24184cf0f421ecc2804f7f84e61c22212c0a308493df61f987d49ef70a040c387049ef3026c12d80609eef1a0c35f4f75998a12e422c850d09413dce20683bc9ee316444e749c78b1e16344e3480390061fc24ccc51d196d2336466833113313dbe21784a89edb26347b5c33111813da64c28997866222f24c9ccb50d39232e4658996918f231c19889929ecf147429f4f65993a08827b1c3d913230f5c55748c593220cc446248cb8662232a7b0cead0b753d7e31c8f5d8dca1fe26bdc7f30f1e11325eacd7b09512f4e5e98bd50ab62ec27adc24504553d662da8d689eaf09cc13a8aec9eab00f40714f538af607ca7a8c62f139d384e0168e128bf716d42fd4f4f85220202387c4490e1e011a7a6c0a901622a7a387c70f01991d363a6822a9e97010400d4f49836a09341154f478a5e3d1634b86709e8701e403b86c90c4d1d2e13982a10e9608aa7a0c273036a09141164f3f87f215641d94d5b9ab60a8a79ec633054d3cee0c480bb02013c162028f049e7316ec79bc33704520c9a79ac7a7101a1e943e785eb0b723cce32986bc9e63098c797c09b00c13cb61a382cf064d3c9679283789997103c6654f2b9e42134c3c68f2999521af2793c4950d613c9672285169e47146c29e4f21885a11f42264f1b885a3c6a78fc47d09a635dc2808f1d8f72203278dc47d1aee11343c888089e3313242884f17856a0de278ac3170d613c4e26386b681cf131c22f40e181ce003c0704f118bd61afa787c29106c53c3626d83ce9e1710e422f4f098bb21ada783c3190d593c161c583be9e07178c35b4f018a763bfe3e087d2875f177c32843a5874a004c1d74efd80763bee1c283a69df31aa4332854e9d6f169c75b4ef7898610e42304ef58f1e1efc29d865708953bce216878f08953bc621c84649ddf19d435b4eed8586192a775c2c306e13ba63c8844a9dcf1f3c2de4ee58cd6153c2a68041070e0e9a771c23906593b8629385ce9dbf198c35b4edd866e0ca276dc4c51da93b663e687789daf1ecc27f4ed5829212e2769c7fb0d3d3b462ee86b69d9f0b0c1bc4ecd8fe61a7a765c7b30f6a1e3c3fa844d0caa1a7a764c52b0a52006a763c439096d0afe15682be9d8b197435b4ec3810210742894ec18c22020275fc0d708c13af618a83789d7708e42e84eb9825205aa75bc5270a9d3ad611c83269d671dfc3d24eb1857a1932757c1bd04813ab63fa87d29d570ad41b94ea9882e0f82753c6c706513a966c18ea38f463a863fa869e9d3f100474ec41d01013a6e28e85bc9d3310bc2554e9787ea1f5274ac03b00bd3a4e1c08dcb8766372c0244e9182b6015a19fc27706d60cfa747c025011e0122746c52d0b9d3a2e13b836b1d131c243a2833e95b313240b84a65804a0ecc6e5804694332864532808515b12866046808714313a1e017805e994712cc6514e858c5e15642fc4e3b80ae38ec0d34e8386d605e40224e81861e0402719c5db1c6535a612281b51ad139ce07e8e73197539fe0c780fa9cfb143435b4deb8c86109a29ac5351bd539ee25184ea8aef100427845718ae215dc3384e79806e017a73bc6770d6d39d626586b69ce70b8c1768e71871e0e343384d4584fa3512737cd93074d39b613180609cd7183c3654e69899e069a733c1251b1539960d98d991a720772731c6650d5539860aa81a49cbf0fb43ea4e5d870632ea72dc18f010139660c880f89caf149c2a64e558bb2180c2e94e538c8a1ada728c085003e011a727c27f0e09393603f84209c9705fc09d4e4986c60b3c1964e4786960202722c28b03263752721c19319a5390630280809c7f02cc0804df3831e37ca71ec017076d38ee37c872e9c2b103c70a4e3985f20bc43384e3784ea156c31885f899a70a646694e3588160ef2719c5270ba938c629685849c5f063c716c0b301f538ae6b581a69c530e0c713c40b076d38563648e149b43024c0ad802704923682712c4fd034d388e1ff84209c430e0c1db4e1f8a961ada70ec383074d386e0ec8e1980320ea270bc6730d6d337e13a855b0c62337c0ef4d438faa350a70ac2990c51384e22480cc9c231c4c0064e0f831e03fa706c6c909e5382e37780489c1315241124e0780660142702c0b301f1380e28d8cb69c030a646ffc40d010135a61398d69045937f6364829906c537ee3ce865a9bf31e7c2534d4b8e2e352a6f0c6ef008d37261c183a89b5702740304749849209cc6ae80030e91368602b8d810459365e12281b50e91364e1c483870ce134ee0238d3b1a95358e3dc84fe9abf09d46a8c0890052094c6ae4d4f8216352a182c73f0eda08ca17ec2fd0cd20c1264ccd6307651d261398748900b00c4028480184ea36aa3ffc3f11b911ff60bb8d4e8fef0fb46af47ef84ee364a3f6cc9913191fae0bb8de08fcf05dc6cb47df87d60eca3eec27b1aa11f6e20b83de8fb31fdc3f5479b8fee1e6a38fc7f70e3d1f063fb87c08ef720043bd46d98fde1b623e4c7ef0f911cee3f7873a8e231fbc38847d58ffa3682369c7fd0da51eee3fe87d88ee71ff43b947b98f761ee23d3c7bb0f4d1e763dd879c8f2b1eec3ca47818f761e023e7c7e70fa91f1e3f387c68eff1f9c3bf47c38fce1f0a3e6c8050f9d1d963b287de8f971d943e6478b8eca)) (q (ReplayFast.packedGroup 6 0x348a883c875066623ca882cd77128d440e3e7880b0d7d3c7e49688731226251c78d815d1e3d440643c833311ed43fe2f68f76a1fb21b419988eaa1f73b1436750f983aa154a756cead1f7d43de0ea8554a1eb3bfc29e50f38b222232878c86721df0ccc47250ed8fe61a6a875c8ed066621ba874c8690666239a873c873066623c2872c1a3101d438e149864aa1c31a3436750df816a039286ec31b09313ba62168ee90fa5436e1498626a1b319ec34088e2a1af14fc65088e299bb337431550d58912241a71dc0871c75434e0c881009ce704947394d4582fe35126aec0891ab93f162c68fc4a097024c8254f3d812e3cf26c3c08d1b0d3cae3428f2a868b09f41a24e8587f23a126d0c2731b411d260448748a1a3028440247ff81221ffa82fc5dd20bd40ee055903a8caf17ac32b50cf83023f627b8c58d1ee134062168d009d23009c74847f7812a1fda3f7c0930fdd369e1f88da69adb09fc6b650b7898a42da84fc4c3213d41960c69064a19b06348274fa986323ea27f6c0bb1fd93c8e2c58f229ea70a5c7a950cb867234426fec1931bf93ade2ef8eb69cdb02747364ee18bb63b82651c18d19453bc602f803b1de143262f085d9218e432403c806300c242d400983d2a19317842ec90c707a20f3c85a801300c9431e85790bf00c1431601c81d8a1870f441e78439070a119276ac3d1079e0e4476a50c1842a086c32750bf8022004c85ec24100fe0f3a85dc6b50d961b443338323097142e62b086d4a16f052425d50b58d6a42ce0a490b1897219bc1964ef1802600dc77883d2a15f01dc03c824100320f3a856c40f21570a4c04050a9866e0dda853c41709fd42963348326a1470a6c1bb50a18fea1a7284fc14920d1427635a8512a13719a467150998b3a1aac2c0857f081638840fb8550a12f0b3c17f509586361ac2849cea31935372e6e581e0a123149c2ed854ea11f042c2c3508d811e1b52845c0ff1c7e04da844c09d00c5421e1228d58a10b102414985cb0c491b566e586d489df103c0c986c909dd07960dc81e4a10700f40724be387363d9a56dc33511512b4e5698adb17c542065978a86a0ff131c230507d8d1219fc3428a00947f2cbc51f8b2f021a298283dc0a30a2941e683b89d30bd2276283bc5ed0bd6273283ac32d04b2339a839c58b0b2227424e3c9c9138e27126c2c01f1b09334e04c8cd2a0e3048c692506f83660a040ee4e8781323a1a836c0310166046c06f506b898241a621c84b88a6314c400d4d218cf6348435e50678ad23f9267ac1c319e9419620384b509dd418e2649020a0c3063c1b14623837607ca310c62100fe188a82fc23904d1333613b80970c6a33324f6c481090a121c4f6505d806a01427e2c67d0a363f1434e4fe98ac23fa2825c15b2095416e2528a44a0b310bc22550578dd21af282ac15d034d414e39f81dea0a306b419981a69cf7142c73d5047842e411a827c4b5029d3dfe27a84208e9f1d1419f422b84561d3c7bf4c69888619c2569c15b02a62b4a626cc7918d216d4626504d998a3bdc1d3504b84a6015a824c3310545411e104854ea08b11141d350438306161a820c445019940fe0cb82a09da711d43ce8ed2a06305dc04690309bc33784398503d83721b5a81dc02702b2033281cc7110e4940de3358464a06b04a4071503385ba1f9a818c10b205f38ac023502d8a4a1532815c5ed06723dda814c10b1691409e33f869ea04b06e46974d6184f63582811c8031af940862f086b6a03f1a34354501d862a037280dc6130d9940667158d98a02f142c2105015896a3f826dac5250a9d1dd63ba873e8b0f0a046da45838b0e19942c150139f8a1a82808c67b0d79403e0d98ff0a01b130c35b500b8f721402804c5d9079d401e1888ffa9b97002c0018dcaa00b1a3435550038bbe1532800c2bd06f13ffe348830d0d5529961be8a649ffb0cdc1834f29950e043451f4b47820a28fa597cb47021604445974b47968e041c5ca47b19e521ec26b1c6c11ac620327fdc6910d553fe61a683769fef131435b4ff5859e0c1a7f9c5250b0917362e585cd0afd0cfe0bc833e9fe309d469746d58daa077a7f7c2cf06513fb60c4812301f53fae0d98fe98506077a7f3c0130032327c2314fe5881a0efa7f1c07900ee1b243154fe1870a0f327efc0ab02b204f27eec6950d993f6e13c80890e093f6625281409faf06143844fd5872619c27e9c4b51991079613d81e49fa300fc1d44fcf817e04027e6c4090b8e0e4c1e74fcb8f9e1e9208ec11d01f53f2618483749f8f209443780c9121d3f163f987bf0a753f0e3048fc18d261b2a7dfc67d0d353ef628e853a9f771324289465789a23eec32b86550b7234c435e4fbb89a23cd47d8453f8cf61a6a223c657088e14fa7dcc3170d553ede35a8fb582da05ac01b80609f671e043e24efb8a9e15340208efa9e03147478085b89f6313442534faf86e63eb614d86389f57308461685b5186d3ea624986ac9f4f1e5c23b4d1f8d26347a7d2c68f0d552f1e0768bc69f4732a435f4fa187363e7e32d8f9d8f2a112a7cdc3c719353e6616186509f2f179c35f4b3f968e2cfc0aa8aaa8ba717642e94f958bfa1ebc3844f938a3a14f27c8c3c70b713e3e1e384a69a031a2c0768481019211dc680844c9f1b10e425e45658aca19c27c5c01f1d270fc47494f898f2a) (ReplayFast.packedGroup 6 0xc3467a82fea32705842f091a50bbe0f048cf91a107361e0474d824f0496464a3c0c39b0f01467e8cf8160a34f134c35e51a58d6a3b0c85a51a3866a21c28d0c33510dd467e2f088989aeb146c33e8d74a33b07f4355519b8b5219426c7cd8f0ca1464619888f0a3030cc444c516f8b421aaa87dc293064d373e1628dce9f671a442d683110d550ab634686ca82c30ab40b08fb322de43ec8bfc85d066221928b7c4c51d8a3b527d9c2ad1f660582895c4130bce19227d9d0fb21791f5e33e9180889f22848bf88a282c3113c859816110d2058415687d69e3f104c2f3864c9dff00e40324161889e42cc156816122e60f0443c885d10e63bfc33a918b079e01fc1fe84091e3e21c42f987790f9e202c7bb833719fe12bc35b4eff878221cc76cc86f0736147419888651dfe16241618eed0ca2179c20985b91db20f7a77fc86f0736147477f853b049e3eca859c4c5216505861568161217d3f561c88fd4a2530b0c8914f998b4e192278fc59b230a160c0fa864e82c3113c156816123160f3c78f840907fa19242d38ada9e3f0cd48c583cf08120ff44558eef098212bc324889f065616242cd8489066e44ac4514a0d87fa10243bec5a90c911de629185f30b7105862279173055a0f040b08779095e0cac19683370cda0b3c78f851d066a2b6c45588950d0e28342f385f32272228a3bcc161055a385c56d4161889e0ab41e0877d098212bc1958337217a3c7c28e839b066a22ac44f867b0ef212241ef8161232e104c40385891f2e19223bec44f055a0f0485e86b70cc60c9c78f851d066e0e6c19a88ab0ef20f8c0af877c941b1afc69885b88efb0e9450647798cf61df43bc87c1195214ec35f85890bce3bb278fc33511413b0e8639128889f113c47c47d7866a226a227c2ad1e3e3b0c11483c1089e442c439910b10ba21bc1cd8e9b0f031f4c3eb87c10f022f8c12b83e2889f113c1568f1f1d8608a41e08f99217f0cd44524f99866a22841cd8e9b0fa61f5c3e087811f7a0f7c2c484131f31113e85f82ad218e113c43284c5225305240b6444fa17e0ab478f8ec3218e08a41e0844f21fb0cc4452444f8662228442e839b1d3613140a4816f0fa612e406387910856113a874c3fd081216b432450bf855a42f61998335112d3c7e00a801721793b0e85f918b003607140de83a70aa5337601c805e855b442c78f82ad1d86385c257832b065a0b3c8748cdd225e0afc040826b013a16b43284cdd855a33741b150e980ea01f41e7801300be45ba761cec3221643f487d90e8a1fb3b0c8858f1f19ba43a2761cf1f22160ab487e90a506ba3b0c8948fc32336464443b4ec389823b147615129a1fa3c7c87d8fc30666466c7dfc8f511d623b44778489073616348948fbea33316347df50fda1fa442c78f8cdd21cd43f687e910b1e3e467443691830cea21dc23f9198a33b442c78f8cdd21dd43f68858f1f19ba13d48cd90fc855b01dc03f82ad079e09ac009805e99bb0af4891826904d600e402f8077013a33728cdc2b922e143f688590fd2216439c88591451e3e442c24490ef233321bc43c851d0736465c2c482b904d209ac32881d3013a017a8cbc53b196a14fa8cac79508a1464e5f18fb39f660f8a8c8c86f22fe21c278fcf1f0572448c1e7918f872616a477d518d844e3a1c137518b87260e148c4c5a90a994616292859b0a9d460e26086b6a2470ff489151798882053425c4447888e112a78fd1791e3e43ee1a690fb0d9e12bc84d4f1fa2f223fc47c910b230621cc4a39185128a385c26082bd06ee0cdc78f518787fa0f3a8c2c39b0cf611fc1e08ecd02c31dec3c78160a3070af411483c11d361f4c3eb87c10f020e6c5f183e30392014c13751818b1a1a728bfc39b1f8945f61ac86950d9d44e62d09138a2f70ae43285179a21643c28bbc39b19d53bfe437839b1dfd0586228816107c545d61678f46a2e70e2c20283cea21713140a4910aa2e3075413450f9870a43e2724c14f1c91429685286cea2df0ae41354cdd99ba3ac28b6cc9f08be11841c2916b81aa006a691c93f1a4545a62c88904a2cf20bc65c88e2a2cb162415c864ea2c701f41b14d218bd6135c690516180260e148b04ea18cf63a828b0c45f08ca124c05a80dc9daf1e8476b515f827205b28aec2b904dd456e4a491411261456634383390d7d3b9e49c894d1dce24c28abc4130c6d45563ca87c4a2a70e4c1c2854ca2a307140de854ea29f19ec244914d9d4644c28a5c871066623ba8a4c1890176053a8a3c5910c71451643b833311e9450e09c8fef868e3fba850d0a10fa54506492865712993b9e7739130a27f1fcc350513d866e04e419450f78b5643da816c59d205944ee34185ed0d7944e6347857ea26f239419c88d0a26b0c641ba513381da2f2a49fc5eb0be624fa898c42f1f6134162178fb10cf63412897c68d1cd5341e2178e991a0e112a77fc51d1dfe14ea762cec51cd544b619b9022a25717cc69151299dea1fca1d5c0410755449e1ac8feea24b19a41944d059a0a1a72773c51d1dce1e92891c4090c99448668e8450a23f1224228511da11604d288dc2bb04dd4466282911788521a8277fceff0b79200e401869e8b7f148c2f985bea22b17ac2c88d20a22706f42a951118cfe1a6a887c2b504dd41de83b89d4a21b167c2a7510b8972198435b51098bd6))) (q (q (ReplayFast.packedGroup 6 0x4c1c8801907fa10247cc90e90bc2076403f839319c244e484981f3225e42841e08779121223ec26885bf15c9168621481610cee130c8d581610986427c2148439097245848b983cf07fa102475685a10d1e160c8ce864e9d5b058421c84c3097210a484f9161079e0ff42048f991fa2124c03c90e90bc23bc41e08ead061a10e426184b9029645e407d909f121223f44338f811146236c4138055033e03b455f4f8189a616fa756c1610852130c84f8439097245841e790e90bc23cb23bcc93311d6235c3bc892a91db0c1c84b831301f51de619c8778885310a448348b383fe160a214d1b302c20f441fe840908523f0c73586d10cd20d348de83d30026005c00c83d10cee0f04459851d11da132c8b686b708f61784572858d23321fcc8c787bf0f421f4429e8e9b0496326c44e48ed80fa0f040a7832d04523a6c8a587d30fea1f5a459c385072219dc1e088b30996119435b80d70bbe2094494891d11da068c7c048b3870a0e4c00b807d029e3cb42f0832d224609642a990ea885346cc1e983850722004c00c83d107fa058421491bd1d5a0f4403f83d3003210241fe8eb10726005c03e8ce10782053c67f8ee7066e22cc3bc90efa346228a459c8ab066a21e2214d1b307a20ff40b091bd23660f4c1c28391002600640b08677085222cc756c4cb22da392623280d7093d22ce1e983930722005c1e8840900fa01fc67083c1029e440475691bb229510a645991b307a60e141c98391002600640b08e49099645b4232847b01ae43bc8e0891d11da24a441284d10346140421491b6a38317848c450ef8bc2462449d4e49a3660f441e98017116601f403f8e4907a60e141c983d108120ff487585e10aa6096432648b3a3660f4c1c983910026005c00c83d1081201f403f8ce102c219dc1e090c904823da48e084cb22da11ec8b288b321de2b928e0c07d00fe39228dfccf5064d3b9e7738ce5865a339419451bd898e144a8ddd17506c6449460d51b78cf6120c34f51b58cda0c9a6bfcd7f0d3d46ce0b0909f10ce058426186770d6e17848c5c335113145fe65a869a9fa3130c21c845f1dee0e147e8514d8a56073c2a7513d8bbe14942cd854ca2630b3c1aa8326a25319dc2f0900ca22744f468c50c98bbe462a850c5ad062e0b0c10f47798be61de46988f769f33177c7cc50938ce60b3c34886709f7f444c1204f9d810209041a583269d6317847584ec586c60c9a756c67b0b1a42843bc432f859e0cba4c9c9931f792836241909291671de42c68eac90e70cc444d416182c223e22dfc7791a6244a2227d191114905862df887302c22834459844e941b058489783d090e705841a690c90da11f167de877f9f3a1f12227c16110e63b642df83d107a601fc00c877f048239ac3348fc30782113c76286b50a1e0cb423d8139066223b450688e89d8b3cb42648ec48eff05843bf83d090e73efc43950c988120f427dfc1611167177c4594f2da17a45fa439c5bf1f8605841e88409225e1b441a68872941b0e6c683487387a23efc3bf8331089d1dfe2f08a0c8b7f1dfc0b083d107fa1ad428985bf12051f363d7876e8b7f05843bf83d307260f442048ce110e644e42f0807f003209042ef83fd078224242df8f2d0f9916fe8d785bf15cb23bc19888a290e7240c1e081610efe178486485df07a60e14009801903b22b9443950efa2ea0d8c1938ee78cd2306e2d1857e95cb43bc57289311152249477384d10736092c60d4ae5a2620e6c3c08e9b0496093c5724f2d8b123cb2898c89f236e2272877d1b5127121ce1e0894d127624cc455892707361224217844b0f021e4c74d87c304962f8a3bfc161229a43bc3bf91b302c23b647dd8872a22714ac8894d058cf644c426884891a0a1e9c3d08589101a1ecc895c6bd225613fa8d9c1610efe0f044a38921128a453c496477f8efe05848a6d0e907a116fe21785230be61a0c3bc85bf0fa6201c3ec914d0d7d1f3648488ff0f9a1ef48d2c39b1f791f363cf87cd23491dfe0b088b30efd3b661fe83d08eff46cc3bf90ef02c20f041e883fd1f763b6442e51b382c20f44506c2b9224516fe291842f0f421f443f48e99141a16fa8c7d1b311d544a62f986830d791dfe3bf8161231e0f4a3bfc16122521dfa766c7e91d9946e61cd8ef4a36f10bc28e867b226213443d187a50f4e1f643e7880d05963a6c79b8d18a36b24748a789288eff1dfc0b083c122ca46bc47291b3229e3daa8d9c331113d46be4749197866222728b2c8ab066223da8a6c33705960c9a3bfd1af02c20f041e883fd0812453449c8925126210bc86a877ea29b23f4244914d0a3a0e6c8b29196a29b122433d914d123946be0b083c11276249c4a68933085e12243bfc39b08961e4c3e1877f0f9e2f8c1f18e9b0392014c114826c941b08a48d748b3a31628341ea481b916603b440d51b188121922877c161225243ba8d7c13905960cb2894d12907a139260a78e48a34b1de448f913112553926724832aa17f11c455c50bb8826193a0b0c1610bc2469485f886991360cd443450b58d6a42d476a8409217523d619888f4a35b0cc4476444f889e22a28d5c68d21c244bc36583cf1f9a0e4425c83210ce146a61148e9aa3270d3485250bf82c217848d2919310e6178485f519f8f5a1dba8cad1950f893cb6161864e861b0b3c79683470d22) (ReplayFast.packedGroup 6 0x1a3c89e918524421aaa914c4171315489e20b89a482df00ec0b7522586361aaa911c5eb22b148860208525074e0e0c0fb8584a43f19a4355521399ea0b9419351c39e1e01d47db4f0f865a3c3c19450b5853e18e27dfc011002a470a47ac5ab1f7122a625581491f7e22a490f91ed11e93efe1f084ab0292485c2629213243e47b48e284891f7e13344a4841709fe1ecc216878f220211327dfc149098a12e425d866f216a3efa90fc4ab1d87052426286751d861adc8ce8fb7243b01e4278521387c227b42558149231e47b490988090fea3fbc65088d6a42712ac90b892f125a3b0c9098932a43717ac34386bca3db0d348f6521986c633fa90bc4c52345485620383ce9f7f0cb419482911f7d3b0e0a484c51d8612ea909c4cd2399384619b8d9e859b0b3470880caa42347248b2520f837a479a903c5250aa147a62ef91849d470d349054d058bbe1552255c90707c2482447e89ed240e23ec2178d051132240c46883c70d020cc44728ea3095534164848903078e195c48285df1a0912ae25391e90955483665088d2a4170c541ba4d1d8d02347482c400d82761c9c0064ced99da1a7a904d1d3240b0c24902520787c223e2902c34706e9480e20b91ff8bd618da7dfcfbf048247f60088019074d45468a88240a3e700d41104f458cea14947a2514f878e453a7c3c42f1f0d472e2d481d70aa93d867b0869ca38b21cc47351c381c605aa756c67d128127b6756847d0906269a11dc1c704760202424cead08fa120c4f688489d5b267423f89c099cf0edc2c14c9381f60bf2636c52b039e154a1f0c4cb19ce0f841d083a30cea31b434686b70a8e470c8e591fc98db0f842658ce7238a107c8ff83a3074213a47568905162e105c8f98f351926114c8fe91cb0d4a31b28f9c4cb01ae124c6fb81711f0a02648f9813706263cea673c3e1099647fc8d18ce711f947fe2658439213e052425e91e3880e473a673c42b19cd3b5e4a384d1124110ae24189068823120c49243e1882210ac26591a30d1a3b5c21c909f0292117c26684bd23c611ec1e088fd1292105c27f87b30ef60f84029816c9daf1044265842b0ef247dc8d188fd23ca3cd476b51e58d1a0d348eb8d0b081e47942754ed7920a105c8d784cf1dae13fc1e387b50f3647e28eec3d11c93101c20482ac8857132c21584391c9110ae26591dd085639228fcc82911ba444421a8cf8a3d304e48ff51dd899611ec23380d723ab32cc4988485105910ae2658411234647548c789490856113a8eac667069a47748eb51d39132458619888e4a2b70cc444a5111899e2482208c4cb23a610427cec40709e134862c2857f03da189a208c4110ef2132c8e28ead1a423cd6242881e9a43104426591c51d5a339e482842b12052c5e26984cf124d10ae8f488fa8823132c20880d71a42104406b84cb23aa104406b91ab22b632cc2158ce7027216241948337162d3ab648d892d126624bc1e391609a4319bc8ea4ce78cd610ac2a8813919cd32ce24191f8962f456c69091110fe61fc43d08ca9220a2c5c8848f9b124d2c5e6bb894a9293229c19888f28857104422a866f0cd610ac8d58cb31292120c79a8b17222216247564b1799661fcc3fc92070f421b9419b92031f3a0ca420b8163162e15448a0c37504120dda58bccb31292120c2c4863b083e095458b4f35a35610ac65989490cd648147564cb3923624b4499892f19660f1c26b8f349967246c659892c8823132c233849f0996119421d866f0cd646ac274841f1dde45040b884110aa200e47988ebc88230f4c2cf8410a40f1fc465487f30f42360c6bb89269f3b360c49144118c420eec208831506ea0de41a48f31013600447ce5141899646ac232866b1bee04e4215846708f6481c756cead0aa125264a48945124a0f1c8a04ead83ae3ab2903d20522b7251449283c722b548162c49205227d348648d892d126624c4690892ea40b1e84901833111e232cc4745203914a32cc44e5201a3ea0ca28ffc4cd213547f68fa801b23f7051c67251f7a24e051c8fb51f9890e20d28fbd12723be050c07d51f585aa0b5c00d51f382e2026409751f18656431e863816ca3df132c72451ed865219a48f1509ba136475a8f5c34d06e93926724845ea3d3105c1e38ed6a3cf0a1c12051e5831a46728f1c34d19fe0cac8f0c2930d99477e16783590d2a46fc18351dd8cde199c194818d23b713ac20786cca3b3033469b81a6a3af0d3436751d5893e117a8e9c439213e05248e8c4bd080e467427851898bbe46228e7c385079d47362f59010a39719d416a852b0ce147261e386568ef3132c3bc4ed7899e3b5c64d4f77882e26ca4eac41713a93ce629185f31e723dda8e3c69703de14942cf8580a38b177c70b51c38cce114c35451c1868e0b3c1839097061603ea8ddcf5f1af946de2c28581236710341db51ab8996468e2ef8eeea33b01ec0c98cfea2c310d426b8f35094d23b634882cf064e0ca467a8143028e23b23bcc4930ef144e62d28fa4a25f16943575101818e05aa875c2cf06b20c9a859c3930a993b0e2628ec3216543a62d59004a1430e141e94f8188ea3bc63cd87a292f719ec340897a9d5b073c64f416182c2240a3bcc0d708cd16862f3864a88530a0c697416182c210a42d084c7091e143c1fe8ed9079e10e41c280e68b43168421483d107a6)) (q (ReplayFast.packedGroup 6 0x283265cc82b086a32e2759ccf90cc223647598be31fdd3ace67c866111b219fc7598ea511c53ace46c867f19f219842678bd51d4b35dc6714bd5905e459c21a8bd492631fc46548e111a311ba633089310dd22362750c78f22551ba633d86e89aef04e47524cf999f2113a698c67b100533e63308bb311b11ba63748d77066e0ca45f1c139127122562658895099e10d465089390fe204e43cb8cf91a1e20525d9c67f1419095e44e82570a7e46e43f942578cf616242c8892305860e6c34f87f30fe21efc3bd8ca917c61afc12b85e721760f92330c6610d8e23ea4b7c3091dd519864b788fb02920ca419680ef23a2198491b48099aee3a84404496f92de2eca67ecfa70fe12ece5d991af0d7205242628329066e33f444d910124a133f60a48329066e13141988f1b11cd2ece498896f8d8e46ba3bcc3590d2a1de2363c149065219dc21c909f23a21b1c7c14939890648d2498c0ef121123a618a8ece91b30c3448348d781de208e33791d081df0f840778929104603bc1f088d723da04e40a488d911d23d9c46b492d8c1e33f2474c48911d248d44b748e98d023a9448e48d987c203bc48748d781de0f8445083e101de46b2411c0ef061a0f8449c47f5812e1d2a3f0c489113a225465087f30f1e31e2123c591048d0b6e19888e8859b18247e1864b1c8a1922123c2470fc61efc3e88f9304964952115c273045503be166842d1a6247b40a48f6701de1fd423f867f1e7604e41a6830d125a246c46b851d2416126c41180ed194e2f343f087f3099a1fa485282db19ea2eca3fac30d12610b3648680ef9a621fd40778f6723da052409c867f05990e6611485e70b750b362448ea511aa10b42448eb3194103be3fa8d311ece47b40a48139061a0544492894511c2435421684cf1b06147434588d91ede1f843d18399073a03bc3c887d9059a3c823facd3123da052409c87f51e6d3d9e1a6869523ee0c2c3bc47f5921610d4267867f0906360c3f087a301d21fd48ef920c9e6f0c3448b4d319a62463a799c68b1f3d34c68e288e51a6243f433f8f330662283444e4f33891205248938331112a32842168eb38fe637e63c7839b089534c6472830d1ed532d634d8cb51f2528361e38a0c997332e45eaccf90f2e1fc246cc68b01da493a457c5e50d6d227e19888ae90531a3c8b747e1a49a12a21efceb307bd1ef66fc87bc86331a2c91e430d861a0c641f089288f4b3e8c3f0430d86320c344964781866e2f523bcc2cf237e425a186d253063234c48f284e91266246c4148161061a10d426b8781078e1e943bc92428f03227c48683c70736129c3c087a31d361f041258f6690530c3448d889f125e3ccc26b85eb049620a446c4f33925e135c46c88070f7e4844791892a97ab1a1421a84d717aa1b02698c319231d2f7600a91fa91b3235c499921b125d20a669892548f4b132c7d445bf827205aa2dec5ad1f710c662df922d07c216f449d86851e6e134c48e87a506320dd419b86c1100e1e847cd89348f4b0c3449a88d9104a10d467c87990f420f1c7d845bd8b7e0c349168f3709d243d42de87a510520c641ba83371aee201c3c787a117ba132c489847d18f30e6c82c4829861a1de491588288f4b0c342de922b18f11de679d80fd002a0b5c67245bd928e3ccc28e88ab078e326c3d187a50f821f3c2de824b1ece2f8c1cb877912313cce21a83c7244248fa5eecd830272343c799482989a21a144a188dd23f220a43ce879b090a03b440687b517ba13fc88286bd0c5e0cdc5ef86a706e931e626883172422188449f8c78a4230c5c89c51979aaa3e4a7d4cfa90cce495a87acf3711f542be485847d22ed3cde2df922d0ce6052426291d10d6e19bc1968329069642ba799c9131e37440478d49499e6616ea2dfc5bf11470f847b445bfa45a43d48cb8f3724b21344198844f12920f1c2df8c9b11461e9c3d08d03101a1ecc23d8d7706d2140279bc8f7089e14741e38685086a326c3d187a50f4e1f643e7880d059616f479b8d76a32f494c8d750f5a45a494c87a9197066248444525197a45a494c8cb90f591d2484447846c38fc6201c31c83670d85091e28e8639048e094487a9254a4b30cc445547b18f62140292bc0d709261182881d10324ab14742dd5253a45a13140a491d10cde3394196801109764674278807900c205b27c1cf8319c912ee262814909754746262814923a23b6a928cf1b1155493e2678d83249b3bc423b524b880e13aa74cce991f973f2c2dc44438032110a916d1d323da05248f24f6fa45a3dba7c6c4cb02923e32924c31b200946a61e3839b20b2341c3c981390f9e46a41965247899e1402922ce71077d1f161cd87c4a48724cc46b882301da135c5ec524182d605b401b80e2a47f20bc4718b1719f148f62168f9ea477121441850c79b5605b2761c481106912ee86384ba87c30f847619239829247b48e94cad995a1a7a91bc4c502920d2c35b90af9f6e01e485784f1216d48d633f8ea4915301f421043e187c222a48f291d2a133149484c52338bce133415652318286103c27552219de2326a895c7b3100e44aa255c40707a10f861f084aa932b17ac8dd48c991920cc44ca43e18b560f8447e88fb1212240c26883c70cae16fc4829221120148be24c86b0a45b1e8c3c89058a2571a14269912aa4570c5c76752218bbe) (ReplayFast.packedGroup 6 0x52425e46e984a63612363c00d0872052467280190992427c78684bc8857052400684c902da1b1c67f4411872a47d21cec38307750c6628e85b885b71a1475241c5838a240a12bc4d7073908ee00684c90476198c33487a70d6d071628e800d23a60c6426481c50cde0b2c331866905ae0b3c35b86e90f4e104416d8257115619ec3ca88ba84af10ac217851d04ae10bc28e87a311c510ae215892685b70b5c26486630d6e19a43d382da8dd3003426481c50cc622ba12bc67b1d9907168e98319038a08ec3c08bdd001a0b6c8d48257124d0b6e48c867b0c5a132437492410586050c1bb869f066e0d243f88ca90d8213341f08fba848f0d1c6cf423b8fb2197416d41c58632071444c8909048e24120e2c00d23a60c641ae834d064e0ddc1148cf5050e090481381c5037a1fcc3e892550bce1b4427082c104751e060a487808fb30034264835d069a0ddc7298d091f751f1619b90a28f471a047d0479181da2f1226fc28b06c50e7621a8cf686330034264839d0cde0b2c331866905ae0b3c18c87910d6e3db43d38917082225144708925129a0e6c28e842f0d0e3e7a208c4c902923b6c26f84db1f6e4904208841d0f451e9e1a683770c7a1b323c8c39d0cc6003426488ae8d8f01dc0304319801a132470b85e52456113c00684c91c2e179418c86c7059e0b2c28e91c5235e10bc3c886851f411e46471839b1e651b1e167866f001a052476d84df243201dc7db4319859e0b5c165800d09920c6448988dd073610b43458f9f0a3624f46818d1f092a0c8492043198cde198416782cb0a3a23e418c842f0f8a162480f851d09920b5c24a924102720c8468585e7078e3a6218cc8d507360c62330c4dd1db512ee2d686a8873b0e7433084bb0f221b1c3d38a0313ea10b41cd84d708961e343cf84a902721e023d3d1a912491e8e75c85168d8f00341ce8661097613240a486c68f230e7433089168f03003426486c799ca0cb40b5816d00223de46d583790a2e04a47df44bb918e12ec46591a9119912ee0a486c71e1e0034264814919ca00440b5832d19ea00647df84bb09b6431c28b83cf023e04a425e866706051b1e00684c900fa137c76a90b68cc300342648e170bca48ac330813902921b1c49088c5128e10bc26b84a90f461e4463c46c78cc205248d7866102721b1c8d487a70f0223b23d3c4d7086a239c25487a7101a432c44f46c7a3522322330c00d0992385c672832d238607148498ca51f7d196e0a1919c8b7f127428845b78d0a35e435e45b380f213ca290c4951e0d0f8620d8e9c86bb0d740a1832886b70d6c30886cc873b00345ee84c9073a47b41a6837702860c9c143824100223de40b883e10cba1adc2f2863d19f6147e27086d087c30d341938377050e0dd48eb8dd5206a145a1cec39d07c222948d488b887c3113c8d4833111cd0e7691c91ae81df0d6c8f08326801b00341f089b907c200340778934861b45cc69040ef87c20c340778669059619bc46c800d1dd63cdc241891d127619ec269869f086a1fcc3f887a10fa21fa46548c9b0b6e16cc4a440ef87c203bc18686c711b20034241891d0cfe2834267843519f224ea077c00d07c20e7446c80ef090624ec269891d0cf6243c2168cf8873b0f8400680ef02921314194833712763c6c487430d801a228a16dc34d23da1b340a1892c801b23f418682db001a120c4eb400d801a0b6c330830d128a22941ce833111e2248416788dd0d02132c5f180d71aee05aa1cec66110460b6c33088a50cd20e741988f3711e10e76452814923da4642006c2db11b200342448912801b198416788d905b603bc4bd82cb02a2251c4528913066223c42df89211dae10bc32d894321ae1fcc3f8878f0f421fa477a8ca9089a3e1c28f8521073a3464055817f0019196e16d85bf12422364452833117c623c22dfc8d70cc110ae123890b1246095e7088256882333ec1bc42db8cc219bc16d8eeb0cd23cdc58b865b059e236433f851d05960c34208842b0b7e445449884cb1272237c7908cb88b7f132c33f88e3086a2f543ec80d70f4616fa208cb170cfe104449391151262248a32dc6610cde0b6c77588d9059619fc5d9865a8f2b10bc766465b8a3a242c216865b0f2a42ba16dc661059e236444b87e1112a19fc28e82cb05b6120c21a8ecc912b227424188948fc3225c46c8661059e47148b087e0912f198446b866f0292474476d84e5098a12f475980d711b219fc659866111ae19bc0a48edb09ca131425e8eb301ae0f0426688d905aa19b433183e123e245cc36486b70bca3b9c572858d233232d43f987fb0fa21ee474d85010496225c0d188149e6f0d348f691d724621b32790c1391a1d3bae0a491ed23a13ace26590c28a6314bc2984ea58f2e32a421a84d708ee1b040748ffc8cc3198447e4d799af211da67cceb30d3d1ba64748914848f17ac12346618cc20c34215466199f2198446c86e91d493ace3f987f10f4232a488984a89d4b128c0a89111141a251c5f18103128614fc75287f312261e8426580d70b7f16fc6c149438b2223a44a14ea5886a14fc3f987fb0f1e1e8477a87b9089a360c1ce85010156032c81c8dec97c719fc34f84a30fe61fc43d087971b06450c8fc4a0d8cfe3a92374c66111b21ba450684cb01ae2f8c0b54a0d8cc223645068eb2926324c434f4a0d8cf6)))) (q (q (q (ReplayFast.packedGroup 6 0xe1440192009c0719f470146e78dce409a1d6c041075a0762865c04103b1431e22c86b69013120c4044f1b85863c6c1bb50bb8cd612e425e8393242942be2628e16a147101c1e64d558bda355284cc5eb13260c641eb8636a1270a6c112508d8a5a1602744c18707da3a22834cc9f08bd415e89186050b9d3ffe15a905e9f5f0b0c2d4864a9aab3c8c6aa87bf066e1f8c7d74d55a1fe35547914f07a4220c5c2d58fff193a087a3e1c51d0f861f3c783853ca09717ac5018377053646ea81bc2bd06ed3b9e23f8ee71a2940d62528be4a03315842ad8c629ffb09d48464235847a08d40064fbf82c6053a7dcc0210156054c046813d125a011a7d8c1931ba53ea614780809f4f02ac0ba813c9f4713e40bd8d869f4302ec866470f80421c3a7c5c0a11f0f142c46e4f838b96436a7b7c09d07fa017c00983cc965b04440858b2c9ed7149c2e84f678c06192a7aec6030ba13cf62619068974b042c5d24f378d4e2e6a799c52d1d753a9e334866702923a9c76d4437815210dc23b4c9987f206cc64c4ebf89963afa790c5cb079d3c6e19b8d3099fb33f48134d7f891235fa787c31502693c367ae869c9e1711c46194a6b820e04145354d7b9af61a6a783d255039208a41344ef18c063b82775c5e1057a192a773cef30fe53b5e2f190370aa53b5675d823923693aee2ee8eba9d9b009c8254ec184f23cf2586c5d916191e0626287809d73178c87b4cd38326334a748c0871d21305e2f18c169d67130c7854e118d220c4c7084e8b82f23a2a756c08d20313a9634790989933158464c8fe89d3b1d0c37880470006077a15dc0331a250aae15d82ab01011406260850081bf00fc67480de9d331a4c2d286a89c973f0c3048d1f0b3639143254e478142108a708c4950d59363e01f83a69b13124483f4d798c1e3b021a8c37506a60d440404d7789221442280c4dd0a2506860d085009a43363c3244d1189a2344268cc0592235342601d803f02d133fe03b80790c4d33e603d807d0c4d33de2ef8cb98cea1f8265ac30103ee0c1a656c0f30605250e3338669018906562ef85a90cea06540ea82b9230a153c2938942994b149464dc69703de46da642c09900c131e629483a10a9931462aa854f0a520e9a623c111020a28f2506c5df0746472a4c7c66d0cca0c024a1c7e1141924b639186ec919b15e4338485187fa10821b4c6970b0906562ef86751cea177c2d486750fc20034293854f03ae153477d85d5032a244c7bc8650832b19d42ef87e1001a149c2d48efb0baa3b8414986050bce15342a781d7125a1adc3f0800d0baa311c67484c5032a1284452884909d20da4473865100ea028407d816912da0c8c466898f10b221442678942919b2124250884d128623544c648b1814208921b4c2c51b7e050c0b44195898a1f8400685d5188e0e9c1c1839706d222c41678e6f092e27b42748c73032a0204162804f119a0bec09a48b1993a22c4473894d809e0892458c4c5058a36fc0a18169018e27b48b28f6d1a2a23543f9878f08a222c21b4c4c50fc2311c18782090ca2104c1cb916513da3db468a88d70fe61fc43fd878f19521ee44729159129a0da42824c4799d245044748323114a05a249ac4cb126a006a60bc52b03a2153a60ac17102da02d47aa4c0b8036051c9004be3921a416448d4bdd864605a25a3c6070ba12cbe23f897e944b2cbc5308b4714492f5669b80cc97670e8421d8464961b18042e84b039896313c1248b0c95fb064c1944aeb95d6311c581824d182d2bae575824504a62bf2575caeb04923052549cdf50b05299e86483ce915301d44544a0d91ce23b43254a03866e32ba4fac18901f52786020854c9337062405d80f892f70e1400d496d92da2d2c516810b166d25b64a88a4902222e624a8c105020e299a4a6c96520b225b2116c5b5045925261c883cc882319bc33684108b6701d42d9494782c604da4a2c2990c550d160558e4b1b120d124a1cc0b190a0dac628493da42a12f249ac0d51263051c0b5492d8c023b82493c95112aa12244af48e78ca2239c325419582860d5c07a8194924b1a5c168867092430084023491d8606238605f867085a30b444704913807636aa478c191026923b603b80790c55239e201842091c30b4c00d48dd8802108246cca4d08e22a4a46bc67b1959235633d90569163134c45848cd961a313c6338c3118be2a1c044855d1f15232e23e88f89193132c64f801b01aa1182463c66f05fd23164c6897f0912260a458c4d713c1213626984d7109922be23e923a9157133c42848a5807e038a451c4ef03220bf244fc4c91c2d227605b80b90ce1225e2658170912b1a746be8eac90471774411883f8cea3fda411c2390a4e17742ea85d1081243e41e648038692391a3f4c5dd0fc3132435b47d980b20aec13544819352120442047a39db642dc21f83ce86cf0d9c6574795934e120441f442b88fe268a11dc47f1335071600684c9038a19dc8e986b70f2a1794123842b0476003433b87a3092219fc484869f0fe21e5c33f88fb0fb22342215c23b001a13240a4909f02d6133406d842b066e19fc40189088fb3095c40f47a781da22c23cac00d0992071433b91d30d6e17943ca87a3801a132428b851108361074729865b06ee0d240404795801a071424789068d171a2c21a83c709ae095c77884a68f03) (ReplayFast.packedGroup 6 0x7c02b4501810e0474067845d00e63c3c40f411d898e033c22e85110a020644059811c8a03131c22e85170a22100433b8ac706f1033e0438073098e273c280896f0226033c28b851115ce25b2067c501010e01cc0af8027088a13d41b28b2910f6273c289850b1c521d244fa87dd1b16029c50e817503561cc438880ce943b295c5298a5907d60b9c1758a5514a205e41408d408e930d9427a8a470e9205d4519889107b22912448c40720291d2604381ab0e5e1c8c1ec8a45080e3f8425184b51fbe28ca289c4530a0225bc043807302be014c56c8027088a13d41b28b2910f622444e784c70cee144c72e8a1d1496290c512817b07ee06ac397872d0e461be43ea8057145628cc5168a3b064629041428277149e1d242018ac6945b09f41248a4106de1d22515ca4b02723e9c7ba905a943b1404043815f09ea0d9450e8175035628a639787231bd928760438073139e27d4280887b004e057c1b284f5088a29740bd81ab0e621c4450e80ce9447387c8654a1d93ea029c7f780fc92df021c039815f00a62b642808027088a13d41b28b2910f6273c2638677035e1cc439787110df2033481d8057014e28742298a290a26288c07d80fd031e25bc5604a239466288c25b885b07fa1adc56385c5147a092451d4a23829e01d403e8a229453142c6c58a4714660f648668a44943b131c28b8511159e2b9c5194891939e0d9426384f5088a123c68b8511159e1f745198a4902ea02ac0898bd490f713d41b280870a02009c0af81111bc206ba280c08700e6273c0af84c7145a145c24785130a2e11ec266805315b20d9427a8811111e1404515889114362894076830910f5224604389f51b162874053817503561cbc391813d09460f645148883880e3f82280c08709ea007c0858aed0cfe05e469888910a02220c21a8cfc945b021c03989cf00a62b640af8a2d003e2ba4577817502f62b8c4fa8b4295df021c039815f00a62b644e78a2d003e0d9427a8aed8356382c3984ae986ca2ba42858ae7159e2cdc592811702ea0112574c17702160112516cae90a162b9c5168a1b021a2042574c4c70a2228bc24784531cba289c2388a1b13ea28748358f75110612945144ae7898e142c0c88461087a03ea571c17b02ee2ce2570cb9108e22e02567c4c7159d2b7e1c483a8958736741504a5b9586296c0858b92959f14446518460959709dc69f4ac98752005c80e4ac79ca6028c2114a238846200c5114ac587020fc41d94ac3822e04345194ac180ea01f42114a239ca60dda4e7c4c7092204dc288812f08c20c2c0c88fce90b70ff48e7481b801e446a3eec19101fd1d265968c47144501ce26390fd0142027c28b849100e6351c87a44298e461cba118c545219501ce26390fd0142145c248809908ba144c714809f06ca13d422291130406086c10782312182160c3a480730fba10a40bb8bc1177a2eec5d6855d1ea110a640d8b6916a22dac5ad8b6707d606cc2ae84289037056c59481ab17822eec5cf8bad0e6215743a08fea8fbb2f0c5948b6c80e71f7440d827500e6273c42d8b82939f056c5948d5f1751216e5c68b5907d634aa039c27510b615841fc8ff100e634ac0038ba322222d5a42dc27510b6056c5948d5f1741216e5a98b7f07de34aa40dc81b10b62d7c5948bb090b709e41fc8d2b00e6304a40dcbb516522d82039c27900e51f76037881b0fba3b04319875b0f1610623eec17700da2e8c3ee8b34903705dc0368ba9167a1f760ad8d508e93160c3a4885b04ea206c3ee817715962b3c3198561139d216e5798aa515862bd4319810510791f763ee83eb07f22c7240dcac915622c445898b15020a18cc2ad885a8fbb1e9c55d8b1b164618cc2b0885b020a2b323d3c55d0dc11d265638aff16022c1c5828aef02ee0fac2ac82830dc108c626390fd0142145c24880352226083c18482030132117456c848f08f6144c714809f06ca13d433b8445222a0ddc36486b70b660c8c25a826704621d2431685d911da155c3ee87a7158e2bfc5808af715de05dc1f581b504f634ba3d3cf57054e1d543a0874b21fe2bb23a5c1b5048a1d2a3a4ce151e86155c2d885db07520dec3a487a70fbb2b045738ae115d22b8c8918ade8f4f00ac3d38ac715ee2bbc05481b504f640f23d3cd9715f62be45628aed07d605dc807474995522a8c6cb8aa684631b2419b84cd06ca08c43ee87491666206c78d80550f4e2062599cb3307b22cd240dc05510351f760ad874990ee34c444842319c2a3d0c2ab85b10fba056c594874904622eac6af8bb68e932e743a48b9e965302a48884231836a09341188d811d211f765a78b291b2e09343ee8b5a969f2d941ec8b6296532ca45a78b5716aa2d44891c17703720fa47f8511b802e0ea288ac4c721fa028428b851308ba114c04f86770d6e01e426383770d9216cc25e85c12185444e87e809f06f144460bb810502b6009c5eacbd503591c660bb8718a21b16d43a447198e3203c2882c1051555440613982a6a1ff06cc0ef50fd898e417424885170a2210044748422a1f3177444f4e25812a389287bc5250b3a153a4fac0bb13e943d607f80fd00ea436e00780508dc31b841d9800b1a5d1f363e685f89f5f177c7d74f6b8bb63daa829c525221917fe1fd85fea07b40f4829421d9a4a087286bc5e104d1435625c84bd080e)) (q (ReplayFast.packedGroup 6 0x35462b083f91aca1d041d9800b80163fa26a3cab71a8304ac5554d3f812e0a0c51d4d2b90b62aba68ec0a11c8533f631f842299e318c42ad8ca299df0c8c54f4ca384ea34bc3848d29036206e43d78243154e17e419185b1063e33925d0c55b1741324620286310ab609d47a78aa71ac21d1c3b285f90b6245ca645ca15190b083c5554c47956a155c13a870107d6310e6fa8ab098830fa43804c3d87d230966fa8ab29827304c7608c1304f218cc04b90489827156413c8633012e0fac3aa87510eb635943dd878b1e7e3a142fe841906f60e0426985b11566485455c4bd5955209e404b8a3b154a2f545fac1f715552f5655482790c66025c551802300921bcc3ac82a306620a9a5e6c20515552f0e1fc8fcd15792f0655081751e762a7a5dfcfe915612ef610d8aaa977704845554bb98c5e18c455a8aa9051637625dbcd59146f0dac0bc8a36976b098448945658ace159259fc05902e12c9e16286510142089a4f3c4fb17e9226e245848d13cd047608e8b3e821f043c08a8117164d217640a885d0192226a5d8c43517012de67b18b78970b2ec45c283db15692ec61ee83d715652eb61f584fd08312eae2708e6a97530fec3ea4ba5806e03925d1c03f01c92e861418700973f05f439387331cd204f25cec0910832368c02345fb84fe17ea5ccc60121191af6196818b064d06863398ae30342176466386bc9727027446e49c58cda172419649b98392417a440c539133d1af620088a909e1068633985d90d6e19240d086a90cd2181457186bd09822bd427946bd8bb2068435486690c9218145718af509e106862ec81a10a0e385a0d0c5d91726395c32486010c0a179c32884cd15c613c4274819315ce11ec57185d909322e744e286830d7a201c3c781a1133a26e467541a18d061af4403878f034244d44c2917712fd068634186bd101a1ee440381a1110127164d08b9907362712440c881215e221a440cb9f215e22025cfc42d1bf12e7615c82c322c926e61cd89b897272e742838b92973b2e745c9845909312e762ec86490c0a19445718495092613c41d2909115ea082490f4b999376274c4d0842d1d42112a5cacefb074912b625688829727176470b4b91826e3a040974b8d83de0892569c4170a091136216847f0899140656985009707025c3a54b81878e3f2c2534b7f8572192a5b6c6690cda15fa5b5c01f0b3228cc5b4c7cb0de92d9e73e8650952b157454a4b65954614e45574b6389e2130425e4b61824e01425afc589200d2d6e0aa81a696b307bc2c2866d05fd2d5e6e390ce96ab178470b4b5397323cdc5ca4b51a2fe3ef25a7c5e31ddd2d2e11c905f04da026c02f4b47864a19c25a1c67511fe2d062c6890083c306cc0f04b3d8bce3aea59cc09d166f0ff42114b3584320de2599c0911b292cb632f86b3168d2846097821b026122ae1e38a10908b27a4246884490ab1224245885490af1224245885690b30ac40f58224909b2134455885896531a5c1834b25a32e3c42591c5dd0a5a1742571c5d90c062b8c3244b1d8b4e177c7cc8ae395c6192a58dc5230bd2163c7b04b15862e3aaa588c05904dd2c3633b8e7487230e4425883d4960f0bfc181818f123a03ea582c34f1d552c0677a90ec95ff004470c4afd83aa2bee2f1854e95f33a941564af78c12166c2ef8e4b0c911df62ef877c95eb063457e4af384fe09ec1398c2495df13ec0d54aed811e09cc3834ae986d609dc6a84ac395863662573c67720192b8e1568e451a152b462689010959f19fc2678cee959302a40bb91d8958f1304264814e94e3132c8344a6f805e321252ec0391b55296e2448d1c8f7b10bc28e839b0a760f1c3de4a59807e117a524c4351f1d16ee2f585ba84bf14b4586411d9492047412f4a578c82421252ac4cb08c9294e2c585ed0d0633c2528c6011d1929260ad825e948f0a040f148c78cce231a520c5cb048128f61208ee103b128ee1fc90b8946702140244a2b8c42189420786ce94470ffc1de4a1d8b5242424e7c5ad1e2925be24786a88e931d246208c890ac232423a4c749187a156462147498aba156c64547358c4e38c43144501956e2d040aa8b4a84bf2b540a98ad0823b05645f040cf9e1a18ea039c365098e13d433b8053010e01cc0af80cf08ba144408e850114561d240b686b71122097c4b7873506de28744e74735819e117426386770a22145c2008ac706ed097e8a08a2b0a2e1444200803f010e0d9427a836f03ee0d344e78a23048617842ee825f0e6a06ac0368177146628ec00f8d5c947728ec522910d149d28ce14c86268e6b097c12189cf010e1cbc37c873500ae09cc13a801f14e1288e2a58e1a8e6b1cd43ac89cf010e370a3a4c08700e6033c22e811d0a0228ac263815f06ca13d433b8a2304861adc519874912dd28de0d587578e661d5a519c0870052015c37b86fd1ade1ccc0d5806d02f205d40bb8a5b1e9228cc08b8bb906462f32519ca41064628ea515cf29022e042c5e24a239446131c067845d0a22145c33b8a2c9447140408e80cf08ba057c043807306ca13d44e78a2b019e1404081803f098e19dc06e80151445273e4e7811702162efa4e7c9cf147928b62008ac6945728744b7c96f022e2e9250ec0871bc6354437e806d0e6606aa4e7c10d14fd25be537810d146d21ee2638e768e9300fc2a58ac88a27) (ReplayFast.packedGroup 6 0x668b7817300f62aac101820503ee285455d8aa32222444c3798ab90eb2006455682771efa2acc550836b210e35647348aa704862af40e18a4080331d3c0c79173153a2ac46488abd00323d4a8b9c18f032642fc54e516f8dd644448914e6984f239a2888d115011e012a3a7cbf51546445481e8a1500460b6404780470dd61c5c8888aab040a0bac3a78abaa223063c0c58aa122222a728b3cd5d1559392e7258abaa22706440c9874f953a1d3c55045ff8bfe2e8655b8117154117fe5508f3717422aec55585ff20d7081455245ff80fa040c79b8ba11576042c54e8aab0d4e02340b9818f155a0a140c487070e721c243d7819115721aec88985ff0b622ae454f817300fa127c24e84f520d6136425283d11565458671083b7093e12741c69143898e1192889c5570ac238061de8ab0974338045d08aa4a1fb446c54e4e378c5a109a5d0c173154202345d04e01808605cc7008e37155a2a8404687d515561d4487e4f3787f20fd479b4c91a2262a84648912b8216448e81e8a14a22740f450a91132237042c5505113a2262a8288ad0ff1551444e3a7905b979a2aea648d03d03262ae41fd817300fa28540468c9104f2380482d474fa1fe1d3a888cd4f153d1d3e8888abd142a0234556817300f62aa456182d90e9e1c72561ca15155a0dac13b808d17ea2a8c0118ac30486091455381c3196232741208ab10aae172c7498ab2a22328540468aad21fe2aa431887ef0eaa2fd4377910d9b322a8a87fc1fd155543f60fe8aa906d639a631882a69c6f05cc03e818f03262a8454e8ab9011a042c648c47119222ac2700c07d00f6162450a806904fe0a1413c8aa7155a2aa40e1818f0316064c5508a9d153e2ae408581f51546008c69d82d903e611c40fe8ab1025a15d4710855116ca20da648cd4d004a13567108aae85ef02047a78271052a0a2c5538aa5155206e470081df0e8e1d9471b85b519222aca048c28307ce102c1ff84050bfa2ae455a8ab30122310426a8418839b02446d4401983862a9c0dd8aa3003215ec0e68e69156100660e18aa703762a8c00c8fe5156211c42368ab9156e390c0c982f71e960292860c57b1fc942e613f8abd04e62aa40e682f69f9f09c47e78557193a07cc3118aa7002a2a8c1398aa9211a2a7423882f71c862ae2846c18f02013f3e0348e9300463f3a834c277050a2aa455e80a3080636f26e5c55d1b95414620b9050a0b72aec824c20115513676557837d1b39081e0ff82071552304c55d503d84062aaa80ecaa9202b085c5554597a33e165a786c3bf07062aba700c55d0ab62ac47008abc9b7740340d647ad82ee05e436eca9d05ea2ab20e6c57b156215ac55d808300f201d403b81cd142a02847ba8ab515422aa41f5863504e6091469482a30eb61e2c7868bad156d07360da81c90af62ac42b58abb0aae020c03c802300923a4c37586ed156635bc3d686dd155209147a081cd0b62473c5b247ad81462ad43d683eb07de2ac42bd8abc8f5b2a840518ab5010601e403a87170ed2008c2ab8a090f5a2ac43ef8e3100121bc43998dbb00da09f413f8aad157a15cc2bc9015153a042c23880f115720b643648dfd09e20d9427a81aca02b0bd408088e1817a23826ddc7fd0faa2a740ba8179153e2ab417a8f3a8f5b028c55a8079004638c42ab81c90dd61bcc6a487ad1b762a942bd856f157a2aec31785931c422d926ddc1b504f6077a17bc0a3156a4074041809f142a028c55a8aa1202a2a9403c8077141236ec558903d03e61ff413e8aad05de0bdc9224dbb9542027c50a810b02ee028c55a808300f201d42388d9915721bac37a86ef0faa1e2c7ab827f155a2af470a86c90c5a36ec278503d803201e41df501d87d20fac5598f0515614056085817704f639943fe858705b20fb41f78aab155a2ae455e901186de37f2806c103021603e454e4f5b84e63d6a7f8c4711cd53fbe0bd8aa09b4b0fb46d24b6383261b242e58b6309e53f3e55581f715453f2e6428aa29f1f155c2ae86290c822aea7bac09f01013d860bc82770fa9295e8428a570c7e02927abc27d0e0934e65c88d391ea304945554b9182462e426e0c27504f62aa46e08aa69e97100c364850b09e12e467a58b9115693d2e1f583e91e6f30945584d39826e0bac5528a1502060b6403583e7141204dc17682e305ce2ab45c88ab507d62ac402592450dd6155c79b4b9181e603d469c80a1172134e607a810305b228245dd8a15026e0bac17682e3154a34e45588e7119753cde6a48a469a7301ac03883e707f22af40408293154e06e40ee8d3900953ca655582eb15493c6e6c98f4a9e2b28246cc8047154600740dd80250036364c5574f0f95560bac54e4f0d82e605dc0ba8a9d153e048c05d80fa9d572adc0918d8a9d4b2ef455d4ea180f2103c2048ab915663d8c238846920ba3a3654e8123156d3a161d9855d15753a060118e309cef008c7494e6b82022a72734ce43217d392e10c8aa89c6302440244e1f84ee2ab26cbcd970765386e5548e19842a2aaa705c0970c6a10626fcc2930812172c84283cf07a2006425790210481371e12282a29b870bac5554d9d8ab22d9479f8d97a33e164a6c0c123197d357e9228ab08723101c1c8430181ea0c026aec2e5155517de18f86b900f20a4412c9075059216c430c862d0bee2af2645cd3f1915))) (q (q (ReplayFast.packedGroup 6 0x2ae236cc1f3224e18aa313c06904e2029c00b800f002a00645528283050209d413d8abd155a2aa455386d901023dd45508a1523ea0c8c54f8da5048241d415f8aa31e86189c312802315721b146ed80bf08822a741ea810b1566366449690ce9bb7155c0348a090ce215c45588e931f9a2aca6d2caa504f62a9c1408aad06461b641418abd003236946e0cab916c71b245b1844109e53696552827b154e0a0c55e85cb156616c41408aad06462a7c03880a7002e1294867872b0eee0f241c091b315611b665528283157a1024559840d15620e042078ab904f62a9c13a8aa905022ab403880a7002e003c8fa8323153e129486787250e5635943bb83c90b6241d455181b30db2008c50a82191d09351e1418abd0032100c6e047658d9619942e7474782f63692048c55b0506077c3a3878b0eca02426a0c015003239ac2ab8d4103d22a926a0cd1d05060fbc41b81b11a5d34760bb8aa0999b0fbc1fc8ab51bb22ac2612c6b9154205dc16c808315520064021810b014a2aac1728aad20d20dac1a187610dde07dc8864bbb830620dc37587d5050209dc88a8aa4973f008c5b2c1f51545267e550840d133e26462ab83bf1e0a0e0c4c8499f84ea024c0d981df1a66267c55c83ed1fad267e6fa8e291323264455948b38aba086c55d438f95620e3c55c846908e23a321c7c103071e2ad46a38837154a2ac40d98fe90e8e1e2c5508bad0c6618bc7254751851a35ca3a1c08d022e011a380c5e7076240542c145ff843222ca116c27f04590e3e0508401071e2ac45508019177a2aec0408e191552024c2ff8d1d052e0a4c5568aa5154e05e41b5855d1ac21d0c3a087330eaa06b488084f51c6d17fe55d8ab1157a156455480a10032020413885ff1f5207e40f68aa704ce2a8c12288be8bff2aec5588abd0ab20fe45508aa901262a942c18c850dc220e410f817702422a721c7cea51c4e0e2c1c18aaf170a389c00980a100a20e3c5dd8a9c871f389c1c18f8b156e3f9c050801300a216241c780e90262083c18d8b650aa22724095c47f133d00660958ab500320fa455985ff1885006600c8aad031e064c54e8ab90e0211ac55b47018e0228546a08701142a17fc558807d00ea333200cc12b156a20dc3a88701142a2a842ff8ab100322a940b9807d00ea0a043838733173e2a740c88ab909f630940d68103199b0edc0098050984b0dac70d4b9f80322a940958ab5106e05cc1408dda8e032a840958ab5106e1d4400c8aa502e633343808ab905022ab40c7818b1ef62a7454f8f4d00961bc40ab8b9e906f025455047518aae17fc558807d077917fe00c8aa50ea22a740c78aad050204ac55a8aa1012a17fc50a83eb0daa158455e812b156a1d4454e8aa1012a0fac0c48a9f02e60064552818f155a0a040c88ab909f617fc50a8da50c5a1c1c39c807d00f6155c31486b909b2128c2528ab31b523f840128aae8bff0064552812b156a1d4454e8aa1012a0fac0b9818f155a0a043828741106e048c2ff82d921e920de3a88a9d03222ae42348ab68ea304ac55a83eb00322a940b98aa1012a11c455c8193031a2ab47a6828105ba1c146a987410206042c50a85ff80322a9403a8e071ce504ae0958aa90bfe386450a412b958217fc50a8aa1012600645528275184a2aec0b980750c5a321455181b3025632fc0288b651a0a004c41b8e010eaa1d443a087d503be3d4c2ab8cc115613806550809300322a9413a87ef054e2ab40ce818b02d2221a095c019154a17fc50a8c251576321455181b30536087c550812b02422adc54e8e010eaa1fbc556819308d62ae2700c019154a09d403e874103be155c2ae8e0099230fdc6488ab09ce741bc5514c258bfe2ea65de8a148bff00645528173184a2aec2ff8aad03263dec5508ab9011a2ea45588c911556085c72e8aa9155e09d40128d4c99230fec1f98abd0d4e2aca5d4c5ff1ce52e862388a9c8bff309455d85ff20391a9e1c590668bff17fc7ec8a9d154202340c88ab9184a2aec0b9807d00ea0dac35381ad09ea109c00c8aa5050205cc316863f0fde2af45d487508d4f17fc7ec8a9d154202340c88ab900322a9414081730e5a1ccc3ea8e9d07ee155c6488ab08bff3f6454e8aa1011a062454f8191157200645528281184a2aec0b9807d00ea040c2ff8ba1157a2aac31f84270d4e13d48b08ab107ee1c1c399821715520dac0ab81aa9fb3446c00c8aa505ba0a046128abb154202348198e65154608345544c25984a36560468aa0984b309400c8aa502e63654558855d0dc20a04739d1731559365600c8aa5184a05cc5048d950bfe2e8455e8f7b155a3f6454e91b3002e39cc5554fd985020b7439e85571ee53dee0c790fc9b2b37d45598ccd1572309403e8f7b1b2a13527bdc019154a05cc37586ef0e423dec556818f03162a7454f8f4d1fb130960358ccd15720fdc6128ab0999b006455281730322064c54e8ccd15593d4e0388019154a15741fb81e3157206440c98a9d05ba2ab2612c3f3184933368478aa099230fcc7828ab280332a8400c912294831ad43284019803205cc08585ff011a2a7455e8aab031e064410281f703fa2ab455c8abb15462aa413b80231482324455a8ccd15620fdc6d44ccd8af6288a648c3ed1999290600c810b153a064455c84f509f622a455a4019a22a00643a7c0931541) (ReplayFast.packedGroup 6 0xce42fe423380162a743af8a090cae0d8c55285f7153e05f4313892d0e121ebc38187230ade2aec2bd8abd0aae029c00b800f00322ee48fa8575088205042fe85f9046616c467086b909e61daa496c65706c62a940f68019010620dc04083ff156917de06080c30ae90d8e0058a9d002e0d8c0c28e2715710d8e00b800b153a15f416e8aad0c4e195c2ab875f11260b6400c8aab125a2aa41b78dd9156a20dc1b19025154e0c8c697870903661ebc55185f7076d24b6496840d1c7924b63a7875f0cae155c0058a9d0afa0b745568abd19462af400b863319762ad2449c28b05222aa4553874f2049213e81e8aa48ebf005c1f383b68ea72ab47a78aa68e53002c54e80191c8a028c5568dbd05ba2a92380c323154d195e00b83ba8afb005c1dd8e3d08162ae40058a9d07ce06141ff8ab5106e189c385878b0e121ebc699840d157a155c2be8abb0ade078c552457d8c5e106426985fc8ae3012400181dc877343fc55243419542042c69e42338816101455c84a51565023e392874103720b740ee400b802e0ee455e85711c32002c1dc8abd051a2aa414b8aa501762a7c14c8aad05262a9c0dc874f011e189c053857d03be15745558abb04362854380810300962a8437586f10de60dac6b7875f0e421f543998759054e0d040d6823302820fc432b470180160ee455e8297154a15f41498aa71a5a0b6400c80fe8afb002c1dc8abd052e2a9405d8a9f05262a9c0dc828d15521d3c047807f0c4e029c00b873f0e821db43918705046605041f885b10e0115c600583b9157a0a5c5528293154e06e41468aa90e9e0a64556807f01762a7c05f80bd0c4e28242ab85711562387c39481de8773002c2be8aa9050e0a245538aa50ea61cfc1dc85571ac10ee63a9873f001615f45548289154a0a1c55381b9177e002c03f83b88ea702ec54f800b0afa2aa41438aa705122a940dc808f00fe189c05380170eda1c8c11981410b6216d4380c4a307aa2aca2bec701156215f4552800b00fe005c0f683be8e0315f4552800b052a2ab41478aa70e9e023c31383f90e121d64380836b15411c063a7874b1cd224b236cc74f0ac2403c7e545c7804a3c322bec01717421d3c04786270e0a002c03f8017076e3544558408f81761b6454f400b802e002c04783b71561023e0478abd0032002c04080830afa2a9405d8a9f0c4e15841fc85c6811f02ec05f80bd1412213c04789c50ce1023e047800b0e0218a43168019017602f46d28aad109e224c559808101062a7c31380a705f20cb41b1836519f62aa415387530e46433c6e04701941202ec05e80bf109e224c55985570ae21c0455848938b960cb2427c08f0016369455680bf017a005c50489450aae15c45588701079e2aca380c01900160204041857d154a02ec54f862707e2171e36c86e0811f006400580810106369455680bb153e02fc05e8627014e005c50486c50d9219c455c81810b8e2acc1f9808e8b8f171c1e7419b85ce2aaa047c7070e4e433a005c00b0afa2a9405d8a9f017e20dc7008ab5157a0ffc20083fd15622ae425f8ab30ac212940cd8a15011e2aa438089ae83372a7c41b8ab507fa2acc2008ab9094a0ffc55e8aa102d2024c554819b0432160a0cdcaa101262aa45528837156a0ffc55885611126066c105884f071e2a8a005cda5155a002c55582e71781002e1f3857d154a02ec54f86270e0e1c2438287271a66359471b8abd1c961014558856100160f9c1d94e4b81762a7c31383e70afa2a9438387271c6e2af43828d65014e2acc8678ab908162ac42b08dac9c6f029c20784090ed5387e0bf8627014e005c0dc90251ac205041f8873f09462acc3b683d50b6208ca70ccfe51561380600c8083106e02042018ab49b4b02ec19b80bd06512e861f783f9156a32ec558457d9b8615f25abc3f9040e28545ea82010db6156455d457d817e02f400a8a0903e62d5c55885758aea15f43384b57941202fc05e801503e615cc55e855701762a7c31383b11b4a40f450a8b571c02060455c840708022acc55a8ba117a92d5e1fc80a7106e2ad41fe840115662ae41c08b57076538065048573207a285455e83f90aae1b6a6d2ca09017e02f400a81f30ae62af400c80811b4a285410380a11569369600c80810106282405f80bd002a07cc2b98abd07f2155c05d8a9f0c4e1b6436d492d957623360fd8aa28db305d45504627802a28241388627119a2af46d281f30db22a7405e80bf0ae51b6613880190db2233455e80150c4e36940f98615010215ac55d86010c2624b45588e011c1b00642388ab908da13c455b850b21fe0292700c20303fe02840278aa115522ad48828635107903c6078912b1541376e55a80a115422854085804a9b4b189c87f8aa904ee459a5d0cab103e607d42ab85ff154639dc50a492d8c4e24b44668abc925b005c86048cd919a189a36cc6270db22af4466c27922291dae55c90cf15651b6636c840d081e2ac455c8ba1002a189c138876b03e60b4c05d82f506511dae36c840d156210245598381081e2ae43138071014e005c0078a090aae0ecc3b5872323ea433c2b980c3153d1b6613880190102189c00b800f002a28248fa86d90ae607cc312862b058a0d6470f8aa88ae715cc46646d9802e003c8fa862704e2005400c80bf0882030c54e86d90af62ac419484711c1a)) (q (ReplayFast.packedGroup 6 0xe0c8334207a02a2aea101cd95142905f6002801901f505066b7817d02822a9a0bec3f520921d3c1018c9d05ea2a743ea817d19dd080e3b485570ade36b455841418b6a41247a088cc818700647d48aa70de61d6437587bb010236f414b829515522af4556874f0c620fd474b8e69067a17ea060c17b1ef9023e1b581ac80d7028c3a84001803200041468dd480032a8450a8aa90016042c035806f07ce0064040808f154a0304556836b01860b64612814109ea142c38c81ad156e00040f2c7310dde1d0a0a0c3e7003213c2061ca150016042c56140c1954228540478aa507ce006400586c909e200642858e9f156e38542bd846d1561023e005810b00d601bc038800500321f9c81982d9155a37f41b2808f09ea3a7c6dd8e150e66155c74e408f8d920f9c278400b852e0a6455290331559001600b82331562023c54f800507ce0fdc1f88ab907aa2aca002c005154a050455c82331562002c54e801908da2adc06188370e9e080c55a8aa900fe142c394828d050e13ac55e8aa70ac207943ba80c08187002c54e8d1d00162a740028aa5018603b41a18aad04662ac431387050dde081c0028aa5011e2a7c31390250e01081e2ae804b01d72ea455d40c386862ab41198ab100162a742368ab7000a2a940a08ab90c4e029c00c80c301d62af42078f4b0d92390c6a9820715423e3c88288b301490d0e1198ab100162a740028aa50c4e0b7438286ef0e82081c2ae8abb20de15c40788aa2840f189c002873d154903c61098a1481d7001455282331562189c2ba40c3800a2a9431387050e82030c55e82931a5a2a9a061c2331562189c2b081e2800b050455c8005051e2a9c14b8abd0c4e0a24554874f00162a7414a8aad03061c2c3bb80c10faa1cb4384874500fe0064550836b030613ac27984f50d7206b407683428183023c54f82331562128c25a8da7156500160058a9d000a03ac07681411572080c31380a70e0e3364078400586c6050455c8203011e2a7c06180c100162a7431380a7002a28240028a15154205dc1038abd0ae607cc16c8d52840f08cc1038ab0800b08cc558800b153a0d8c0a08ab90406189c05380151a3a00122bec40707ab12d41e640059aa61c2c6a682d90ee200140f985570fbd0d8e0a08ab90406002c54e862700322ad42008aa1010205dc3ea86eb1bb5080e00c8083106e02042008ab48283002c54e823308e22ac2047c2331562002c54e90bf07aa2ab436c86570afa0d8c55e8203001604e44a182331562005c00786c9011e0fc41f58ab3156a2f0c2c2863f1f0617da047c363157a0f5455686c90db22aa404780190e9e195c040800b153a05f431380a70e061c8c0a084a30b650f5636c8aa904062a940058a9d05ba0f5236cc363157a080c552800b153a05f41198ab10c4e029c00c828d1c02195c0408f75014628545508ab502160fac55584711aa62ae416c82dd20222ab232bc363157a002c54e82330cae2ac22bec363157a002c54e8233156215f432bc40f217d15f61198ab100162a7400c813906c62af4554808f0afa080c55282dd155a42fc0408017001e3f8c8fa8b63065917de8fa832c8afb2aa41ea8aad06c62af40058a9d04662ac400c847108da2ae455b8e431c2a3f8c7a585d9014a2ef432843d5811e1d3c1018aa50afa08cc558800b153a00641f383eb01022ad40508a1520662a82047c74f06c62af41018aa500162a740be82331562189c0538017003201fc14c8293155a2a9c16e808f0afa05041fb83f109462ae455983d50c3613ca1b1c203154a002c54e817d04662ac4313856107f20d8c32b8aa90e9e17dc16e88931559195e1b1807f04662ac41018aa500162a740be80a700320a1c1458aa7155a0b74238846d1ada17dc55c8ab70e7e20dc3918ab51cf605021b1c2331562002c54e801906c608cc55883f904062a940058a9d02fa189c3848d330bee195c55486d91fd2285436dc00301da353232bc00b153a080c5528aab04662ac41fc817d0c4e1c24699856104123fac55145f784662ac41fc800b153a05f43138203154a15d62b0873c86c7020c41b8081156a100485f420384662ac40058a9d0032080c41b874f156a2aa41448dd5217d080e09c83630aea002c54e817d04662ac431385f7157a2aac1028203157628542ac86da8bef002c54e817d0c4e04e41b185750e0e33640538015052e07cc16c80f08aeb08cc558800b153a005400c83e707f20fdc1f58abd15722ad414b8dd503e6020416980a1018a28542208c250b6515ae36485b286c704e400582330ad62f341b1456b8ad62ad409c8575052a17dc0058a9d02fa08cc55886270032100c0408ddb01421bac3ea83f71c1a1b2455c456b83de43fc55481390aea0a542fb800b153a05f41198ab10c4e0fac5ab8709157a1d642b58abb0c6a11c41538ab906ca37f22fbc23300161d3c7008aa904020d8a2bac57520b515f67458aa08aeb04e41198ab100162a7400c858906c60a5c700857507ce0fac0408ab51bb6028c0508aa10dd62aa450a87171a9e042c16c8ac28aeb002c11981390b120d8c14b8e010aae002c54e817d04662ac43138aab04061b6c50a436392862db42bf866b018908ce0058a9d0c4e28242be86570aae1d7c1b18aa50af615bc55e8abb0bee2a7c0be892d0e121d643d78233155a43fc55486311cd2) (ReplayFast.packedGroup 6 0x2ac400e8091154a0fa455983431e0903e600280190301030e0028019018601bc07c818181f634e408040c381862ad40788a15003a1d3c0488aa504ea1b540a0c5610aba081455e40f9953a00740488aa504ea03c450a874f01f22af42b083f91a5e1b6c39e40f9953a030c55a801d01222a940788a15040a15747fe880101d7000455c40c3876200740488aa501e2285400c8d3f01d62af406190ab154d030e0488aa501e2285400e8d3f157a0ec407580c3155a0a6407c8d1d1cb62a7207cc091154a06e41f580f1142a007413a874f000a00643ea87050dd61d0402581dd020603b42b940c381222a940dc83eb01e2285400e82750e9e001400c80c30faa1c1437587410096077408182dd0ae5030e0788a15003a024455282750e9e001400c8183153a030c0ee8d490dd6012c08180fa8187060c54e82d91781024600e829b01e228540488297157a03e455a80c317aa2ac2061cbcd012200741478aa704e21d3c0788a15157605040f68aa31e0a030a0a0c023048a06d43a6804881f302441478aa7052e2af400e874f01e228545e68abb0c622fd45518d6902fa16c42da875515661bbc42d8e8f155d030e0dd801d01e22854048828f154e0a5c55e827100fe001455985b501863a3c557804100360e0c1c48ab10bae15640f689cc812300640488ab51aae2acc0a080f9156105060488ab50032375a07cc091156a006407c8dd3157103e61f88091156a00743a780f1142a060455d8205157a09e407c8da90046233207cc0f1142a001400c83d5030e06145568a9d028203e437581030095060600e80f1142a00640408403157a156413c8fef1b61024600e829b00322f3455d8081012215bc5588c13157a08ac20781f3157211c4787409181e2285455d801d0e9e001400c8181156215ec2058405157a2ae455981ef03d2040404883628303155c00e863518262af4207840915722acc6d78d650f0a16120bec2731b8d02460c28a9c803b2aa410383b9003a00642ad855d157a2ac41468dfe803b0e3c55e80f1142a006400e8aa5050602446df8081154e080c1458d61155a3524375804b020605f454e818305ba3cdc39e401d83020e3c55e80f1142a00646de801d156207d45518d950ae90a2608180f8803b0a2400280191bb2102c1da8ab51572171c00e801b03e235022e3c0f1142a0a2400c8dd9156a18bc71886f50f1616163fb8aa0830306041dc457581e22854011800500323a4c5598407157211c47878ff083030e3c55e80f1142a006414180911b7e2a9c1018d611a921bac0c08ab107f21b520c0c0f1142a171c0244091850603c450a801900fe0f9c2ba86d5156237642058405156a2ae4559862f188202440c0818703722a7c3808aac8aeb03c4101438f81e2285400c806b051a2ad4040883707ce10342048ab1156636bc3b787711a661bd47498023154607d455280f1142a001400c8dcb00960b648068aa083bf09e438240f19c3632142ba8abd01e22ad40508019071e0ffc0408aa3109e2ef455d863104e21d3c550855b0366077c66f8741048a1d5455387ef05222ab22bac0f1156a028400c838f07fe02043a78aa105260a645538aad06d632143a58aa2871f03c455a80a1154200645588575071e2af42018081052e0a4c14c8aa5154e2ab46b087410eaa421c7e5438f956203c455a8bbd157618c46428aa31b3a32fc81e838e8aeb02845de8abb003215742ac8aa5157a0a5c6b940f1909e2ef455d8635000a00642ba8a9d01e216143ad878b1c1604045c880fa8b0b2a8400287ef155a2aac0908d708aeb09d43a78bbd15762a840bb857515620fac3d34575954205dc13a8bbd157618d43a78c3d0e121d643f78aad155633c41078abd133e2a8a2b8c409051a3dd2078caa1000a13ec27e8eab157103ae5588aa501e22a8c2ba8abd1a7e304c07540f184ea20dc1f380050032322c55e840f15723fbc37087090faa157469986eb15763fc416c857101e115d613a840f157220dc1f38ea1142a008c7f78da884572af42078ab9036220dc1f381bb03862a8c55382451fde08aa2b7caa90c6a1d3c2068405157a2acc2b781bb03862a8c7ac8aa68adf1014559840b1572103455e874f000a07cc1ea836322450f560c281870db90d8e13c83e71b523d8c00e838300350cfe5548d5d155a0d8c3d682d90e9e0014167833f0ec21d14377871d1e2a0bec54e436382163c3a1a1c41304ea1d3c2ab8c41188e2aca19eccc3155d086e2938552840b2aec201863f040e2aa43a78aab1542086c03b80a1142a0814552827504222a8c0118363156e045c1a1804b0c4a1bac37985b11ade1d647a0833d154e2ab452b8e151566030455c43638142285455182751542001400c83d506c615ba2b9c0fb15390f560028c91157200047338a9c86872aec2b48ab10aae086c0508a15040e2aa45558205154a09d4550874f022e012c74e8ffd0dd61bcc399806f192235243ac83431572078c1b2836b05b237f4556421b95562aec8358abb040e2aa45558aa10e9e18fc13a821b04222854551802303660f5455b81171b321bac3798d6f1a921d640ef833d0aae2ab470a8f5b15722a9c060908515650f5613a8aa10c7e100c213850b157232441ea856f8ffa2a721eac00500320d8e09280fa86870a8419a81a4867b045c6ac83351d05023e0bc808e8467))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132479283748fcf124475f47b19ebe1a723d6c4c90a2d1e9e18389f506511e9614483a88eef125484a4775890e1e423b7c39b0ed745dc8aa853a8ec3131c6bb470f81261c3a3afc5e3056a45c23adcc051796042c5464753880637aa3a8c4e31d3d1d3e3d286368e9b121c23f88308e8b22bc761899c8e8308fc0e3473f807e117467480e28e7b169c394c5df0a9d1c765f88baf021629ca38dc29503e5086e2ed821a8e3314643298f970ba11c5e07885808e1f28dc3f74701829216ca370c39b13491b76160837889df064c36484ef02da103c0a484f28db705dc0d344ef898a1324277463d8c7a1ada36cc1131c491b560898e128caf04447dc46278d26138430e86ca8bf739c41db45f791fe17361cd88f88b8f1694803458790e2244406488268b0b17ac92a457b8d261b3a0f2c1e51f4515e60898e251a6e384a2bac0ab0e1d15ce6938945064d15be73883ba89db13443d844d5824e43421efc5e11f6d0f5634291a70b6e3cac406810520150ee67648550876b177411c826c871f105c31b436387260f4a1a1c5e103a645721a0c6030d990cfe21d8c9a867b1764528825f19921732182c6011e650bde2f082bd0ca10b863038e4085bb0e6c29d428f8b463baa144c0170026037213ac915019221d2115c8551089081e26989f0840b06349254203947e42020f6c5e1084507a61e383df1491078e2ec8ee115be173a0f0c5e30aa5077e79d832883bb11fc8bb41bb866e235a0dcc5dd164609a42f38fac833701840b441819db61e0457a8f9c8283064c27840f98bba08e42ea40f18cda199417f40eb8bc6075482940c3816a3efa052c09303bd02460ad8ae880e30b743f5871b148d007614686430591006604a8e5e800b271c7b8907313b5000e310862908121752000c005003a2a940008aad04ee4452000c01d154a43fc04882d9003a2a940018a9d01e22854550810b000a01c400080831552029413c827300322af45538ab1040a32747e785890aae15e45598a650b9a34aa048c003153a03c450a8aa102160014000808301222aa41398277154e2ab402583230dd6352c54f4091803a2a940028003153a00040488aa721722d92048c091155a00745528003153a03c450a8aa1021600040418323153e2e7c69d40918002028c55a801d154a000c54e80f1142a2a84085800500e2020c5cf8bbb008d0076555800505022ab41418abd0002351c55a82751552000c54e80f1142a2a84085806d010600745518d990de21bd4399878b0122404455c90510fed024600282751552085c55d8003153a03c450a8aa102160004041801d154636643758d4905022ab4038807914120b6417482e103c2372c2ab8d5e803b001413a8209155100660028277155a09cc5538279157a09d45528d5d1961001600280f100320004052801d15660244621401d80062a7407883f507e6007200cc0eb000a01bc0018a9d0002020c03b80f1142a00640518ccd156a2a8455e83ed0186042c55c8aa5155640442c38aac81d700140378003153a000404180f1142a0b640758341154903ae00080f1142a030c55a80a3067e2a82061c09115620fb41f78ab9157a15ec71a409180062a7407883eb07f20fdc55a801d81d62af2002c003153a03c450a911b0009002e2ab84ec800b000c54e8001154205dc04180f1142a1f54375804a8007001400c81011e52002c0018ab1000203c400e8141014900760058aa904ea03c450a80031562001400c810101f634e400080830da9002e00280190202002c0cd8aac801700040018ab1000a006408080fb1a72040c16c808301e228540058aa50502399455180910aba0072048c00101060a0455081790e7900761068aba8017001400c8dc30201000e002801901f63d440028019020203ec69c82d90002020c03c80f11412000c55a80a3154204dc55482eb05ce0bb41718aa5155a491413a800a8007001400c810101f634e416c8001010601e40788a0900062aa4550813703fa0b9c17682e3154a2ab49228281001705e42ab873c800703c4209800105360292000c0c31562000c000840b1fde2ae2000c0c3156200740488aa50006060454e8183155a000400c81851572390c55e82f71576002c55a86331e9e2a9c13a874f01f21bcc3ac8dc715560844551418180162ad40618ab1003a02445528275000a006408082d901f21bac6a4899103c503e60058ab501862ac40788a1501f21352001c001003a0244552827501e228543a78003155e00946d4400381862ac41c180c315620edc0058ab50002030c558801d01222a943a7840d157a18cc1dd85570006328c55640f9804a38c2005c00101862ac400e8091154a09d40788a150e9e00641ff800b01020a4c55380f90e0a409437785571d1e0cf207cc00b01862ac41ff801901020a6407c400b81862ac40c0800b15662af40618ab107fe00640dd80f91e9e2a9c2da8091154a06e400e8275060a35820ddc0c315620ffc000801d01222a9413a874f003206ec81280030ea506ee0618ab10303155c5114003800200740488aa504ea03c450a874f000a0064697873d00060b6416e8d4d05122a7207ccaad02f22a82005c0c31885000607c8a9d003a03c450a80191e6e2af40008ab907da0fcc55a8ab31aae002c55040019e6e2af407c8a9d01e206040008ab4830303c450a806f0186) (ReplayFast.packedGroup 6 0x1b8647f89ed0dc11b9e20f83a513b627245ea89c08cc30ccc43340ef81de07a647f914508fe19fc5e78a15066643ca077c0ef09ba3a9c0a48661216e2eec85840ef91fe262c5e086930c4e03bc35b86e108f611fc5578511136a27244eb8413099a07a2370c90706bb1b9c8bb40ef87a20e94331835d01de0204370847f136a272445589d68dc310b41d28151038a090c59f8059018e281c4e486e10cfe16446bd4a079416284c24e8103024e3614503498b91fe2f043098f33179a3db48c0883713152f3623f8f6c977f16b45df4ae195c22cea41bc59117991dfe1cd8ef50f661f8c8539233071d19561cd88370ca619543bf853a97ab105c6434bcfa37243b2553c48b17990d3e1a78fc892bf25742c8895e942b262c2c8898c8f9f178455345339caa14cc50a47bd8a5a26bc6648c1a8ecb1764301864917421d942e78e450cca0d02365c6951fba391436547938b120b32253d227133910be1e3839b085e1ef42c4901f08f641643c9878d0f9e1e7c18c9233094d1ef61cd83c70f7a48cc78044439f82179c8ab8fba802b00542214bcda37244fa5e5c68d1a192f0e349901a9783241c47c89010bee1dac47f40f9847246d407c45c58cee05247c68ff70b8a0caa3c0c66f0f012efe80f90dd200927264d3839b13912ef616b80dc9737130c2478b9a977710fc55b8bac9773184c7994bad89ba1b2a5d4c39b12fd2e8e10285ce8a6714cc8514ba18bb23d9a32ed1d70cba199c1a6857b0da2429484d84c11bf212da5cfc31506e12e6e26e851091c3238407d4a3b8b163552141c28314752e4e33a8e7c9723133478c42dd94c22a2427d8a84835f3c2400641a98916032416e4067835e019c0d44b8b92de123c333907e970317a485a467d8b1e19f25b6c4a307992d96251813c96c7178c586467d8cfa17a43d84b5b89123e2488f4b5782f6069a0b7c03f02dd2d362ee8edf1dc522868d088a089cb139479e46dd862a1b7257cc61315f12c5e2658466956b17a4502ca050c6d115e33b889d08ae251248dcb17156a246a02ac055000117f61c18079076d12c6258840712910fbe1f782790c6617f2591c4c708cd2c6e1fc8d6696332c645e783f317a12c661fb83f117b10e7e224802d073d2c06338844188822c02582c4c902d52c0621f801a95eb31d43198c4e854b0dac1524adf878e2f5a56dc3ef0c661062561c5230bd22e0255ec5ab200d0e661ac90eb07321b323a5c67d0bd21f5c55d8e030f621fe43a586e5012e18da55dc67d16352a6e07c84091d7526e614d89b89467107432648d991b22a6a024c049146600840004ab98472379255bc4091e4105360a68441018928ee0428a3a956b135c4994a0587ae16e2500cca1195645620b0c161138d06160bd8185173509d613a882a93fb2804502858b13f92ace010808d0222011a558c2730e092abe35a8516955b02340428ad685bb0e6c8ca82dc955719a4336858093bf0b4c6ee46c18d06134436049b7882e18ea4d9c1d5057226466828aa3134a09ba3abc10d1435039600b801301c90a8604982a10eae06b248bcce9174520b641688770192245a3ced169120d1e6e5a68a6b17351e6629385d78b562bf223ac28104fa30821ddc87d0346221216ac0bd2119055e16a8df5076e01e41dd91b30926124423d866d0cde0ec44c889b30b9e26bc2ee85d71dc21ad4556832502da055c56d888e82af10d433f88fd099e11d43cc879d0f361e843fd87b51b061a6c923815721e6221a4d9caab1322124c248847b076226dc4d9867f086a133c76949b393ae133c4ef8685136526de1d8847b136d26ce21a89b2936f27044e189bd0cf610d426b89b39f0229224cfc4cf082e07a24c8caab133e0edc5548df50816271c03c807f077646cc65d8491020626dc4d589910b4626bc4d8864f0cda19a42c089af057207f41208c4c9323271c4c889b3136217ac7bb8c94955b3e148f780629323271c336866f088a173c2ee85d70d6a3ddc2328b8b063e0c947c28c8317de2c640bf8990933f37d41db840b138e12444cf8aab876e102c1dd91b31f812aa606980d90035250e0ba8942954f16b45bf465782ea195a0f2c02503c92a960c98f4a9547177c8cd4aa1812a2eb254fc685234d2a762ec9056838b14dc0e242cd859a347a2b7c65f0add1d4e051875294e316b484a4a57824e2012528c50917250076051801c948f0c245824231838208c251fc2bd21ad28ce00f8a32946f054c7d34a158bb23d72504c69920f9271e2618ec6938b176c72b49af8bb229424d2c09d1d29254667488a4923b0b4c48e434582fe0d1244bc0d7112d095e34282568f2b132c8b64109821225423a6c74d0f29267e4db84d3135526467ef90392075081625a8204928b00f46894943810e2d6a289c2490a2524b601e801b01ba3d540ec83a114e1233601d8385075122ce01a8cbf1d0e244c0ea83a9074a0e1c75f48af83163d3a449c2930b963aba42ac0891ab6015a427c1870d763e52287c4c7091e143a2b7c6650cda15ba422c0db01aa14c23b5c51b0b1a11fc3b54837873612245804827891a445c68d436d86da4462400c4d31ac51a7e2f08b0c8b7b1a342de44778d1e36d40fb8ff2889b10b433f84890d3e35fc3f987f10ff61e3c3cb87b9089a33ac23b843709fe00b40bb8105019602543888df08ffb03ec70881008fd7)) (q (ReplayFast.packedGroup 6 0x16242e241bb8bce06ea23ccd150fe21e5c654867b10122a7c26983370bce2aac2c183b1165203a423c440d861e07bc34b85891b8a2d6417e8aab081a03d430680811b9e013c5c647a3867e362407380d90a62326c1c183688f3b45a447f444d89a6113238bc2d319591b9e16787a68b8b1a5c40485c50bce0cdc38b450181661402349c0b306051716269848311a9095e12b879d11fd095e34988ff0c260d9c48282570a7600340e2847b0dcd095e30985050fe21e5c65487f30ef61a4c47f83670f4614ec33d889911a2095c47e8417019e0a6c12a8ea907823e3447d90a91a21095e373847b0922207c12b88fb213e133489685c48f67134484f88ba8f4714ec3d989ed0f451ece373847b0f4720dc47c475195ea31aa3a5c4a718d51b9e264867b0a3e145c19b841306ee0a6c0674693920a1a4c30988ff0a0a1fe437287f30fa21b9c481471f833e2b4a373c67b21311a4e47f86130a0a1fe437283670dce184c47f85050d262402373cf330bce451c3e28cae8d271fe437287f30f7e17b479189b9228d1976901899c8c7718dc13b80971d1118562f38a0286cf23fc30983670f3a23944828d7d0fe232a48ac85e706721a048158f110c2a460230bc105159118564808f331205184e002890886cf00144b0895d12ae257c33d894f066222b430983670f61184e2f385ed0bd62564799895a8b83180477645af8fba2f122bdc7eb1e31147e5c890228a0b19fc34e44558c2a185c0404341804640c2077c6030bb20d043b186690cca2e8c194400588aa001407785050a3e06bc29dd18b10cd147e1a68677098e147c37383768a3f0d3427186d10c7a0dda282c00508aa13961a6903688ab115447241af8d3e06ba22ac00501de460434f8660835f19dc26581ae859b180c32442b78cc221f2002c2b70ed60adc7518905056e00141a6881f11fe1e74483918b08aa1a4c2bd8bb90d9a133448185e7104e147447e82cd176223ea22ac2b711fe1e7448389010cba07241b282b50e960d6e82f8902864f28ac3664005800a219a15bc8e5000a1982141c2a9056e020208cc077052e01441104005823211545e580ef0232115421d8ff923d60d3426586770d6e110c2f2835b09ca035c06d82151e6205b40a187510cce19a434a86930b5e117c19391d5000a32741ce8b1f191a170c54c8c450506325a272c4cb08ce05c401d8f3088ab04643b584548557050c155445582320d3407784cb0cee1adc27285e50a0a3fe40b8816d01ae035406d845d08aa050c29a853b0cd20c9c24f85c30a3e0b0229dc34d23ae1b3433886130b8238d42084505869a132c33b86b71ff2026c7988fb71f0a036c0a18a551ba2199c30c86cc89cb046421dc2b51ff110d61398c208733138c367411991ca24148c0843501de10ec20f88ff0232334418d841f0232407c58685dd0731110e7e88f8c8733162447e881f082e240c79a81a30a0a14743d987b70f7e1f4437285a50a762ad44804119892611ec58685dd0d1a132c47e881f082e240c0d1851d15a61ecc3da87d10e3e0e6446880ed0232031c272877f23ba2b7c47d4435920a239421d80ef0f46460426680ef091e2e6c58685dd11f6240c21a8ac31d32240221dc8e5230224140778443118a035c21d89830fda26144c68a1509ca48a45678980887703bc22188c501ae19dc272863b08f63afc58b86670cde10f421d839715fe0ea478d803b076a1e4c4e089b5133e275a31dc90701de231447f85910d421fe4372863a89cb132c0a48f8d09ca2d34861463b91fa105c1b6863a918b035c26586770d6e12442888517167e13840f6444391ca110c8c0488d920e1ef6243881e8887239448280ef11fe110c483881f0f3a23f424681a30d421fec3dc8ad28887132c33b86b70bba241c40f879d120619fc653851d13261fcc3fc87a10fa21b9455a89010886133426e8a4911f51e8e24784cb0a211e4e24188fc8eff266c0b5465d920e35d4480433f8cd60cfa077c0ef0cba1dae18b91ea8cbb197447c46e7858e1b9a32ec0ef0cba0b0c7fc46e799f635e428f465d8cba27b43734751869a476c8eb46e781de0d3490586e685830b046e846e78cba128437388ff0ea220dc4df47518f3a195232ec0ef0cba3a8c3a6435b89923c641ad851709c201dc211435b9e320d6c3d6465d81de23fc1a684bb06ea0c5424e80e10cba0e9406485f716f519764478837111912ee1a684c906ea3fe418a82af093a3c6428b835b89c63752166c4dd0cb903be07788f883bb026c03140ef81de077425d40ef86b60774462898d130a03bc4c186550b1216344c382cd0bb21784326c00d1e590d6e0ee835b09772efc077442f866622121adc1dd01de23fc4f69181120e23f45e085e10f2619520eec8e501de0774330868d0ce60d6c217847b09750d6e3399063132d0776077835b130a26341cd81dd0ed61e344c3879f0d2618247e18bad099a260452487bd13110d6e1ad80ee885f13248318f0903890d6e8c08bc10bc20ae434986091f860d6c3a8864c81df23e447280ef0cc10326064881e81df2414077842f11fe1e8c47f84990e8a407c2c4877e9157052489347a3a4920c6c2c48cd108f61dfe3bf88fc885f10bc07746e186b243ac2e18d0a885f23fc8c090f9120610bc47d84dd216e39243d141e98a6a3aea077c1e901de132437040ef81de) (ReplayFast.packedGroup 6 0x19d42c4891c81e304640dd804d01e603dc2c481f1024203c208cc1bb009a03cc07b86990b12177c50682f518f2453424f834f11923cb2079c1bb009a03dc34c811903aa075c0e78c9f01e60e84410834f1e5903ce0eb869511aa0b440794119809a03dc34a81bb0cea12dc1d183a105a204642a18671193e079c1ac8dc4823301340dd80f7061e16242a782f3109503ce0798182817f19d42a28852809b03dc34a81bb0cea162402685270bb642444e2914d02320b4c33880bf03070d6465a41198cea257a032c9f51fe9013607b835900ca03dc34a804d0c3e06ec17a81190d9a0c9c14982cf065e27d465a412186b203da08cc1bb01ee019417a804d0c3e16241ac80f18d2a1b3c3668327051a07ac08c800f05b6362c4b040658c3e215c07b8359037603dc34a804d01e2075c30f834f03aa091c75785df0d96183c533806503ee060c2c48209075e36ac367820f115213ac90b86991092126c09080fb06060ada0c1c6751eaa0bb444e406581ee1a543678699093621240dd85df0d96183c0eb81d50d7219d416c81fd077a01940a88c4b18aa2dc46338c5f04fa0d141f88beb13ea063417e8bc51af207e405481830106080c6a940658d32212424d8065103e2dc4421885d04162c0a0fecf55113a02cc4c740f181ee0d64078413380b63142078c0f10c3e03dc34a83270d9a0a4c87541218d32212424d896d103d03c607b81bb0b12177c365860f01e20d846bc8dcf075e028417240f181ee06ec2ef85890e5203c434a86cf0cda45346828699009a212424d8c5112a233a401a803b1b160c1c09081fd04de1682090c0f70376177c2c4872901e219b434a830703fa099c575896d102d03c634a86cf0d961624593898f032235e2026c1bb01ee01340eb86950cea03c41678e6e81e3187c09981bb01ee0bd402681d706b20c3c34a85890d9e0c9c17784dd1c6a12ac0f5812101e2231c1ca82d085eb0e6434a8589048e2eac3088080809b06ec07b83010c3e0132177c695064e1b340f5828d044904ce30f80f703761a6424b813310ad013634a82ef05ea0c3c2c487170446013476442f58d2a07ac1ac832685e703cc1ac898e85df0c3c34a86750b122bf42a8834f05de088c10f804f05920a341af86cc85df1a540f5832705ea0bbc6c9848682670c3c34a830103ae04cc76480f30e2e07e409a41338602177c3658589229a0c3c34a86752006139c0998f1b05e625341b088a30d9d04ce169813289cf0c040eb85df0d9616248a6830f0d2a19d458082f309ce253630785891af2373c4a642f383f20bcc09a43018bbe1b2c3078247061e1a542c48729164e19b404083610601187e07b81bb238e187c075899b1d5e43aa4cdc0f70376162434a899783de262c903498d9ed638cc30c83cc931714947f98383236d1b2e2c486490d96192a172c22705ca08824b0c5510cda1a5418381eb064d18466e7841d075d121e18783a71b1e00d4096424786be18447ee40f781ee091c0dd86750b12121c42b491da2ea329242bc857120920863f391ee896f16242a885550cd614a429586b515521192243c525067e45d464d40f7848e208408184b71316245448c858f090e24440dd85892122075c4e285db0a4e19d434b81ef238e24747f985e70706235c46282d1066e03dc5944821837612dc4b0858f13162444410830f1239262e0dd8589096e27141cb852715fa262c48e83091dce459248ec589138a176c29386750d2e07bc7f9891d0706231225bc4b71317215c4b0c247120912de0dd8247096d0d1e15a834706e112de2c486970a4a07bc8e380eb236e33e48e980172381110622084b690af163c4804847866a21d2246c85713d61234423495f859e3c6a46ac1d7039e006a462c58920a645340eb801a90fb327c43e42ed8cda19944628ec881ef0bb407b88e0918b02cc18348bb80ee36320f8c5250d2e162490383a3074207c243ecaa91b11091e34c81bb032a177c2c489b3048d0b8e1718e6e8a030654796424783761a640ca82471e590c0e4fa8500826703cc18181f9113a04ca429c4530ce11686120828700ee239a1b7c33706de168446b484b8b1215542a783a31d91210e5438b7102222ffa413c8ed1c8520262958aa886af0b0c1d741f1a36e07c41ab43998d2a0d841cc47ed9446422458447eb898e19dc06b8491162e145c810891302e1139e1b084e70d9d1f7615c905e837706ec47f47b790a6122442147b5888212fa0ddc1bb16811e9e03a921c86af19dc64f892485ff3bcc403412185fe0484183435586aa0d5c04046b38d661942284c6b50a1219223cec38323651e5e265866b108a1182304ca5908c114be83d841d1482144223cc67b09a233b2206c6b50c950b6e02091f283771a640dd888d0f3a14bc12381bb204e1fc42c489090f4e11e40f78697081a2aac2c085830c120b6c3358df50836192435a85e1096e46ba206c6970bce235c19b86e683771e742978479037611ec23f879711f106ee3ce852f08f216240dd81ef0b06182420d840b213a19220ddc79d0a5e24240dd840c8f4f07bc26688d50bce160c20586088f4711fc4d44797861e07bc34b87170b121e8a304c1ef0d2e2aac2c085830cbe17ea2e2c47f090e212a297c1ef0d2e16243048fc30b02160c2978e2688f307bc2e289091966162423c88fc8b8b07bc187890911fa))) (q (q (ReplayFast.packedGroup 6 0x1fcc3e88ab5019f033c4954333921a033c48a43078c9a0c1c0dd836c860f071c1b6864d03aa0a562ef85a9052a31420e3c36d03b6071c0e8c30d098e19d47818f2c838f0db447281db06661a0403281c7220e10bc067c417019d071e06b84cb176619342f18307074624d48fa852b03a208dc60b82690402071a199c36d0bbe2394032837306661a0434e87f30f4221b45738f9b10d50dce8d5836d86da0dcc1bac47f11f10dce47f836d0d0201942fb8b5086db0dcc12b40cf86da033a1b9d0f103b61fac34f864c86df130c8d1436782ba2b4a186c4c90fce035c248817102d62c5c79d83a3025e327c5378a11182d099e21c893d1e79076e3de81da843b25944b3896b0d82258a0fed15b119d076e481826703fa1a6424e821d00ca0c743508c730ff21b941b3859f0b52076c4ac88ad170225720edc699093a0194639859f0b52075403286a10ff21f1c33f81db12b1099e8e981fd0d321274032831d18e60d9c2cf830d194207543fc87c70d02099a1b3c30d04ad03260648866861b07f434c849d00ca0c7463985a90d320c7424e83a50bee316a10ec94f03fa0872181cb8f15320444606421d8d32127418e881d043a43d43ba419b81fe3cec6f48075033508763ba8de9108507f610e84cb03fa19fc032869b0ff21b943e386770d320c0c4a7895912b60c3418e8367115a2e048d1895c86cf07548d181db83b62572186c95704ae40840e243078bc6075426581e11dae31b429480db22d50c0e8e9821d099607f433f80650d3619dc34c89030606178418e87e1093e0c343ba881e86071fe43e3867f00ca1a6412b81d5063a099e48081db120908767968699063a087424f830717fd08761818699063a095c0fe867f21ce441c0ea80650d361fe43e3914b03b7148c55d85e90cfa08a42b1829b04ce076c10e41bb8b5206ea1b0c4890ca90d7e04b8ada865f021428942f1812a0cba16ac2f105a90d760de8a3c86a3167423b4115822a15d21a7c0931ec100660bd8018868b024c5db43438bba2d2a197c17b15dd0c366f4877e83fb43c4265830d234619dc18690f10d320c7403285a318e6127c83181fc861b0c3407591d2861b1a641b34307860e219440e819f11d50c1e19990e510d90c0e2f0887a84af1a6412b43018d7a3b1217ec61d06a10bd624f8c7285e727ec2c689fe84c3098479742ef81fa37a421e907e85db383c1ba42e5826a0b4c84642d9833e3b2c56942d79d0e3d92169c137016604d215fc9290912243a15bcbe718a62a0462b8bf716de129432b429580b60d0a13ec14b0f6908ae15f82590d79081e26b820683d708ac2c6827c82db05b40f5414d85ae053213ec89b0f6d09ae1618227044a188c14a8372848f25d4244896a82db0ccc0b641eb90fe0cd445b416d8662218208cc3fb109d0196032811910ad04ce2f1813282330464032816d048e1624480858d03d623fa123c5e100ca162426491a3000a1f8415c86630d66192c20d857283d717840f5416d8232178403285891202163415c816d11fd04ce099826e83d70ae40ea8b1111cd06ee2f089b282db07544c8411980ca14ec0068b4310ae24043f0858d0bbe23fa078c80306ed0196032811901e2132c33b804d0d3240847818256823303c4075804d00ca03c434c82570bc221ec8789001206e046447491d48233013434c8257000a16241b7890881e3474c29d80f103e206ec02680650d32046412b853b02da223402680650d32046412b853b02da162429289031212207c0f5868b11f5080e1e388fa82331a6408c8af7032a14ea08cc11923a507f60e28f68823307c403284c70cee1adc0fe847b0a76046432287ac83fb14ec0e288fe83e3003429d416d8b1205b43f38c79087a23120f5d09f0d8e3e3426d8669061905b624880d702da2c5a0ddc62723da3fe40a182c08307027466e40f78bbe21ea032c06501d623e407b91d282db2abc4898ad881ef03dc34c853b0976003207bc0f70d32060c23d89ed0a7613243d68f190802108c04e870102d9060e07b81831206242448285eb11ae0cdc8a0418380ca162490383971dce2422095d0591245048642388a681ef019407580f700ca1a6457b850081ef03dc075806481ef0d9403291e9227a1a6457b81950c5a14dc2ab85891f5e0b0c2c9860b0c1a0ebc3e487cb1d5e26943aa86f506ee200c48b88e90106028420e80491092128453f910114f90196002804d0d32095c33f86990b1201943d189ed0e9a10ac47480f7165e178415c864b0ca2179c305860d083a02040908229025603c419c91028243178435e826904d6198c8318cdc81ef1a643a688e9165e11fc4394065809a01942f081211396255c07b8985067234c426684d7135a0ccc8858886824301942f0804d0b120484468835d135225fc50085e716fd048603280f71211019603288bd066a221c7b4800d0d3223a424e87ad1e32046432d82b31d3d046600683771e321eb41a4834b1d3d03de2f085891d9e0dbc81b40f386de0dda078c04d11a101960e2853a809b16240dd867501ee1a5402680650a4e176c4e28c7907460b44338914d193d019602681bb0cea01942f18f130376013403280f70b1207542f18555074631e460b8a4701e61a6424f88c921e1019609080f701e204640798695064e1b340f5829300ca0cba078c04d037603c40e781d7193e) (ReplayFast.packedGroup 6 0x99c09580d50436149c2ed86950cea0b3c45581e719d21952095c30b04ce04ac0b284cb169e00320b2c26703c204ae0a1830b04ce0ee434c8195061a19340e385e31092128406a8675059e1adc09585530aaa31b43358529042e09bc02d816502ce006c60580c505ce12da10bc621042e0c1c63a412b8d82050c133830b0d320654186864d0bc619d435b83b9038e188442486a10fe61e3c250841f01aa0e5c1c3812b0cca2bec1748217096d0ba6167826f0ea20594174832887730c2c1dc869913d90ee60a186990616099c186864d038e035424b830f096d0e1e34c830b02861b0435087f90dca1fcc3c780d5059e099c0ca864d038e178c33a83971cde016c137829b02560c1c31c430d86161a644f686c114121a6c10d83970bb6099c0ca86751fee1542185c3b9061a0e1c18580d48773099c2648b4f01aa0c340a186c114121a7416791650fe232a43f987d1089e3ce4572438799ee099a1bcc107172d079e10d83a107460b4429381e707710c362ed8cb904cd0c2e34a82cf06b23f7487d8326858319d4338880908c10abe48b812e84cf050c878424786120d1a11fc4c91f6908de34b859f132d05c6093817084430c2c1bc41e783ce1d020a1d20501ab08840a18b63046e088406a800c846f08840a181e18bb62c320a1c1e1047e050c21d80ce8287050c11b8699124e050c0f08237048e0884067823f04ce0abc1b286c10d421fe43f886e51952240c4718995239a44242f5863a855f25a44bc897312fa453c4b84247844207840678699047e0af47fc8194847f0784110800d046f088433a84c91e060aba0f0c2211046050c0fe86cb0286086c1cb87b5061a1a6450e88df0d8207846be89270aa1078612389750ca61a820a1c2210c36178c586861b047e033c21d83870c5a1b0411082c10c3608fc06781430bc61a64075875f221e08a411b805b07c607842948c0b066e240c4f68d23157625021f1c5e3221e014c3af822901d61b04340869d0fe61dec1cb868b15760f8c1f283c7082e27c2345c3970bc6443c029862d07ca27544de43878c3608fc067843b04420b0430d823f019e178c33a86b70bc61a640ca910f0ebe0ad407586c102ce05943bf8379066e0c5424689031a46252a133c5e3098a34640a490bb03c205bc13383a7070e43520a1c1430c370b04110800d047f088410d8775061a1a2c30d83a3074208fc49a461b84360c3436086810d320b0450e861b0d391dd62ed82c1044219d434c8195061a39d436086810d321a7410d861b872e27b42a8c7f30f1e2f8c329812a8773132c1d183a11192006c22e8930861b08842ed883e858303542f187a28287071c11040d584421ed40678775055e0c340a180d501b6132433a91eb1ff2085c2b6873f07710abe3da82210f36033c3ba82c123da47ac1a68ff9028e0c541578217114a481c2a88665064d0b060678143899205ac1a68ff902860b04270861b1f751dd63da80cf0f361b043ba89028f6b176c3d1ccb904411e862ed8cb88f3733dc110477f82d2096c1bb412b825624523bac9050eb7412c48446538ff21b943f9877b0ca50d9e3fd87b90fe61e3c2448367223d1d563018f6a81df0d340774343882e23f2110c3430a76178c8878e87056a03ac3af8c9d044216a448283430a7603ac3af82290eaa240c55d89008eab0d0c29d82390ebd1c6e01a83a689171c0424588688e03205419a880e8da3086475e46cb869a176c29391eb208e0dda150c27706d60a821a1c0cf04363cb41a1803b07691b1e33a91828ca71f6c1c783c10bce3b820d4c1a90916194c5e746c18b124244032461b8806100436846198c361864040426180720982359cc9f1b11195632a85528d1726341c28e3283a307cc38d81d08cfb32f4324465b8002285c0838abe8cab364c634461d858a18720fdc2e10ba107d60fa81fb0c95187e1088209174118764768a328c2301ec12086bc8c1f2e0c31c460d831e0ca2305ceaf0601150e067914489cf150c2738a308bf73dcc51186488bd3124c2c944bd9c0e082c20e8650887f23c488e43cb8292131421f83cb097901fe03f9162843b268c2f9821c8ab7156c2ac8c388b4301dc03c862882e329bc0b84575851a0b22103c2070ae90bce17989fc897312e425f86b5230e46c41e7421d843a27ba2c9c5ad0d61163e8f38cf504490bce179858f0b2227e210ec21d13d234444f14207840e133c4f94575840e27da2b6c517145a14422b1c4010845037e22e80de8a871e6c088810b167514c65c28b7916ed144e0988d248a03132c1d244e794d629321b9c83d082e20d2183c373060d12de27484b689bb07346d480851615136e26d855b0aba319226dcc2b0ab230da23fc47f14ea156453c44bb8eb6406438e40038006174225bc91b18e1126e29a85d0890f2b1c28b447f8ab62a52126cc1115e2093461044778ada17ea21ec259241d10be010801f00010dce83c8372885702340d641f783ee46da1cac5eb0e9d0dd62ce8fa486e724fc4ee436d82aa2fa2199c28d0c490c1e83b89d884cf10e413383850979076e7a385311249074614b86cc819f23440678902838f178c41f40cf819e0db40ed879303a20dd2067c8e50cc223948c0836d019e13245a740cf8c9a0c1c0e3836d11ca0194075868106661a743f9878f19d624141b98523019d0dce34e87f90dca)) (q (ReplayFast.packedGroup 6 0x97c16c81c30f290b6626580db0c123bdc333833c8387070c54941e785b21d9201ec03d0b52079a16bc25510a900f616b80398992468c0ec803d00722b6216bc00d0bb20b5c0f381952346149c3b284cb1df5079e0de81e7218a0bda17fcfe51982192217bd1d305862f741bb42d98bb2172c33e42d7a456474a0ecc1bd03b10b4623e84d3085a0f52132ca5d04ca331a160c5691ee5044e04b8d29048629ba087c025008e2ccc0468bf2821325b408782c10212044c51a42c1821e1d5c50f42bf8c22053c672419f80ee39320cec3bb033e06744c14289851203741688692857b1a44356423f8cce08fa14dcc2b07ee30ca0eec4c7092221f464f83a108bd018e37181dd1dfe089a02ac81901c220b4031805510250a5634b913d0b3607bc4c5429189a609d2147c4391d6618241d082d1058108761cb821c84eb13fc78e913a84df167435542678bb20b84324416f8996036c0b78a54847f19ac3378b06843b0bfc54f4211859e3ad20f0c69703de07820dcc695037107ae249912e83cf00f40ec41e18b462e6203dc07b00fa18aa07ac0f5025906e61ac90968097368c02541a98736111c88f40f3835203cc032858d0371071629b800481e703cc0d4c53704ad03e666d88dc81e70b0c7fc80f3024206bc09080f30d3e0484161837701e619dc2658f09038a0d2c1a4847b1e323a7c3d640f38352079c0d488e90d3221240f585e1057a03e4079900081f304840f585e103c206a447480f90b460d4c6be87f1195219ec34c8849195e2f3c10e41a9824203e40f582bd06ee0d2c1a483e105ee3ac47dd85a3104d03e609081eb0d3206a409085e1057a03e411c87d911ce084476741a991d2178415e84c906ee418c32f8a9d0352346402c8c14835313240d48081032616fa0f5c1eb024200340f5812111d208fc2e281c4847f04841618377066e23a434c849d0a3d07ae09082c30bb2091c11f81e103d508fe1bb8615047d091e29b8612847f17643f0865f06ee17445198323047d08de63f8561187508d611c8300842f179c79941eb9afa1fc4654869913da23ec13788fc824314dc33081eb0b1a16440328121042e23cc47783052179085e0f5858d00ca45a40dcc1b9120107ee57f90ca83d7184c87880f1039207ac33d823483d719ec07881c91afa35d465b87f30ff21fc428c87bf0dca32a42a0839b03d607ec12b85d915ce06e4495891f21de2cf456841fb9afa1fe43728869122224341828ebb052a24520f5c1eb0a3221a448885dd060a3aec11c89150bce1c643e29146824307ec4328879042e16440908874842f07ec43c886510c61a0407881c9042e08d64cc8902842f03c40e48d75071e21c20fdc67b01e207240fd8065196e147444541fb81e207246ba853b11120c1412b41eb8cee131c784825681e303c487841a98bb201ec14881fa8243162414d806481e30c2c06a88ff024203c43c9412183521624032804d0b22163409085d903720b5c87741a9921206a429f87f90dca1fcc29d82b520be085a0d4c2c3035214ec133835a837317642d185c0835303540d4831503d606e42c4806511420ad42ee918c837307ac07880d5057e07ac0dc80f101aa24a449d893710de243c29f85f706cd07ae0dc81eb00ca164409041eb83721a6407881e713da03c411b853f0fe61fe421d87bf0dca0ad482f82351205079e4998361123106e60d48315200214ea0d4c1a90612038407880d50d3206e40d4804d06120d1c12341b9857e3f1c2508b70835303c40f380d521b206a40dc8929057e24dc412886f1f8e0b6448741b98b22123413a83e5122906a686c80f103ce03541c3869d0ff61ee40d48929057e209438f886e835303540f3835d04860e1c078836503520f8c0dc41e781e2035486c81e70b1201942ec8eed0c0207ac16b886911420e6c2c685872241079e86c80d511fe1a743fc82c30772091c82f85e11206264c3e185f30bce0a3c0f341b98372240a21dc83710d1091e0d4848b087503c607882470a7510ee6be87f3237221a20d4c91910f206a441743e5873644821f1c51d21b20ee434e8cb70bd626543f987f90fa21b942dd8637036a1fd21dcc82f154e2462090cfff02410e3e1a68bc2870f24dc48a8875035220aa16bc2b5221e0b5c134435d891604844348837114103c606a825701e2162416180651bce106c20e88031b3d0c361a5837681e314ec27280f10bce0c341a9c337206d0c36657890881e317841618eb1083628cc078430b81aa0012174c4610c121e9422f42e7863617a2163c29106b904661428118856702543a342ab8d0a200214dc7651742180c2ec82b3058e19246ab83530d9a1d8c3348ddf19c50a562f3838e81f3177482f83b51a32016c07c8803153619b429a81471dc503e611c80f906563b5420482aa8007177411c8ebb0d7a1154001426f95a23c7c23c42178f7e240c7de851d0fa2085c48242679afa1fcc3e88a3f225208a41018e9a846b469432e8236837308d482f829b047235f43fc86e50cf608dc3d881b9136e17b44954237925e0d8448a4235857a417a10bc5eb1409079e1cd891083c305248858ff7099a198c76e9022838f028447340d581aa08dc09541658cca1c5c764414392f61102095c26702860594095830b01aa1a541ac90eb046a0c9a0a1c26702861a7c14a414382ca0c2c0a1864c82cb) (ReplayFast.packedGroup 6 0x27c611827318420f5400a8c2f049f0f7455b83851851057e00c8015185e020c00f83e30df60f641ee8c2d18520e1455b8c21049e057c02b43e3808601d41f14019802a30bc00c83d587b230b200ccc3708ca308c04f8a7317e20054617807500320f543fb878507c71bbc1f143d588ca308c5f8817b013e29cc00a8c2f07da01e42f883dd18520f543d584d909463f821eac0750dde11c47288baf02060f5200ccbf1002a30bc03a80190dd60f92232c015185e09e431982b317e10df608189f4846702846158c33002a30bc04d8c2317e208cc1be8c3704f218cc159437d985a00546178c3307ae30a46168bf102f6026c611809914e60054617807900ee0df461082730ffe0acc2ab862d0b421894719800486fb00ec6168bf10136308c04c8015185e0df4232825d1c120762232ca731d0230421bec17b002a30bc1f6808300f201d403b8a0f0dd61bc437a876901820d3c399878b1b5e309c20c855708e218b414e85a10c4a2ebc0d686c50b92040c470423397e205ec04d8c23002a30bc1f68083141e08cc20c8e0b06be18b461a8c3708f230841398ab106fa35942324479956e42142b38fd486fb026c611808300f20df43818c290eda00ec0df4465802a30bc04d8c2306be30dc1f680831f9a10643168bf102f60264539807900ea283c3ef84710aae2ebc84285a118421ae4576873909b2128c4a483cd0ce2005c34a810084672fc400a8c2f0f0a3594246809b184600546178079141e09dc13c8273184e30dc61085cb079e0dec7ea87df0d8a155c2b940a1846611e4616838b08ca2bc404d8c2304f209cc0508c36895f38ac72844a187b22bc223cc015185e0f5c2fe8c28846700546178c3307da1194578809b184612841af8e0b08f230dc61a8c2d04660f5c61444a197e20054617848d80321e0a23cc015185e0d7c7058c370d4e30d2232c01508c330bc22bc3d908ab37d4616444f9c4230aa1fdc17502ee2f947f68bae8723048c5d742558b960c7c1c885651fc506fe1c28ab7079e0ea461085b10a923d0460840a1956e308200ac09d01422bc453983fb002a3942051c44f185100563758d6f037e30dc04e8af117e2283c12a80a300da05ec0bc817502ee30cc6138be5175e13bc1918fa1184230b47a483db18220054614444f9c5230aa223c15102aa2f9405a904e8147027457880a114e606fc61b825518621bc43998bf1014618fc20f84f502be361a051c0a3116109560df8c3701422fc404e8af10146308c227825516ba111c160822484ab1bb437c82551d21113e0bd817918662a94613444798561bc439983fb037e30dc5f8809d15e2028c611808300ea111c1f8829b185a142c5528205184e2f941b58e60888f1bac1a78c27154a30cc2388baf023e38b21fdc0a107f329cc5f8807507c106fe0508a73013a2bc400f8bf101060fec61981bf008e0706081871d022236445ae41bf837e30ac1fc83fb1866028c611827917e2020c37581c10faa05d45f241bf837e30a404e8af1088337d421dc3db18590fee0518c23014202745788bf100ea0fec0bd8fdb0dde0f965398bf107c739441f0c1030e3a0f5608883e083831bb437c86eb037e30a40518c2304f20284539809d15e22fc404181c1069e1f546138177175e0f6c6168fa102a20cbc1918c2083830fe41fa8c2b1fa630b20dfc0a3184609e40508a73013a2bc400f8bf10106283c72e8c2b07f20f5461887430dd61bb4379834f0faa1be43ac8c2702f605d40bb8c3317ca2ebc00a8c111bc6094c81f40158142005409b89f4802b02ec050807521160b5417c8f1b1b2607040df8457096600521eace5d18560fe40518c2304f20284539809d15e2007c5f8808300ea0f547ed86ef1a9a2acc081871d07c338b45ae43d597e205ec0bc817502ee30cc6138be5175e142c79d83590f4d0f4e5f88a730e3a04447028b5c8777188463d43b982922d32064c0c911f105fe0bc817f17c10e5631486190c490e3e0bc87d4870f3c4440586e522062c94307839486d302346a143678a920e921b0c2090d610d7689b890882b3056405583f904f21c1c3938b6d02790d6e03e842120c62b021a9c1270697117445242dd834613b2100c9010b1623fa0ffc3b1040208640ff820b09b6306461a8c9918f5080654685590ac22a2c1008a7284f729cc5308a89150a0b7453d817b012a09ec6a1434782aa2c3a19fc90921d2184a19ec33716290c2e2d586b083ef14942ce868f03ed0c260ea80d482973b8429385df0b4e3e644e281a10c960ff46628dcf1df6052c79e42f7862e40020f5c31b03d50b662d2896e84cf16a412fc5df04be454c16c83d3079a01e403e826685eb10bc02342d98bbe0b642578eee85b3177c17a854f05b20bd62ef91530cd6149c90a84b885b3177c8a990030082480212fc5df04be149c4e283fd1fc20dbc5ca425fa30e216c85941ef87e21c120e1c0db00ca0134079830523a5036e0e181e10d2e070c0f0867704be07bc16c8a5501b645d433b892485b3168c0e1833f03c107be0e181e103de168c12f85810b46070c0f081ef04be0da426586770a6e372431e82da84bf19ac265884508ca0e5c3cb847b0a32404a0f0c0f3019d070e0f085d90a5a168c0e180f3135e180433b85370d321f8412f8df50afe199c8f788cd112d097e18e82f48387168c23d8601135e)))) (q (q (q (ReplayFast.packedGroup 6 0x7e00c80a102a20c941908c2708ea00a46198187002a30bc041801f14e62fc427d808f06d6056c0d68b5d020600c45de401f802a30bc0148c3307da007c0e640a197e201dc5788015185e00640508c2705aa2ebc1ee8c29005230cc03c8471089d02860148c3302f6005461784fb00ee2bc400c808300ea023c0d382f102060dac611809f0e3a02f407d408f805230cc0bd8015185e13ec1f680830e5a1cdc3d4878b09b21fdc35c86bb0c5a0f6461b8cff185a172c23a87d480ef0054617802918660fb400c809b18462fc403b82d5184e0dac178834f0e5901de00a8c2f005230cc5f884fb0132020c5d7871d0db61cc437780c28053006400a8c2f01062fc412780291852028453983f9021e009437586f10e421ccc0838be500ee0f7402281a715e213d404d8cdb1846128c1b5813d184e02c40e04077805230a400a80a107f229cc08786f50f161bc4399801917e2093c6178083021a2bc404d8c2300ee336c27a835f035a30dc1b5856b184d01de0868af117e2041c5f2815316ba00dc00c80b7005230a405083f900ee00540478c2f07ae30b41c58ba501ba055c759410d805230a400a8bf1185e01d40d58116811f00a46148015185e023c0838be502a200a4614801917e2093c00a8c2f010629cc1fc810f004a0f7437586f1008a2bc439087330136069c61184f506d6336c61384a305aa04f40588bae820f00a4614801917e2093c33686690cde00546178083141e028453983f9021e0f743778af1013601dc6118b471fa6308461683e91561028601481991851023e04c804f87ba2bc2014c01917e2093c00a8c2f010604fc539809f013200d46118af1005230c47148c2b07d60434027808f16ba05a4013810700ae1bdc1a787d5184e09e42778c36809f2fc409f8a73006a026457880291862043404f801902b20b545d780a1009e20420accc2317e2309c1b88db8821b05440aa815b17ca2d7422e90de805304fc539809915e22fc400a8c2f00ea00a40d583d4805304fc539809915e20054617810d056600a2086c015185e04345f88019049e13f409f8a7301322bc404f8c231c760564159c3d9070a30b2127c17902ee309c0e0c2d5175d00a604c8af1003219a43378a0f0052009c6088b5d016e0aea086cbf1003219b43348075141e040c08688e1175d06ae0ad81c082bf195c5f2413f8032010c5f88e29185604fc04d8c2302be2ebc0bb8015185e0fac04183f91b361bbc5588c2103560c7c61341ab80862fc47148c2b027e026c6118015185e0fac1fc834f0dd6030a0afc01900ea02f4167810082b300641298c11008247d2083c0190cda19a43378a0f0492041a08bc3d71859041e5a38c208187366c53940a18032030c0508bf08187040c00c8a73020e2d7405b834a814304145ae808f816e0d4a00cc24f1852056461881ab14e6057c5788bf1022e005461784fd0136308c00c808300ea283c0508c2b07d6023c61b82790c660d7c2368b9d0f062ebc0108023069e1f548458b5d1822309c0ba80b305f22f946c989450966030a047c159186206ac5398bf1022e366c00a8c2f02be2bc40ac8c31035629cc5f8811709fa026c611801901061bc439982b3011e309a159c0790d9215ac0a084c10a2d093e0ac8c31035629cc0af8af117e2045c00a8c2f003201dc119c3d708a9057e5f881ab14e6007c0ac8c310032005461784fd0e86045c378873312862f940af8c2907b208ca0e0c44716b906ae00a8c2f01322bc40d581bf87ba30a20d5c1ab0bfa30aa0d5c09915e22fc404f8c2302b230c400c8015185e020c0cc8c2907b230b41c288830afa128c5f2815502ea06ac51b813d16ba029c0588baf0236362a0d5c3eb09fa1cac39387210f161c1c3968aa1053a06aa0ccc09902be2bc20acc19915e206fc0e08bf1013e308c0cc8af1002a30bc0508c2b07d600640418079006a0f646168385110615f41d384a317ca11740ba8b5d146e05643938c370e0e093c21a41c1803206645f8813f95e229cc00a8c2f07c60704392873107ba30a409f825592860f645f28233912230b209fc015185e13d466d84a307b230b425a8be502aa05d409f4199803202645398bf10382366c00a8c2f00320284615809917e2070403b8c290136308c1f5808300f21bac37986f50f761d643c58233083213d40cc8c350fde309c0a086b90d9230dc26d83ee833313d45f8809b1846005461783eb010624141a78c2704aa30dc0cc8c2d0b5223320ccc2791d2e066476042558d921e9a119c7690032028404c81c100ee30a45f8809b184600546178c2b07d6283c31686330c6a30dc61a834f184e38542ab85651b5e114c77e8c2c80ef2fc404d8c23013229cc00a8c2f18560fac041807900ee00941598a65008e155c37586f50dde1e2c119862d0c6630dc70a8625184e05e47ab83d71842172c6164233802a30bc5f8809b18460fac0418a0f07ae106461684f5040a2f940ba834f014a2ac46138c3704aa30820e0cbf1038229ca050c01900f2283c050823315e20ace04c809b044908ce00c8e29037f30a40afc01507ba30ba050c4771c69006600a8c2f1866006427d8bf0803330cc0508c2b04662bc45f88019002a30bc1f6808300f205ec0af82b30e0a1c0c1f1876d14e60f641ee809f185a30a461180350c6a06fc61a415f80320054617815f14e6) (ReplayFast.packedGroup 6 0xdc01184c90a2e006400f8c29006e30bc0188af117e2058c5f28175004613d40a88095034e1cc43778b3314e6005452b4037803e30a40188af117e2058c5f281750046054427a8019006e29cc012808d205d00de0188af1006e008c00a8a0f007e0ffc0309063084500fe61584d5186200c4578803700460054507806120c6005423485631865007e0188af117e2058c5f2817502a2008c00a8a0f007e244c72e9063011e29cc05e801f1862108c5d7840108d630ca047c4f5003202340d387310e661bbc0478d991821041e7368e7c811f244c5078bb504ba09946118c2105362bb201fc0230992005401f8a73017a145a01fc03115e22fc40b18be502ea008c27a801902a230bc04a81a7011e1cc2018c02302a213d40188c29007e29cc5f88107185e02c604280191ca202c43788c330e662d5a083c10717ca2fc401f8a73010a00c461480230992054427a8019002a283c0868c3108ba142c73e8c3302f639741d281a70a6e468c2a385db0e62108c61a80650f92100c26d8594821b02140a884f50032005472886ed0de21be439981a71f4605e46198c27080222bc7228c21065e308a083c053004613248af403f806230a400a80bd186200fc615846d175e046c82e403f807e020c06b80508187007c5d78015017a11b461840b7986e09e461140318062021c5f84031804600540188c3101862ebc52b815109ea00645398bf1016e1b6a061c0311862008c0a884f500320054059811f1b1630cc52b8a7317e205ec25740b7820e1cc2018c39700461324507847b016e2ebc06180e314e600c408d82ef047e117a071cbe5004613d400c8e510de21ccc06cc94317e1030e05b8baf02a200540c48bf107ba0f6c6178c2d1aae030c53981e5186612d476c823d226238fa061c11b13e902de2368441185502c600c8e510de21ccc12a404b812a00640254031816600c408d80e2814b00540528277186e390c613409987d600540f782710102103c61b8e4f04f20f646108c231ef22bc203cc0150131011673c8af080472fc40228015016201e407280e1023e2ebc0118cbb009f030c6154023808a00540118e791852013c6174045816202dc0118c2901b230bc0278151002a00dc0b1816717ca043c0ba890516c2025400c8015141e29cc0128b33008a1bac37883650e66069c20a87d504e20a7461182c904c61ada06cc0b7002a043406c8167083e043e1ef8e1681b3008c06c8c28821b008c614816301b3036457841078dde394206cc01507b622a40cf8d57185902de0588079092d02c603c8c3113da30c40118c2900f2005466880b70e8a02c461780d9014230ac8978e3481b30f5c616840711e213c205bcc331862008c614801508d230ac6fa8c2d07ae388c6174023816e30ac0118c3101b203762348c3281b3008c03c8c3113da1d1405b8c2b01420af421f40b194e2333a011c015017a29cc03c849917e2023408f8baf092e11ec05b8c2b007e0e5c0638019141e363c1d2837b070a30b41f880d9185e11c4239846f1866037448284a708a21e343cf810706ce1a8c6088e6f0046366416586eb0dda3e7c3b48773036e1f7c36b8523016212a41e44107986a401431a862f184630dc146840f19961a3c39a40dd8bbe169c7cc81a1200a103c1ba8d2081b30054061c8dd1e1502f6093905c816f01e4041c03f1c3901e647e80b7185602f41c18079185e020c61884f71c4e30ca05ec079185e02dc6158233185102de0418c3100f230bc507846908da026c6198baf01b2034c0c88e3f17e213f405b8eb308720b3c0ed89bb017a13c44e18407081e30dc2f985ed137a078c48240bd8986001434a828e816f06e427440a188da026c08d8bae813f006472886f10e6611a46198bf109fa250c5f283d90afa30b204dc46908da30cc6c88bae81071174614845b00f230bc00a808301ae026673c804e8107006400a849f06e60f74578803716aa018203cc01500f2388c21088dd1856100c61989c70106246c23882ad175e047c24f4083986630ac2348c3080f30054428401f823632fa00ccbf10206005400c8a73003e2ebc0828078803f040c4fa801e80f320145ae4029986e15c4616401f803229cc0818015003e00a203bcc2b186e136c79f862f0b2d01d600a8029a1b62d7400a905d18522f940a98e071a4a01446088af102d2004c1ed8c2d005230d410c8c2315d239fc6134029982230a429c80fb00fa0f3c10d8886803f00645398103002a201200cc01900861c7400f860d00860f8200fc04306fa1c7200cc04302222d7438e8103059e37a200ac075003219a45f8801f15e20264539807702a20054081811107a62d7401b8288802b007c578809914e6026c611802918662fc400a8c2f0106027c03c8c20813f05ec1f68ab1011f1bbc6cd4079803e2bc404d8c23005230cc5f8817b002a30bc27d83ed0032020c18f8c2706d62b2a03bc01f00ee2bc200fc015185e0f74614801f002a30bc03c83d91fc230b200fc4a30142007c5f2808f15e205545f8408f80520064251801f1e7a2f94050815117e2054c5ae80b71749007e00a8c2f005230cc1f6801900ea0c846138325059e061c610801f15e2026404d8a7318462fc457684fb06d61ccc215810307a5007e00c8321184e0c9461080291866061c00a8c2f07da020c00f8c23013e2fc453983e31ead)) (q (ReplayFast.packedGroup 6 0x10400f8b5d0032076421e81bd0a961514065801f16ba029c054897b175e173c0c4806a8117083461a4029805229cc08d801f16ba02f40558be5185e0f6461683850afa02c2014c029021a30bc1098c350416308c31a89048053007c5ae80bd01522ebc0558be5031204346178c11019a02440458253184630d4482862f07b200a2045cc11003e2d7405e8007185e022c01380570df61cec0e54091819a304400f8b5d017a02a45d7811b185e022c0138019002a086482e8c230246094c6f18c3117e21bfc27e8e3b01221d64036817b184e0a8c6198e43027903360668a7300323612066c0e714e6007c5ae80bd01522ebc0558be50312046c6178053002a09346df83d9185a101c058cc3301622fc205ec01f16ba009c00c80cd14e602f472840cd827e37d408d812b186204fc00f8b5d004e00646158155019a1c3439080dd070a007c5ae857d021d055609f811b070a00d482241419bea30aa09fc3d5185d04f63198c36825704ac5398c2f0116007c5ae802700a6006405e82f48257046c617808b003e2d7400a803520ba2fc40918baf07b230b41c2812b004e411430b412b821a30bc093c4171209046e0df8c2e821b30bc0df8c2f07aa37d40868c310c5a30bc61583d9185a0e145f883d9185a022c00c84fd15421e1c39981a7128605ec5f2857d18650436617810d08ae30aa086cc2f037e30bc1ea810d002a41740918baf006a0e1400f847118660ea41d38407096248542ed82670b5236241668140821b18b4617808b003e2d7400c8a7307ba30a472886eb0dea0f64390878b185a37d461583eb083213d40868c33040a043e4418be5094628dc5f8410d8fee2fc207dc0df17e1039e5398c1100321ba461140e381362fc2058c01f16ba056c27d80b0817b1bb469a80ca813f027c1ed8c28813f2ebc00f8cbf1cba04c46158f8b1e15013e00a8e23009d026e61583fd002a283c04d80bd14e63e2c21184211866027c578802f00c2418c74340bd813630ac1fe801f16ba005404680bd0de21ccc071815102b62bc402f8f6f2112004c25a83cf186611c45d781891e76355c11c913081c70ff400a842101bf006427a850b034e05ec61940bd803e2acc5ae409b803e2d7400c809b14e600840468de1013629cc046801f16ba2f940ba815307fa006400a8f7f034d026e5f283fd003e0054210850d01362bc4017816b00bd02e600f8b5d02a602ac00c8c310172384c53980bd1851034e00f8b5d0e4a37b2061c019051a0a6461180a1184d02f61c28035209902e600f8b5d02ea1b64617808d022a30a466284a30cad02860498dcc813f13d45f883f7003e2d7400c801502f6021c0ad8d4304e2355c0c4808e8137007c5ae84f500322fc45148942812f11c402289f5175d020e00a8e431866007c5ae801908062fc4457809302f62f940a984a5034e10a451b407798461f5413c8273186e3084390801500ee30b47218c33003e2d740418e9506462bc45f284a51fbd020e00a8077185a390c619801f16ba0544191807997ca02ac252813c80ef0e1455b403f985e00fc10c8015042600d4028802318560114619807900ee020c2cf83a4810713d41f58c111846020c3168015012e0a4c85684e30c51025e6118c11184209141d2812b0b56151c13488c08107025c00a84190f121e1c3ac873302fa00dc8568c2080ef308c03b8c2e80f3308c617840f00ef30dc31989050b520e9201fc015006a01441cb8c2f004630ac61a871b06f600fc0228c33081e138426d858300ee268477389d2808b11a42388391186100fe6178c350e360e2400a803f0c5a18bc31a8c3718460a341058081074a2bf4848857519f20bf4199403f8e360e2448283a5075e082c3944023985e008c1c18df5185a0f641d3803b15e100de00f8b5d003206440c68baf17e22f940a986da806330a408b8c2e804730a41198c2e803f007c01b8c29004601e46174023807e30ac1ff83b7007e30ac01b8031003e008c1c680e701c900960128742807f00c4618809f004600fc26380370062117c05c8eb3185230c400f84f5003200548a48bf117ca11a46198d8b023629cc012808d008e1bc43998943008900fe01b8c29003e005473c8af10876005400f8e7915e200c4618809f006230c400f906d14e611a46198fa101c500de0188c31003e006400a8083185600dc61789a515e200fc61683f1014229cc72880850dd611a4236809b18662ebc200819117e210fc040835504e20e3c61340a1810630ac01b80c3185d027e2368bae807f00540188037185e027c539801f134a2bc40418c2b003239443788733006230c400f802309ea00642368baf08d202cc01f8c32813f0e1442d8cc5197e363c7e88b3701a6235450e40378106007c00a8037070a30b474a84a0806f30ac0508a73006230c401b809f15e102866158031014230c2041c0831cba30ba041c03715e20e0c1ec8cd7185900fe86680d917c900c6018803f18521174041403f806e2bc421d8df5006100de00a801f1cf100c601b8c2f006230a422e80311852007c00a8e951b1e0acc57840379856008c2858c33006e30a401f811f011f11c45d7403f803e037a01bc02317e2142c619817b002a295c539808d053630ac27a8019004a011c37886ef08e21ccc5d7842b0166047c6f480fb1c5e0e64613870506762102018c079003f) (ReplayFast.packedGroup 6 0x1ebc614800b0bf100c6025801519a6064c7a78faa804730cc00a8f870032007c5ae8c33007e29cc010808d008e1bac39086ef0062008c615802915e200ec0488baf02ee01d40c680b8812330cc018802915e200ec0118c2b009630b41f883810032007c5ae803f14e6008404680470dd61da41d986890dde11ec00a8a0f032201d40ba824f02f22f9461380bb1e76390c17c8c371b26157c00d81b10da602b40578dfb086d01d60258c2d07e200543ea8271014a0204611840f186e393c029cf79184100fe018801500a600a4578803f00ea01f60a88e94807f005482e8491007d01d6029802915e230bc04a803107f600d4021804b185a008c615838107e201d45f2818d00fa103c61b8091184607fc5628d650131024613c8633022501f604a8043009630b41c083f10032005404082710e161c1c6a187710e660ecc061841703fe044c6114075802a417401a801f02723a54030816b1bee140467484971d92175a014c01f16ba056c0144053802a3e1a018c0150062100402984208063012c01840539852012c616850b07ae30ba011c015003e014c714840b076e0e3403a9143004501d671a913908160edc1c68013002a007c0298e29092e295402f846115e1014e2059016809737d40258af117e2007c5ae815b0052026c029404b97e20244614801f16ba006400a80a7185e025404b807d07ce10142038409185630cc03a8c3702f613ec0d3815102a63a1c02f8be514e6003c5998a650096053c37587f709461ea42f684d8812f050404b8053003e283c0588a731d0e29bc05e850702d63b4425a84aa817b02c45398a6f04863a1c0a8802f014e30bc1f5809717e2025400f8b5d040a2f940b580ab02ea131427583d10326309c6a28c210b963de461b8c23050a18cc15240b1814e30bc0488c29012e2fc400f8b5d00322ccc3758721016213d410280b99bda2f92058c019014e30bc0488c2916661bc439983eb012e2fc404a801f16ba005401b808104e202c45f284b50afa13cc1e880130726186475d8060816305d40a98368812f2fc40538c2f012a007c5ae8019186605ec27d905500eb050400c809118521cc43778b3314e630cc5f88045803e025c022847100ea2eba054ce8720c629ba053cbf100a6005450783fd01360e2c6648b39014e388a048c01f16ba024457880a90052056c5f840a980a637d407140918076005402f8f85070a0e9c5b188cc80a702a400f8b5d080e02445f2805315e202c4009802f079a29cc251865717e102c60588c2900a62bc400a805f02a22fc400f8b5d186202445f280ab0032384c38880d28163014c5788015141e3e142568ed123c502466188091186612d40588baf08da332461540b1812230cc0c6840700a62bc400a8fa1017602c4869894706aa324a058c05315e200bc0488c33096a02ec203818d002a29bc1e881e90c3236ca054c0911865014e618801f16ba0054029802717e2021c0ad8091005230cc0548be5096a06346628d57185211240588baf0c2e13d410240b1896a0ff47d083d1047a2b648328533117502a65f8801f16ba056c0148c31015605d406987110daa02e4614872f198a1c8c5b240a7a012460a048cc311bea11a46154083803e2d740c4815f17e101ce61a80730012088a039c2430052014c00f8015006a32fc041824d043e0a1c04882c917e201cc8fe91e721220222048c2870c8a0224848915081130e9457f86b2810700a40418035186a090c1058c23049230840ec854b0c9630dc31884f5002a2cdc1638c270e1e2fc2041c4f5048600a420180890416308c1248c21112630b40418c2717e21c3c3168e468113100c0298015049a087c6df86431581019e72e8c2a807330441298c230052019c01c8c350c8e107a033c053003e2b644334039803e2d740138009182230dc01c8c230052022420f82430b12283c03388668113007c5ae80270012304461b803918461624044841f005102260148a0f0572217c033c00d21221404729403984a609e431888548013007c5ae8027001229cc1058c23007230dc13c863105ad00e60048a730052082c6118089003e2d7401380150806019c37b8057048609246108e470842224c01c84f5185a020c0ac40678052100c0048a7304160e5c00a8067084204e401484031846022400f8b5d004e005427a80a718660244040818903162fc41b88159175e309c04f836b028a11ac30b8d071301024627a829305320242053c4f5002a063472190ad0123309c5f88c2104920d12036c421098e0e92033c7210052100c0048a730416308c044801f16ba009c5f280ab00ce090c02b86ff01221d6431682a300da04ea033c029001229cc029806681232f9400c86fd0e6600a400a842709ea0362033c403041632fc020801f002a07ec21081cf03ba0e9c1c18c2b008a30cc721816902b100262c48029003e2d740138019002a010c0428e511b0a1bac37686f104861da43908d350e66424c611800917ca40ec2228231075a019c03586430aea05cc1b281a517e1019e2a5801f16ba02ac00a80a7087a0a1c2e78d5702e604ea004cc230486010400f8b5d003202440338c37014e37246158f3f06f6002482083aa814f30dc2c48f6b10b630b40538c2b07060ffc6738cc2814f0e0479f40678032005420186430aea10941b284f500ce2fc2048cc230486))) (q (q (ReplayFast.packedGroup 6 0x540138c2b1976004c028827107fe02040258c2d141e048c0178be5013e062c5788c2704ee0a146118c37020e1d4a017c02314e6001c00a8027185632ec009805102462ebc034804b185a007c5ae8153094a28dc390872d01be013a013c045000d008e0048043005e01a4138801f16ba30a401680070032005402386f10e66008c61583ff19760e340408031025a108407d914302a20322011c01900d209c40258c2d07e600541d88a6508e2155c5d78027184600c401184030c860e52011cc3709b617bc61a8023120900c60258c2d031240d4041402f9852001c00f8b5d003230c409b84f9089220d45918830804f005413b8279184e37cc61b40238c8e18fc05b400980460024618802f17ca009c0c480311b0229ca018c04b185a001c1f9817b003e2d7400c80150042023402386eb0de21da43b980c10e6609c40d3808108060ffc61b8c2b07022b1426785f50791009e0138006805f00246188007009630b400f8b5d094a195c5398cbf0246009e5d7847100cd0026011800702f6007c5ae8019002a283c23d84f9004e29cc01a8cbf026200240d3808701262bc461189a51166244c10c82b906b600bc20f80bb16090026011800702f6012c616801f16ba1cbc39180790e5e1be400489a5002a283c00f8b5d000e05ec01184f9004e29cc489835b048600d423d88b30e5a32fc098804b185a0fcc00c80bb005e08646118093054201dc613402f809630d410f806b050639b47bc83ff09363eac2ff84db1399002600f847b16ba001c0bd802309f2009c5398cbf02622bc4748802f02d206240188213001230d2018c01f16ba3a440118c1100723b340358c22805f32fc01a801f110a01cc04482130b560354447402780421d0c6b58d868047007c5ae815102b626945784007809630b4619800707e230ac0118e291851008e6198023009630b400383e9185e0fd461b8c31003e2d740138a7300421d0c37887330dd635bc03783e7002a0f6c1e283c315e2195c5f2818d215a02040358c210186308c0a88f4119ba3042013cc330046012c616800707e230ac1f48c2f07ea30dc618801f16ba38a461484490016064471a8cbb05821abc00b8fe7186a269c02681008017007c0258c2d026234941ed8af0800f001c61b800b184e05e40118c311866007c5ae8015005e29cc010808d0e8600fc37686f104ee11d437c8733184642b40138037031a2bc427e8be504b630bc0a98115122630a2017c007186e002c6138023186230cc0258c2d003e2d7400a8031005e09dc23a8c23215a082c0c6819118222f9409880ab02a6015c10c8cbf186a30a429c837f0daa0e7c3b3871480af007c5ae8c33000e30dc00a800b184e00c40178475215a06345f28153015606445d78179004630c4617857908da028a018cc330046007c04a8087012630bc5788c2300d60644289402f9866001c61b840f0016309c0bc80231862007c5ae80150e061c243ea86f90eb21cb40138af1005e00c40a8815300ba2f94121818d01020a346ac8c22806305e43ea872d0032350c0508e2509ea308c3a98c2e804f05e400f8b5d0032056c0148e91014206941218c2306ca0072003c00b184e05e40118c311866012c616801f16ba00642f38285000e30a40188af1004e021c0ad803f1c5230ac1c08b1b1d2e07fc39680a1184500fe3f287428063001c614800b184e0a140118c31186600545078031185e100448981ed198e1082018c1790032005404a84fd00fa350a003c0231862002c6138179050a0094539801f16ba11241cb8c33000e02540438093185e2bc4611802f043239b461a820b14a230442aa84671101001e0258c2d02f20a140128a73003e2d7400c87050e063a5c388876d0e5a0f6c578802f1d0e29bc0a882430142384c61180071ef208b46104025811a1f94012400b804630c4619801f002a064c00584011e9e30840188c29007e29cc09b808d004a1bbc7218c371c9e05d40bb8be5175e02ec1aa8e58807f30cc00a803f1c8630da01fc0311866064c00a800b08023d3c0118e45009630b461085b5003e2d7400a8a0f184600fc1098c11036a368457884210152108a01fcc231842012c61685b50bce007c5ae8c311852112461a8631120a103423385d3134500c66198193002a002c2008f4f1842012c616803114e638a46158381007e30d47218e45186e3eac57984db18463cfc31887cc807f064c00a84011e9e308410982191822308c01f8cfd186d00fe049804b185a00547ac862d084500c6046801f16ba00846198193002a002c2008f4f1842008c61887430dda1be40188af102b6015c197824d1846002404540318dd635bc0c9801508023d3c610804b1226390c7d882431f5609c4117400b804630c4619804b185a007c5ae8019002a30bc01484fd15e2390c61b800b14e600841eb8743173a30a43758633007635bc61180611ef209841218c21182206d4116400b809630b46198c2f004630c427e802915e2002c6158381008600547218c37006208640ff8c35158a18bc6b28785154100c600f802300522bc46928131186630bc04a8c3109fa00547218c370326012c611835f04f218cc0898789120a05d43ac85930c9e2f9415385a90176065c002848710ce13a47c689ec801700547218c370326012c616840b00620204138828b18460d7c319878907ae) (ReplayFast.packedGroup 6 0x44003803700371cfc28884c9098e0382009c033001e177c2fd802f002242840038b8b16fa289c5a48ce9157a03f402240018022003c0038cf319d2000455e80fc8003004c008800f19e619d433686651cde00ec354847b0a52363c292856f0a8a1a640038033006e00bc27a801b008200040238049145e11c450d40498a6e18b45b54047944e2d24022cb31021600fa020c02f0066001c292856f002600fc020804314c60414521404382220de2020c4f50a6e00bc01b8033000e003c34c852500221514679856f0a52363c33a866d0cca39bc01d80130d5211ec00d803f0c5a01040888b6b0cb5010600984f5005e00dc0198007001e14ac29280110a8a33cc2b785291b1e19d433686651cde00ec354847b003600fc020855d0ab201140828a5f008629b2022ca4f1472010e14b900703e501060078cf30cea149400385df0fc2161a01fc833078e20ea016cadd005a2b5a01ccaad011a021456e802d88e22afa00dc4e711b22b8400d8c0f16422f7c0168c1e8037061400d84711626302460e802d82b60d0200dcacd16a62e9c0ad8eac8027003c33286ab002233cc33a866d1cde00ec67485291b1e14942b7802f21421a640038033006e14dc316801b0026323c644802988e22f6a00dc03b14321ff44fa8d7101fa342487082eb00f61d242c38b8716ea04645c44013943218b4009804916d21662009ca97151e11c45224011801e177c33a854d0cca1aa473e800f0bbe1534679802f06c6155400380370ca23eec13080e1019214c2007c90701aa07540178037001e00448be80ce802303542ef802f001e00dc0169192801f001c2ef8195001e0654019802f00ca001c00880f7093a122c1814011832a001c380400f90f60382003c011001e177c332801b0bbe003c332854d0022124467491fd1df6153c3348ee5092a040c0198037005e19d40098f450d2a06540ea858f10b218740319083025a03d48a48e3905f6020408e82b7000e0f9c20d828102fe09ec21784dc802700bc00884910bbe003c332854f0a9a33a400980cf092a07547b640138066177c33a87e1210604b41618b9f04424232007c011001e004c2ef801b8cea411c5b340138cea00442ef84911dca003c019854d19d2153c67b9083025a452401781d523fa163c33882d50655003e2ef86750fc2004424a8033005e004c0079149025a0c5418780cf120d004e0088129023e14942b7802f006e004c0328c7718c611c45e4401380221254483400f802212442ef800f005e14ac2948ee5092a00cc009801b13be150a009c66d0bbe149429585291dca006c06289df024a09aa007c5df0cea1f84007852b0cda00bc0dd82be8023177c0148035006e004c3368511001e004426384c9006600bc01c8d051b1e04bc09b830f020206ec308403983ae00a201ac9e10a9d00a62ef80350a9a00dc28884c723fa314429784c9005e145401981d5122e00a409781372292411c020864a806b00dc28884c9098e177c6288033005e1994294852b0d5200d41048ebd061e150a01ac2d3003500ce01b85df0cea00e42d480330a9e34143368665006a1d8473740338bbe16a41058651083a453401781d5005200e4107864b19ee00fc0198131229201066f9832a806700cc2ef85a90416194401c820f1e4e00dc01f8511098e33dc0ea8ebd14de00bc0fc80e5122e437c89e918905fe059406789d110ee001c020855d0fda0db45fc404197da0d1c601403f8bbe16a41058b930ca100e62d480370bbe12f42a78d050a5200d465f91bd074d00de01b84e109c6373c2ef8675198e2a8a01bc03f0b5200bc2ef8037008206542c98ef91a06082401c40418bbe16a401b803f008216a42ef802f0cea01ec32585090ad901062d9802f0376177c2d4914d008200fc8f4913d1a060a5406780370322010c43d89170262381c3a6884300a9010e0eb831d041e077415740418bbe16a433a8cc706ad00fe28391a2807301ec32540378b6636dc66a402f8b5200dc01785df0c96194420e830d05c100de8d184c921220754796402f8b5200bc29385df0a9a21ec5ca40318b52079a017cee10bbe149c32090910baa096401e82c31e5900b60de80298482479c8714027829217ac2c2831904520f043c0832c804717ac1c3401f9676157459540198a4a15347108350802b1a3c81690f704de0d440208e1c801713141dc40098c460a5c0fa400797e2001c0048c2f09f602540258c2d07e605ec00f8b5d0032002c0ae8d428017002c6148015004e1e7461b82790046308a013cc2b0dde00246178095003e2d7400c8027124229ca00ac00900522bc40058c29000e30bc27d809502f6006400a873100fa069a011c00900522bc40058c29007609fc029400b801230bc02581168013008c0258c2d001230a400f8b5d005a001c0bd801907b62bc40178c2b001607bc3778047004e29ca017c015141e32ec009802587fe009471187e100bd00960f68daa8017002c0038087011a2bc45399071011d002e618801f16ba012c6168007001230a40178be507e605ec011802514e6002c50784691e7630ac1ff8cbb077a0e348ba402f8156054c25286d5207228da011c0091852001c266804b185a007c5ae801504e2008c539802718560ffc65d83bd071a02040178c3100163f9c897844903122f9425f84a504762792017c02314e6)) (q (ReplayFast.packedGroup 6 0xb0c7d9801509be062c158906107620b142ef85a700221a6400085370c5a00c45068493161a3cf40308051005900c600482c31f66005c00a82b120c2169c000849906364894332873d2312082c006c12d0e7a00442d385df1df6003448b40158022169c000901f2492005200bc00905860044000801704123adc326401b88fe081c5178a7714d201c452540178012177c2d386ab0cca00d40088001229a3ecc35891890e7a082c00d8017093225ec0068917025a3cec892400d800200f4719800c803700242d386ab0cca1cf410591890bbe00d43588fb3058a0b0c008800109261174030825f103e289407f819b1152067402740178b4e1aac3328ce9231100262d380010bbe19440e380090b4e177c328864b0806397489e801a8013177c2d3803100120c5c0088001002e2714326403186a20dd200bc0170b4e177c000800906361a9402f8a1d0062126202fc5df0b4e002418d805e80130894004822680bf005c2d385df0ca2192c20180110002067c3158015802a126200bc5a70bbe1ac477c820f14e23ecc3288001103e005c45480ff0211005e2d385df0ca2340c35486652312330c0088913203e3be40eb86b1041e000c5388fb3229a1a6400085370c5a37bc49680b5002e0e9c4648f3d005b246c016405da2f2050a029c55b046d00c61d185df18f247d405f402d903e06745348c0f16d600b200ac03100a600547d782c30d8a0dda00ac5df15ce0d3400086cf01f20052018c05d1de243243aa836f0061017629391891de243243aa805f00ba287401e854911aa03845d0861f0166082c09a405d9de243243018ef10a4e16a450e877d00ba2e8446a83fd029a373c0c7825e80bf180c58e8001092d01768c48cc50ef9015e85388fc80ab484c37340458cfe0112029c0010c9901061a691408057000402081948043279c624400b82420784005867709963b44079918f004203cc00581fd024203cc29b802b000a095c45a88c303860ce445f858d204500ae2668121038a1ecc461400b80a60784079853700160e6c7e2800504ae474c182802a8017014c0f080210a6e001412b88b900160c144d0405380420784079853717523f1412b88b5060a261a005cfc50736246448680f30fae1fc465481e10242234c19c8d11238a002c485402b83c2048401589ef13ee25dc52d800b13e500ae47e88db122212245ad8d1514021fcc3f887bf0f1e1d740d4844b00561964219843105be3fac0d986de804300840e2824300a60484902816c80a701540d780570042071429b869905e6014c44a405780aa070c0298505038645a2029c021038a014c2c8894a80a71fe437288fd004207144a589b7053e001c47b4021800e014c01085910b1a0154121890503862b92010c1c500aa090c006805709961a6448d9023066e008402e8329059e343c18e405d8486015447e81c5001a015c09c8939235d0086121805511fa120c0e2800d00ae246c27484cb088a0cd402e80d70206090c638802102e22a22010cb730042034438986f11566300202ec6991966127c638405788720f2c0a4818102de47d202ac1c5000e090c8b28007066a23f41218331089a4712029c2431e59013e5fe8ad507b22fea001c3170d6216b468b88d1009e014c40f86b10b5623fc48286b100ae17b42c486ad0cf219943348cd106ca28ec36e9135066e0d2435f80231016240c37280030c72094444c405399a224240768d1700aa23f478b805280ab040c269805c80a715ec29d404f80a601546688d1700be013c40f89c301da12145e28de916e1017e02f805300aa334468b804f16e237a43c8884080bf013c3568667061615ec6688481098e0ba202ac05500af44bc480405580be1ac42d589cf00ae015435680c70cce334468b804f00c63bdc231881b01fa13a440f891b178d018e20f87450e95017e35680c70cce15ec83f805e80bb121402e4057867e015c2bd8445018e017e06486b10da204da02bc057139e241202ec5af18e1015e21680c70bda23f423e82d109a6207c2db80e90261015668b88d080a7334468b88e2809f1ac468b9135166a0b92025c58b120901262f085ad22f5011e341858b00450116026869c808303bc00640158b520d5a009c59d0bbe44f400983a1002900fe0c1809d06b6355a01bc2390cc62cb411a40118376075434f80108067148c7c8402f856a1d7c0ea8f068053488c8ac82171205007e80283ba80370efc1ce85292311004e1ba81f71b6900462d381bb057204ca007c68f05b1001e90280f28003177c36385a9006e003c0228001098e123c2884001801e2af42ef800f00021cf40088009008219d4003802f214200d402383a706f600a40098397006600dc29b862d0036007c1d8803f1b2e25640768b18803f157400f8b451442042c01f4009a00e0022020c5df000e19d43f080c8807f00fc41c8833106220ec2918559176216e42348ee88053004c2ef8001006a00bc00890a1001e001c01980370cea01045c5804709ce00fc0148c8e808f33a407e8ffb0d220b8a022c5df0089004e2ef800f00260116681848f0029004e00780010e7a177c0088037005e01045c58ce923fa004c28a8511203e1aa420d84c90cd20afc2b9822b0c95004e00785df0bf60104009804500021cf433a820916cd0116019802f002242840038c5d17f22a0c088803e8083) (q (ReplayFast.packedGroup 6 0x219c26b8d01103e14848784005800a001e00189010b8e0002002c001000e484400240098016385c000400591ca00240028908801323f400388d100121a1c1b2800123a643c4075800d0f9e179c00b400d903e068c4828029101a1ee40088ad30a0611ec3a2844311f5002646883390002001c0f5831b119620a400882aa800b000c4808001000a003457c85250bae1932003c9010007001c481800306ca002400a800105ee2c540178905066e011c47f4003a1e200040018fb30025005e40f8001001642bc47d889f0d3e23f43a282dc80270004005889f083e004c2ab8007000618841838001062231bc000800b113e0042001c0010016227c00d8013000e155c00b8307120a002400e801f00420004001847b0026001c2ab83070c4224140048023136226f426889d504e9008e20f89050002008c4d58f77062e31ba011d1c911f900864c489812392260a00fc009000e456440387d1120600cc47d401d801642bc000401b800e005c482800900160004339895b113e25548e48ff712a5005e000855700260054003867300921f3c831840311da1082003c0070013004c4844007802a0004004833d000d002600a8013000e0cdc108835c800f000400a87990aae00244828201000e13d42f6868300221d3a003c007002a000433988fd11ca1fa43304007800e000400a879911fd001e004851b0096001c47e4009802e0004004801500260bdc02482b90f9e3ecc0e986050c0e002c00086730d6e08e455c8301013a009401f806d0821005e3ee8015a3a6006c00a8001062e23fc00586730a76385c91587e10a02107c00885cd18b100568e98001003623e40098909062e16ac00b88fd0eee005200dc00123a6000c24788fd0026242423d922b120a004414840178002000c23d800b001223d42d589050cca17b410e854c802b000400586730a761f84586922e802700040028abd0002001400980150b560004002800b0ce6407c8638eb8802b00348e94013801a474c0068001000a00243468557001616ac3cc81d51d72453462881d105b60aa419390f100763424191826c801b1dac000400b801624142f08012801718b4005800111ca005c00a91d30bba178c48188ff0bd6003400d87d30fa21f043f186c31f7a47fc26685cd0826143c008401b802e005400591d30bba240c2f585e3003623fa00ac6b50002242430986e1169e005200bc00b002e240c2ee91d2802f002c35a801711a2002c47285370c2617ac91188070fa2006e18c90f1004e080a00bc8ff169e474a00ac68d0ef20b3c1ac831300a9004e00591d2801b2d7c000400b8016000418b8f168017002c0009211062e00344828903113224042ed88ff0c26080428d8a3b0bda001c20f88fd0686294c637824b0b860082003c0010006123c003400ba40a00344828001242216c40058589062e401483c86211e2e23440098f2703e1004e902881f05da44ca005c00b120a003691580008017002c31685b10c26000418b921111ea16ac3468307003d002e31685b1000217ac00588ff24220c5c2d5801e8017002c00092111201002e29b862d0b620d94000800b066e2c542f2400b8d06008a003c001000611ec3b788f88003241c00080070bb217742ed920904ad001e4838007001601143f88ca90fe61efc00b800d002a00044838239104623fc005821100260cdc1da87190392013429e400b802a000400b8823001a1ae44838257006e002a009c05900b6084416783551dc62a6c0a38534800f005c4838013000e241a00bc01523a6241c00388ff0cea3fdc006801523a60004483800711fe00ac3d087931a2a1fec3dc88fd120a23ec2688056801b0054000800d23a6208c309400d920e00344844015920e0004878853b0472001c3af88fe8003240c4838017002a00040f080450fe61efc0328f93039203c200bc24700010056483800103c201143f88ca90fe61f4448182cf1e7224043df80651f7a19ec3fc86e50b9a426406d89048003241c00081f100270c2447f4011824e23f2000c8ff120e01940008905120600448e9800d0eb500461848906801723fc00587e102410036002804101a9002600885a70002002457185bd0c99002600485a70002177c00687a70aee3352006c0130012169c2ef81a1001a01ec776400d8012169c008800103421932004c5a70012005c10486ab0cca4624006866903ae00542ef802d1f660ac416282c3229a004402e84590c163bec0a5827d05c1005e00485df0b4e00b400b800d229a0ac47d9801303e6000475b82230636058424c40178b4e082c10a8e630e7900362ef80130b4e17ec00b800d0636006c630400d80120b0c7d98015001a01fc1628001084200d200dc001002a246a006c5a70012006c173831b244a199439e9189041600342d3801b244a19a47d981de803700542ef8fb30026169c2fd8017229a002415881f3005a0b141618011000212645068051006a0074018801b115203fa00dc01b109a2a445e88c3f00c200e4821401b807a081c25d8bd30412155422e84e70036010c814403d95222f440858c06806b002400085df0b4e00547d980130bf6005c7cc803504123adc03d80ff103e234448d80ed17a100d600480010bbe169c01684990d5619948c48459234500c66408c7d00a6081a00bc5df0b4e002400b802d86c23be200bc0170012) (ReplayFast.packedGroup 1 0x400280030016240400389090c26189c2ce801906e9001e000800312020014003800f11f1001e00388d10002000c480868f000a002426084c911f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31268 : (runProg 6 (evenMask 217) (s31268,get4 s31268 0) p31268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100) u102 102)
  have u43 := (R (R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100) u107 107)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),Z5868,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2012 71),(R (R Z7450 u28 28) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4992 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1146 7),(R Z6839 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2246 43),Z7781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1390,Z6987,Z1390,Z1390⟩,(R (R Z2477 u46 46) u64 64),Z3382⟩,⟨⟨(R u7 Z720 7),(R (R Z5590 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z7156,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2661,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4789 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z6735,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7568 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z2872⟩,⟨⟨(R u71 Z367 71),(R (R Z5202 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z6886 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2294 u100 100),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z580,(R (R Z5393 u26 26) u90 90),Z580,Z580⟩,⟨(R u93 Z1485 93),Z7034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u57 Z2516 57),Z3441⟩,⟨⟨Z774,(R (R Z5667 u36 36) u100 100),Z774,Z774⟩,⟨Z1746,Z7208,Z1746,Z1746⟩,Z2697,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4848 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u69 69),Z6755,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2128 121),Z7621,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2911⟩,⟨⟨(R u65 Z430 65),(R (R Z5256 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),Z6903,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2377 126),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z5411 u26 26) u90 90),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R Z1577 u29 29),Z7064,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R (R Z2586 u54 54) u58 58),Z3501⟩,⟨⟨(R u65 Z847 65),(R (R Z5691 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z7246,Z1871,Z1871⟩,Z2748,Z3778⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4936,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1114,(R (R Z6783 u28 28) u80 80),Z1114,Z1114⟩,⟨Z2185,(R Z7751 u28 28),Z2185,Z2185⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z489 u90 90),(R (R Z5325 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1368,Z6947,Z1368,Z1368⟩,Z2435,Z3326⟩,⟨⟨(R u30 Z669 30),(R (R Z5453 u36 36) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1598,Z7106,Z1598,Z1598⟩,Z2632,Z3609⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5761,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z7297 u28 28) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,(R u126 Z2813 126),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1007 84),Z6030,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),(R Z7472 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2856⟩,⟨⟨(R u7 Z337 7),(R (R Z4997 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z6845 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z7821,Z2254,Z2254⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨Z550,(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100),Z550,Z550⟩,⟨(R u84 Z1425 84),(R Z6994 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2482,Z3388⟩,⟨⟨(R u71 Z742 71),(R (R Z5594 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z7162,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4795 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z6742,Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7589 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2876⟩,⟨⟨(R u1 Z389 1),(R (R Z5206 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z6890,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2318 u46 46) u61 61),(R Z3118 u128 128)⟩,⟨⟨Z588,(R (R Z5397 u26 26) u90 90),Z588,Z588⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7039,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u121 Z2541 121),Z3447⟩,⟨⟨Z781,(R (R Z5671 u36 36) u100 100),Z781,Z781⟩,⟨(R (R Z1761 u100 100) u102 102),Z7214,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u84 Z2705 84),Z3750⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4866,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1079,Z6760,Z1079,Z1079⟩,⟨Z2151,(R Z7647 u28 28),Z2151,Z2151⟩,(R Z2925 u128 128)⟩,⟨⟨Z453,Z5276,Z453,Z453⟩,⟨Z1232,Z6910,Z1232,Z1232⟩,(R u126 Z2390 126),Z3257⟩,⟨⟨(R u93 Z635 93),(R (R Z5415 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R Z7075 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2602,Z3517⟩,⟨⟨Z864,(R (R Z5696 u36 36) u100 100),Z864,Z864⟩,⟨(R Z1897 u5 5),(R Z7255 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2758,Z3795⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4942 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),(R Z6790 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2194 43),(R Z7756 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R u121 Z2957 121)⟩,⟨⟨Z493,(R (R Z5344 u26 26) u90 90),Z493,Z493⟩,⟨Z1374,Z6954,Z1374,Z1374⟩,(R Z2448 u107 107),Z3341⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5470,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u30 Z1609 30),Z7123,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2645,Z3642⟩,⟨⟨(R u84 Z947 84),Z5769,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),(R Z7355 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2826,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4739 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1011 84),Z6606,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2024,(R Z7491 u28 28),Z2024,Z2024⟩,Z2860⟩,⟨⟨(R u7 Z341 7),(R (R Z5001 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z6866,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2281,Z7842,Z2281,Z2281⟩,(R u121 Z3048 121)⟩,⟨⟨Z557,(R (R Z5377 u26 26) u90 90),Z557,Z557⟩,⟨(R u84 Z1429 84),Z7017,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2503 u80 80) u128 128),Z3415⟩,⟨⟨(R u71 Z749 71),Z5613,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z7170,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2677,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4839 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1048 u5 5) u29 29),Z6746,(R (R Z1048 u5 5) u29 29),(R (R Z1048 u5 5) u29 29)⟩,⟨(R u57 Z2091 57),(R Z7593 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2885⟩,⟨⟨(R u1 Z398 1),Z5220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z6894,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2332,(R Z3123 u128 128)⟩,⟨⟨(R Z595 u80 80),(R (R Z5401 u26 26) u90 90),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7046,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u121 Z2548 121),Z3471⟩,⟨⟨Z811,(R (R Z5683 u36 36) u100 100),Z811,Z811⟩,⟨Z1765,Z7220,Z1765,Z1765⟩,Z2719,Z3758⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4882,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u30 Z1087 30),Z6766,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7727,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z2930 u128 128)⟩,⟨⟨(R Z466 u26 26),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u121 Z1276 121),(R Z6922 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2404,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z652,(R (R Z5444 u36 36) u100 100),Z652,Z652⟩,⟨Z1588,Z7084,Z1588,Z1588⟩,Z2610,Z3545⟩,⟨⟨Z897,(R (R Z5700 u36 36) u100 100),Z897,Z897⟩,⟨(R (R Z1921 u69 69) u102 102),Z7275,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R Z2767 u125 125),Z3803⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4947 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z6806,Z1129,Z1129⟩,⟨(R u43 Z2207 43),(R Z7763 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z514 u3 3),(R (R Z5348 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1379,(R Z6961 u28 28),Z1379,Z1379⟩,(R Z2452 u107 107),Z3355⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5485,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7133 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2651,Z3651⟩,⟨⟨Z958,Z5818,Z958,Z958⟩,⟨(R u7 Z1990 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2834,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1015 84),Z6725,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2055 u36 36),(R Z7529 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2865⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z6879,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2290 u100 100) u107 107),Z3071⟩,⟨⟨(R Z569 u28 28),(R (R Z5381 u26 26) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1439,Z7028,Z1439,Z1439⟩,Z2507,Z3425⟩,⟨⟨Z768,Z5648,Z768,Z768⟩,⟨Z1720,(R Z7198 u80 80),Z1720,Z1720⟩,(R (R Z2692 u20 20) u36 36),Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4844 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),Z6751,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2115 121),Z7598,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5248 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),Z6898,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2344 u125 125),Z3211⟩,⟨⟨Z599,(R (R Z5406 u26 26) u90 90),Z599,Z599⟩,⟨Z1560,Z7050,Z1560,Z1560⟩,Z2576,Z3489⟩,⟨⟨(R u1 Z823 1),(R (R Z5687 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7234,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z3762⟩⟩,⟨⟨⟨Z287,Z4888,Z287,Z287⟩,⟨Z1103,Z6774,Z1103,Z1103⟩,⟨Z2173,(R Z7743 u28 28),Z2173,Z2173⟩,(R u57 Z2947 57)⟩,⟨⟨Z481,(R (R Z5321 u26 26) u90 90),Z481,Z481⟩,⟨Z1341,(R Z6940 u80 80),Z1341,Z1341⟩,Z2425,Z3321⟩,⟨⟨Z657,(R (R Z5449 u36 36) u100 100),Z657,Z657⟩,⟨(R u93 Z1592 93),Z7094,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2619,Z3550⟩,⟨⟨(R Z915 u90 90),(R (R Z5704 u36 36) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1928 38),Z7280,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z2800 126),Z3818⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4951 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z6817,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2214 43),(R Z7767 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3018⟩,⟨⟨(R Z540 u67 67),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1386,Z6975,Z1386,Z1386⟩,Z2461,Z3373⟩,⟨⟨(R u7 Z713 7),Z5503,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7147,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2657,Z3671⟩,⟨⟨(R u84 Z999 84),Z5856,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R (R Z7446 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2848,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),Z5871,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),(R (R Z7451 u28 28) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2853⟩,⟨⟨Z334,(R (R Z4994 u36 36) u100 100),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z6841 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2248 43),Z7788,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u57 Z3029 57)⟩,⟨⟨Z546,(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),Z546,Z546⟩,⟨Z1391,Z6988,Z1391,Z1391⟩,(R (R Z2478 u46 46) u64 64),Z3384⟩,⟨⟨(R u7 Z722 7),(R (R Z5591 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z7157,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2662,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4792 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),Z6737,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7578 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2873⟩,⟨⟨(R u71 Z370 71),(R (R Z5203 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z6887,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,Z3105⟩,⟨⟨Z581,(R (R Z5394 u26 26) u90 90),Z581,Z581⟩,⟨(R u93 Z1487 93),Z7036,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u57 Z2518 57),Z3443⟩,⟨⟨Z777,(R (R Z5668 u36 36) u100 100),Z777,Z777⟩,⟨Z1758,Z7210,Z1758,Z1758⟩,(R u84 Z2699 84),Z3737⟩⟩,⟨⟨⟨Z141,Z4862,Z141,Z141⟩,⟨Z1076,Z6757,Z1076,Z1076⟩,⟨(R Z2131 u107 107),Z7622,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z2914⟩,⟨⟨(R u65 Z431 65),(R (R Z5257 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),Z6904,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2380 126),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u93 Z628 93),(R (R Z5412 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1578,Z7065,Z1578,Z1578⟩,Z2592,Z3503⟩,⟨⟨(R u65 Z849 65),(R (R Z5692 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1873 38),Z7247,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2749,Z3780⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z4937 u26 26) u90 90),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1118,(R Z6786 u80 80),Z1118,Z1118⟩,⟨Z2186,(R Z7752 u28 28),Z2186,Z2186⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z490 u90 90),(R (R Z5326 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1370,Z6948,Z1370,Z1370⟩,Z2437,Z3328⟩,⟨⟨Z683,Z5465,Z683,Z683⟩,⟨Z1604,Z7112,Z1604,Z1604⟩,Z2635,Z3611⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5763,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z7303 u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,(R u126 Z2816 126),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1008 84),Z6070,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R Z7483 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2857⟩,⟨⟨(R u7 Z338 7),(R (R Z4998 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z6846 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z7822,Z2258,Z2258⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨Z551,(R (R Z5374 u26 26) u90 90),Z551,Z551⟩,⟨Z1426,(R Z6996 u28 28),Z1426,Z1426⟩,Z2485,Z3390⟩,⟨⟨(R u71 Z745 71),(R (R Z5595 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z7164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4796 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1044 u5 5) u29 29),Z6743,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨Z2083,(R Z7590 u28 28),Z2083,Z2083⟩,Z2877⟩,⟨⟨(R u1 Z392 1),(R (R Z5207 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z6891 u28 28),Z1210,Z1210⟩,(R (R Z2320 u46 46) u61 61),(R Z3119 u128 128)⟩,⟨⟨Z592,(R (R Z5398 u26 26) u90 90),Z592,Z592⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7040,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u121 Z2542 121),Z3449⟩,⟨⟨Z782,(R (R Z5680 u36 36) u100 100),Z782,Z782⟩,⟨(R Z1762 u100 100),Z7215,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u84 Z2707 84),Z3753⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4867,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u30 Z1081 30),Z6761,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7648 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z2926 u128 128)⟩,⟨⟨(R Z461 u26 26),Z5290,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1235,Z6912,Z1235,Z1235⟩,(R u126 Z2393 126),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u93 Z641 93),(R (R Z5416 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),(R Z7078 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2605,Z3519⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5697 u36 36) u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1914,(R Z7256 u28 28),Z1914,Z1914⟩,Z2761,Z3799⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4944 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z6791 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u43 Z2196 43),(R Z7759 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u43 Z500 43),(R (R Z5345 u26 26) u90 90),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1375,Z6955,Z1375,Z1375⟩,(R Z2449 u107 107),Z3351⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5472,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1614,Z7126,Z1614,Z1614⟩,Z2646,Z3644⟩,⟨⟨(R u84 Z948 84),Z5771,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R Z7358 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2827,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1012 84),Z6614,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2030,Z7496,Z2030,Z2030⟩,Z2862⟩,⟨⟨(R u7 Z342 7),Z5031,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z6867,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2284,Z7843,Z2284,Z2284⟩,(R u121 Z3055 121)⟩,⟨⟨Z559,(R (R Z5378 u26 26) u90 90),Z559,Z559⟩,⟨Z1430,Z7020,Z1430,Z1430⟩,(R (R Z2504 u80 80) u128 128),Z3417⟩,⟨⟨(R u71 Z751 71),Z5615,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z7184,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2689 u20 20) u36 36),Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4841 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1049 u5 5) u29 29),Z6748,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u57 Z2093 57),(R Z7594 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2888⟩,⟨⟨(R u65 Z415 65),Z5221,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,Z6895,Z1217,Z1217⟩,Z2334,(R u126 Z3204 126)⟩,⟨⟨Z596,(R (R Z5402 u26 26) u90 90),Z596,Z596⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7047,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u121 Z2550 121),Z3472⟩,⟨⟨(R u1 Z814 1),(R (R Z5684 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u36 36),Z7223,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2731,Z3759⟩⟩,⟨⟨⟨Z247,Z4883,Z247,Z247⟩,⟨Z1088,(R Z6769 u28 28),Z1088,Z1088⟩,⟨Z2164,(R Z7735 u28 28),Z2164,Z2164⟩,(R u57 Z2939 57)⟩,⟨⟨Z470,(R (R Z5317 u26 26) u90 90),Z470,Z470⟩,⟨(R u121 Z1277 121),Z6928,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u43 Z2407 43),Z3317⟩,⟨⟨Z653,(R (R Z5446 u36 36) u100 100),Z653,Z653⟩,⟨Z1589,Z7088,Z1589,Z1589⟩,Z2611,Z3546⟩,⟨⟨(R u84 Z902 84),(R (R Z5701 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1922 u69 69) u102 102),Z7276,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R Z2769 u125 125),Z3805⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4948 u26 26) u90 90),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1132 7),(R Z6808 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2209 43),(R Z7764 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z522,(R (R Z5349 u26 26) u90 90),Z522,Z522⟩,⟨Z1381,Z6966,Z1381,Z1381⟩,(R Z2453 u107 107),Z3357⟩,⟨⟨Z705,Z5491,Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7134 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2652,Z3661⟩,⟨⟨(R Z969 u67 67),Z5831,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R Z7418 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2836,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4783,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1016 84),Z6731,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2064,Z7543,Z2064,Z2064⟩,Z2866⟩,⟨⟨(R u71 Z363 71),(R (R Z5198 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z6881,Z1182,Z1182⟩,(R Z2291 u107 107),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z574,(R (R Z5390 u26 26) u90 90),Z574,Z574⟩,⟨(R u84 Z1440 84),Z7029,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u57 Z2509 57),Z3427⟩,⟨⟨Z769,(R (R Z5664 u36 36) u100 100),Z769,Z769⟩,⟨(R u38 Z1729 38),(R Z7200 u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2693,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4845 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),Z6752,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2117 121),Z7603,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5250 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z6899,Z1222,Z1222⟩,(R Z2345 u125 125),Z3231⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5407 u26 26) u90 90),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨Z1562,Z7051,Z1562,Z1562⟩,(R (R Z2581 u54 54) u58 58),Z3491⟩,⟨⟨(R u65 Z840 65),(R (R Z5688 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7241,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R (R Z2741 u54 54) u61 61),Z3763⟩⟩,⟨⟨⟨Z290,Z4895,Z290,Z290⟩,⟨Z1105,Z6775,Z1105,Z1105⟩,⟨Z2175,(R Z7744 u28 28),Z2175,Z2175⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z484,(R (R Z5322 u26 26) u90 90),Z484,Z484⟩,⟨Z1352,(R Z6942 u80 80),Z1352,Z1352⟩,Z2429,Z3322⟩,⟨⟨Z663,(R (R Z5450 u36 36) u100 100),Z663,Z663⟩,⟨(R u93 Z1594 93),Z7096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2620,Z3551⟩,⟨⟨Z917,(R (R Z5705 u36 36) u100 100),Z917,Z917⟩,⟨(R u38 Z1931 38),Z7281,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z2803 126),Z3823⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4954 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z6819 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,(R Z7768 u28 28),Z2242,Z2242⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1387,Z6977,Z1387,Z1387⟩,Z2463,Z3375⟩,⟨⟨(R u7 Z714 7),Z5505,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z7148,Z1659,Z1659⟩,Z2658,Z3672⟩,⟨⟨(R u84 Z1000 84),Z5861,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1997 7),(R (R Z7447 u28 28) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2849,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1005 84),Z5872,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2016 71),(R (R Z7452 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2854⟩,⟨⟨(R u7 Z335 7),(R (R Z4995 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z6843 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2249 43),Z7791,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨Z547,(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),Z547,Z547⟩,⟨Z1392,Z6990,Z1392,Z1392⟩,(R (R Z2480 u46 46) u64 64),Z3385⟩,⟨⟨(R u7 Z723 7),(R (R Z5592 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z7158,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2663,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4793 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1021 84),(R Z6738 u28 28),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2080 u102 102),Z7587,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2874⟩,⟨⟨(R Z386 u80 80),(R (R Z5204 u26 26) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1206,Z6888,Z1206,Z1206⟩,Z2310,Z3107⟩,⟨⟨Z582,(R (R Z5395 u26 26) u90 90),Z582,Z582⟩,⟨(R u93 Z1490 93),Z7037,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2535 121),Z3445⟩,⟨⟨Z779,(R (R Z5669 u36 36) u100 100),Z779,Z779⟩,⟨(R (R Z1759 u100 100) u102 102),Z7211,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u84 Z2701 84),Z3738⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4863,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1077,Z6758,Z1077,Z1077⟩,⟨Z2136,Z7628,Z2136,Z2136⟩,Z2920⟩,⟨⟨Z436,Z5273,Z436,Z436⟩,⟨(R u84 Z1227 84),Z6905,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 Z2384 126),Z3255⟩,⟨⟨Z629,(R (R Z5413 u26 26) u90 90),Z629,Z629⟩,⟨(R Z1579 u29 29),(R Z7069 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2596,Z3505⟩,⟨⟨(R u65 Z856 65),(R (R Z5693 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1874 38),(R Z7253 u28 28),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z2755,Z3782⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4939 u26 26) u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1121,(R Z6787 u80 80),Z1121,Z1121⟩,⟨Z2187,(R Z7753 u28 28),Z2187,Z2187⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,Z6951,Z1372,Z1372⟩,Z2441,Z3335⟩,⟨⟨Z687,Z5466,Z687,Z687⟩,⟨Z1606,Z7113,Z1606,Z1606⟩,Z2640,Z3613⟩,⟨⟨(R Z943 u3 3),Z5766,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z7322 u28 28),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,(R Z2821 u102 102),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3885,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1009 84),(R Z6318 u80 80),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2022 71),(R Z7484 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2858⟩,⟨⟨(R u7 Z339 7),(R (R Z4999 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z6847 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,Z7828,Z2261,Z2261⟩,(R u121 Z3045 121)⟩,⟨⟨Z553,(R (R Z5375 u26 26) u90 90),Z553,Z553⟩,⟨Z1427,(R Z6997 u28 28),Z1427,Z1427⟩,Z2491,Z3412⟩,⟨⟨(R u71 Z746 71),(R (R Z5596 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z7166,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2668,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4797 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u5 5),Z6744,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7591 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z2878⟩,⟨⟨(R u1 Z395 1),(R (R Z5210 u36 36) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1212,Z6892,Z1212,Z1212⟩,Z2323,(R Z3120 u128 128)⟩,⟨⟨(R Z593 u80 80),(R (R Z5399 u26 26) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7042,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u121 Z2544 121),Z3469⟩,⟨⟨Z783,(R (R Z5681 u36 36) u100 100),Z783,Z783⟩,⟨(R Z1763 u102 102),Z7216,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u84 Z2710 84),Z3754⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4876,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,Z6762,Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7649 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z2928 u128 128)⟩,⟨⟨Z462,Z5308,Z462,Z462⟩,⟨(R u57 Z1250 57),Z6915,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2401,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z644 93),(R (R Z5417 u26 26) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1583 93),(R Z7080 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2607,Z3521⟩,⟨⟨(R Z887 u20 20),(R (R Z5698 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1919 u69 69) u102 102),Z7261,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z2764,Z3800⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4945 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z6792 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u43 Z2198 43),(R Z7760 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u43 Z503 43),(R (R Z5346 u26 26) u90 90),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1377,Z6959,Z1377,Z1377⟩,(R Z2450 u107 107),Z3352⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5481,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u30 Z1620 30),Z7127,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2647,Z3645⟩,⟨⟨(R u84 Z950 84),Z5772,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z7360 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2830,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4768 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z6713,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2038,Z7508,Z2038,Z2038⟩,Z2863⟩,⟨⟨(R u7 Z343 7),(R (R Z5193 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z6868,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2287,Z7847,Z2287,Z2287⟩,(R u121 Z3057 121)⟩,⟨⟨Z561,(R (R Z5379 u26 26) u90 90),Z561,Z561⟩,⟨(R u84 Z1437 84),Z7021,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2505 u80 80) u128 128),Z3420⟩,⟨⟨(R Z754 u80 80),Z5616,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1706,(R (R Z7192 u28 28) u80 80),Z1706,Z1706⟩,(R (R Z2690 u20 20) u36 36),Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4842 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),(R Z6749 u80 80),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7595 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z2897⟩,⟨⟨(R u65 Z418 65),(R (R Z5235 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z6896,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2336,(R u126 Z3207 126)⟩,⟨⟨(R Z597 u80 80),(R (R Z5404 u26 26) u90 90),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7048,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u121 Z2551 121),Z3473⟩,⟨⟨(R u1 Z817 1),(R (R Z5685 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z7226,Z1803,Z1803⟩,Z2735,Z3760⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4884,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u30 Z1090 30),Z6770,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2166,(R Z7737 u28 28),Z2166,Z2166⟩,(R u57 Z2940 57)⟩,⟨⟨Z473,(R (R Z5319 u26 26) u90 90),Z473,Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z6936 u28 28) u80 80),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2411,Z3318⟩,⟨⟨Z654,(R (R Z5447 u36 36) u100 100),Z654,Z654⟩,⟨(R u93 Z1590 93),Z7089,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2612,Z3547⟩,⟨⟨(R u84 Z903 84),(R (R Z5702 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u69 69),Z7277,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2770 u125 125),Z3806⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4949 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z6811,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2210 43),(R Z7765 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z525,(R (R Z5350 u26 26) u90 90),Z525,Z525⟩,⟨Z1384,Z6970,Z1384,Z1384⟩,Z2454,Z3359⟩,⟨⟨(R u7 Z707 7),Z5493,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7139,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2655,Z3663⟩,⟨⟨(R u84 Z997 84),Z5833,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R (R Z7424 u28 28) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2838,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4786 u26 26) u90 90),Z35,Z35⟩,⟨(R u84 Z1017 84),Z6732,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2076,Z7550,Z2076,Z2076⟩,Z2868⟩,⟨⟨(R u71 Z364 71),(R (R Z5200 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z6884,Z1191,Z1191⟩,(R (R Z2292 u100 100) u107 107),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z575,(R (R Z5391 u26 26) u90 90),Z575,Z575⟩,⟨(R Z1443 u90 90),Z7030,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u57 Z2512 57),Z3428⟩,⟨⟨Z770,(R (R Z5665 u36 36) u100 100),Z770,Z770⟩,⟨Z1732,Z7203,Z1732,Z1732⟩,Z2694,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4846 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),Z6753,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2119 121),Z7612,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2908⟩,⟨⟨(R u65 Z427 65),(R (R Z5252 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,Z6900,Z1223,Z1223⟩,(R Z2346 u125 125),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),(R (R Z5408 u26 26) u90 90),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1563,Z7052,Z1563,Z1563⟩,(R (R Z2582 u54 54) u58 58),Z3498⟩,⟨⟨(R u65 Z843 65),(R (R Z5689 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z7243,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R (R Z2744 u54 54) u61 61),Z3775⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4921 u26 26) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,Z6776,Z1108,Z1108⟩,⟨Z2177,(R Z7748 u28 28),Z2177,Z2177⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z487 u90 90),(R (R Z5323 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1358,(R Z6943 u80 80),Z1358,Z1358⟩,Z2430,Z3323⟩,⟨⟨(R u30 Z664 30),(R (R Z5451 u36 36) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1595 93),(R Z7097 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2623,Z3572⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5706 u36 36) u100 100),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u38 Z1937 38),Z7287,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u126 Z2807 126),Z3824⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4979 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z6825,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2243 43),Z7779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨Z1388,Z6978,Z1388,Z1388⟩,Z2472,Z3376⟩,⟨⟨(R u7 Z716 7),Z5507,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z7152,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2659,Z3674⟩,⟨⟨(R u84 Z1001 84),Z5862,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),(R (R Z7448 u28 28) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2850,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1006 84),Z5998,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2018 71),(R Z7471 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2855⟩,⟨⟨(R u7 Z336 7),(R (R Z4996 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z6844 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2252 43),Z7808,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u57 Z3031 57)⟩,⟨⟨Z548,(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100),Z548,Z548⟩,⟨Z1393,Z6991,Z1393,Z1393⟩,Z2481,Z3386⟩,⟨⟨(R u7 Z725 7),(R (R Z5593 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2664,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4794 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1022 84),Z6741,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2081 u100 100),(R Z7588 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2875⟩,⟨⟨Z387,(R (R Z5205 u26 26) u90 90),Z387,Z387⟩,⟨(R Z1207 u20 20),Z6889,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R Z2316 u46 46) u61 61),Z3117⟩,⟨⟨Z587,(R (R Z5396 u26 26) u90 90),Z587,Z587⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7038 u80 80),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u121 Z2538 121),Z3446⟩,⟨⟨Z780,(R (R Z5670 u36 36) u100 100),Z780,Z780⟩,⟨(R (R Z1760 u100 100) u102 102),Z7213,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2703,Z3739⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4865,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u30 Z1078 30),Z6759,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2145,Z7639,Z2145,Z2145⟩,Z2923⟩,⟨⟨Z440,Z5275,Z440,Z440⟩,⟨Z1228,Z6906,Z1228,Z1228⟩,(R u126 Z2386 126),Z3256⟩,⟨⟨(R u93 Z631 93),(R (R Z5414 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R (R Z7072 u28 28) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2598,Z3506⟩,⟨⟨Z859,(R (R Z5695 u36 36) u100 100),Z859,Z859⟩,⟨(R u38 Z1879 38),(R Z7254 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2757,Z3789⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R Z6789 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,(R Z7755 u28 28),Z2188,Z2188⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z492 u90 90),(R (R Z5342 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1373,Z6953,Z1373,Z1373⟩,Z2443,Z3337⟩,⟨⟨Z696,Z5468,Z696,Z696⟩,⟨(R u30 Z1608 30),Z7121,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2644,Z3641⟩,⟨⟨(R u84 Z945 84),Z5768,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1977,(R Z7353 u28 28),Z1977,Z1977⟩,Z2825,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4735 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R Z6410 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z7486 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2859⟩,⟨⟨(R u7 Z340 7),(R (R Z5000 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6863,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z7840,Z2280,Z2280⟩,(R u121 Z3046 121)⟩,⟨⟨Z555,(R (R Z5376 u26 26) u90 90),Z555,Z555⟩,⟨(R u84 Z1428 84),(R Z6999 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2501 u128 128),Z3413⟩,⟨⟨(R u71 Z748 71),(R (R Z5597 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z7168,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2671,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4798 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1047 u5 5) u29 29),Z6745,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R u57 Z2089 57),(R Z7592 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2884⟩,⟨⟨(R u1 Z396 1),Z5212,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z6893,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2330,Z3121⟩,⟨⟨(R Z594 u80 80),(R (R Z5400 u26 26) u90 90),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7043 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u121 Z2547 121),Z3470⟩,⟨⟨Z784,(R (R Z5682 u36 36) u100 100),Z784,Z784⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z7217 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R Z2713 u100 100),Z3756⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4878,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1084 30),Z6763,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7693 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z2929 u128 128)⟩,⟨⟨(R Z465 u26 26),(R (R Z5314 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6916,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u43 Z2402 43),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z647 u69 69),(R (R Z5431 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1586,Z7082,Z1586,Z1586⟩,Z2608,Z3524⟩,⟨⟨(R u84 Z894 84),(R (R Z5699 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1920 u69 69) u102 102),Z7272,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R Z2766 u125 125),Z3801⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4946 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z6802,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2204 43),(R Z7762 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u43 Z509 43),(R (R Z5347 u26 26) u90 90),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1378,Z6960,Z1378,Z1378⟩,Z2451,Z3353⟩,⟨⟨(R Z703 u94 94),Z5482,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1637,(R Z7128 u28 28),Z1637,Z1637⟩,Z2649,Z3649⟩,⟨⟨(R u84 Z952 84),Z5782,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z7389,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2832,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4772 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1014 84),(R Z6716 u80 80),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u38 Z2044 38),Z7518,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2864⟩,⟨⟨(R u7 Z344 7),(R (R Z5195 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z6871,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7851,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R u121 Z3059 121)⟩,⟨⟨Z564,(R (R Z5380 u26 26) u90 90),Z564,Z564⟩,⟨(R u84 Z1438 84),Z7027,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2506 u80 80) u128 128),Z3422⟩,⟨⟨Z761,Z5630,Z761,Z761⟩,⟨Z1712,(R Z7195 u80 80),Z1712,Z1712⟩,(R (R Z2691 u20 20) u36 36),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4843 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),Z6750,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7596 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),Z5246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z6897,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2342 u125 125),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z598 u80 80),(R (R Z5405 u26 26) u90 90),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1553,Z7049,Z1553,Z1553⟩,Z2560,Z3475⟩,⟨⟨(R u1 Z821 1),(R (R Z5686 u36 36) u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7227,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z2738,Z3761⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4886,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u30 Z1093 30),Z6772,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2171,(R Z7738 u28 28),Z2171,Z2171⟩,(R u57 Z2945 57)⟩,⟨⟨Z479,(R (R Z5320 u26 26) u90 90),Z479,Z479⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6939 u80 80),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u43 Z2413 43),Z3319⟩,⟨⟨(R u30 Z655 30),(R (R Z5448 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u93 Z1591 93),Z7090,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2613,Z3548⟩,⟨⟨(R u84 Z906 84),(R (R Z5703 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u38 Z1925 38),Z7278,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z2771 u125 125),Z3808⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4950 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z6815,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2212 43),(R Z7766 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z531,(R (R Z5351 u26 26) u90 90),Z531,Z531⟩,⟨Z1385,Z6971,Z1385,Z1385⟩,Z2459,Z3372⟩,⟨⟨(R u7 Z710 7),Z5502,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7146,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2656,Z3670⟩,⟨⟨(R u84 Z998 84),Z5846,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1995 7),(R (R Z7444 u28 28) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2847,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4787 u26 26) u36 36) u90 90) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R Z6733 u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7564,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2869⟩,⟨⟨(R u71 Z366 71),(R (R Z5201 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z6885,Z1197,Z1197⟩,(R (R Z2293 u100 100) u107 107),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z576,(R (R Z5392 u26 26) u90 90),Z576,Z576⟩,⟨(R u93 Z1484 93),Z7032,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u57 Z2515 57),Z3434⟩,⟨⟨Z771,(R (R Z5666 u36 36) u100 100),Z771,Z771⟩,⟨(R Z1736 u36 36),Z7204,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u84 Z2696 84),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4847 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R Z6754 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2126 121),Z7615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2910⟩,⟨⟨(R u65 Z428 65),(R (R Z5253 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R Z6902 u80 80),Z1224,Z1224⟩,(R Z2347 u125 125),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z5409 u26 26) u90 90),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R Z1574 u29 29),(R Z7058 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R Z2585 u54 54) u58 58),Z3500⟩,⟨⟨(R u65 Z845 65),(R (R Z5690 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u67 67) u107 107),Z7244,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R Z2745 u61 61),Z3776⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4925 u36 36) u100 100),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1109,(R Z6780 u80 80),Z1109,Z1109⟩,⟨Z2183,(R Z7750 u28 28),Z2183,Z2183⟩,(R u121 Z2951 121)⟩,⟨⟨Z488,(R (R Z5324 u26 26) u90 90),Z488,Z488⟩,⟨(R Z1363 u28 28),Z6946,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2431,Z3325⟩,⟨⟨(R u30 Z666 30),(R (R Z5452 u36 36) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1597,Z7100,Z1597,Z1597⟩,Z2625,Z3606⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5707 u36 36) u100 100),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z7290,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,(R u126 Z2809 126),Z3825⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4990,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z6835,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2245 43),Z7780,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨Z1389,Z6985,Z1389,Z1389⟩,(R (R Z2475 u46 46) u64 64),Z3378⟩,⟨⟨(R u7 Z719 7),(R (R Z5588 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z7153,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2660,Z3675⟩,⟨⟨(R u84 Z1002 84),Z5867,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2010 71),(R (R Z7449 u28 28) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2851,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31268 ok31268)
