import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s21111 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918828888695078956) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 119854821359706) (lf 102816082649251) (lf 102816082649251)) (lf 1008921229322190992) (lf 16577781975)) (node (node (lf 81605370723245044590002182) (lf 1080962874669400116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8120623157) (lf 1130494775867523092) (lf 8120623157) (lf 8120623157)) (lf 119311374647448) (lf 3195211)) (node (node (lf 48930482233353) (lf 981886980462428218) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 138004279394352) (lf 13624713411) (lf 13624713411)) (lf 6913040483) (lf 131950724382820)) (node (node (lf 123708011454621) (lf 117654858416200) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385855918090) (lf 8560172032700990390284) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 827469) (lf 819740898920677404))) (node (node (node (lf 873787397950750852) (lf 94566053920812) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1433647) (lf 139646433427556) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 140203773386943)) (node (node (lf 5436088337) (lf 8043699250522946633782) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 1130534358689366042) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3539291)) (node (node (lf 85231410240267290920763402) (lf 9372026955618059157562) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 1130531062973005892) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777095) (lf 810731503863889944)) (node (node (lf 15235080355) (lf 126451891093576) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 972868784883105830) (lf 121510062301387) (lf 121510062301387)) (lf 140203907735727) (lf 85768618442780))) (node (node (node (lf 319495) (lf 98962757976116) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1130493675550572552) (lf 16040583343) (lf 16040583343)) (lf 14967054551) (lf 3162383)) (node (node (lf 1728659) (lf 100062672486454) (lf 1728659) (lf 1728659)) (node (lf 96111964126363120197550110) (lf 1130514568150859812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 105785658228184424664121374) (lf 3391859)) (node (node (lf 1279039888305635348) (lf 963875880085143616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117661570228418) (lf 1130534362850115672) (lf 117661570228418) (lf 117661570228418)) (lf 7047274597) (lf 83569595187224)) (node (node (lf 127005875364007) (lf 8265105231896812109908) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 8560262135479863541828) (lf 6375989323) (lf 6375989323)) (lf 16175136976) (lf 9371981903129110954012))) (node (node (node (lf 1663115) (lf 8265123228703135580212) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 1130491476795719692) (lf 12550824083) (lf 12550824083)) (lf 53332287332425) (lf 3309873)) (node (node (lf 117110136348821) (lf 918836583665827898) (lf 117110136348821) (lf 117110136348821)) (node (lf 1144019321196298414) (lf 1130511270018580522) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1843297) (lf 3441023)) (node (node (lf 4228112411) (lf 1080969471202246720) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 909801896485978120) (lf 57729796874309) (lf 57729796874309)) (lf 16108036326) (lf 9371927857734559154200)) (node (node (lf 7046832165) (lf 117654858530902) (lf 7046832165) (lf 7046832165)) (lf 1712209) (lf 1859763) (lf 8264961094718503436332)))) (node (node (node (node (lf 548899) (lf 954857686116761644) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 1080987063388242016) (lf 837765199679471754) (lf 837765199679471754)) (lf 6107603027) (lf 2089211)) (node (node (lf 1433739) (lf 837769594302578742) (lf 1433739) (lf 1433739)) (node (lf 991287) (lf 1130491477735243802) (lf 991287) (lf 991287)) (lf 52232909840411) (lf 3342673)) (node (node (lf 10805780617) (lf 1008908578226700346) (lf 10805780617) (lf 10805780617)) (node (lf 14161600707) (lf 1130512370872401982) (lf 14161600707) (lf 14161600707)) (lf 15504007331) (lf 7527046284777389129752)) (node (node (lf 123708011454609) (lf 1080983764853276744) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982156300482) (lf 972865486348222496) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129856929895) (lf 7527109337371195686940))) (node (node (node (lf 4630585349) (lf 7527091336166825705524) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 1144040757646000230) (lf 7449485359) (lf 7449485359)) (lf 117112149942421) (lf 1148555359906676926)) (node (node (lf 14026940557) (lf 8265096208204882935862) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 137999447097376) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101305037) (lf 3408225)) (node (node (lf 120407060603027) (lf 1080969471201968192) (lf 120407060603027) (lf 120407060603027)) (node (lf 112163408068740) (lf 1130522267014070342) (lf 112163408068740) (lf 112163408068740)) (lf 127008828350631) (lf 7527136356769936703512)) (node (node (lf 6778429477) (lf 139646433427528) (lf 6778429477) (lf 6778429477)) (node (lf 114912724033677) (lf 8781695105466144456742) (lf 114912724033677) (lf 114912724033677)) (lf 1144046262788341934) (lf 954848890023739420))) (node (node (node (lf 79791760533807327459983364) (lf 8265060178308352278580) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91882494649641645491191824) (lf 1130507969201946632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 9076798002144061571270) (lf 3293455)) (node (node (lf 46731190542357) (lf 100063612059702) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691405487) (lf 1130496976098770982) (lf 106115691405487) (lf 106115691405487)) (lf 123710025162959) (lf 3375481)) (node (node (lf 121506840682651) (lf 981890278594658368) (lf 121506840682651) (lf 121506840682651)) (node (lf 1035945575865442498) (lf 1103512766159634536) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7047274569) (lf 7896161310237346398232)) (node (node (lf 3288653861) (lf 1008922872817385556) (lf 3288653861) (lf 3288653861)) (node (lf 7449862223) (lf 8560262136579375169606) (lf 7449862223) (lf 7449862223)) (lf 2056437) (lf 1080949680529866780))) (node (node (node (lf 81000834017446539126980612) (lf 1008905279289163828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134152566751396) (lf 134699570036748) (lf 134152566751396) (lf 134152566751396)) (lf 48933972287513) (lf 3506491)) (node (node (lf 7822230218758660702340) (lf 102261695512634) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356162593) (lf 1130522265135022122) (lf 35738356162593) (lf 35738356162593)) (lf 1585320401054597152) (lf 837764098019508268)) (node (node (lf 35736342732825) (lf 112156897542216) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 7305793433487435923464) (lf 57729259970569) (lf 57729259970569)) (lf 7449960491) (lf 1008889887468552216)) (node (node (lf 7046832137) (lf 117655798104150) (lf 7046832137) (lf 7046832137)) (lf 101553310987325458780586000) (lf 2007221) (lf 837764093523214380)))) (node (node (node (node (lf 1335429) (lf 981879283881033772) (lf 1335429) (lf 1335429)) (node (lf 3288703019) (lf 1144037459111116896) (lf 3288703019) (lf 3288703019)) (lf 14295916739) (lf 2007261)) (node (node (lf 1187857) (lf 864791192066850870) (lf 1187857) (lf 1187857)) (node (lf 8120705077) (lf 1130507970409906202) (lf 8120705077) (lf 8120705077)) (lf 1558295504352788506) (lf 3473749)) (node (node (lf 119307280490633) (lf 102262635266106) (lf 119307280490633) (lf 119307280490633)) (node (lf 8338874188302428700867) (lf 1130525565012131902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7047258181) (lf 7084360455804573614104)) (node (node (lf 1335331) (lf 123152416637000) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 8560199065293870940192) (lf 981896882577490058) (lf 981896882577490058)) (lf 69826438324303) (lf 864776895194464284))) (node (node (node (lf 13221568645) (lf 819754094939258932) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 1144046255204139120) (lf 4228243495) (lf 4228243495)) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 1204243) (lf 963870382929657910) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 1130517866417356832) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14832738461) (lf 3457381)) (node (node (lf 981870491076804746) (lf 918839885153534016) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687899719) (lf 1130517869235929162) (lf 56630687899719) (lf 56630687899719)) (lf 9076870068535266394310) (lf 864774698050256920)) (node (node (lf 98967590576290) (lf 112157300392012) (lf 98967590576290) (lf 98967590576290)) (node (lf 990904631520952460) (lf 7969876249829001691198) (lf 990904631520952460) (lf 990904631520952460)) (lf 1974385) (lf 981870487788011548))) (node (node (node (lf 10201727113) (lf 8265096207105371308084) (lf 10201727113) (lf 10201727113)) (node (lf 3959873587) (lf 1130517864806744072) (lf 3959873587) (lf 3959873587)) (lf 66526426882133) (lf 3440925)) (node (node (lf 99516071190675) (lf 7896071256936496496698) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200686117039) (lf 1130512369261789222) (lf 140200686117039) (lf 140200686117039)) (lf 140202699612375) (lf 3473785)) (node (node (lf 121506572181645) (lf 1008911876761583680) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 8560027915313891016712) (lf 40136939708425) (lf 40136939708425)) (lf 8121032805) (lf 954846691940007960)) (node (node (lf 401447) (lf 116556286427220) (lf 401447) (lf 401447)) (lf 16040730831) (lf 2056439) (lf 7527082324569524437036))) (node (node (node (lf 112711552835717) (lf 98963160858676) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1130514566540247052) (lf 1499191) (lf 1499191)) (lf 66526963769369) (lf 3350935)) (node (node (lf 14429905043) (lf 8486421110491804434490) (lf 14429905043) (lf 14429905043)) (node (lf 12953567392) (lf 138001460478000) (lf 12953567392) (lf 12953567392)) (lf 123710025179345) (lf 98965375500340)) (node (node (lf 87045020344130017658339344) (lf 1008922871206674504) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745161) (lf 7674737322161552801800) (lf 57730333745161) (lf 57730333745161)) (lf 13355938164155175485482) (lf 1143997876692353048)) (node (node (lf 32438747488291) (lf 119853881786458) (lf 32438747488291) (lf 32438747488291)) (lf 123709085573325) (lf 8121147447) (lf 9371783753541599313964)))) (node (node (node (node (lf 1597579) (lf 1080958476085919788) (lf 1597579) (lf 1597579)) (node (lf 11611226276) (lf 8053932132) (lf 11611226276) (lf 11611226276)) (lf 14430134419) (lf 1720444884563640414)) (node (node (lf 2214731785) (lf 1035927976699035702) (lf 2214731785) (lf 2214731785)) (node (lf 532505) (lf 1130517866014703642) (lf 532505) (lf 532505)) (lf 9224371956933029609626) (lf 3391835)) (node (node (lf 32437673631771) (lf 9371981919621785370682) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 1130512371275055172) (lf 55531042054213) (lf 55531042054213)) (lf 108203214782563847118798918) (lf 8043591147639215128600)) (node (node (lf 12013838499) (lf 126450683117640) (lf 12013838499) (lf 12013838499)) (node (lf 5436448843) (lf 8560036937906308562980) (lf 5436448843) (lf 5436448843)) (lf 140203907735783) (lf 864776897476165660))) (node (node (node (lf 11074183301) (lf 7527136372163099492404) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 1130484879457419272) (lf 12819226795) (lf 12819226795)) (lf 1761367) (lf 3178761)) (node (node (lf 1220755) (lf 9371927874227233570870) (lf 1220755) (lf 1220755)) (node (lf 35738356244535) (lf 1130534359092019232) (lf 35738356244535) (lf 35738356244535)) (lf 53332690034767) (lf 3285391)) (node (node (lf 18143888236565) (lf 954868681233039424) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 1130534361910591562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870067985174806694) (lf 9371810764144247308312)) (node (node (lf 56628540137507) (lf 1080976068272013388) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 8560199085085080240196) (lf 5436465223) (lf 5436465223)) (lf 132507192074449) (lf 1080949679992897564))) (node (node (node (lf 614411) (lf 8265105214304626065460) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 1130531058946473992) (lf 12148170899) (lf 12148170899)) (lf 53332287348761) (lf 3211559)) (node (node (lf 117108525703317) (lf 864793390150582330) (lf 117108525703317) (lf 117108525703317)) (node (lf 140200551833775) (lf 1130525563401519142) (lf 140200551833775) (lf 140200551833775)) (lf 1144037465621479638) (lf 3416479)) (node (node (lf 990879889489035404) (lf 105561170149440) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57730333745223) (lf 7969741112153366380552) (lf 57730333745223) (lf 57730333745223)) (lf 8121032777) (lf 9371909843336049639448)) (node (node (lf 860199) (lf 1144030862041350228) (lf 860199) (lf 860199)) (lf 14966972615) (lf 2056419) (lf 810742498040643628))) (node (node (node (lf 7527046280383705464964) (lf 1035926877456089140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220161190) (lf 1103509461450686476) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123709622509721) (lf 3162439)) (node (node (lf 14362787986) (lf 8043744288718243676218) (lf 14362787986) (lf 14362787986)) (node (lf 4765294659) (lf 138002668585008) (lf 4765294659) (lf 4765294659)) (lf 1013431976714764448) (lf 102263910383674)) (node (node (lf 106113677893785) (lf 116556286296136) (lf 106113677893785) (lf 106113677893785)) (node (lf 58829979623499) (lf 8560226073697495678984) (lf 58829979623499) (lf 58829979623499)) (lf 876589) (lf 774704902646890524)) (node (node (lf 90068884532267570048622602) (lf 8855473103149164445786) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 123709085556881) (lf 7986798647) (lf 864785693569187884))))) (node (node (node (node (node (lf 548869) (lf 918828889097732140) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 1144034160576118874) (lf 783720904639398026) (lf 783720904639398026)) (lf 1080987069898670224) (lf 16577781943)) (node (node (lf 1187979) (lf 7084387493895012302902) (lf 1187979) (lf 1187979)) (node (lf 532535) (lf 134700106907668) (lf 532535) (lf 532535)) (lf 123159866687640) (lf 3244363)) (node (node (lf 10805780629) (lf 8855419042361449857082) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 138004682096688) (lf 14161584323) (lf 14161584323)) (lf 7181475939) (lf 131950724382826)) (node (node (lf 106113677861009) (lf 117655797940296) (lf 106113677861009) (lf 106113677861009)) (node (lf 99740291233317385788735498) (lf 8191237155624174780436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 827437) (lf 819740902141902876))) (node (node (node (lf 1089541) (lf 1144008871808679980) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 126451891126374) (lf 3288719403) (lf 3288719403)) (lf 1531272257522516036) (lf 1148555360443678942)) (node (node (lf 5436219409) (lf 918834386253217846) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 1130494776672829472) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14832853197) (lf 3277151)) (node (node (lf 85232590957989897477251082) (lf 1144016568390189114) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289221) (lf 1130534361507938372) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777063) (lf 9371756720948718764056)) (node (node (lf 15235113123) (lf 131948912394312) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1044926379994775590) (lf 114912724082829) (lf 114912724082829)) (lf 140203773452495) (lf 85769021095964))) (node (node (node (lf 581639) (lf 98963160629300) (lf 581639) (lf 581639)) (node (lf 1071961176664260774) (lf 1130494775062216712) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804250415303) (lf 3211535)) (node (node (lf 14161240211) (lf 100063612010550) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608856825886) (lf 1130517866685792292) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 105785658223678075989245982) (lf 3424627)) (node (node (lf 1279039888305586188) (lf 963875880487796800) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 126457663250626) (lf 1103509466953613406) (lf 126457663250626) (lf 126457663250626)) (lf 7584161895) (lf 83569997840408)) (node (node (lf 100067236438178) (lf 963886875604074580) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731147) (lf 8781623064364780814404) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 1080949679992946716))) (node (node (node (lf 1155085) (lf 981883681524891700) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 1130493675819008012) (lf 3557187605) (lf 3557187605)) (lf 66526963769429) (lf 3424565)) (node (node (lf 117110136283269) (lf 981886979388538938) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 1130512369530224682) (lf 1581121) (lf 1581121)) (lf 53332689952801) (lf 3506559)) (node (node (lf 6375596059) (lf 105561170198592) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 972852292208689160) (lf 44535120437257) (lf 44535120437257)) (lf 1966313) (lf 1008889886126374936)) (node (node (lf 7046733833) (lf 1080981565830103126) (lf 7046733833) (lf 7046733833)) (lf 53331750395977) (lf 1728691) (lf 819749696892747820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265123224305089069100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 123153356193888) (lf 1417261) (lf 1417261)) (lf 6107619411) (lf 2056411)) (node (node (lf 1695883) (lf 8043645207327418089526) (lf 1695883) (lf 1695883)) (node (lf 8120623129) (lf 1130494776270176282) (lf 8120623129) (lf 8120623129)) (lf 1558297154224275530) (lf 3375445)) (node (node (lf 14563942553) (lf 9371954898024021098554) (lf 14563942553) (lf 14563942553)) (node (lf 15235342531) (lf 1130514569895690302) (lf 15235342531) (lf 15235342531)) (lf 126459072495778) (lf 774702705502683160)) (node (node (lf 864779649611399312) (lf 1144034160575987784) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8043708269824413548682) (lf 7969849211738563002400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826572574827) (lf 8043618171436002656284))) (node (node (node (lf 9463472261) (lf 7896026217641687826484) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 131949449314410) (lf 3154468903) (lf 3154468903)) (lf 121510599237781) (lf 9408965512754617893054)) (node (node (lf 10805715081) (lf 954863183272247350) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276715) (lf 1130507970812559392) (lf 105015911276715) (lf 105015911276715)) (lf 15101304989) (lf 3440993)) (node (node (lf 120409073885339) (lf 8265060184905422045248) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561454579844) (lf 1130525565549002822) (lf 116561454579844) (lf 116561454579844)) (lf 135805726941351) (lf 7822284261949826400280)) (node (node (lf 99517413499043) (lf 954875279242330188) (lf 99517413499043) (lf 99517413499043)) (node (lf 990906280989769924) (lf 972881979022753840) (lf 990906280989769924) (lf 990906280989769924)) (lf 1080995317645164718) (lf 8855392004271011168284))) (node (node (node (lf 83572548509828) (lf 918833286741590068) (lf 83572548509828) (lf 83572548509828)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3326223)) (node (node (lf 46732801155093) (lf 1144014369366818870) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117051) (lf 137999849750566) (lf 140200686117051) (lf 140200686117051)) (lf 140202833862871) (lf 3408249)) (node (node (lf 86322065875085) (lf 981890278997311552) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 8560009900915381501960) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642341) (lf 8265096191712208519192)) (node (node (lf 319525) (lf 9371954912317672259668) (lf 319525) (lf 319525)) (node (lf 14027448523) (lf 8560262142076933308496) (lf 14027448523) (lf 14027448523)) (lf 2007267) (lf 9372026939125384740892))) (node (node (node (lf 81000834017453136398098442) (lf 1008905279691817012) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152566751380) (lf 137998104920076) (lf 134152566751380) (lf 134152566751380)) (lf 66526426865689) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 1080966172667084858) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477601) (lf 1130525563669954602) (lf 4362477601) (lf 4362477601)) (lf 123710025212121) (lf 94567328940076)) (node (node (lf 53328528777241) (lf 112157300195400) (lf 53328528777241) (lf 53328528777241)) (node (lf 57730333810761) (lf 7674728314962298044424) (lf 57730333810761) (lf 57730333810761)) (lf 7181262891) (lf 9371954879332323426328)) (node (node (lf 860169) (lf 1144031961552863318) (lf 860169) (lf 860169)) (lf 101553901283135817486237712) (lf 8523817079) (lf 7527109346167288709164)))) (node (node (node (node (lf 1597573) (lf 1008900881242652716) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1080990361923141732) (lf 24741897609229) (lf 24741897609229)) (lf 14295916691) (lf 16779215068)) (node (node (lf 1140957193) (lf 954863182198407222) (lf 1140957193) (lf 1140957193)) (node (lf 434201) (lf 1130511268944838682) (lf 434201) (lf 434201)) (lf 12765570287405265141786) (lf 3490133)) (node (node (lf 119307817394313) (lf 1144016568390025274) (lf 119307817394313) (lf 119307817394313)) (node (lf 1613893) (lf 1103509464806129726) (lf 1613893) (lf 1613893)) (lf 13134550210374361710628) (lf 810731500642664472)) (node (node (lf 2886000675) (lf 1080987063388209224) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 7969930276531855818784) (lf 981897982089117834) (lf 981897982089117834)) (lf 110621361578709332567638062) (lf 8043645193033766928412))) (node (node (node (lf 10000375941) (lf 819754095341912116) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1103458883646619656) (lf 7449468967) (lf 7449468967)) (lf 9003002018649834406036) (lf 3318163)) (node (node (lf 1812111379) (lf 963870383869182006) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998013082) (lf 1130525562998865952) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8265136760400524181660) (lf 3408231)) (node (node (lf 981886983818403978) (lf 7896161332227578953792) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 98530627489893313900199942) (lf 1130522267282505802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8781695141208057757862) (lf 864774698452910104)) (node (node (lf 94569074278532) (lf 1080976068271964236) (lf 94569074278532) (lf 94569074278532)) (node (lf 990906280989720716) (lf 7674737355146901635140) (lf 990906280989720716) (lf 990906280989720716)) (lf 7584211049) (lf 8486511165991677591580))) (node (node (node (lf 106507) (lf 954862083760619572) (lf 106507) (lf 106507)) (node (lf 12282405043) (lf 1130522262853320712) (lf 12282405043) (lf 12282405043)) (lf 48934106603545) (lf 3490077)) (node (node (lf 99516339626131) (lf 8043645209526441345082) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911309487) (lf 1130514568285077542) (lf 105015911309487) (lf 105015911309487)) (lf 140202699612367) (lf 3506553)) (node (node (lf 990879889489084564) (lf 1008911877701107776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852103) (lf 6272640657369000624136) (lf 48933703852103) (lf 48933703852103)) (lf 7047258185) (lf 8043744270026546003992)) (node (node (lf 3288653833) (lf 1080980466318524500) (lf 3288653833) (lf 3288653833)) (lf 13893198023) (lf 2023651) (lf 8043591158634331406380))) (node (node (node (lf 112711552966797) (lf 1080962874132430900) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309031) (lf 1130517865075179532) (lf 4228309031) (lf 4228309031)) (lf 66526426767385) (lf 3547567)) (node (node (lf 12215058578) (lf 918836586618650682) (lf 12215058578) (lf 12215058578)) (node (lf 12953567392) (lf 138001863180336) (lf 12953567392) (lf 12953567392)) (lf 123710025179297) (lf 864793387331960839)) (node (node (lf 87046201075363972919820304) (lf 116554944118856) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99135754527527676485877828) (lf 7969885227341442498568) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 925803) (lf 83570937643032)) (node (node (lf 58827831894059) (lf 1080983764853358682) (lf 58827831894059) (lf 58827831894059)) (lf 132505178595533) (lf 8523800679) (lf 7527136367765052981292)))) (node (node (node (node (lf 1335443) (lf 94566053871660) (lf 1335443) (lf 1335443)) (node (lf 11611226252) (lf 139646433312868) (lf 11611226252) (lf 11611226252)) (lf 14698569923) (lf 1720444884563640382)) (node (node (lf 3288473609) (lf 100062672257078) (lf 3288473609) (lf 3288473609)) (node (lf 991297) (lf 1130522264061280282) (lf 991297) (lf 991297)) (lf 9224362949183415074970) (lf 3440987)) (node (node (lf 50031738724379) (lf 1080966172667363386) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 1130517868833275972) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798886) (lf 8264952076524132401176)) (node (node (lf 15235063971) (lf 7114358856) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1044925280483147812) (lf 44535388921869) (lf 44535388921869)) (lf 132507192058063) (lf 864776898415689756))) (node (node (node (lf 13221666949) (lf 864790091213045812) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (lf 103367511432038939215151174) (lf 3178765)) (node (node (lf 10403094675) (lf 1008906378800791606) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 1130494776941264932) (lf 69823350956091) (lf 69823350956091)) (lf 69825498701915) (lf 3309935)) (node (node (lf 18143888236557) (lf 9371900858127027437632) (lf 18143888236557) (lf 18143888236557)) (node (lf 118211393151171) (lf 1130525566220091472) (lf 118211393151171) (lf 118211393151171)) (lf 1908841) (lf 954846689523990552)) (node (node (lf 56628540203047) (lf 112158239965260) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 7969930296323065118788) (lf 6376005711) (lf 6376005711)) (lf 132507124957392) (lf 85769960849436))) (node (node (node (lf 1155211) (lf 963869283015376948) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 1130534357481406472) (lf 12550856883) (lf 12550856883)) (lf 66526426882121) (lf 3227943)) (node (node (lf 99516071190661) (lf 8855301948771138011194) (lf 99516071190661) (lf 99516071190661)) (node (lf 864796144299327662) (lf 1130534359494672422) (lf 864796144299327662) (lf 864796144299327662)) (lf 1144037465621479630) (lf 3359103)) (node (node (lf 2214846491) (lf 1144019866924908608) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 8560036922513145774088) (lf 48933166964745) (lf 48933166964745)) (lf 16108036326) (lf 8265123213309972791320)) (node (node (lf 7046750217) (lf 981902374564741206) (lf 7046750217) (lf 7046750217)) (lf 16040714439) (lf 2056403) (lf 8855247897879028072492))) (node (node (node (lf 7527046286980976582794) (lf 1080962874132480052) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362526773) (lf 1130534357749841932) (lf 4362526773) (lf 4362526773)) (lf 123709622493337) (lf 3227975)) (node (node (lf 1253401) (lf 9371909862027747311674) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 138003205521456) (lf 5033730115) (lf 5033730115)) (lf 1013431976714698912) (lf 918839886428602432)) (node (node (lf 123705863938201) (lf 1144030862041055304) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979639883) (lf 8560262102494514708488) (lf 58829979639883) (lf 58829979639883)) (lf 925797) (lf 774704904928591900)) (node (node (lf 90068884532267569981440010) (lf 1035947769116541018) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 132505178579089) (lf 17114783975) (lf 918828887084433452))))) (node (node (node (node (node (lf 286739) (lf 918828890037256236) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 9372026973210245202010) (lf 837765199746654346) (lf 837765199746654346)) (lf 1080987069898653840) (lf 16577650871)) (node (node (lf 1433745) (lf 8043618185729653817398) (lf 1433745) (lf 1433745)) (node (lf 8120705079) (lf 137998641790996) (lf 8120705079) (lf 8120705079)) (lf 123159866671256) (lf 3178833)) (node (node (lf 10268876937) (lf 9371927876426256826426) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 1103489673596534846) (lf 15235326147) (lf 15235326147)) (lf 7181492323) (lf 8486204919017992585240)) (node (node (lf 123705863905425) (lf 119853479051336) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410416455883) (lf 7969876230037792391194) (lf 120410416455883) (lf 120410416455883)) (lf 630829) (lf 7084387479601361141788))) (node (node (node (lf 872488965) (lf 1080958476622889004) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 1144040757645885542) (lf 3288719399) (lf 3288719399)) (lf 1531272257522515988) (lf 1148555360443678910)) (node (node (lf 9731940489) (lf 918834386655871030) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629402) (lf 1130496975696117792) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14832853149) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 105559827742784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 116561924366530) (lf 1130514570432561222) (lf 116561924366530) (lf 116561924366530)) (lf 131407143526599) (lf 819738699897421848)) (node (node (lf 8338730055520019054755) (lf 8053932104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 1071947978161651750) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452463) (lf 85769960620060))) (node (node (node (lf 1122313) (lf 1080962874132201524) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 1130496974085505032) (lf 7583703085) (lf 7583703085)) (lf 122609976631495) (lf 3244303)) (node (node (lf 1220629) (lf 1144014369366769718) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 1130525563267301412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123710025195735) (lf 3506547)) (node (node (lf 88521223397525) (lf 9371909865326282195008) (lf 88521223397525) (lf 88521223397525)) (node (lf 126458200121538) (lf 1130531064717836382) (lf 126458200121538) (lf 126458200121538)) (lf 66527500755017) (lf 83570937364504)) (node (node (lf 126455515504802) (lf 963886876543598676) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989319) (lf 7969930297422576746566) (lf 6375989319) (lf 6375989319)) (lf 1666396739890462770) (lf 85769960898588))) (node (node (node (lf 42334217805837) (lf 981883681927544884) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1130494775330652172) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332287332377) (lf 3359035)) (node (node (lf 6641530511650192507012) (lf 1008908577555415098) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592305) (lf 1130514568553513002) (lf 4362592305) (lf 4362592305)) (lf 1585320401457315920) (lf 864776894657298439)) (node (node (lf 6375858207) (lf 1144019866924957760) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 1044909887320358920) (lf 57730333745221) (lf 57730333745221)) (lf 7449960547) (lf 8486511163792654336024)) (node (node (lf 401417) (lf 117655798054998) (lf 401417) (lf 401417)) (lf 62127843418185) (lf 9224480056518695862450) (lf 819749697295401004)))) (node (node (node (node (lf 1138821) (lf 981879283478380588) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 1080987063388291168) (lf 26941055131685) (lf 26941055131685)) (lf 14430150867) (lf 2056379)) (node (node (lf 1695919) (lf 864791190724673590) (lf 1695919) (lf 1695919)) (node (lf 532533) (lf 1130496975293464602) (lf 532533) (lf 532533)) (lf 1558297154224275482) (lf 3391829)) (node (node (lf 88520954912905) (lf 102261695742010) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161633475) (lf 1130517868430622782) (lf 14161633475) (lf 14161633475)) (lf 7047258211) (lf 774702705905336344)) (node (node (lf 1008894837687255184) (lf 123152013983816) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 927853687049044106) (lf 8560172043696106668064) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826572574823) (lf 837755299711893532))) (node (node (node (lf 10000343173) (lf 8043600170231632674868) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 1144046255204073578) (lf 4228243499) (lf 4228243499)) (lf 119311307415701) (lf 3187075)) (node (node (lf 14026940553) (lf 954863184614424630) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 1130512368859136032) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 3490145)) (node (node (lf 120409073868947) (lf 918839883811356736) (lf 120409073868947) (lf 120409073868947)) (node (lf 116561924366468) (lf 1130531063107223622) (lf 116561924366468) (lf 116561924366468)) (lf 131407143297191) (lf 7896071238244798824472)) (node (node (lf 99517413499013) (lf 963882478497087564) (lf 99517413499013) (lf 99517413499013)) (node (lf 936861435992506508) (lf 1044953867785797680) (lf 936861435992506508) (lf 936861435992506508)) (lf 1144046262788145326) (lf 954848890963263516))) (node (node (node (lf 9664798852) (lf 918833287144243252) (lf 9664798852) (lf 9664798852)) (node (lf 3691421747) (lf 1130512367248523272) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3195163)) (node (node (lf 46731190509573) (lf 864793387868880954) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691372719) (lf 1130507971215212582) (lf 106115691372719) (lf 106115691372719)) (lf 140202833862863) (lf 3424633)) (node (node (lf 88521223348365) (lf 9371927879724791709760) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (lf 7584161893) (lf 954846690597830680)) (node (node (lf 2617548809) (lf 116555346903124) (lf 2617548809) (lf 2617548809)) (lf 14027448519) (lf 2007251) (lf 6715425585324827770924))) (node (node (node (lf 112710479126669) (lf 9371954894725486215220) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098977826827436180) (lf 1130507969470382092) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66526963769417) (lf 3211583)) (node (node (lf 12282175635) (lf 1144016568389795898) (lf 12282175635) (lf 12282175635)) (node (lf 12953567392) (lf 1130531061228175402) (lf 12953567392) (lf 12953567392)) (lf 123710025212113) (lf 94567328989228)) (node (node (lf 53330676293661) (lf 112158239719496) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (lf 61030076604459) (lf 83569998069784)) (node (node (lf 1400875) (lf 1008926170412744794) (lf 1400875) (lf 1400875)) (lf 101553901350691461298487312) (lf 8121147495) (lf 8043618180232095678508)))) (node (node (node (node (lf 1204363) (lf 1008900881645305900) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 126451891093604) (lf 26941055082509) (lf 26941055082509)) (lf 14698602707) (lf 2089087)) (node (node (lf 2214731789) (lf 1008906378532159542) (lf 2214731789) (lf 2214731789)) (node (lf 991285) (lf 1130512368456482842) (lf 991285) (lf 991285)) (lf 9224371956933029675210) (lf 3359063)) (node (node (lf 972865490711117960) (lf 1035930175990972474) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 1130531062570352702) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 7822230218754297856024)) (node (node (lf 11208532131) (lf 123153356161096) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8560262115688654241824) (lf 1679437) (lf 1679437)) (lf 110621361578709332299202606) (lf 864776897073512476))) (node (node (node (lf 11074117765) (lf 837768493448773684) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1130480481410842632) (lf 7449600047) (lf 7449600047)) (lf 9002984002601856041108) (lf 3350935)) (node (node (lf 3422773267) (lf 981884781036519478) (lf 3422773267) (lf 3422773267)) (node (lf 1126002723126591642) (lf 1103509462792863776) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1826911) (lf 3457383)) (node (node (lf 981886983751221386) (lf 8265096213702441074752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 1130525565817438282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076843046387410583718) (lf 8855301930079440338968)) (node (node (lf 98967120789636) (lf 112158239916108) (lf 98967120789636) (lf 98967120789636)) (node (lf 1695823) (lf 7969885260326791331908) (lf 1695823) (lf 1695823)) (lf 7584210993) (lf 1008892085552283676))) (node (node (node (lf 221195) (lf 954862084163272756) (lf 221195) (lf 221195)) (node (lf 12550840499) (lf 1130525561388253192) (lf 12550840499) (lf 12550840499)) (lf 53332287348809) (lf 3178785)) (node (node (lf 117110136283283) (lf 8265006138411358617658) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866551) (lf 1130517866820010022) (lf 140200551866551) (lf 140200551866551)) (lf 140202699579599) (lf 3187075)) (node (node (lf 990879889489084556) (lf 105560230625344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729796874311) (lf 747672308155727880) (lf 57729796874311) (lf 57729796874311)) (lf 8121098345) (lf 8265105198911463276568)) (node (node (lf 7046832167) (lf 116556286476372) (lf 7046832167) (lf 7046832167)) (lf 14966972619) (lf 2023635) (lf 8264952087519248678956))) (node (node (node (lf 6346382602072256233604) (lf 98964100382772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292339) (lf 1130522263121756172) (lf 12819292339) (lf 12819292339)) (lf 123709622509781) (lf 3178821)) (node (node (lf 14362542226) (lf 9371864826031473524794) (lf 14362542226) (lf 14362542226)) (node (lf 1581216) (lf 138001997414448) (lf 1581216) (lf 1581216)) (lf 123710025113761) (lf 981886982677020730)) (node (node (lf 87046201075363972919787536) (lf 116555346772040) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 8560181037701221892104) (lf 1663051) (lf 1663051)) (lf 876645) (lf 1143997876692402200)) (node (node (lf 90067113590792198824411146) (lf 119854821310554) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132506252353743) (lf 8523800663) (lf 8265006130714777223212)))) (node (node (node (node (lf 1597587) (lf 1144008871808630828) (lf 1597587) (lf 1597587)) (node (lf 95119165653132) (lf 131949449314404) (lf 95119165653132) (lf 95119165653132)) (lf 14698569875) (lf 1720444884563509310)) (node (node (lf 5435957257) (lf 1080963973643829302) (lf 5435957257) (lf 5435957257)) (node (lf 8120705049) (lf 1130525562596212762) (lf 8120705049) (lf 8120705049)) (lf 9224371956382669815962) (lf 3473755)) (node (node (lf 50031738740763) (lf 102262635315258) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 1130522266879852612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643239) (lf 810731502521712664)) (node (node (lf 11476983971) (lf 131948912345160) (lf 11476983971) (lf 11476983971)) (node (lf 5167996941) (lf 765703199339659302) (lf 5167996941) (lf 5167996941)) (lf 132507192058031) (lf 9371810766343270563868))) (node (node (node (lf 13221798021) (lf 864790091615698996) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 1103469878763061256) (lf 12819226791) (lf 12819226791)) (lf 119311441748167) (lf 3195149)) (node (node (lf 14161191059) (lf 1008906379203444790) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 1130496975964553252) (lf 69823350956087) (lf 69823350956087)) (lf 69825498701911) (lf 3482023)) (node (node (lf 15944730714125) (lf 8043744292016778559552) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 1130534362313244752) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755045) (lf 963853888912949272)) (node (node (lf 88859811120685952352403462) (lf 1144026463994724428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 8560226106682844512324) (lf 7449747535) (lf 7449747535)) (lf 16175186152) (lf 1035913683316555804))) (node (node (node (lf 1269899) (lf 963869283418030132) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 1130484879725854732) (lf 12282388643) (lf 12282388643)) (lf 48934106505241) (lf 3195179)) (node (node (lf 117110136316053) (lf 864793391090106426) (lf 117110136316053) (lf 117110136316053)) (node (lf 1144019871287689398) (lf 138000118186026) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1144037465621446862) (lf 3383707)) (node (node (lf 4228128799) (lf 1035933474525855808) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 8781397851398063046664) (lf 57729259986953) (lf 57729259986953)) (lf 16108036326) (lf 981868288362102808)) (node (node (lf 401445) (lf 9371927891819419615318) (lf 401445) (lf 401445)) (lf 16040845519) (lf 2056371) (lf 7084369473998944649260))) (node (node (node (lf 253969) (lf 98964100431924) (lf 253969) (lf 253969)) (node (lf 450613) (lf 1130488178797658132) (lf 450613) (lf 450613)) (lf 123159866687700) (lf 3342663)) (node (node (lf 2214797333) (lf 8265123232001670463546) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 138003608223792) (lf 5033746499) (lf 5033746499)) (lf 1013431976446263456) (lf 1080983766665396314)) (node (node (lf 106113677893777) (lf 1008923970718318664) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979607107) (lf 8781695088973470040072) (lf 58829979607107) (lf 58829979607107)) (lf 925773) (lf 810733701544968220)) (node (node (lf 102816082665643) (lf 9371981937213971415130) (lf 102816082665643) (lf 102816082665643)) (lf 132506252353681) (lf 17114783959) (lf 94564711465004))))) (node (node (node (node (node (lf 548883) (lf 954857685714108460) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 123152416669792) (lf 837764100167843978) (lf 837764100167843978)) (lf 5839167571) (lf 1693419988264484952)) (node (node (lf 1695889) (lf 837769593363054646) (lf 1695889) (lf 1695889)) (node (lf 450585) (lf 1130525562193559572) (lf 450585) (lf 450585)) (lf 1794139) (lf 3244369)) (node (node (lf 14563877013) (lf 1008908577824047162) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 1130511271360757822) (lf 13624729795) (lf 13624729795)) (lf 15504007363) (lf 702645111867277336)) (node (node (lf 123708011454617) (lf 119853881704520) (lf 123708011454617) (lf 123708011454617)) (node (lf 120410282221763) (lf 8560172040397571784730) (lf 120410282221763) (lf 120410282221763)) (lf 1957999) (lf 837755297430192156))) (node (node (node (lf 2483101701) (lf 819754093060210740) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 1080990362460094566) (lf 4228259887) (lf 4228259887)) (lf 1531272257522401300) (lf 1148555360443547838)) (node (node (lf 10805715085) (lf 918834387595395126) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814563866) (lf 134700912214048) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101305045) (lf 3375457)) (node (node (lf 102814874558611) (lf 105560230395968) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284410613892) (lf 1130517868967493702) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143526567) (lf 819738703118647320)) (node (node (lf 1351717) (lf 131949449314376) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 8560262118987189125158) (lf 121509793849485) (lf 121509793849485)) (lf 1144046262788341966) (lf 918820092602056732))) (node (node (node (lf 4899086345) (lf 98964100153396) (lf 4899086345) (lf 4899086345)) (node (lf 62126769446957) (lf 137997836484616) (lf 62126769446957) (lf 62126769446957)) (lf 14967038151) (lf 3260687)) (node (node (lf 29139004497941) (lf 1080963973644107830) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115691405495) (lf 1130534359360454692) (lf 106115691405495) (lf 106115691405495)) (lf 140202833862875) (lf 3252619)) (node (node (lf 88521223397517) (lf 8265123235300205346880) (lf 88521223397517) (lf 88521223397517)) (node (lf 126458200178887) (lf 1130534363252768862) (lf 126458200178887) (lf 126458200178887)) (lf 8121032807) (lf 918817893578801176)) (node (node (lf 126456052375714) (lf 1008922871877861460) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 8560226107782356140102) (lf 7449731143) (lf 7449731143)) (lf 2023669) (lf 1144000075715657756))) (node (node (node (lf 81000833945388945089052676) (lf 9371927873127721943092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1130496974353940492) (lf 99517816152213) (lf 99517816152213)) (lf 66526426865737) (lf 3391803)) (node (node (lf 7822122132367603810436) (lf 102261292859450) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592289) (lf 1130517867088445482) (lf 4362592289) (lf 4362592289)) (lf 1585320401457315872) (lf 837764092583575559)) (node (node (lf 1318945) (lf 9372026958916594040896) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1071931485487235080) (lf 48933166948361) (lf 48933166948361)) (lf 7449960523) (lf 1008889886529028120)) (node (node (lf 860209) (lf 1080981565830152278) (lf 860209) (lf 860209)) (lf 62128917192777) (lf 2007253) (lf 7084387488397454164012)))) (node (node (node (node (lf 1204357) (lf 8486484153190006341676) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 123153356243040) (lf 26941055131661) (lf 26941055131661)) (lf 14698586323) (lf 2056413)) (node (node (lf 113261375783050) (lf 864791191127326774) (lf 113261375783050) (lf 113261375783050)) (node (lf 4362510361) (lf 137999044444186) (lf 4362510361) (lf 4362510361)) (lf 1558297154224209946) (lf 3424597)) (node (node (lf 119307817394325) (lf 1080966172667314234) (lf 119307817394325) (lf 119307817394325)) (node (lf 15235375299) (lf 1130522266477199422) (lf 15235375299) (lf 15235375299)) (lf 6778806341) (lf 6715425574329711493144)) (node (node (lf 1008911880453062808) (lf 1035951066443415624) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 981897982156300426) (lf 8560181050895361425440) (lf 981897982156300426) (lf 981897982156300426)) (lf 69826438324327) (lf 9371783744745506291740))) (node (node (node (lf 11074084997) (lf 8264961099116549947444) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 139646433427562) (lf 7449468971) (lf 7449468971)) (lf 121510330671253) (lf 3227907)) (node (node (lf 14027071633) (lf 963870382527004726) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998078634) (lf 1130514567882424352) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832803997) (lf 3514795)) (node (node (lf 837755303000948874) (lf 918839884214009920) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (lf 135805189808295) (lf 8265006119719660945432)) (node (node (lf 810742502000967812) (lf 9371927886321861476428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989769868) (lf 1071984262045827120) (lf 990906280989769868) (lf 990906280989769868)) (lf 1144045712428351662) (lf 963856090218020892))) (node (node (node (lf 10201669764) (lf 918833288083767348) (lf 10201669764) (lf 10201669764)) (node (lf 3959857203) (lf 1130514566271811592) (lf 3959857203) (lf 3959857203)) (lf 48934106603593) (lf 3391773)) (node (node (lf 46732801187861) (lf 7527136375461634375738) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 1130511269750145062) (lf 140200686117047) (lf 140200686117047)) (lf 122610245099727) (lf 3449251)) (node (node (lf 121506840682645) (lf 1008911876358930496) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 738665108900970504) (lf 57729259987013) (lf 57729259987013)) (lf 66527500738633) (lf 954846691000483864)) (node (node (lf 7046750245) (lf 1080980466318475348) (lf 7046750245) (lf 7046750245)) (lf 14966989007) (lf 2007219) (lf 7084360466799689891884))) (node (node (node (lf 112711552868493) (lf 1035926877187637300) (lf 112711552868493) (lf 112711552868493)) (node (lf 134152566636692) (lf 1130512367516958732) (lf 134152566636692) (lf 134152566636692)) (lf 53332287234073) (lf 3277119)) (node (node (lf 14429905049) (lf 8043699252721969889338) (lf 14429905049) (lf 14429905049)) (node (lf 1581246) (lf 1130534359763107882) (lf 1581246) (lf 1581246)) (lf 123710025212065) (lf 98963160465415)) (node (node (lf 53330676293657) (lf 963886874261880904) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874249) (lf 8560172030501967134728) (lf 57729796874249) (lf 57729796874249)) (lf 58830516477995) (lf 83570937593880)) (node (node (lf 58827831877675) (lf 9371954915616207143002) (lf 58827831877675) (lf 58827831877675)) (lf 101553901350691461298454544) (lf 8121147479) (lf 837764095804915756)))) (node (node (node (node (lf 1335435) (lf 94565114347564) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 131948912394340) (lf 95119232770189) (lf 95119232770189)) (lf 14430134467) (lf 69826438225983)) (node (node (lf 3288473613) (lf 100062269603894) (lf 3288473613) (lf 3288473613)) (node (lf 8120606745) (lf 1130514567479771162) (lf 8120606745) (lf 8120606745)) (lf 9224371956933029675162) (lf 3359067)) (node (node (lf 1269787) (lf 8855473085556978401338) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1130534361105285182) (lf 55530505183301) (lf 55530505183301)) (lf 61029808136231) (lf 7896017195049270280216)) (node (node (lf 11476967587) (lf 1144037459110920264) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 747687701318516772) (lf 44535388921925) (lf 44535388921925)) (lf 110621361574202983892762670) (lf 8486367050803601473564))) (node (node (node (lf 13221601413) (lf 837768493851426868) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 1103463281693196296) (lf 11745452199) (lf 11745452199)) (lf 9003002017000365523092) (lf 3514795)) (node (node (lf 5570256915) (lf 981884782378696758) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 1130531060557086752) (lf 1564735) (lf 1564735)) (lf 53332690034775) (lf 3457387)) (node (node (lf 1286173) (lf 954868680830386240) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 1130531063375659082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076870068535266164902) (lf 864774699392434200)) (node (node (lf 98967590576260) (lf 1035940072535146572) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436465227) (lf 8560181070686570725444) (lf 5436465227) (lf 5436465227)) (lf 62129856716849) (lf 85769021325340))) (node (node (node (lf 352267) (lf 8043744285419708792884) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 1103509461182251016) (lf 12148170915) (lf 12148170915)) (lf 66526963769431) (lf 3277089)) (node (node (lf 99516339658901) (lf 864793389747929146) (lf 99516339658901) (lf 99516339658901)) (node (lf 140200551866543) (lf 1130522264866586662) (lf 140200551866543) (lf 140200551866543)) (lf 1008928926708973774) (lf 3219847)) (node (node (lf 990878240020267148) (lf 1080969471202197568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453641) (lf 7453232278088559411208) (lf 44535120453641) (lf 44535120453641)) (lf 7584161865) (lf 963853891194765336)) (node (node (lf 319497) (lf 1144030862041235540) (lf 319497) (lf 319497)) (lf 16040714443) (lf 2023603) (lf 810742497637990444))) (node (node (node (lf 7526974222789667537028) (lf 1144013269855141940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 1130525561656688652) (lf 12819292327) (lf 12819292327)) (lf 119311441764505) (lf 3227973)) (node (node (lf 14362787992) (lf 954865382698156090) (lf 14362787992) (lf 14362787992)) (node (lf 1597507) (lf 138002265882672) (lf 1597507) (lf 1597507)) (lf 1013431976714764496) (lf 102261695397895)) (node (node (lf 88521223381137) (lf 1080980466318344264) (lf 88521223381137) (lf 88521223381137)) (node (lf 58829174317131) (lf 7969930263337716285448) (lf 58829174317131) (lf 58829174317131)) (lf 876621) (lf 7084324429206577840156)) (node (node (lf 90068884478223274941366282) (lf 1035947768177016922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 132506252353741) (lf 7986798679) (lf 864785693166534700)))) (node (node (node (node (lf 1597603) (lf 1080958476085968940) (lf 1597603) (lf 1597603)) (node (lf 11611177100) (lf 1144046255204073572) (lf 11611177100) (lf 11611177100)) (lf 8043744303020015894674) (lf 140204310388959)) (node (node (lf 3288604689) (lf 100063611781174) (lf 3288604689) (lf 3288604689)) (node (lf 991257) (lf 1130531060154433562) (lf 991257) (lf 991257)) (lf 15101305051) (lf 3490139)) (node (node (lf 50031738707987) (lf 1144016568390074426) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 1130525565414785092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805726957799) (lf 810731502924365848)) (node (node (lf 12013854883) (lf 8053882952) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 909818389160394790) (lf 114912724082885) (lf 114912724082885)) (lf 140203907735759) (lf 981870486714122268))) (node (node (node (lf 73735) (lf 864790092555223092) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1130491476527284232) (lf 16040452263) (lf 16040452263)) (lf 122610110881991) (lf 3244301)) (node (node (lf 1269907) (lf 1008906380142968886) (lf 1269907) (lf 1269907)) (node (lf 69823216705591) (lf 137999715532836) (lf 69823216705591) (lf 69823216705591)) (lf 69825364451415) (lf 3359091)) (node (node (lf 18143888187405) (lf 8265105220901695832128) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1130531064315183192) (lf 127008023109831) (lf 127008023109831)) (lf 57731273498697) (lf 1008889885857742872)) (node (node (lf 127005875298467) (lf 1080976068808933452) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 8191327254005001420868) (lf 5302214727) (lf 5302214727)) (lf 16175186128) (lf 8855473069064303984668))) (node (node (node (lf 1400971) (lf 9371909858729212428340) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 1130488178260787212) (lf 12550824099) (lf 12550824099)) (lf 66526426882073) (lf 3309867)) (node (node (lf 99516339626117) (lf 9371810782835944980538) (lf 99516339626117) (lf 99516339626117)) (node (lf 1144019871287689390) (lf 1130507971483648042) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1144036915530088654) (lf 3408255)) (node (node (lf 6375612447) (lf 8855473088855513284672) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 765686706665242632) (lf 48933703852101) (lf 48933703852101)) (lf 1908966) (lf 981868288764755992)) (node (node (lf 3288637449) (lf 1008923972329013334) (lf 3288637449) (lf 3288637449)) (lf 8781650092566125297862) (lf 1859795) (lf 8043600165833586163756))) (node (node (node (lf 647199) (lf 1144013269855191092) (lf 647199) (lf 647199)) (node (lf 3691421721) (lf 1130491477332590612) (lf 3691421721) (lf 3691421721)) (lf 1008925627905638552) (lf 3457353)) (node (node (lf 1677893641) (lf 8486484160886587736122) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 134705744511024) (lf 13356277955) (lf 13356277955)) (lf 1013430876934635680) (lf 9329000548)) (node (node (lf 123705863938193) (lf 117654455763016) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 7969687071156861091852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925741) (lf 810733701947621404)) (node (node (lf 102815948431523) (lf 1080983764853407834) (lf 102815948431523) (lf 102815948431523)) (lf 1080987069898670284) (lf 17114783927) (lf 94565114118188))))))
set_option maxRecDepth 524288 in
private def p21111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c06587a881ff1d3c067870681fb031462f80fd05260a543b940fd8e3e03fc07e8a3b151202ac0284c5f8b9217741354a9182ce0bc252ec10b089118de62f817285bb1ae43234135826a221c66c8ce484d318dc34941af880a139a09accdd026a17242ee81af106609a41358a5d18aa31220d7c135052a232209acceb0b92182c2ee860d035e2a4402e813519d106be304860d05ba0b8411e81af1893333c54741af8b92177452e8c49190209ac00d800f18f606ba675c5c90bba09a4674c28904fa21f2671c48d0dbe1a6636c86988d9b1b3c366468d8db21a325f6c24f0549221e171860d19c6221c5f64ce58c1a3392673c5b71235339646c8ce38c12338c15c82bf12c9338e30488cb0576223a443c2bd110d33861fb85be99bf17d425e861c99bb31845484cdb96160f0c58b413584d602ec09a4cd9856e0bba66bc251057e0a9262ec0a718b9335633586730d421232669c60904820f442dc85ac8db71b7436d8c3898a32a342b68a9683bb31140e881dd03ca2aec521802f009a02ac6284cd18212013a667c1d115152f8e5f18a3a999b074456c4ccb82123326017804a998f0f440474cc5844608945644cb787ba136a53fc02d009d297605d8c48827b04f453f8a5d0272297a53fc13f027629f209eca7f151204f453042498c1216a42d785b1076a09220fbc1f718d70204635865c842b085465b8a6699870f1c1e183bd076a29bc5388c4b8056312a660c60b15ca0c1c5714cbf8c160e3c5378395004a019a65ec1930a2e06f265dc1c903a6290210ac215041e2af265cc60b07860f1c569830715a1199636e866494df182c0308307071e29bc1d18b26996f08345314cb595a6145c5924cb3964e32b459d4cb194de32b453b4c9f993e328a657c18105e932b61ec8c929957162c4fe4ca982b604ec0408067194f190436a863a994b00dc03c4ca380b600ac03a4ca18c1a182448c858b12291efe306860b13f2245c08d87be993f183c64e804b021204140a94c9d8c1e00ac0168156836f0f2c0db467d87860f1c59246358cfa020431a864a8c6318c43228080993701040218ad09933137c649843915ea325e28b82fd067106de02d860b036d325607d804a9927182c3048c91888e137a647c60b07860f1c646caf7060e2bd2603c02d180d322e1838b2a8c67028c1de8632849309240404c89805e0132330c661077a2942643c06112cf0f2c047495f8c12259c4b0858f12bd31c60f281e714b119861148c7114a218ce04085b70493192412486330cc132160f28a3a98fb015402b8a8c98e3028c04d8a5098bb016c0a68c5c988b09dc6224c6f8c1a18246374c45847a31120d8c60d036231f402d8c71039608f410c819d0411072e6388ac703962b6a641c27705c131c65818c7103ca296a640c14718d131c663e803518e2013263fcadb03a62c0a63ec1b118f7183410d8c79843e31de02f823918e531c60d8860d01060214638821b18eb087c639c197041131c63068609010a31be16f80a705e92fae1ca860b0c120c1c1d283a3165e2c8c59e804307720be41a5862d168e0f5426d84df09c210e45f54c6d8daa19e2316c3b90086058c04086410c8a18b431886850cf60fa425b833298d71b5c3214c518c1a18246284c5f8102317c32a4c698c1a182c099c05d02650b76306860905ea0b72633c0b901e506c663381b1158e07745814c678bba1724134826b007206cc0ca8c6595b607445814c638212012a0dbc3a3071d06c60d88011036d318602e860d0c1602fc09a4c5f8daa190262ec03300e9316e30583c50782316659783071671315e04282e098ab08f40ca81c298a706540e24c51810a0bd416f4c4f8bd6186c5e7cbcf0c0d31360188bdc989702940264c498c1a182c623c05d02693116306860905c1310e12082de988316643124c3f833e06842f24c1f8962307a31bc6370da530f62f386129877046c0a04c398bd6187261bc0d7186b17a461a45f782ce0bd221dc5f7066210ea61ac25304d511de23b84e6986730040104c318d1e1092617c035036511de34686d90d5103662f3840d08ee12bc06c8432985b102421246c38d861712615c3fb0b7d1946328868f8d9e1a3a614c69f0d5e19a2613c68b0d2f1b7434b4c258d2e1b743644c23891a171434d86cf0d851a5636e86949843183415882b304be080a331c6510d9e198a60fc17d00da055260ec2370405306e27284058d9a1b3c35543ff87fe021c2024c19889e305e2038422982b003c00e832698270ac415a805f032e08e410143d385960ac2183c06107a60c1c1c94c118bd209a2072c10301720392607cc0f16ee0d545b94c0f98122de41ac8b70856b183415a4c0d8c12184a605c087031930261b5835316e9301e055810d0095301612a82689807022c0104c018332066c2f24bff815604240c54bfd817a107a5fdc3b707d92fe6055810903192fde243860917b62f8a5fac10f09092fce0818bf18172039a5f7c4a907652fb6304860d123d2fae19983e917d319e45f3c6d50d092f9606881ab004113b6276861297c7293c2448a5487170184180838a97c30f3417f834297bf0f342014bdd815a01325edc4f5079e136a5ecc0ad00950e2e1cf83cb07152f5e2ed85cd17ab12c43094bd38bb617345e8c4a90c252f3e36484138dba1b6a208c411082600825e6c40b0915) (ReplayFast.packedGroup 6 0x2b74698c1d3159134ae11f8d1a842308440fa48ed80f608fc110808d011212243058d1b060e0e3c1c9839505ee23b2694c68507d523b64768d2395aa2cde0e98af891db18b463741f183a62b4a03dc4890c1201ec1e885ad0b7218fc57b81e9166d01ee03d800b0c1e182c6918d2900c20c1c1c783930602023c1d980a709f607c4472835706a22c6a472c6090c1a23b425d88e49a5301ec2448d309a4701ec24483d71a611ba61e8811f1a46023c57b860d0dd101ee244800b0c12183403d83d10b5a047c31f8ae515ee348c04786e980b629c410d820f0dd1348e57b8ae5056e183405780a9155e0bcc68eca71043632a610787e68c7f182c0308d2d071d047e306805f040a082404781971a5101ee005860f0c16182431f822d00f6018418383d7071e0e4c04785ad0b5e0e5400f801305ee0c041d9806f0b82148c0d9811f18df2b440e98af4823f18b456181cd15a901ee244816300aa00fc3048b31013a0eec04086410c8a1b5436386850cf601ec2d685af0b62145462d8b250a5a148408f4c5b8776027401f835707de12dc19b407b80aa1224598809d02c600fc1dd80810c8a1b1c33d86430dae197432686410daa1a1431c808b010e0f6c5928357032207d403d8121000302c4003800111eb0ccc024843901f603d20c8c03f032200240c9833518b62b4a03dc1370c1e082c47a807500f600dc1d548f596620eec30786090c1a0ebc538806511ea12ec1f4463f891218fc6908d23198118fe3068ae50c7b017c0658d1c83e334340ee8af480171824306800b03e22c44120862f85c209dc0f9c1d715b107c630682a115d6017c065823b00cf082456c8197039a2b12005c60b0c1218342448ca90016343412082e104ee019c6998cd3060e047e59b81db15a5019e654800b1a1a0904244860f0c1634c403083d7071e0e4c047830118de0eca005cca90912047c08d811d00aa00fc305832f078a34ac0f983e107a234cc67d8b0b01260094030838f07260e5417b80670c7e18f436386d70c5e190c00581f1010134ce1e885d90ba21824306824119a60b842d782770a6907ce2448ca9065e34ac307860b1a6201841eb838f07260e5417b83010766018c0f98221048218b467d41f3891234c4030860b07ae0e3c307839306020ecc17b8395011e01b40f98c6f161907ce08d83570c5a07cc3d14d318c12183458582411a5f0b8413b8d1a9a57182c3048d2b07a234945728adf00c20e3c12085ad1a5b0fec0474d2b8c1e182c695806107ae0e3c690839315be0c0412083b318de023a695cae500be032c68dc1d715a532a6244860d054232a4685805f019608ec10481971a42346a694c0a9043d3486306805f0476082400f860b07ae0e4a68dcd1b15a532a615084890236047402a803f0c160cbc1e28ca91a420f8405783d11a4a2b946898061071e024c012808f072a019c1108a3a9a431224307860b1a3e01841eb838f07260e5400f82f706020ecc69080a70c5a023c11d8ae699530f14197848900aa00fc3058d2307c20f446928ae5154a344c030838f013200941ca8ca91a4f089c56e4d2587a217642e8860900be032c11d85ad0b5e16e429a4d238912183c305860d1a3e01841eb838f07260e5400f82f706020ecc0318d210c5a344c11d82088c5b015404e83570c5934863068221044e082456e4d1f8c1a2b9402f80cb047634761048ad3032e346e0e68ac09a3314b457a4d1794ee06dc59d4d1594f606dc59e4cfb96222c34536848919f5344e5758a6715ce12240db8ae49a232cbc556867d077a04ec5374d0f854233f62b6837d19f934266428d0898b3182c62c4d0d8c162c24588830709122c2a685ccc109122baa684cadf045e2c5a683c395071d34161ca83e89a0700440e24c51822631445504d018ada0e0a642c22d190933fe32286c70cf60bdc00f803f06a2316c19a478782761e1a67ec1f90b0a0dfa296c6090a590df611682a1000e0024092837d03f519f633e8b2f077e2ce267dc1b716151f9e17482a10fcd33e6653822715bd33de580852115e933d630583c1078a2c2c1838b0899e733cc1198235159933ce56d8231162d322e6458b3499e301545678a65005204ec0334cef8ada2402640c60b07860f1c6404ced8db21b0636085c499d7065c10f48858c161824306888505720af44824ce98c161824306888b129a0afc46942c185420b02667c43909c21362653c22d04462bc2296c52d0b5d321611a8aee98b714540e248b98792316a442c60b0c12183445c82bb110932065578307155931ce1e080808cbf19240fa86a50cbd317e3068abf15ba017c6394a7d94fa2a8254dc67b066529f61508aee8cef1b1c33b4a3b994e02023a7cadd05422bc2333c05f0195172620584b709190b7616e80808197183406541538db2199a089cc6101fb2a3c642811301fa29fc53e411381fa29f42e48105147503fe2ee85d104f103f607e80ff051a0a540a9811305ea258a089c113147617260f28a8e82a7031430785c90bb610cc4ea8963019e1f140bc815281ff03142ee85c904d603f430785db10fa03fc2198a9b10aa04d6233884281ff21f414d883d0c1221fc3058865026a03fc54e874f01de13623a7c60910fe182c43280ff089617ac27982f110860adc2ac8bcf187103fe25d84bf10d611e442e40cb833a08dc10440c781fe)) (q (ReplayFast.packedGroup 6 0x2b62161c02700f5042e0058027168e0f0c02a803f02c208d404086430dae193432e86810216199c6878aea8217009c0f9407b83a62bf2013c00b00f6009c1f6810b0586024c04e8c4519f50b0e013800b00f60fb4085806b045e018445c816300aa00fc30580810c82191432486d50d8e1a9431d86850cf61aec6228af11a1a07c4586859719f50096107802483e307c42db859300c200fc3058357058a162416142c586ae018401f860b0bb50b0e1f783eb096e0e5419982f70721042e0b180550542042c11688b9007e02042da86470c2e1ae433782c50586183430482851245176e590833705ee12dc68283908b6b22e4116803f0102191c35c866f0c8a1b1c33d86410daa1a1431d860b060e2cbc58185b503e218f22dac0610c16345459e8597841e0f2c012cd0700490fb603d810b001601ec01383ed0b2e01ac030860b011a0e4c18082f704420c1c0b1805518de18c428b862c8b2f07b415b824287db01ec0858027001616d4035822f0c1601ec18380611172058c02a803f0102190432286d50d8e18ec342865b18de0fb42cb85db036e0e2c1e5838f07260e5417b808f1a6e02bc28b8cf11545165e45c805502c601ac117803f0102192435286bb0c8a1b1c33d86410daa1a14316851718b615cc2cb462d83ca2b2a1f6c65b0cf6018430584bb03e2176c1c583cb07da0e3c1c982f7011e34dc1fc858f0b1a28322edc22f007e18243068ad5161a064c28b82e104e206f22dac00b00f6009c1508c7f0c2e1824306891f0ba2182c18385d90a7224642c489210b7e0fb61e5863e83e300fc1ab80610c1612fc25d833307d20bdc1ca8390804f009c0f883a58cce311456f41f1804e34d40f8823904672b340e98af083e334d4005802700d601ec3e581f1040f08a41198aca83e3182c030860d0412007c1c8839507260f2c0cb82050416174418385d90a7222e40b18055007e020432086d50c761a140128a25074a01cc2df87c1097607c43df83ed15aa145c59341f18b161634650811b0f7901ae0d88b16804f01ec030800b1172058c02a803f0c16009c0468221071e0e4c1ca801f00260bdc180806b0cce342c5708add0c5a00a404d8d130102018c320821b0daa18ec03481b3042901ae03d80610c16009c0468393003e088430681f1040e01ac085c09b013a34e40db8af880d7082c00585d10c1601ec18385d90a7201841c98301003a0e3c45c816300aa045c01f860f0c1218342ed80810c8e1ae43378c7f0c2e1f041f081b700d6247c162891904e2162449083f7121612dc47d844901e6042c0838155027a1e3a035c055007e020432086d50c760184305838f072a046c0358cbf14ca29ac28b85b48f83183c304860d076616fc03987c10236247c48c858912411f0630487c083e301ec030860b004e02341c982f7071e0e54110800b1a162bbc31681f10126344a013c07b00c2002c45c816300aa00fc30587cb004e199c6858c8501022d141c583cb15c233fc1c94b458cce2b9c1ab88b900aa058c01f8c850102190436a868515de185c30485bf15ba16dc5168a638aee0faa3e5c0610122026c04e808f07962be2013c00b056e33cc2e8860b00f60c1c2ec853900c222e40b18055007e182430680810c821b5431d80270c2e07c41028209003e065c1c9839107961f2c08d891f123216242df8920804b009403447cb872a082c01f80810c821b5431d85d10bb214e4304806b144a01cc2df87c18f961f1c2c487c0944b29940e68a6283e3185c00588b900aa058c15b8cf3007e020432486a50d761744305807b060e176429c86091a162b2428b8a250ae61652013c06100aa182c3068aef040a0824105801f032e0e44563839517d6009c0348a7a80f7122403d81f1161608f468d41f1891207c4572807b0442002c59c88b902c6015401f82a10c2e2bdc04d80810c8e1ae4337863d85ca0b0a0f8c07b09122bdc04480cb03e116d604086490d4a1aec2da859480f7002c2448b3900f62b9411788b902c6015401f863d0446020231ec00b091201ec57286090c1a18f46978b0a8c7b191c35c866f167208bc0b182a10c2e0b0c1728af680f7122403d422381362bda03dc60d0c79019e1398ad28017182c03d800b00c20c1c1eb838f07262cac1ca82f706022c7c1a882231676019c317c3d70c1218fc2d6422380ce0ee404e86090b5a16bc2d8851507d62fa4590400b80f6019c00583d100f618242d685b915fa07a45a2400b80f6002c033c23f03e5002e03d8b3b0c121834005806715d6088c0b0862e844718242d7851500f62cd411188ed165614b42908ad903b62d12476c3b7007e0bf44764b21807e23b61ab833480cf01ec306805f00cd002e03d8b3516761824306800b0c5f18bc5884223966a0edc04e8055007e19ec36386450102088c57e400b80f60f6c595835705fa021c04583b7013a002c02a803f0c1205844728aeb045a020432086430c8a1b5436b86c70d0a197433d83350a2a16a42d883eb072a0de41cb839b03f22c7c53b820b1949239630680678196019a03dc8ed00f608fc110808d011212240b1800b00aa182c6958307071e06dc1cf839305ee34e469d85b907ee23945908b1906d22cb2590c35d06a22c8269dc6090b4e14546378631807e0f143188d369a73026c0498a6a9a6f00fc33d833506a22b3c0e98af29a6b) (q (ReplayFast.packedGroup 6 0x26005860b0c12183401381ed054200241ba8061060e0f541c784db0b6a08b431d8af50fd229bc0fd88f100c6083c62c859104361fc23f4c60907c20ef462c837d847e0df231dc60b060e31ba116c5b50016182400483d5004e0a8411683c7077218ec1238787847e18bc1bec37d0b59091e030860b07aa0e4c180860909b60e3c15081ed056e183469181b717b613c41fb821b05e61e1c47088eb0fd2091c46648e186b60d4458e47878c1e045c0aa860d15e629ac55483510f0d18ee030860b00160f541c983010c120e3c02a81170c1e18345918beb1a2a2cf41a88bdb157205543c345b58c16002c304800907aa136c27084df087201841c9830105ee0e3c1ca8307004e08b40b08055007e020432086450daa1b1c31d86850cf616d458c802915ea2384537820f00d123861b183e88b6b00fc2da833306b60d4458e84f116350026013800b0012064447988e08a5b08fc29648f38016009c004819105420edc1bd88f283f708fc0fd48f3995a23c615b860b0c1218345938af517b62ab417987c185d223620fdc6090b5a16bc1fb8b270a4217020c8c2a1065e0efc1dc867d166234ac3744009804e08b40b0800b00aa00fc04086430dae193432e86810012064431888e08323002400581910b261f040fd88e1995a2c923e0c609047e14b42d78af50a4607a459641fb8c16002c304819109b61384013822d00aa058401f80810c861b5c32e86410daa1a1415084b50c1a23ec0c981fb06f2164c0fc85a70b622fec65985b907ee23c447088f30a8a074c58041f983a6076c67b419187b20f745974009804e08b402a8161007e020432286c70cf6190c36b86810cba1934150800b0c1618240fc86310322137c26d84390df2002419946f986b60d5c59984f11661002632e8055001215a40fd4191804e08b402a8161007e020432186d70c9a197434081f90c621914363867b0c821b5434282a1001602341e78b3106ae06440fd8af70b6e298a31ec4e107dd18c6150822d02c2015467e41f9804e0a8400586090c6207e459c83dd047e16b4374837d8b5e148c2e041f9804e08b402a8161007e020432286c70cf6190c36b865d0c9a002c305860906fa07e4046823f09be136c21c833306b60d5c31e46319a36009c116805502c200fc04086450d8e19ec32186d70cba193432086d50d0a0a840f682b70016182c304837d121618c43e084df09b6090c21c833306720d741ad85150b4e348c27885b9167d07e6013822d00aa058401f80810c8a1b1c33d86430dae197432686410daa1a14150800b0c161824306837d0f820d5c47685b5066614541ca8379073610e468186f903f2137c105808707ba01e453d490b807e182c30483570b6a0ccc1bc843903f6137c0c983dd15b51f0601f860b0c1218c426f84db08720ccc19c835b0a2a16bc31ecb3d09e22d02318c3cf07ba2cf22dac03f0c1618241ab8333199e0fa2013c1610016015430585b500c20c1c01385db0196348463783c718fd176e030860b07aa0e4c180860906ea0adc08b860f19822b841dc835115ce06dc5ed8a6702aa2a94179813b15ba0ba43c840278c1618241ea84df087201841c9830105ee0c1c15b803f004e032c6908cf301021914363867b18fe31bc01f833306720d4428b8ace804f182c30483d509b61384030839306020bdc1c7839506ea00fc6608ae1004e0d4433c867b0daa1b1c342864507d2020457382210c5e32122dac00b00f6176c2da823502c2002c02a803f0102190432286d50d8e1a1433d86310cce2b9431e8667007e182c30482fd004e0f3c5738add0b6e0d5c1f78ccf0665009e01f860b0c12137c26d843906660d6c1ab80268c6316d400586310f8203de07b800a91f732b456847c1846a05843c7cd1b00aa00fc04086450d8e19ec305860905fa1e3c56587c1011a137c26d843906660d6c1ab87cb95ae13c456a47c180be183410481970f7f077c55d478f85fa00fc04086450d8e19ec30586090a2e23b419c843909be0f3c59b4631846a01540b0803f01021914363867b15ca2b24318863d995a2b8a318c03f0c16182417e8517067223b421c8ae7079e137a2dac00b00f616d22edccad0cf916d6577805f019631fa2c9ccad165d042e1e784f109b501ee0b08055007e0f740858667047e14b457182c500f619ec36386451a4e0202085c1bd02160fb665682c584622c9457183b71a4a2c9a118c32f077e0ee45728d25166106f611382311595042e0b08055007e020432286c70cf601ec07bccad18dd024e304823b0b5a16bc290811f0b8101ee305860907ba137c21c84db007e347c17e8339066614541ad83570b5e08ec013cae709e22ba2005c00b004e042c2c98025162201ec1624025812601540b082a10049024e049809d1a2d00965a3822f07da182c1838b2b078e018401f80810c82191436a86c70c7618e433d865b01ee2bf40de8597167606dc1e5802514ed165e304860d07c216dc2df89210b1e246a0dec03f01021914363867b0c861b5c32e833503be002417c8ac503ea2c7c0ca803d041606ca07bcb47045e2cac1e3803f15b2064c28b81bd066a0cdc13880030872012407d80f68b27009c0858aeb00c2032c0f943ed8c160c1c595835106ae2c7c1c58b3a8217009c085809b15f90b0e29c85171229042e0138b3502162c4416182c5988a) (ReplayFast.packedGroup 6 0x1a1432685a91a0616c41f783eb072a07cc59a8b1107360a8453b8123026e01da0f9c6450d8e19ec1ab8003007e182c304839916160bf433e833280130f5c1ee81010cce02341ab800300aa00fc305860915be2bac56e82270011040619783e10006182c2ec85d1020216fc29c81f302c2058c03582710b6e2b2c57e86890a2e0f544fb856d1a3509c63058609140a27fc2c789f883e70404103808d00aa00fc304860d010207cc32286c70cb60b8c17081cb04e232f431642e38202081c0f981ed00aa00fc040832f0ba2176429c83e10b7e000c171838303a62b645668adb07aa0a8426c8cb50c610e0e19785d10bb214e4305860d15961d3c581851711fd0b8e001822b03a62b343388ada84572bc43388b02840f33cc10381ca83e70234045860d07c2040469a8209003e0cbc02a803f0102190436a86850d0e07cc1ef85b5044b074c56d41f386ae182c1c8839507d616dc63f410187ba04040b181f282030f740f9822503da0404662822b159504061128609011a183408082df05c60f5c37c8d1b00aa00fc04086450d8e19ec32186d70d02190436a868506ae000c30482fd11da0e0c1998515087216a412485b103de0fbc27085968df3075c56542258c1a0234080808b00aa34d410481970df21a2411287be8df30234045860d0c120b7c1718d35040a082c1eb803f01021914363867b0d12092428a81d311da2b4a344c08d0d0f2b2c119c1cd18bd04061ee808d01160d5c001860b0c1a08cc58888e5020108ce1eb808d04660d5c0018055007e182c30481bd00130204320800700121b5428a86850b5216c41f7867d897a262a338c60b0c12183415086171209192e2238ae28c7f182c3068b2b15d62d1c18382a119de2cd2012c00300aa2d1c57580250c762cd2080c10115d518ee17e8d008b2f182c304860d120a23f425e88f88987199c30586090c1a185c4828a030542159c66042c396122b8c1618b24877705840b18b108733000c30586090c1a002415084bd1209001e32286c70cf6190c36b864d11da2c840038b0a86fb182c1da860909b6000c08b860f0cfa2c9c0db838b17b613c40aa8b191a222ca41b3879e866f1824305898a85870a84117c56b120108a6030838e801700fc1ab800a8443182c1dd83b71915047630b84c282030a84471400b865e0ccc19b82f705fa23c465a8b38801300fc32186450dae1b1c326867b0666001e0b0800300aa001c17e81250542347a001c00b0586000c622800881ef18241be4003800603da024c609048216b42d785c10a76148431e8cf68013000c0058009195a2c22001c00b0c1618241cc84df0872136c0048055007e08bc08e822100d631141e38af10c760e24114835b02b6040404086410c8a1b5436386390cf60124001833284430cbc3048009047e16b42d785230b8234cc57881e91629047611783990012002c02a803f0c161824110806b078e1f2c103867b0d8e1914040815b023a08b42cb8bdb03a62a8a2cbc5d1065e176429c8ad50b7e145c31843898c1618242cb4221845e0cbc305800b0c120e6426d800904420e241df864b06b60d4437c863b00c20e4c12083010b5a18fc58d464b87320cbc117822107120efc005860b0c12002408b860f0c96090411d8b0d15e22c2c56f81b717b629b410d8155155604ec10787788c970cbc2ec85d10c12192a110c5d90ba2182411085ad0b5e14d42dc8ad5044a2be21c4c22f065e002c30586090732136c00485d90ba20e241ad863b0482192e2d685af0a6a16e4691463b961a13c45874389845e0cbc005860b0c120e6426f843900aa00fc1c480810c8a1b1c33d833305ee0bf44788d1a87130024005860b0c12056c11683890482165e5868bdb15550e262ec85d10c1216b42d785350b720e92117c60b001618241cc84db09c2137c21c800900aa00fc1dc83570712199c31d806b188a2b7c578822f0b6e0fbc34386890d8e19c433d864b066e020408e85968c7708fc479438986ae0ee4305800b0c120e6426d84e109be10e40048055007e242c03582070c76047404084d9071118ee2e8832f0bb214e431d878e92170d5c01f88f3048208ca479c3b90c1216b42d785b107d314541f447cb878e0cbc305860909be10e426d803f0f960bdc17e88f1196a1be419b48f18c161fc603083928f970f1c305860909be10e426d803f06660ce41ad85170f951e3e1e38ca107d30cdc5f483ee87130f1c197860b0c82191436a86c70d0a19ec1f48333066e0e5417b838919690e66004800b07b20e645848af5188a18f60e98ad08733002400583cf07322c3457c8c45074b074c56a43998012002c1ee806b07aa0f3c1da8055007e18341ab83a5045e16fc31e8c4516162bc42b685b71236047404086410daa1a141cc83ea8c7b002c1ee83cf0b7e002403583a5045e0f541ec83b500aa00fc2ec85d10c12183429c8d1b0ada1364040811d0c62247c2c6891a89b31914363867b0c821b543428357007e182c30482fd11da0ccc28b8439159613642db863c874b00241d2800b07ba0f3c2df800900d60f541ec83b50bb2174429c8d350b6a0474318863b8a2e165c56546318c1a328448b45b5840e1e3a004c00b00120b0e04c809b013a08b2013cb31167a15b4013422d8c1618245548bdb15f107ee326865d0d0218c2013c32f0bb2174430682c315a9)))) (q (q (ReplayFast.packedGroup 6 0xed40028003022e183c3058609077e0f1405a8b111616136c1c48bdb036e0e2c278815514da238409d879e816b00041e283bf000a000c15080b5048e064205ac1ed0c16183459a81b7043629dc10787ec8127009400080050c162c340498b27060e2cc41e08cb2812700041da80f7000a0efc1e28b31048e2cea003c001076a001457c8007047e346431783bf15ed001e57880250002024c57a8007078202d2058c88519d1024e0008005077e0f1457b824715f9009600080050006009445c804900f6024c1e383c3016232b41be40b18c16322a049c60b0bba1744304806b15de2d1c02f80cb17b60bcc55c82e904f233a203dc001117200143058b3d16760f1c1e1837d060e2cc2024cc8f16050096000802515be01246608375078201ec5754049878a08c42ed8aea804b0ed46908093058900060f28001188a1be2005c239023d00266228acb1606182c2ec85d10c1a0cbc28b853913ee23fc0e6800903da15b40f78af7101e06dc10d400995ba08e462f4001800a2be402a803f15e205840048b03046a020432386490d721a9435186bb00022bd41e68af1160608d40b0800319262bf4115811d0c2e2b7421c84c1023e13840428bdf0b62165428a834680032bc40b08055007e0024581823501021914363867b0c861b5c340800515f2000c30586090016199c56e800104560d6c012810b15f5002e5818af907220f3c3e5400995e205840028af90c120f440048667047e346456e85ad000216e41ae8b008013001457c83d115e205840018055007e182c30681bd0102190c36b864d00122bd4003809315ba1d3c117400995e205840028af9000601541978d2515ba1d3c000812502460d6c1a880b1016604dc57d8af3150a041c01d842d01cd00161f08005076a0ee41de83b7044231643f48049195a0ef41dc83b718b208841da80030c1618345848b2500c20e4c69085db06020a8458c836311c5001e3058c8c800b07940038005001231140e58c6f040e0f842df8055007e2b2c005808102c602d66568afc8017190c36b868100162b7411c82328017182c1838af7000601542b6838113fe0f944c3400987c200142df80070006182c304860d001602d40048667048a07e42db81f3120618fc150864b09bd07e600280090cce342402a803f0006001c1f085bf001609140b080810c861b5c32e864d022e0842004c00b0012001400583e10b7e001c00181f903e6074c47d8ad883f30014112800a816b002c1f080050b7e001c00180b50cce3424122816103f10916305806b16122b7c2db830705c507e602a803f0102190c36b865d0c9a199c1f080050b7e001c001811703f20f6431f84c304232bbc53e824483f3182c3068b2f15c616dc1508902816b002c0048003000e00141f085bf016a0f640e98adb15b207ce30586090b6e185c50240b58bb2174459785390731002e1f080050b7e001c001860b0c122bc457a8b0303e602d46498afd0c2e002c0b08055007e08d404086490d4a1aec32386b90d46000c30b84c10b2a0f9c19b40b580be032c56581ed011a08ca005ca030b122812002c00707c21824306800504820b8413b800b016a0122005caf507b614b40244005800e0f84001860b0c1a001433380f707ae0f6c161400587c2001c005860b0c1202d40028161077602de6488b08800b001c1f0800b00120f84003800b0006015401f82270102190c36b864d0cba02dc1508125000a084205bc3e1000e002c05a8d31012631ba05ac3db0c79002e2c3800300aa00fc30586090c1a2bc457a8161060e0f6c0498af70a5a2b743a78acb037a240448281f9010215bc2d388ff0c8617042f986d70a76146432686b3024a1b6405b80b50d81001e1f080030c1617642e88609065e0e0c2df8007188a072c29c839904e22b2c28b8cab13ed001e1f083830b7e001c1ab8003007e182c304800b0cce07cc1ef8161077601ac26f84db0b6e0e6421c84e107d10f7e1c1800b0cce342400183e10b7e07cc003835700aa00fc30580810c82190c36a86d70d0a1a041ef806b15be16dc31d86fd07d6341c58543df8706002c3338d0900aa00fc04086430dae197432686410daa1a1400183e10b7e07cc003835707be0a8412243df8c16182457785b7140a0fbc30b84e109b62baa005c3e1070616fc003832f0006015401f85d90ba233cc29c800b01020584035839915e1002e19785d10bb214e41f085bf0c16182432286c70cf6002c21c84df072208941ccc5b704e10e4619785d10bb214e4305860915e22b2c5818afd0c2e145c4fe4383800e0f8407b810183ca1be2004c1d31599000602a803f194e020432286c70cf6190c36b864d0c821b5431c81ed00061d3c0008124800f0f84001860b0202199c0038c450b7e07cc0048161077601ac56f83d50b6e0b8e585856d13fd002600181010cce001c62283e10b7e07cc6848055007e182c04086430c8a1b5c363864d0cba19ec0048245054201ac2db856913fd091600180550c1618340928903000a09140fa41f38c161824306874f16062404482858b120500261f085bf0c16182456f8add15de16dc50289ff0c2e163c57588ed07aa2b92003c101011a182430683dd000e320c1dd400782020234304860d19060f5c1ee8101010e023404583570006015401f86090012329c04086410c86001c36a86d70a2a) (ReplayFast.packedGroup 6 0x138405b8113054213c45548afb016a0b9c1e886090c1a23641bc88cf07520fdc57985a7119a0d941a68cf68227182c1e8860909b613c427082f3037a183456e8aa515d20ba404f80b5022623641bc88cf195a0ea45718ae1069a2332089c16100aa046c0b986570d72191c1f68080816f01040b080550c1e183410d815502260a840c9811d016e0484530820f012e1fbc0fa837b18d5048608f82a10c1e055430682e90fce1e1410a813d005e04145ec411f8002183451f8ca914690476150860d155229ac09d82e70f09044e0b080550c162b745338aa50276025c174810b82e61e643c9865706f60b72059c04105e606f40b080550c1a028c05982a1020202d42448ab305d2027c46c837b0102191c35c866f022504060658afc8167018c1f08d130169028e307860d0436055405182a1016602dc2448ab3195229da05bc60b0c1a234c3f682e9041e2982059c60b0c1a2aa45358afd027612243c540a38c162b745338aa515d604ec17484890f250286000860b0c1a29145238a3f17c60a8405b40658bba1744306806515922b2c150827905de0b94441828911b901ee0658ad880cb01ec30586090082019405083dd09b613cc05980a30202042a089c2730581042e01580ab194605ec025410183260a840de816100aa17742e8860d041607d432e82790dae09cc33682c105362222051c3dd0c16182426f8439037a058402a8add15ce2ba4051810081670f74305860909be10e426d84f3096a01040de860f0c1a086c1d7810b054202cc57c8a73041e1fbc3f683790fd502ce020816100aa0edc0898a6b14ea028c04086450d8e02cc6584113854202ac306839b0fd6083c1098ccb157d042e1ee860b0c12137c21c81bd02c2015456e8a6715ce2ba404b8101876e0204656864515c61b1c059c2fd06a62a6a050c041037a058405080b10542064c0658b3b076e02ac02a8afd0146020432186d70c9a19740fa820b1946317409b8a8701660482058c0cb15d50286307860b0c1a086c1d780a1054203fc0588af91676083c24487ec81ff29dc065c489016902c6305860d07361fac477820f09122bf2050c60b0bba1744304860d14ce2bac5738489073623bc4d782bf04f22282032c07b037a183c305860905e60194052802b01320f7426d84df09fe027623c804a813301040b0805501260a840c9809d0c861b5c32e81f50416026204ec09b15f22ac459d809f18e5026e1db8081014602845544099814a327a049c60f09f6182c56e8aa515d62b9c03ec2e90912138c4a3406585e6183c3058609075e0554049821b0c1e182c30684fb01320a8403e84890f1623bc47e88d30fda01940b68a608133183c27d8add14ce2a945758ae707360ba4271892a80f706f40b080550002290c5288a45148e010405183b70542064c04086430dae193432e81f50416083c1068a351482016c01a807b18ba029c51c8075016604dc090407b8542183c305860900f6024e1ee807f89b6137c22084fe80171224338800a80fb183453b8ab3167604ec1cd878880f7183c27d80010c1618345f18a5514a228fc27188fc80d30f3c0474047947601a2003c007152d01165888aab0c1e182c27d8b0d09c627b2005cb470c1e13ec59e860b0c1a0a8433888fd09c62ae2001c3dd01ed00060008c4502010006000800319b900261da83bf0a5a2c22001c001007e182c304800300c20c1c0808667000a0114005807d00fe057400483d509be136c478838f08720bdc180839518c211045478a9515422a2447084f506662a6433c8be700f5002e30583070002011c005407b86ae16dc1f54047800200fc6308a8f18fa2a8404d83c70102190432286490daa1b1c35286390d0a19ec35d804711e2007417b8301152600a41a888f4808f000455083c7151e026c1e583d5153216fc54e81f103e5011630483d70f0d002e6308a948007000c080866718c2002a012caf715ba15b45814007951a15ac089400398c2000c0008609151e001c11f85af0a4607a454f400780022a3c0e98a8a800731840014005994e33e456e400380020f7400483d1000a0f6c1da8087011a022c01f8a8f152e2a6454a822700b2001c0018395072e0e6c28a8a9314be00dc03c820b05ca0922005c00118a100260b28c611539001e02c8357007e182400180810a2a19042d486d50b6234a2001c03f00b218d447640018c16000c0008091013602740038d3915f2016c0db8223008a06c40048af5079a002c56e856d004901161208cc6804b011c4c340078002026c57880071606027404c822d15fa185c00080030c161824023898a800f000404d800315e202c400383d10002024469c805b011e08fc07f40078002001604e809b15f100060008007000a06c4622804903a632e2002c0070002011430586090c1a090416f800519a618bc17a8bdb18e22bdc1e08afc800b001400083b515f203dc1d240078002000c30586090c1a009400388b9009201ec04982a1120224142c88b4717b60bcc55c80b785d2234a049c001000e22e4002860b19b601ac5888307078e0df2003c02500020ed404980070a5a08fc31780b716120efc58540b78c120ed42d6862f0006182c30682a10dd2240437a8377011e0fec477400780020ed43058609000e032c67a80b71621032e00180b581fe02c617780b0800f024c00380250002)) (q (ReplayFast.packedGroup 6 0x1b1c33d802707a216b42d785b90a2a2c5419a834f189a2c1a013c66715be03dc1ee8b11091215ac022400b85e6009433380010016293c5578c4b0161002e01282f300f602540058099004d00c60ca81b2804f02b4179866715ba2bbc55282e902462a94307815500fe299a005c02505e601ec3338095004e0a84018800b009a183c3058609010e137c26d84ff08f2013a013c5bf15ba2bbc5528ae705d216dc2b389608017024c00582a115fa2acc1748026812b0094179807b0cce182411f809507a202b42d685b9012e02661508bdd0063183c305860d005a00ac64e8031027a0ec43c5878d06f21e2204bcadd15da07846448abc812b0094179807b0cce03dc04383dd0246028a03dc6670002182c304860d148a291c51f80a101660a8403d82e9047e0f7403e88d911a603dc2d68a4d06f216e44678a59075223341a78a4a80fb0f6c2964025804a3122032c2ef000201945244025804a2bc40e88acc80ab08ec2d740258002009402a8a4f00cf0bbc032c1090156062c64e804a80ab019463282ef0bba174413c80990ace221a024c0010c1a291452882a10ada339a020c001148a2f8c3388a54804f182c30688d311b212242b68b46804b0bcc03281bd02c20154000860b0c1200945278ad315ee2ce4557804105d2027c0248067166a009c03180b709b6026c32b86b90c8e330c040402795ee2abc04f80550c1e182c3048a7102aa009c09d808d0f3a1e6426d859109c218da033c001149e2abc59c816100aa183c30586090c1a22e430b8081129a237c320811b0daa1e7432a8c9d02aa05c40528c9480932bdc55782e90002293c59c82f30c1218341218ae501620a8402d802b014a236446f809d011e162c1e785bf11b500961798065004a012403e809500ce0b9465680968133159c672409795722a8c2ec85d10a7202645564067837a058402a80010c161824174809f012e2b6c5218cb900ce136c04d86570d72191c0408cad1935019e56d85d90ba20f3c1ec85bf15aa14e40334097813e0ba40b080550c16182402080970786020432086d50caa02d405b809b09b502de020805f0c1a02341e782050416085c31981c9158502d60b08055013e01041e180810c8a1b1c33d82e90002182c30480b509be10e46568c97149902d602f80010c1a02341e782050416198204bc041013e0ba40b080550002182c3048a5b012e136c04d86570d72191c04083bf0b25026e27080a5005632540ba409780be18340468205042e07245634095896a06f40b080550c1e182c3048155004e023426d84df09c210e404a8aa3157232045308041012e020432286c7195a19ec64b8aac812b058402a82e9013e026c532813b0dca025204dc16100aa010404a813b14f60f0c040864519621b1c17e85170cf60ce204ac60b021501f6179806500fa312c04a40998a2e159c4ae40958002182c3048a5b147e2f8c52a82e90c2e253203ec2f30c1e055403e80cb156501f6174807d019629dc03fc13b0ace1e6203ec60b168e29ec244813b0f2501260de8001148e2b2c55480491606032c57e807d00560294000804d148d01f6020816100aa182c3048a6b012a020432286c70cf6009c0468c98804f017c3068c75040900961798065004a01ec625802680cf16dc4af402780ca0bcc012860f0c1a086c0aa807d01fe019c17981bd0c16182401383cf09b6138405b402780ca0bcc012860f02aa01f4033860b0c1201fc0c98041054206f40b08055076a0f6404c86d70c86026c0138b2681330a8402a865d03f607d41078a7a80fb086c5528a6705d204ec3bb85790f3101ee000860d14b6291451f856d05421f02033c06505e6019c03d80a3014206f404c800b15b100960de86090c1a00945658add0e9e012458186f7123e236430b82bd03f62bf436b8659195a32f457a40658c1a019402f823b0412065c089806500be08ec30682050412065c10f807d014e023c1ee8101016a1224666407d80ca183411d805f0412065c03e811395a62bdc0e48ac080fb019402f823b0c1a08141048197043e000403e83dd011e029408e8a4680fb0bcc307860b02260474052808f07a213ec08f8ad5154601f456c411f81960724562411d800232ec52141138002183c30586090c1a291c5548afd014a122404783d109f62be4271894711fa0aec4f740ff954632a453240b384360004522811f148d01ee059807a80cf0bcc56480b3012501962ee85d10c1a019457b8ae5054209e4177806705ca220a07dc0ab00950276305860d11a6182446f8001149e183c59a84bf0976234446a809d09f102c65728af70c1a3472032c60b0c12019407d8bdb0162044c07f811d005602bc631411d8c1618245ed800117c602d207fc2a1037a058402a860b0c1a086c07f820f012e1fb437387ef09120dec56c80810326197a089c60b0c122f6c08040b18c1618245ed80b081f701941e881bd02c20154000860b0c121834179811314862b245658aa3015a0a84174809f0de62364469837b0912020456c864109b61b54270865502e605d409c813b01f62a0453280330095044e179806507a206f43058609008202cc26d84e1016e02a408982a1023a0484091c02b0099048627880010c16183451f8a5305d223644698379119e0ea452588cd195a0d34526411d80ca010405981bd05e60f44305860909b6) (q (ReplayFast.packedGroup 6 0xadc26041c7832a071a2e2c255014516ae1eb823b0b550f761ee862109b516e626883088927124c2dc857d0af626c22dcc493142e16044dc44938ae6124a04ec4a70139150e1ab85908a6f15542a189a082e714dc0b941658a6e2de40b28b7a8ad321044b980cf0f4114de2b48536814b155c2aa899e8057029401545b7893e103c04d45b58a1200822d4c5eb179e186207fc19d01fd169e2d3808d0b51165e229845908be27222cac4ad00fd164e20484228b2316441b18369178d16465d9836f176d0af625782bc8a5b0d54296426984d2181a1acc35906ca2da22b7c56f176a0dc45db456f86ce0da45e4456b86a20d741ad8bc08ad30d6c1ab835d1795159e5ba834d16dd14de29b836d06de2f2229bcbc506e22f1a299c10b0d9114b61a78b6a839307245ad45178bd22f5228ac5370ba614ca27ac4ad057913ce03983b289e3128c10744e3895a083a270c42b0c25062e0c586e2839307245b244df8942184a26cc4b101cd130e33b8682898317fc055449d987e070a03cc07900e9051e053814700e9126e20b8499861e179224bc10301e912560c483f909f5124e2bb857513650df61be808e89230f5c18780ca84eb132c0c881f50c1211d41e983b709ee001c13a840d0bce11240408be10a4a1792247c3f902fe10c2245c60d0c2512262cc84778bf6028221bc5ed0c0d10d620684338c0a1792218c4ab09f50fbe2ff82cf013d0fb62f5860687d7181422443e98976122a1f3c07304350ba623d82e887b715b45d241018bf604021e3c4a9078d016e030805b003200341ed43e5822604bc21143af89620eba110c22101610f7e2c3861a8787127c1e143db86560ec21e9c4a708ea0af21e3c06100b60fdc1d743c380c2017426380988783016c10d43bd80b6017c10d43bb80b6017c10d83bb0dda160c37f43bb8aea15e437543b9877215ec2ba870287731bfc2b98700876f132c27c43b5897612321d4c17905e10e961348424873708dc0ce81c487330f6c1a34393803a0dfc20880e687230e445b281d717450e460f381d103ca2d6a1c7c6db0d910ac620a82b0845f12ac23a840d045d0e361c1808f00ba0ad21c5c3db01410d0e21f830b014214941a14389807203a21c1c05f0472023a1c0c03d00410dfe28386030bc90df6037821a86f70b1c12d806682b312c4039815886ef0ddc2aa854d10e90dde440855110e50ce60c382f4866f101c22684248667101c1994335880e113425e847708490cce2268cdf084a1a3c37040d781ae01f2196c5510c0d0c9e06e807c864b129c0404309882a026a182c0bb00910bde192801306590ba6250840f01390b8e12a82b485bb12fc24942db85760a9a162c60b0c250b0e12a80f684e301cc13842c184aa01f215fc5870c31024e2068092857b103404e42b3894a0ac6095809a855f12ec24742a1881209de618869a84e7118c2128423018a0c4c138c1590766059c1f084e8846308c42df426f8b8e184a136c5a1011d05fe0bf808e84d709042d542498a96181a123c25500cd091612782a8848712dc2e482358d321aa4119ca9109cd08c61e783fd011d08be070809c845b102424840b38bfa02ca115c4a3012d00de01b8076844b08a43f8830117dd00ae0158076844702fc024422189ae08562fe80aa8427105424f84c50129051605d81450091030e024813301860252108c50b0bc9083e2f48612841b12b461e4209895e184a103c4cb09ed081618583090bc9053e0a786128407064c19341fb8b3e02820fcc253182107d62fe84cb013d07ce255861280f32f5403c41f183260caa0f7c3cd0801072e60081b2837b0b6c12080a0836f17f405041b18482023a07dc02f01f5064e18283030bc906462fe84cb0141062e09e84e480a702bc200404780a6011a0bac0db17c905ce29d8c0e82e31834609416586da30220b1c60d07a5016602c837e8087010c19941618d9e1b0a0aec6d90c9d056e339866a827b1abc35641318d5e1a7a097c6af0d250496357865282471af435b41218d7a1ad208fc6bd0cfd047635e86b082171b7408541138d8a1712085c6bf0b89042611c82cb016d04063048c4081ff017c60e407980b601e207bc5e904d9032e030838c816f017c10440b580be080a059c6090c5502c630486288157182431240a38c1a0ac2050c6090c45027e3048626813b179c219409b8c16125a04cc60b0931025e305849a812b182c24a407780b601da03ac05b00e9024e2f384348103179c218407f8bce10da03ec5e904d501ee2f4826e80d7183415940678c1a0aba032c05d0261012602e812e808b182c24e40418bd23012000c00114a5009e0008a46804b000451f400b80022962004c02b014a012a003c10318cd00160e881d716c1000e63080250cce001c00180650009000e002806700120a8400280250cce0004305860d148e002c177800305ca234a001c00117c62fdc001400b8002291c527860b0c12296c0208bdb0b7e0122004c0250cce00141778001148a002464e8bfe801300043338cd114890016012866718fa00040058a4916162bc456f800500d615b400480ad009a00b4017802b193a086410a813d0ef500260058b0b004a199c56f8c7d000a01ac2b68aab15e20bcc2df8b0d0b6e0bac4b0400595e22aac04f815b0002292433380050c1208fc03e80091612010c17e80810c8a) (ReplayFast.packedGroup 6 0x59c23c80c7028103ae0b082a702b616ac18381ed06ea03ac3db87c50f8e141429d853d0a2a1ef2282c5bf07ee1ed430d864d07d103ae1ba80cf0552247c48685bf05b60fdc1cf87f1121223a400e801309760c640758b828553046c1168c2904890a9e5008291052e252c3af824b85de0bd40c182db070505860ad80b1047202dc00f81730fe1056e1eb823b0c8d048e01f80230b5607b41ba863b0ade05842828575106a218c3be8877023608b434e86a10246056c33d82a70552335c43782b7049620c430182788a0b20dc432877f0a0a046c350815b0c5e0a9c66c862a8a0b20dc432864b0efd0586244865d0aea20d443a88630efa21bc08d84090a0a17b4116869b0d3a1a840b0812302b609442b882a71062161c2e4465d906e21c443e88650efe21e408d84090a0214f42f6822d0d361b340b0843704a21144235883310ba196e077871e8c97046c1164647816e007c3f8464588c6119c4cb46418522252a30dc46308ce26422e5c46308ce264a2d9c5df0ba611222a5c53b07d90f2605f8064874302bc201422785960f2201fc06f03fa008c1838375007e152c11342a18522192a113c2a1095218345e986130b9e171c2e5856f044e15cc32a863f03da191c06785750742287c4f98409084a1a4409781230da619ec1f68a130a7614c22a5c3d70b590e862258451089219ba113c63d17a60e8431a822717a6033c34086610bd610242bd854b084a1a2c09784130d2e1b4c11683ed022e16cc05182b70c35152e2258451089227821d0c9ff0cba28ac20483a1084a1a2c34b822d022e0a4414080a312c20b1c46343a18896114422489e6854315bc1d0863f0c8215cc32280cf0caa15d42318a1f054227ca1d0c63d0cb6152c33587b10f8e1f141d087b68cd7033c2bd863513e209dc50d454b945a27fc32e8a2b04ef0fa4204846304ed0e862f584630a960e8201fc56f0cd60f2416a82cb007d19ae1e482cb05aa19ac2b7468388c20a8615083e88d0315ec4f8467f8aea218a338c31910850a3e4b2828f0ee919763e180cf13a501be16d806e8cb3115c236896e8743181c20483a087d310241f4464f88120fa4231864d984a0fb2130c02104c2106620c85e482e70fcc2df416582e60592308c4090c2208b2319c86510d621f443f840908c60fa4308cc27084509be13781fa865700f4195451f8a3e283a037c1ff00461fc400981b500dd147e25d8a0080df07f4030806f043d0e8661283e8865b1a5c35342ab87ee0892084c26f013d01560ff81fd0c1a018416d87f1061a0c3c180832d06ee18441d085bf0b820bbc15581090bca147c02a43779a5a0eca196c2db00c201be037808e85b70fcc138c3d70b7d008e011827105b60ddc196448f8472123c1c143778ce218cc14683768c670a344b04629923615ec486442788c6109a196c2710add0b6e340807318f20bba138c0730d020b6c1388ceb016e08e4177863b051a18ca16dc4a30cfd09c603083870d0201cc251860b03da045c0948ceb016e008411c823b043e00e401e84f307ee02c41778613065a09c416d432d865a18ac43f8837108618a443842718aea19341228669027a197432782708c9b235c1488910865b13cc1f0815902ce0cb432f82450cb21934138432d923e2434484891d0c9a17ac196840509d10b6e2ba862d10ee21a432988410bd6156416d4681894604ac33fcbd7013519b633689d08cfb0cc428c467b8a0a163c2b8410b8a0a042a33cc2bb122115962b28618858b0fec1c1402380460b1233bc12f0da60fb2339c3e10b7d0b16251809b0b9a0b12338c64b052219562ba86548cdf15d42b989e28cdb0a4449b403f8aea19b4148803e8cdb256413d88c28cd719ac31cc2910c7119ae4b1827b1191199e14288308cc3286c2bd8a2c8cbf283c14889508cbb282c148894e8cb7281c2bd8a0c8cb319943534657852a274232ac5731439194e2308463133d193e23084630aea267a326c46108c62692325c575007d1926144870e8c871edc2bd87c28c6724dc2ba89388047008c111463185022232314c2bb06322c122d5c19d046e02da1e4c0b1013e17ec2d543778af62552113c6470af61eda0afc46108c611344c1413f907a21f4023c285106500fe2b98956804718c42518385070e182c0308395041604b415681ff0c26171c04f862900420244011864b015e02b41fd821f0c6600e42b1803f06ee011c321815f044e04fc3244227954e07a451e415f946607a45344047946e07a4541403f956a2c4c5a18a7915fe295c5a4815f044e00fc1e480468c970ecc01e821e8c931eb42aa87aa8c87033c32186478ae619162ba87b88c871edc3d1854f0f8918c61c380710c6119062b98575141118fe2b98575139d18f64e9857b139918ee429857510a918c605f8631009118e6140888e8c6f0a444aa4635945615ec50c463180c218c2319c23b0b5918c60ff802085b718ac31686070d96054c3178575106a0b6c43b462f906e0b6c43f462d90ea15d443e462b907a15d441d462983fa023a2b7c56f10e215cc439456f8af615d443d40798c1a01e21a1c4430685150e1f085428a5b0d74296456b8ad615ba21ac5e708690b7620582dc89e712c427942758bfa09d2158c4a50561189e04d85e3056918962eb80668c470604218460f84b609e22f9c5ef0c0d176e16784c08b93))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1416d813f016219fc011807500f2170c01f40b18b86040a03ac071059601d405882db07ae08a203cc0230b8601c434282db00ea18cc2ba857904f501d616580b105ba0f5c2d086a50fe1008e09b8023026201c40a3828f04e2051c15586810812051c1cf829700ea01e43144075828e0e7c31484a909f613dc03a844b07ae16ec29d83ed0d961a34211829106ee05ec3994271826201c416d814704e208a21cfc77f0862188c1bac17b058b056c41e42ab90ca28043d886230c810a3e43f87c70862188c0bd828e8263008c038868306ea1a5c15586810262281c2c18814826317ac1f484bb08c6193c09886990a761b8c35486190c861392155c8110b0627c210ec63710e1044e3068bd480f3051c31182aa804701c40898147004601e20a3c3cb0d4501e631384a909f6141403ac0610fe2089400980a700f2051c03a85cf056a123c0514023822604dc038821d004608a41e5861b0aee15d41d18431052e05ec3a3421d82260e7c011c3f700460b14279807306020cac10e411380e21a0c34386330cf60dd42ba811284ef0a043ef41138d3e044c131c5791025044e20485eb07d212ec13b813104c61b8c2b281128d3f15e44064689851220c2333c5750ccd1a0e038850505b608a2084c10907cd0b6e162802307cd04de34482db00e21a7c09b865d019e1a5c31482ab0d06160c1ba86a08d071a0c50346a5803e02d2341c9f106ea1a0c4cd46a387ee08a234fc2db0d121a7c32e46a19022205434187fe8d3f1a0431b869d8522160c3fc46979436160c41146938b061f62344c071026e0b1424a466b8b0221c2334c58113790b6e335813700e21a14162866905561a2434342ab85b60aaa334c669026e1a14162867a8d13033c2ba83750af2203440986830ff91a1e2ba8579103919a63358685026e0b142ba86688d0b01c424ac50504510aae3f8801309520aac24a80748c9b12a4326466b826e0e7c16286328c8f0a44318416188960582318c2810fb9055e14088a882ab05542bc85831399055640380e98aea2022036c06d02aa03a40ab40718c6201c4330866b0c8e1a0650c867f8b062082323c67f0c8e18f62c1863c8c8f19fc25182910b06191c3fc467f8cfe0a04460467f89460a4432389548cd701c4335867a8cfb0fdc27d467b8aea19c62bc881a8cd701c4330866b0aea15e4337c2810fc519ae2ba80710c62198425186470cd30a44333c5790fed1986319865d8fb2195e2c188708c9b0fdc27b464b81fe183a323c37b058e122c07f85c70c1d18ce2ba86328c870f842c385ba84f71f8c13d87f68c7f1f3414287ce8c7b0a043f24499861a126231dc315108518ce2bc87d687bf14ec1ef85ba8c6301c4317c6270c5118ae12d82c7014518a631485830b02200a314c8170b0a26c2313c5770aea15e44004625806a01da21bc53d086d15c62b88a188c3715dc2ba89b48a7f02a403b403f8c7200fa282c3cb04e101c630d80710a7e14142ba85811376173414088a48c3714fc282861b0b9a23041408a188c3714fc28280710aee26d42e682811145173616382ee8b870b542ff809e8a7f141403885c30a7d172622884671301170e2ba85c30b0224ba2e1c575052215c62c089ba8a7f1414038853f0ae116b6505844d13c915c64aa8291143114fe29f8577125914fe148857713691456438854f10851416038839f080b21c41d3c58110990e8e2ba85770f4d0e7e2bb857510950e26095809b06fb173424543778f2a0c643c842dd8c4a027a162c02300e20abe306821b05b60e9c30987f10b9e007403282b480e3018401183850946189c096838700e106662ba885280e30df40388219043606641d18067055309042df4071804201c410d42a78c1217f42f242a18c0214e2139c4ad0bce122a137c28d12c509160b68706844f139c2028606820707b450c406f850a225a023c53f0a0219f201fc0471079008e011803f096201cc0378227188e055c0aa81030712087a113c01b003a02dc04687f0824b0a7c39140c78aea2562037c03f004601bc092827304de0a8406341ed852218c2092c27304de07f4113863f03da01cc1ba81250aea15cc5048245143d09ce32a826f8c6a0a54063424b882e0082084c1fd0211048e2ba89d08213042409141ed896201840c0849512ce10c20bbc6671075042603083d70fe20c0469684f281d305dc07440eb8b86181a063c1fd00e618ec06381090aea03ac2b7887710ea17ac0f68122848b102425883e90d361a6434786a904e507b61ba858707ae0aac43483e9097604c43718618821307f443880eb0212048c2b7415b853a1c7a091c073096201842df82db073e0dda084c07306ea0f5c2d682ab0ce218ca075c1090ade1834258826f01d616fa084c4b107ae1fc418084f30ade03ae30682c50211031e33f8864807f008c01f81ed06ea048c06380eb02b604920b0c6010891056e2ba8573139e1ee4154890e824b15d42b989f281d7008c01f8123018e03ac32180c703da0dd4314811b048a19a4098822d0c7903ae011803f0246031c34089fe818f031c2ba8657018e15d40758125052a1eea092c37503da15d406782a902c2056c1ba8913122209dc670890681d727d414882971292092c3ae40c782c207b41ba82a701d623dc4eb87a902360914334812502620b7415789c3138e12a41fb84fb09ee) (ReplayFast.packedGroup 6 0xed44a4413f827e02cc138817b84b609540bbc1ed02ed04fe0bd813e84e722d4145875c827f04fc13880b303d904fe09f8271016605dc1cf806a84e319c4059c0b304b6055c2ba863d016615d412a8692849b0a2c38942498c02090e2f280e98a0e16d2059c0b301d2055c2ba8243052e0a043b382711179090e05980e90aea197a11ac103004102ce0ab80e90aea21ac11a80b301ae22f41458766846b03a42ba886b02ae254414e864a81d303a40ab85750d3a160c14b85970e19088606c8854834b0b1c1d480f481d303a42ba869281ff1294035837d040101b6164812b082a0ac425280a300ea025c26782d30022007c065806d071902d6211812b02e201d415a80ff016903a61cf8157034a03a431183b50d41069603585750d2d055e34f8156816b04ac15a81a3003e12941588415099e025c0d28c1f019502ce12a80d705920b1c084860501e901ae059822100d602d44348235050209cc45d40b58d0e09544a780d7053a1d8a035c221016608d403581170256092433f80b504e608d205ac463048617f415584b508c60b2c05a824c84870b2c13b88b5048622ba13bc2cb049a090c140885a849b218c284827e849302cc4e68579100d08d611080b3046a05ec3fb82850fc508d611080b30af22554142817b118108860598157903615e450c40b3870a17f428280b3046a055c124806b0556045c25a82210452160c40a87d510161f8428184090be20934611424981660e142fe858304920e8c3f04249846a02cc2c182850fe9055e11a83850166092411088510452055a110c2cb0a0a0882124c0b3046a24d431c80b3046a0e142fe82550492159408488a88493095416a8565115108d634180b3870a14142fe80e901661a7c2318583046a18c403582ab0452085402e8117096a135412480b504ed092623187d30f9a0dec13d85f10d361f6c36682488c6317f431f82910bfa0424318463f8f9e0a1408487cc846b0b2c16a86470c7d02d611a837a8167141433f85050d3e19b42c185751022171408b824708c609542048041032e02d411d8643016519b616a85830cda15d433d466d8aea19b233dc2850fc919b612a888f051619ea321c4b50c851596142828b0cd90e8e16a8108870b0e1413985650d3e0e8c140857511790e8e1c282730aca1a5434f82cb105e0ea41d14565870a09cc035812b01d21a7c33f85650d4615d414088b08d47118c035812b022e0b2c12186a18b0615d4408456584e601ac095811705961594415828b07521c5a2b2c4630596090c2b2882c8d3f160c2ba88208d2b0e14343c06b025619fa341c575141d18e61488850870b1a0c098862f0b0615d41c287d910421a1c31c468f8b06199c3fc468785aa17fc2e180ab0b3e135a1c2c1130b9e0e12074c58301d10e1609584a5070a108c1648171056a01d407f8011034601b40d246838bd21a0a30ec6950d9109ee2d0827b011d098e1318a068beb17d420584bf19c61872164c01b059109fe45a827f0eb9189e08986268d0b00e40184131826215cc2bc857510310ace25d84bd0ea50806252812b0566080404b4683822618ba311c12b0c450e1626983850131190e321848c869308141a4449d847e1272314c12b0c511a0623789788c6f102431b467f859608861238221016a065c0204221811a08ec110467b81ae1cca336c0d70e55196614f87288c9f105c153464b81ae1d9a321c6190d35190612a80d6876b12ec204825508c6186434d86e1076a30e408b82b70b89186634786188c6f095430cc619084918a612a862382e2010230cc0c500f901ae165806a87ab0f5406545ed862a3062085c68b0bda042a284c28105221424445459782f20bd22b2c2cb05160ea438c450985960ea21bdc409091909ce1bd80ff0bfe09ca1dac4090769141626882b0895f12bc1e544e588c6119c235873e895f11942348994892b272c236897a891f22fc230889e87d322a4233889487971da43a284610ea108061ea84dc82bf0fa40af8659079506960d28201011d10c61f4815f05ba1d442cb89c487d3123c21883e8891f27044e4845b12e110c6228846712f9108e02e801700e90fa64ca844f13bd0f2e4e2845512f10e8e145871a873f038403e437786ee219c25b885e86ef12f425d885685e70bcc38d845f10b10bce23884570e2d0b76238845708da1cf216dc40d054d0b260938074855f0abc22f847312f90abe39f845b0ea9021e04384d680d701ac051805f0bae0b2c610806b047602aa155c2cb013d062e0c58618851f0de44db427b82fa0bca139c2c70c1d09c616383a88213096c0844229858e0dec302864a8333096c16a80a280cf096c16a806682f7096c09fc2d50bfe0422098c1310afe15ec40b41378bd617c44654131942e160c40f412388da210a03fc5e700fd042632580668207180c058c5090bc901fe257848a80e3177c2ea807080eb0ad405182390169015602a802304e61252038c1bf0a71015601185e70942122a01fc4a1081e00f401c807e8047008c01f89cd0d06160c404403f80ea008c342803f024601c402a802302060f5c3f8801f003a02c4164823b00ce01ac2e7811300c902c605a837b0161040e03085bf07960fec04782c905dd01560848055055d02c61408575115501d62ba807480f3306c1f64075804619b401fc1990047008c2e1807500f2)) (q (ReplayFast.packedGroup 6 0x15c0fb4265849e09922e8c5750ffd168e1288cec899b17ec26685a3014114fe10283408497004400d80e6837b06f404f40bd817a092a11ac25306fe08d2019c0330a7d02ee05d80648b2b029c01980768aaf171c2e88612801f006c00781b2809f00bc027452981be14a2191c3230b29142628481f88a5f094c60881ad01e20082294c1ad058509de172836316e507560ea8277011d03de0d680e301ed149e2f085d304f11396140884088e706541ab446188ae118c49944238fe2032c251809a84bb14a429785e48207149c211407184ba01c40814381934a283c23089d486af064c1c0434b811e09b42ab81fa85cb0b945b6835717750b961a5835116ed0b4e16982e509ca11cc236874a8c2f304461a84438072039a21ec70b057f16143a341e38b021c220f0c67912b1076e221843d0bc9075626681fa839f0afc2de41c98392073c0ed81d50392073c0ed8b4e839f07240f081e3039e2d520eac1d5169917262c087fa8b230d5c1a58b6e8a6316042bb86fe884b101c228842486bb12ac60642e38bae178429841e98a760d742c841db83b607a40f18b9680bf2d4c2b68b5c80bb017c02e82e2816318242fd80b08b6b007420d8049045504a60398129004233ac1f341b789a206da2d7c5750ee50ede0fa8191040e0edc234c24108d116962bd87c88ae331b433a45658aea1e8a2abc3cf0b7d137e26a81fa84ef0ff413b44c393a2194c505427b84f6023a1c8c0a90b810c7e2bd89a685971674234427b8b3a16f213bc18509fd08f613d82770ed508262f38208833f08f462a81c3033e30420efc5e7072210d407a41d385960bba0e6c2cf05dd07260e681c916a107360ef81d3039a2e6a0efcb9903be2e8a17dc5e70c16137a02cc2fb00b2130c18f43b5876a0c0400143cd87a6129c23a803b010108ee11d80b6868f0f341a3455588a6027a295c52b0a8e15442aa8a128a5714ac29bc9a70aa62872295c5570a6d0a962538c3c815b09441524051815a014211bc7b30e0a05bc3cb419d833a08dc0e140bf817e03d2284c253007201f2282c49f098e026a281c4b709cd13ee14b87d089e30df401080d100f90f5620384510cee1092178c25301ae07e461a82cf064e00e45f982f0861f038461a40978bbe026c04b830f07a90dfe2f4837e89bb060c17a44db97f20bd21dfc60b09e10bf630d857080d302b40344043877e0bf402142338a76181c369813d0465133e1a88bbc874b0e943034225828e08920dacc35036909ce039827283bb127c0ee44978172125a13ac4a704e90e4e00f8392889f127c22744c58bd207ca101c03b040512be01d8c1501cd12562fd85a50155123e4528581118111ee14d888e81f303e41cbc25900f904e609c8397172511a60578cc6813b11ec04e426d8b3e09b2233c409019210943288c3a88a70b44047444f898e13ea21dc16d09cd0e3e1c783ec869f0a7c14a871485d715ac5b6834f16f509fe13f8bab05d62e2a219c2df04f1108e29585e485ff180c29a42b385fe0aca1d4c17d05e907b60f6829b07511066146884e88030a5441c437f84a60dfa0eec4c50611009e0ee802687f3180420c43eb87d62ec21efc06107bd0fc61e784dc87d72efc30b8bc287d3136c1f543e3817e03ca09fc9db027e27a21efc3010041049614a8124879708e405b43b591e2000a060c0c1049603e21d8c5e300f90bfe1f4846d05fd071611e81c487530a5414f8710874709042d7439f84a610ca1a7c34f16e50bfe449889508c6227a16ec2ff06f90abe16e82ae872303042f2438581a600821bec25704b200821bcc41504e10d1630e843a86370f3c200423f847e0712172c2e50e7611c44b842e588d6118c39f42d787c613a2169c4af07961a044e44287850e191424a42c980e60eba159c48f11590a1e4d489d908c2284213fc2e505ce2e2213dc2b30eb612fc3aa42778ec212dc3ac41ed83da0a34149873683cf079c0f5c28305321c9a0f3c891050e1cda0ecc39103d6079c0ec8b5484e712c41d84271894a0252114c41b01950876114821d08d2114c4c1426f88ce11cc3a442638aea17244ba845b138508a64e2875108ba25e210ec745089e1d5a100c29d107907b641f82990e410696137887c82f70bfc1a2417787ea0ff41c6413f86f226b2095c5eb0d961b7c1ef860681670c6c05941098996122205ac59b0b7d02ce18c896c80ff0b5c2d080aa80db0fe41f8808e80d702cc131807f016602d450c806b139a286c095813f1182181403689f1076a21c41488109058e2552036c25b0c5201b209fc0b3016a28640358a1b139a069405980b5143218a409f412b816602d450c806b1436273409589f1076a21c414b829102f61db2095c17704b602d40598a190256188c315821c82ef02cc05a8a1900d6286c4e688c102ee06964f883b5027d05ee2cb895482ef02d405988c100d6286410085e30c4604fe1408870816b02d42e78626816b01fc05a40ff832e30ba05ac13f01fe08a413880b302f604fc07f80b500d605da07fc2c9027e0694059827101fe05ee2bc866f0c6503fe03580ff02ef02cc13880d704ee05dc139828b076a1d320bbc28b0ee104fe13880b302f604fc13880b30cce15e414e870b052230dc319413f84e202cc0bb839f016609c40bb80b304e204fc31181ed050a09de45588b5076a23120f6c93712b6) (q (ReplayFast.packedGroup 6 0x914399402390fa145443e802310d6025442e8457008e21fc25e8090808f21f404a885d0bde008c435845700ae015441e8227096a0a1441985ff013e21f4011886b012a217422b8055107a17bc303807910f6026c42186d102421bc414288330bfe0b641a583fb0b7e21c42c38599008e21e204dc057004621ac43e809510ba115c2f786070da604f442682d71085025602a883d10fa0a14419829d0cb5024643e8057004621ac0d783ec80af210c011886b00ae2154438809100aa20f40b6877f10fa19741d383190a9e059c0ac8073018a109c10f8691025e069c08e86d301d6144a02bc055107a008c435816d0efe015c011886b00aa20f40b7871f02da1dfc06c885d1086008c435887f097a21c40488055107a21f42a782e7071d024602a883d004621ac0b6877f02de1c7c43e845708c6088442e40798b6215ba02bc609041101562b7887101ca008c435887d00aa217402b887f097a04aa02bc87d00aa21742f7805707de122441988790a0210dc36581290b46074c41b40578bee12d4378802310d621f402a885d0bde139c35586cd0c0e14ec09940558d2617dc43e805500f220cc2f885fd004621ac10580570b7a028429d84b5044d015e43e805500f220cc2f885fd004621ac07e877f0dde1bc42c3859904da21e404885010a7a10dc36586d10da6054c090813d0a36146427381bb03720f1425a82ab013e20dc15b80ad04a2046402b82a280f3008c435887d07de176c25a859909ce21e435586cd086d0156011886b10fa03f443f80790b02213409584bb10ca1054251809b012a015411141338b7a117c2e04129880e04d207ec02310d603f425a812910ba116c25e84b710fe219424483ef10f220cc43885010bf2129417d838910fa215441b840704a214cc21b412981fa12d4011886b0de20394099887f0976219420a8379094a026c15888710cae1f6417d88550b02213403983e7070e04a410f8011007200f4421823b016e056418c823902f212141f5413381fa12d437885fd09be0ea42aa40fd81fa0396072884281fb1bc407e885d028221f4095c87f004621ac2f5812b02660adc11941418bfa137c17782f502fa114a07ec45b05de0adc43e85ef02560b3c419828b01f904ae011886b10fe0e3c29d812a826b215420582fb10c9048e26981fa81fb165c38f40e5804621ac236887c80f312d443f85eb034a008c072886b00f2115442140e5804621ac43e812310ba03f438f8079107a0a14077883280f301e4072802310d604ac43f41338b7a17042c383e1031503f603c80e501fa21fc011886b10fa11c4095c5f709ce1a9c20981ce81fb20f414e887c80f3039443e88430a76008c435887f08da16a42c3867300f10396438857b10f502062548c0c806f0f240cc40238ade101443e802301021bc407280370e3d039609c83f70193061413685be806f21f406482008047020409c864d089603241ba80c9107a020401b884d0c9a008c42e847902b500de3bf887f0282032441e8081042620dc15d803710aa03f4432811b0bea217423a83d3081a0f3407284f881fb16dc18282e902b500de07e8213108600dc43285ed10ba088c0ee40fd90fe04bc36980fd07d900de4218315019220f443f883705761dfc1ca8487053a046c2c981330e3e17d4308868d10ba0e740958479026a0ff401b8b84828312a420240c981fa050443f8081019219ac326884c828302041f7883305160ce438f40c98896020430a83ed0d96057434681810efe19ac4268023027221740b3818708ea1c7c42a80c9185a0504432811703b90606040818103a9084e3068213054a2152109c08100aa21fc04080fd07da1b2c3468213109a12a41fb83ab17a60c4c04a859310c9084e31d8c170b262174109886481fb1bc429d85c10b7a210c1fe83f50a8a023c2ce8878804721fc04084a907ee03f442a82c500460eac1898c17025e1b4c2a585c0858b1dfc43f80fd10aa020409c83f7106e17042df853b0b0e0f5462780c905761c7c0c3883c81fb03f42f38bd081fb1dfc306860b18d203f441b811b10c907562028139895219f2040c08107ee101209ac8650efe20dc099811b16fd02062df887d096a161c09a8081089604e443f817f0b5104e609a8081089621f425a84c709961664432885d10f2102c0bf8344826b161c43e84b5094e12ac254849f09d613bc42a877f109a2194204813510ba11440bf840f0d961a3434c8c17084a2f3409c848c826b04d40bfc53b0b8104d6265887f10fa12d409a40818b0e21f425a85c10a7605fc42e84cb010221fc42a8135826a16a20bfc6f109fe170429d858710fa12d40bf885508a216a443f861f04da16840ea417f8b8214ec2c3887d096a116c2d4887f0c3e0b12040c6f1094e13fc2f384cb099210341e983cd010216fc1d1859d02fe03921d1c3a3076a184a22dc45b10f90b162e0853b094e21f437884c70996166413685a110ca217443c840b0b1a13fc0eac1d503120b122c6c87d096a112c1a2c40f068a210a22dc45b1085103e1f6887f099617cc42e427784ee2f1201fc60b081e00fc0e541a5834a0a5414d883c8b17162c513858f1455162e2c5858d144516265148a310b1228ba2e9c4f101b630d222fc3d105de0bd405781b084df117c22d826e88bf174c22f846b12dd174e39d84510e7907de256808080af) (ReplayFast.packedGroup 6 0x42e23a815a81cb226c2ba8896808b0114304820d030e0114304820d02f901960328170819b15d415d409f8a8e266204cc5a1098101fe206824880f317ec121406f89aa023a032c0650176003c161405981ca08ca022c04503a60162022c305008a02644924045808a01bc103899e80df011410382c4808b042c158804505a603bc159828502a5011602286090bd2016430984a30562044c03782e5023a0ac4085804500b217a408986090c26128c037805d00f201fc34685750c6e261a03fc5fd00fe039435486cb050a10dc04f84b50876023c4c783fb0b3216fa03cc6090bd2184c2518113050a00dc066406f933e26343d0898502e612d40b78117033201ba022c10b0562047402c8079063e011409c82d280f30ac4085811d00b201e40948045808a093204fc4890b862262022c2550bd217f403f80e50c12083c25984d1082a06dc244809f054e0e342488045055a086c2af8390825301642f48609133e05cc26881ba80f30ac402c825501ae0164304820f090a01e416a8199029209fa085c129040e04a4122812905ca0ac40af805904aa0b8c30485e90c26128c094810b0d5615d4095899102da140c4c3412b8c12145c3d1412985c60ac402c8609025217a428b8613094604aa114c5e906b90616265819108f209b41fe818482ef09542fe80e5099607d423c807f02ee0e340c2c18509f905ce2e1806e8273190402c412b82be267c492897f131a1e84094898502da095428186ab0217101c2288618813315d44934073898e1414114809880b30c1402c82e3094601cc0958059023a0b8c127810b05f205cc172815f048a04e42ba81cd113509162ba898082e7016408e82e3049e128c304820f133e266c42082970af21d040b987fc80e70b8c0398244849f0164171824f077e081a127c05905c60efc094424d8b0617220c3c58105d105f616f89688187030c04c41398bde101c12881390a1a14441f241398bde101c30386cb0d1a168c2878c16823b0c3418485751345042e25184c707de193409c81870555032625b816e80b3091418282e300b20c4c064807305f2042c08e40c9877a03240af82d3029b039426e82328217042c3d2811b029a211c0678c2d0d16199417782b717d9053630485e902e62f443a2817d1329042e085824d0299042e08580c9063d05362b281730aea05340be8990849b1824254820f039a0ce4126829705021c92126c24d104d042e3d0810b131a05f43a08173877a0bbc17a818308a609b40b9410b933e102430483f7095216fc107899b0b3221042b48999049e042c616431386260c1618e8972848b0c14122431f8ca62632189c2b105f20c4c17140738c122f542e3807307ce065c11dc0b7047608e40554313862615d44d2829b124d0c4e4c2899f124a263416284630c12145c3d0811b02fa05bc3a084b712fe0a140778896860b160c2e842b185c612a4304820f060a081e2ba82b081930f1c25483f7089613fc10380c901210c1617184a90c12083c09442f991ce15d447440598626029402c422d8c12145a02cc059063e0b8c17c8059045a15ec4228281039a2272116c3050bd215ec4c481cd113a02042f884090b96181c365868d0b46143c2c940cd97aa1e0202cc2f905c62614473899f133a15cc02c84e5039a225a02cc409072a18242f481cd0a2e020444b87a1131a17c408d8463074a181c06686cb0d1a1a642c9837b045a12e402c4313862625da18ec57512e90c4e2bd8972861b15ec184c99d0ae6266a17cc2f90af624a42bd829b134d0c162bd88ea85f3249414d899e85c70b8c4b482e98aea25aa172c57513490b8e2c082df8aee266a16bc609041d02ce4bc80b3133d0b16148884085770a4401140978942025a158c92700460a444d241cf898e0f0c0e780a08373061422741a78372069a155c48107c60c220fbc32103ed037e06f83848143131c05042a385f20c7214ec4a9041d0a365fa82f480e701cc10f428b851628542a989a0851715242a0899e823304645bc84cf178d09de2f085d70bba178c29a849d05c509be2b18534848b266c2bc87fc8233150c08c8b74846709b4229821483870ddc0e18860814b08cc2a880a50ab22672119c5370a9a0292113cc45000506ee2598612836b00bc0ca81bb009e04140da4223823617d2110c05d05bd087630585e50427107420d80208417082c461829b1119082e1448201850625620fdc30d06fd07ae20c893083bb02e407a41d588522ff20e7c09f09f211a427b41b185de0bd40c181b0838721b425f88588377013404281c2837310e4157899508b21d120d7c58b0b11069e1578757130611bc4ef418b8bfe131c04f418185b212520bec16b08ca119a0acc1590d9505be1bd832d087505762a88559124902b608d840919aa02b20adc40d064905663468c2c82a7130c2ba8380829b1d042ba874282832564146887480a301441d9413585361002097c3f70b8104ae11185b8808f011c4a887b502d21d9a094c92510820a444cf412189aa0e2a08ec9870aea261208cc3550b2103fe1c385b481fb085c07f40eb829a1652072c5fd09bd036620683cc813700641c940958bd20e7a048c26f043901e614d81ea80af00e4619405580aa0b941ad8353069a2daa02ac05500ae0d9c1af8b7080af2ecc1b68b6880ab09dc5da4047808e05ac0b78798808f)))) (q (q (ReplayFast.packedGroup 6 0xaf402240978c362862042c40d03ee02fc27a405f8b02160c3f940598516068c03a402d8e6e00b43cd405387320d1c2dd404b840a300c1a440498a0e096a01dc03b13a20c5418c89b480770c5c18c89aa806b001415540318b060afa016c16b02d2254a00ecc6705d5001e0dc89d0800b001c002811d06723324025802d00f5001e00e8597000d009e5d381d11759007626d8004800f001407d82f4800b001465780f9000e00141878c37003a001400385e9186a053c17a401d890a038200dcc670581001e00282f502f20bb2002c027000a03e400383390bd22f443028253018611d4085819301b1001e002833905f1001601380050a1230d402982f5041a2fca002c01b077604cc2af80f900a6006c17783bf05ea0eec00e82b702ce001c19781db067e0cf40cf81cd091201ec160807d01ca0b841be80850b3a08e40d681730b7e0c1c1f08005056600d41434005800a00ec5178031119100ee09b860702aa1b44369811f027a0dcc2748319140d00d61448031000b001402f40318a3e02b200dc00703b6006c018805900f500c62b08031038e0762018c561077603e460882570076319c06d84f101ca0cec0c0828d03d1006e02983bb000e03e419f833d003601ec160807d0bc6096401d837d006a158c0728097067a0cfc1d681e9087e0124211401b81f2001c0ed801b04ce00e419e85e9006206ac0ba80bd02ca0b4c12e82d88063158c01881d8803703e419e833f0082006c04bc18b0742039a00dcc1100760df406d856303bd001e02980f90776006c1df82f505de0074003809705d500761ee85bf185608545ed401b803a0eec00d8059838e015e2b081d8803b073403d401b81f2076c02980ff077e016403e8c1100720074124801b0496015c2cd81b080b303e430085e104b203cc17a80070306025c03d8059003a32dc29c40ff81f2180411b80ff00fa00e4124819b032a09ba124c5e904ce02f412480d118cd08de07f8c1083b7138c029c053092505962f4848503b60c2c278411982320b7c0b241df85d203920e6c00705e90516083844881ff158c11b4097800e01f42f185d714b9015e30080e90a7100ee01d82dc80a703e402b80ef00ae025c17a82ef030603e41dd805901fe014c15482e0812f0bd400382c080af015c24282f9055e30d202bc2ef05ea06340418c0b01f217a417c81f9186a14241298605039a0b1c0a28bf301e210340ef80570616025c1f442f985ea0bb600382eb872e03ca070c0e105a60002174c48503d10b7e21684ae83d30b7c0f4837106ca0dac5b542bd85d615ac1ac82bc82530fe4094802085bf07a416f836706be2de216fcb6f06da2ef207dc0fb05bd07a60f482e906c20d8c5bd42e996ee0da45e54075817601d2172c03b00c20c0410341b7836e0bd2157c5e909c1069e15781a685770bd42af81b6855f0abc15d42e387fe046216fcc0700f507a65e08bbb06de2db20dbc3bd036d03e60f48c3501f107a624b82f483af00e40e5400583a2075c002405f80be07940f442d985b207440eb8b6285b32d640f28ba081cf0b6417640ad8f8a275448e80ad1401007662a82ee8027007400980e685b303fc62b84028597094c06142c986820152162c205180614fa048c48101220002161c29d092500160028b670ada2d7a0f4cb9d07b62e7a02fc05f16ad04660f48118804f009c177403b807600f403d42bd8ad6159a15dc2bb08de11543ab42bb8ed211744ef42b194fe013c03d42458eae277c0b587ae83731eec48888c3015a27d20c5c24503030e8417a40ff811a0b82065c3d9068203fc26b40c3982201f401c8bf0814324dc228894080e717fc24f8181098e028406183d7019601cc00e804883030b540c5406d899a060403681b9011d0a161428289091d0aae142828908f50a9e24f8c0c837b118c27441778bfa132c0bb81bc84bf097c0ff828b81760ad2142c57504150a0638a84630e35091e62a819d048d09fe27983df059109ee01985be84ef04841a1409f813e0a2a0eac30303a904862fe812084c3183413042358bd208d2136c2530c2d00fe2f3803e81c3038415e426b92a224e419b894284b70c442ea853482fb17ec30480e902f90946283864e84430224110424f988614e204ec0dd07620272126c0fb05e9085610a84d508a509161e783d108ed07d60fa826b0321090e616842513b908f60d680db058504ae12a812b058108de2e7827680cb010412a806484670df406f807c82df1a3c0b7420f982201f40078442837706ec10c407f8bce01fa0f4c1e90a5a2da41b08b70815302a4312420786fa02fc03e41d38b3e16ea04cc2d90131073e230893f08a224d20e1c577004505b611b816902da1d920ddc625043506de2de85c108d20bba0c3c4bd087505fe1fd83f3011d056e306829c803f007c00981b2814b029404fc5510ab2027a052c0a502b605fc1dd853b0b7a0b2c17a417f82fe02920bec4110bc905ce1dd853b04f5057611e82970385054e14f82950e39026e009809a8173094c07a80b900f902fe07181528147096c05f80a282b70a6c0ae40d981b2056a0b8c0d908ea056e194815a82df199c4aa415381aa00820a4c49f039d046e10282fe8193046c064413984a630d4095c175182104a620b8248823b062417a4117882207da072c0e505ca267a072c28901c9044e305849f041d) (q (ReplayFast.packedGroup 6 0xd2028c2030075013e003801305e2055c14d816e8077157c056401d800e004c12985e9003a00ec1288131077a04e201dc01d000e004c3048049007604c461a81ab035a03441de8020807b00342e9403b8092007400380130bfe094c30485e9007a30d40d581ad01a2158c01d81c1036a02dc1628051015a001c0098c3501ba013c23e40518bd20f04239404f8c120b0a01dc007186a03440d681ab0bfe094c30485e904f20f2c1e080e9023600ea01ec0490026001c2ff86090036037406d802d17fa007c0244021842608d200ec007002603bc00380130bfe094c30485e9003a15740248195036a314c044808d01da0d5c1a4807d01590076009801b0aba04140ec40138026001c0288199079213442e14013803a001c1298051002600842d5801b018606fc2f4825304a20f0405f4021803a006c3428048803b17a4028800704a6004c1288609009200740d581ad007a042424482d7009e011400d844701e2030c2208021041a10bc041831b00a900f60038253018601440098049003a06ac2f4800704a6094400d83b9017d00760248051000e004c2ff860900a612242cc801d0bbe00b40078039007a09b4220809280a70124028800f00a609b40034053800e17fc1298609086a103413a802d01c60c8c017803d012609dc022856305c5007604a84450541004e028800704a6014c00e8049032a314c044820f0036004c297401d80a6014400385ff04a6182421a840d034200740e280aa80a7014400385ff04a618242f4801b00a602640248279018610d4206820d033602dc02b82d70856142c10285b30436188413d40578bd2075a029c01b00a2001c2ff82530c1217a4029804903561574061843504ea142c102820d14fe01141ff811880a7006c02880070bfe094c30480490072030c206802c80a3077400d404983f2001a016c5e9039500ae06a80f4804f0b2402240098012086a00ec5e9020608fa00dcc35000f001c12a801b01ae319c064401b803a17f4003825500ba18242f48051004e1054268801b056a0f8c1608145040a04aa00dc007003a17f401384d1082a014412a805d0c1217a40ff801b05820514102803a804f001c12a804900a200b400e85fd000e095402e86090bd206740ff81fd0192009c11e80dd01a200ec05e802b093608140c9814500de010410b861309660eb41fd806900ad009e00380c9004e03fa028c01d0bfa001c30485e900ca105406481d7008100b600e85fd000e095402e85e9005a014411e847902920f240c282b5099606442fe860903fe014c090820503ea1494130405381821122028c01d000e09d412a80c2805b0074003800504aa17a4028802d02ee01641604051803a001c13a85fd04aa052423c820e80930a2c160402d803a001c02e825504ea00141078479076e12a415580e0803b001400e402784aa02ec0b1401d800e01740878117035a00740d58213055609542f482c1004e00ac06881e6804f027c003802d022e052c1238026805b00742f482a68057182403c401d803a001c12a805d00560324145802d00ca07f4024859901c90126064800700560954145819d013e056c304820d004f157c0af847d004d00ee06880db004100b6003825501920a2c0ce805d0c1217a401685fb00ca097c08b80ff01a205d41ab82050932158c024402d800e0954064828b033a00ac2f4852b0aba0204155804101fa076401681e7022200ec013402d81ba12b40168050807704742ba810c8057001c12a805d00560194064828b04be07f401d805305ae040424480f90965014e2f48609000e095401585fb00ca032412f803b04060a2c0ce805d022e158c07f807f02e900ee12a805d0bd203dc06a817c8057001c12a80ff01920a2c06e819d055601d416b84b305ee157c022809f00a600ec5db811f00562ee40a381d3044903e6310823080eb03fc064800704aa0a2c155819d0aba00ac06e8255051603e4156813300e900ae01580fd039104ce06e82f6823f04fc19889fb051e288a08bc041000d0326160800680cb0194003403598020842003c005000e007611680c8800f001c01a801d022e0eec0a641178556045c2ba811e81930aac09d40c785a21252059c0c712c500d601a80fa800f00140a786090556055400388ad1166222445f8783112202cc09983bf019104ce1558136800f053c3048155055604cc1df81170aea001a099c2ab02650556155829d0275053e002814b8c12083401a813b8c36045a09bc8c30b02229a099c20b0b020a0c498410d8b5a2742059c10d1165001e0598cd9000d047e10088c2800f282c4f289f5096e001a08ec9e9141e11344ea4117855623241418962821f0aac0ab40c9819222da086c44d117d038607088050afa209207fc2ab03cd01fe1028499009101ce071807e80db0f0c036807280fb041c03e40fb8caa18d207cc0bb0b8903ce1098387045609c40a583f1075d03960bf85be816727d44f280b3096e282a059c95901ca001a016c17b0a56063c022855b0906069c059802d179102ce2ad8483034e2e5201dc03b0165039e0f08a2080eb011401d807481cb244415c88c280eb14ac2ad8b8100ea2e1c09d8b8d021e043407281e880eb16943dd402d848a00b4198816c80b3016416d824b00e903961a382bc806703ac01984fe81c316142bf89be81b3038c08b80be815b) (ReplayFast.packedGroup 6 0x6e3e280cf13a9005600a80308033166c2af401580020a4c2d7401386660b9c19a40118436087c0cb802e8017000407d40038d3e000600180050002002614a86608007000414d868e8003000c00881f9000202940048013002a0a74126800a802b00040018013025e002400d40138022001402a8009802200140528011186a03bc0048003018a001c08980208013000c00885e90002029404e82b100162f440088003013a001402a40038022001400c801103f230d401c80070bd2002400a80610442000c0128613095a1362004c0110032004c2f581f9035630d401c8253000e17a400080a500520c3c11980250962007430285170916002c0168008803b031421880f3003900a6008801904a6000401280c3072a063c0fc81ab186a00e412985e9014a108410380d9064215d40238ab7171a0ac42418b4b08721814014820509322e3c5c88351008615c4151402580aa00660088005002230d406e8c37018a001c05280ef00320efc01d4019814a00440038c3501ba00642f580c501de00dc2ba8269006900662ba86688023011400081b7009d00060128005004a094c0038011000200ac2b180330032018411083c7000605c426280c28067000400880250056158c0fc81ab035a30d401982cb01a601541fb827e806707e40d58c35045e11d408584a7054a021401982e518f6000a015c0250bd2004400082b100560c3c04881f28057004401282cb002200940158c34804f08fc2df4025802207b4000855f0ac60ef417a82ef03120b3404783f5016900460778011000a00040088113186a03740628007014a008613180210bd600762ba82690039008601e82690bde15d44f5401d80a20a6c49c4001804e001400e860500a6009c1298c11186a00942af82d3090a0ac42c082cb0002012c258805b004100960038253061e03542af82b1004a01cc21a82210a3a149a012c18f004a15d4023401d804e00140298027077a007423f843104a6304461a855f0c060b2c1588001004201562c0804a803b009c002802704a6304461a80390356081c18780530bd200742af809b09060ac4000401d853e0a6c00e872e80a703bc1de8027186a034406e8c3704a630440d58039018a001c2f480a50abe180c0748005043a00ee01d85eb0bde0a6c4a2404d8a42148c245804c807700dc30385750d961b4c346813d007a0144135803b138501466168425053624f201ec243053624ea01ac29b04d5009e2b180a5077a00440f682f505de0b3c1668167056e049401a8051069e009c2c083ed189e1b4c2c3813d0b7e0f840bf803c80a30adc16682cf014a103417d855f00a216fc057818d190e08242ec817f03de089c15040518b0e148465b8161189d00d609281ed05de0adc17a8167077a00d41f6838f189e1b4c0ae8587027a0bec2df834f07c205fc2c0803d837a00f2008c563077a00442af804505ea0bbc166818302fe02d404740458aea0692008c0510022165c0224051808a173417a82ef030631dc2cb81ba809f0a542b7404d8c06093c13c40458b020112011c2ab000a008a020c2bb05ea0ef42fd80c703060d2a008c00f0082004414d892c8023004402682910385013600780410aee2552020c0110081012e14d86588083033400785810aea24ba01fc15907d9007622b872c802307e4142800f801e00fc0fc801d052a212c008804c807f007400280488023086410f82f505de00fc0c18010803b00740fc80238aea0a54011403d852a212200ec005052a160400e40318aea008a007c339001e012c0fc8041006200f2026c5850fad012e10c821f05ea0bbc0c48011858e01dc00883ca80630a5c0184049852a1a22007c00f043e0bd419c80eb00f60122007c00f052a0a2441485811061012614a829f0c91011609a81ea808300c42c0858309f500fe17a82ef1816029c1c1403d8fae16144254031887a00c40f1403b938e061c3d440378536073a01ac29505e500be16383ca805b16ac1e58278804f0d3c235829505010076144882880370a7c14d87330ae61cd2009c00705360a7c39c400f800a082c14d805e800f17a4304800704a6003c00e8013003601740cc8067024e01ac29481ff01d204a416a8c370145008606982530bd206ac06f835703f609ca00fc29b0e61007600385ff04a6006c16a8067073609e200dc00f045a0124003800f0bfe006c31781ab05ae054411d821a802708a4007c0070bfe1824009800f00ba0b540cc8041058200dc033860f025a065406d80210735003e009800701de001c129801305e2182401a800f186a034406d8c11035600741df802105fa14c414d86fa803b001c12985ff0026007404c8035186a037406d801f18220b5c24486090bd212cc04384d7019632241e7804503e211f402a401f85ae122408086090bd2133414e80f909da13ac101801901060134013400f803a00d42cc8013000e02642ff86090bd2012400f800f024601b401f804506560d0423e80710366003406d802f011e04540578054801f007400980350092007c2cc8489000e18242f4800f09ae022c1ec80710ba5003e01a80130092007c0038253001e17fc30485e9013a107c058803d005900d60038253002617fc30485e9009e30d406e80d101b630440d5804b020e041401a83bf00a100d600980070bfe094c08281070c1217a401d81d50326))) (q (ReplayFast.packedGroup 4 0x444ad800d126d005608980070f7627944fa801502b6025a00aca2101ce088c48840138002004c0528014802728844f2895913a2004c50540158536256c4a083d5126d004614d80a0801f000c1298009064e002e000800b0ede0a644ac400b853e007a004c0050007000400580010006165c000800b0002002400a82ef059a0bd40db80030306023c00880190b7e05fc054800f05f9002e0058140802b013c07d400382a6000a004c00902ad003601f894880170a6c14a883a800721d4149876e8003000400b8015001a07e41de81b280030054012802904a6001c2f480010036000c09c8507000a002c17e84a9025e0134670401b802a00a4003800100360084001801d05fa06ac12984a902b60fdc2ab802704f200ac1208ce0803b000400a80070042169c0d7855d0a5600b40da8b7d03ca0072016c5a7035e2ea40e8801c8057094c2194029805203bc012c01b00020092014c015186a0314003801b000200a406e8575145e27544f489630026283a014c0b9002900962ba8024803b169c00e40258ee60a644b1402183f2005200ec1af175d006e0028015808a00c400a859700160054000815705ea173417781670022018c00e81a90aea24743e2801b04ca198c0a1401d85de0adc02085cd05f603bc2ba891d0f8a28bc500822313d1) (q (ReplayFast.packedGroup 2 0x140008289050602ca000c001000e001400540078012001c0004003800609f414a80008007002c31640018002000a005c00100460122004c0010415001e0008022800723242ba88c280030eec00080ef000d00060018001186e001e004800a8003000c0008009000e003c61a80c50026044c00a80a50536) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21111 : (runProg 6 (evenMask 217) (s21111,get4 s21111 0) p21111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h75 h79 h88 h94 h100 h114 h117 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s21111 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5262 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1060,(R (R Z5833 u117 117) u124 124),Z1060,Z1060⟩,(R Z2078 u100 100),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z317 7),(R Z5415 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1398 28),Z6120,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2292 u100 100) u124 124),Z3663⟩,⟨⟨Z564,(R Z5562 u117 117),Z564,Z564⟩,⟨(R u65 Z1692 65),(R Z6528 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2509 57),(R Z4684 u114 114)⟩,⟨⟨Z800,(R (R Z5676 u100 100) u117 117),Z800,Z800⟩,⟨Z1895,Z7014,Z1895,Z1895⟩,(R u62 (R u54 Z2789 54) 62),(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5308 u117 117) u124 124),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1129,(R (R Z5862 u114 114) u124 124),Z1129,Z1129⟩,Z2136,Z3257⟩,⟨⟨(R u7 Z343 7),Z5456,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,Z6292,Z1461,Z1461⟩,(R u126 Z2380 126),Z3741⟩,⟨⟨Z620,Z5585,Z620,Z620⟩,⟨Z1743,Z6624,Z1743,Z1743⟩,Z2645,(R Z4797 u124 124)⟩,⟨⟨(R u65 Z853 65),(R (R Z5700 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,(R Z7584 u88 88),Z1952,Z1952⟩,Z2860,(R (R Z4996 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5357 u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z5976,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u75 Z2222 75),Z3382⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5495 u114 114) u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1574,Z6380,Z1574,Z1574⟩,Z2425,Z3835⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5619 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6700,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u20 Z2670 20),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z961,Z5754,Z961,Z961⟩,⟨(R u7 Z1992 7),Z7813,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2930 u88 88) u118 118) u128 128),Z5050⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5390,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z6044,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2253,Z3550⟩,⟨⟨Z485,(R Z5521 u100 100),Z485,Z485⟩,⟨(R Z1605 u79 79),Z6464,(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2454,Z3883⟩,⟨⟨(R u7 Z719 7),(R Z5647 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,(R Z6833 u88 88),Z1830,Z1830⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4882⟩,⟨⟨(R u20 Z983 20),(R (R Z5803 u114 114) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2030,(R u121 Z2962 121),Z5215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5273 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u117 117),(R Z5840 u114 114),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u57 Z2089 57),(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u71 Z325 71),(R Z5429 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6236,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2310,Z3696⟩,⟨⟨(R u75 Z577 75),(R Z5568 u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u65 Z1700 65),Z6576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2548 121),Z4773⟩,⟨⟨Z804,(R Z5684 u100 100),Z804,Z804⟩,⟨(R Z1918 u117 117),(R Z7440 u88 88),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2826,Z4968⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R Z5868 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2171,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z364 71),Z5466,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6308 u88 88),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2388 126),Z3759⟩,⟨⟨Z632,(R Z5595 u100 100),Z632,Z632⟩,⟨(R (R Z1761 u100 100) u114 114),Z6640,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2655,Z4827⟩,⟨⟨(R u20 Z879 20),(R (R Z5707 u100 100) u124 124),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1963,Z7632,Z1963,Z1963⟩,(R Z2873 u117 117),(R Z5017 u117 117)⟩⟩,⟨⟨⟨Z163,Z5366,Z163,Z163⟩,⟨Z1206,Z5996,Z1206,Z1206⟩,Z2236,Z3388⟩,⟨⟨Z453,(R (R Z5504 u117 117) u124 124),Z453,Z453⟩,⟨Z1581,Z6404,Z1581,Z1581⟩,Z2432,Z3858⟩,⟨⟨Z682,(R Z5626 u114 114),Z682,Z682⟩,⟨(R Z1817 u67 67),Z6710,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u20 Z2676 20),Z4859⟩,⟨⟨(R u20 Z971 20),(R Z5772 u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1997 7),Z7828,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2950 121),(R Z5054 u124 124)⟩⟩,⟨⟨⟨Z270,(R Z5397 u114 114),Z270,Z270⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6058 u88 88),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2257,Z3595⟩,⟨⟨Z490,(R (R Z5528 u100 100) u117 117),Z490,Z490⟩,⟨Z1614,Z6480,Z1614,Z1614⟩,(R (R Z2480 u46 46) u64 64),Z4200⟩,⟨⟨Z770,(R (R Z5657 u100 100) u114 114),Z770,Z770⟩,⟨Z1834,Z6856,Z1834,Z1834⟩,(R u54 Z2723 54),(R Z4887 u124 124)⟩,⟨⟨(R u20 Z989 20),(R (R Z5812 u117 117) u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2052,(R u126 (R u121 Z2998 121) 126),(R Z5223 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5288 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1080 54),(R Z5852 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u121 Z2117 121),(R u126 Z3205 126)⟩,⟨⟨Z334,(R Z5441 u124 124),Z334,Z334⟩,⟨(R u28 Z1407 28),Z6260,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2320 u46 46) u61 61),Z3712⟩,⟨⟨Z587,(R (R Z5575 u114 114) u124 124),Z587,Z587⟩,⟨Z1706,Z6592,Z1706,Z1706⟩,(R u54 Z2572 54),Z4786⟩,⟨⟨Z811,(R (R Z5689 u100 100) u117 117),Z811,Z811⟩,⟨(R Z1922 u117 117),Z7477,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2839,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5321 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5872 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2183,Z3322⟩,⟨⟨Z387,(R Z5477 u117 117),Z387,Z387⟩,⟨(R Z1496 u94 94),Z6332,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u126 Z2394 126),Z3780⟩,⟨⟨(R Z647 u79 79),(R Z5606 u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1773,Z6656,Z1773,Z1773⟩,Z2660,(R Z4832 u114 114)⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R (R Z5739 u114 114) u117 117),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1975 u118 118),Z7772,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2878,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z5375,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u57 Z1248 57),Z6012,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2245,Z3454⟩,⟨⟨Z469,Z5512,Z469,Z469⟩,⟨Z1588,Z6424,Z1588,Z1588⟩,Z2439,Z3862⟩,⟨⟨Z696,(R Z5634 u117 117),Z696,Z696⟩,⟨Z1822,Z6804,Z1822,Z1822⟩,(R u20 Z2681 20),(R Z4866 u124 124)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R (R Z5777 u114 114) u124 124),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R u71 Z2013 71),(R u121 Z2954 121),Z5197⟩⟩,⟨⟨⟨Z292,(R (R Z5404 u114 114) u117 117),Z292,Z292⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,Z2261,Z3613⟩,⟨⟨(R u75 Z535 75),Z5537,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z6500 u88 88),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2485,(R Z4300 u117 117)⟩,⟨⟨Z779,(R Z5665 u100 100),Z779,Z779⟩,⟨Z1838,Z6864,Z1838,Z1838⟩,(R Z2745 u61 61),(R Z4893 u114 114)⟩,⟨⟨Z1034,(R (R Z5824 u114 114) u117 117),Z1034,Z1034⟩,Z2058,(R u57 Z3022 57),Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5300 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z5858 u114 114) u117 117) u124 124),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u121 Z2125 121),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z5449 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z6276,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,Z2345,Z3735⟩,⟨⟨Z602,Z5580,Z602,Z602⟩,⟨Z1726,Z6604,Z1726,Z1726⟩,Z2634,Z4791⟩,⟨⟨(R u65 Z845 65),(R (R Z5693 u100 100) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1927 54),Z7499,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2856,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5341,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5960,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2189,Z3351⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5487,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1554,Z6348,Z1554,Z1554⟩,Z2403,Z3823⟩,⟨⟨Z653,(R Z5613 u117 117),Z653,Z653⟩,⟨Z1791,Z6672,Z1791,Z1791⟩,Z2665,Z4837⟩,⟨⟨Z932,(R Z5747 u117 117),Z932,Z932⟩,⟨(R u7 Z1984 7),Z7806,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2910,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),Z6024,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2249,Z3500⟩,⟨⟨Z479,(R Z5517 u117 117),Z479,Z479⟩,⟨Z1597,Z6440,Z1597,Z1597⟩,(R Z2450 u79 79),Z3875⟩,⟨⟨(R Z704 u94 94),(R (R Z5641 u114 114) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1826,Z6814,Z1826,Z1826⟩,(R u20 Z2686 20),Z4875⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5788 u124 124),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R u71 Z2021 71),(R u121 Z2958 121),(R Z5204 u117 117)⟩⟩,⟨⟨⟨Z296,(R Z5408 u117 117),Z296,Z296⟩,⟨(R Z1389 u92 92),Z6094,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2275,Z3642⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z5551,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R u1 Z1663 1),(R Z6516 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2503 u128 128),(R Z4408 u117 117)⟩,⟨⟨Z796,(R (R Z5670 u100 100) u124 124),Z796,Z796⟩,⟨Z1879,Z6876,Z1879,Z1879⟩,(R u62 (R u54 Z2781 54) 62),(R Z4925 u100 100)⟩,⟨⟨Z1047,Z5829,Z1047,Z1047⟩,Z2071,(R u57 Z3033 57),(R Z5243 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5264 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5834 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2081 u100 100),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z318 71),Z5418,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z6126 u88 88),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,(R (R Z2293 u100 100) u124 124),Z3665⟩,⟨⟨(R u75 Z573 75),Z5563,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u65 Z1694 65),(R Z6532 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2512 57),(R Z4712 u117 117)⟩,⟨⟨Z801,(R (R Z5678 u100 100) u124 124),Z801,Z801⟩,⟨Z1897,Z7149,Z1897,Z1897⟩,(R u62 (R u54 Z2790 54) 62),(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5309 u117 117),Z35,Z35⟩,⟨(R u7 Z1132 7),(R (R Z5864 u117 117) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2157 u46 46) u58 58),(R Z3258 u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z5458 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6300,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2382 126),Z3754⟩,⟨⟨Z623,(R Z5586 u124 124),Z623,Z623⟩,⟨Z1756,Z6628,Z1756,Z1756⟩,Z2646,Z4798⟩,⟨⟨(R u65 Z856 65),(R (R Z5702 u100 100) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z7586 u88 88),Z1954,Z1954⟩,Z2868,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5359 u100 100) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1177 u88 88),Z5980,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2223,Z3384⟩,⟨⟨(R u65 Z431 65),(R (R Z5497 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1577,Z6384,Z1577,Z1577⟩,Z2427,Z3837⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5621 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6702,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u20 Z2673 20),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5757 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z7814,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5391 u114 114),Z247,Z247⟩,⟨(R u28 Z1291 28),Z6048,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2254,Z3566⟩,⟨⟨Z486,(R Z5524 u100 100),Z486,Z486⟩,⟨Z1606,Z6468,Z1606,Z1606⟩,Z2463,Z3885⟩,⟨⟨(R u7 Z720 7),(R (R Z5648 u117 117) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z6835 u88 88),Z1831,Z1831⟩,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R Z4883 u114 114)⟩,⟨⟨(R u20 Z986 20),(R Z5804 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2041,(R u121 Z2963 121),(R Z5216 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5285,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5841 u114 114) u124 124),Z1076,Z1076⟩,(R u57 Z2095 57),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z326 71),Z5435,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1404 28),Z6244,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2316 u46 46) u61 61),Z3707⟩,⟨⟨(R u75 Z579 75),Z5571,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u65 Z1701 65),Z6580,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2556 u114 114) u117 117),(R Z4778 u114 114)⟩,⟨⟨(R Z805 u79 79),(R Z5686 u100 100),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1919,Z7457,Z1919,Z1919⟩,Z2827,Z4971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5869 u117 117) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2175,Z3263⟩,⟨⟨(R u71 Z365 71),(R Z5467 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1484,Z6316,Z1484,Z1484⟩,(R u126 Z2390 126),Z3760⟩,⟨⟨Z635,Z5601,Z635,Z635⟩,⟨(R (R Z1762 u100 100) u114 114),Z6644,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2657,Z4828⟩,⟨⟨Z895,(R Z5715 u124 124),Z895,Z895⟩,⟨(R Z1971 u118 118),(R Z7701 u88 88),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z2874 u117 117),Z5018⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5367 u114 114),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1235,Z6000,Z1235,Z1235⟩,Z2242,Z3390⟩,⟨⟨Z456,(R Z5505 u117 117),Z456,Z456⟩,⟨Z1583,(R Z6408 u88 88),Z1583,Z1583⟩,Z2433,Z3859⟩,⟨⟨Z683,(R Z5628 u117 117),Z683,Z683⟩,⟨Z1819,Z6791,Z1819,Z1819⟩,Z2677,Z4861⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5773,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2007 71),Z7844,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2951 121),Z5055⟩⟩,⟨⟨⟨Z271,(R Z5399 u117 117),Z271,Z271⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6060 u88 88),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2258,Z3596⟩,⟨⟨Z491,(R Z5529 u100 100),Z491,Z491⟩,⟨(R u28 Z1623 28),Z6484,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2481,(R Z4232 u114 114)⟩,⟨⟨Z771,(R (R Z5659 u100 100) u117 117),Z771,Z771⟩,⟨Z1835,Z6858,Z1835,Z1835⟩,(R u54 Z2729 54),Z4888⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5813 u117 117),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2053,(R u57 Z3019 57),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5292 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5854 u114 114),Z1082,Z1082⟩,(R u121 Z2119 121),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z5444 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6264,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,(R Z2321 u61 61),Z3713⟩,⟨⟨Z590,(R Z5576 u114 114),Z590,Z590⟩,⟨Z1712,Z6594,Z1712,Z1712⟩,(R Z2584 u58 58),(R Z4787 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5690 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),Z7479,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2849,Z4983⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5323 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2185,Z3326⟩,⟨⟨(R u1 Z392 1),(R Z5479 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u94 94),Z6340,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2396,Z3786⟩,⟨⟨(R Z649 u79 79),Z5608,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1787,Z6660,Z1787,Z1787⟩,Z2662,(R Z4834 u117 117)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5740 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1976 u118 118),Z7798,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u54 Z2879 54),Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5376 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1265 121),Z6016,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2246,Z3456⟩,⟨⟨Z472,Z5513,Z472,Z472⟩,⟨Z1590,Z6428,Z1590,Z1590⟩,Z2441,Z3863⟩,⟨⟨(R Z701 u94 94),(R Z5636 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1823,Z6806,Z1823,Z1823⟩,(R u20 Z2682 20),Z4868⟩,⟨⟨(R u20 Z976 20),(R Z5783 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2016 71),(R u121 Z2955 121),Z5200⟩⟩,⟨⟨⟨Z293,(R Z5405 u114 114),Z293,Z293⟩,⟨(R u28 Z1346 28),Z6084,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2262,Z3620⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R Z5540 u124 124),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z6504 u88 88),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2487,Z4369⟩,⟨⟨Z782,(R (R Z5666 u100 100) u114 114),Z782,Z782⟩,⟨Z1839,Z6865,Z1839,Z1839⟩,(R u62 (R u54 Z2774 54) 62),(R (R Z4899 u117 117) u124 124)⟩,⟨⟨Z1038,(R Z5825 u114 114),Z1038,Z1038⟩,Z2059,(R u57 Z3029 57),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5301 u114 114) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5859 u114 114) u117 117),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R u121 Z2126 121),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5450 u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z6280,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,Z2346,Z3737⟩,⟨⟨Z609,(R Z5581 u117 117),Z609,Z609⟩,⟨Z1729,Z6612,Z1729,Z1729⟩,Z2635,Z4792⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z7520 u88 88),Z1928,Z1928⟩,Z2857,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5346 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2210,Z3372⟩,⟨⟨(R u65 Z418 65),(R Z5488 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1557,Z6352,Z1557,Z1557⟩,Z2404,Z3824⟩,⟨⟨Z654,Z5616,Z654,Z654⟩,⟨Z1802,Z6680,Z1802,Z1802⟩,Z2666,(R Z4839 u100 100)⟩,⟨⟨Z935,(R (R Z5748 u117 117) u124 124),Z935,Z935⟩,⟨(R u7 Z1986 7),Z7808,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5384 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),Z6028,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2250,Z3501⟩,⟨⟨Z480,Z5518,Z480,Z480⟩,⟨(R Z1600 u79 79),Z6448,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R Z2451 u79 79),Z3880⟩,⟨⟨(R u7 Z707 7),(R Z5642 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,Z6816,Z1827,Z1827⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),Z4876⟩,⟨⟨(R u20 Z980 20),(R Z5794 u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u71 Z2022 71),(R u121 Z2959 121),Z5205⟩⟩,⟨⟨⟨Z297,(R Z5412 u117 117),Z297,Z297⟩,⟨(R u28 Z1395 28),Z6100,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2281,Z3645⟩,⟨⟨Z546,Z5558,Z546,Z546⟩,⟨(R u1 Z1666 1),(R Z6520 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2504 u128 128),Z4428⟩,⟨⟨Z797,(R Z5671 u100 100),Z797,Z797⟩,⟨Z1885,Z6879,Z1885,Z1885⟩,(R u62 (R u54 Z2783 54) 62),(R Z4933 u117 117)⟩,⟨⟨Z1049,(R Z5830 u124 124),Z1049,Z1049⟩,Z2072,(R u121 Z3055 121),(R Z5247 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5266 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u117 117),Z5836,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z2082 u100 100),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),Z5423,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1401 28),(R Z6128 u88 88),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2294 u100 100) u124 124),Z3689⟩,⟨⟨(R u75 Z574 75),Z5565,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u65 Z1695 65),Z6570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2518 57),Z4746⟩,⟨⟨Z802,(R (R Z5681 u100 100) u114 114),Z802,Z802⟩,⟨Z1899,Z7373,Z1899,Z1899⟩,(R u62 (R u54 Z2792 54) 62),Z4966⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5310 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z5865 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2159 u46 46) u58 58),(R Z3259 u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z5460 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6304,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2384 126),Z3756⟩,⟨⟨Z625,(R (R Z5592 u100 100) u114 114),Z625,Z625⟩,⟨(R (R Z1759 u100 100) u114 114),Z6632,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2651,(R Z4801 u100 100)⟩,⟨⟨Z859,(R (R (R Z5703 u100 100) u117 117) u124 124),Z859,Z859⟩,⟨Z1957,(R Z7587 u88 88),Z1957,Z1957⟩,Z2869,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5360 u100 100),Z141,Z141⟩,⟨(R u20 Z1195 20),Z5984,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2226,Z3385⟩,⟨⟨Z440,(R Z5498 u114 114),Z440,Z440⟩,⟨Z1579,Z6392,Z1579,Z1579⟩,Z2428,Z3840⟩,⟨⟨Z679,Z5624,Z679,Z679⟩,⟨(R (R Z1815 u67 67) u100 100),Z6704,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2674,(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5759 u124 124),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),Z7823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5052 u117 117) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5393 u117 117),Z267,Z267⟩,⟨(R (R Z1313 u30 30) u58 58),Z6052,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2255,Z3589⟩,⟨⟨Z487,(R Z5525 u100 100),Z487,Z487⟩,⟨(R u28 Z1611 28),Z6472,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2475 u46 46) u64 64),Z4069⟩,⟨⟨(R u7 Z725 7),(R Z5649 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,(R Z6837 u88 88),Z1832,Z1832⟩,(R u54 Z2720 54),Z4884⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R (R Z5805 u114 114) u124 124),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2042,(R u121 Z2964 121),(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5286 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5847 u117 117),Z1077,Z1077⟩,(R u121 Z2112 121),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z332 71),(R Z5437 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z6248,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,(R (R Z2318 u46 46) u61 61),Z3708⟩,⟨⟨Z583,(R (R Z5573 u114 114) u117 117),Z583,Z583⟩,⟨(R u65 Z1703 65),Z6584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u54 Z2561 54),(R Z4780 u117 117)⟩,⟨⟨(R Z806 u79 79),(R (R Z5687 u100 100) u114 114),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1920 u117 117),Z7466,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2830,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5870 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2177,Z3318⟩,⟨⟨(R u71 Z367 71),(R Z5471 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,Z6324,Z1487,Z1487⟩,(R u126 Z2391 126),Z3762⟩,⟨⟨Z644,(R Z5602 u114 114),Z644,Z644⟩,⟨(R (R Z1764 u100 100) u114 114),Z6648,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2658,Z4829⟩,⟨⟨Z907,(R Z5723 u124 124),Z907,Z907⟩,⟨(R Z1973 u118 118),(R Z7728 u88 88),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2875 u117 117),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z5369 u117 117),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u57 Z1239 57),Z6004,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2243,Z3443⟩,⟨⟨Z458,(R Z5509 u100 100),Z458,Z458⟩,⟨Z1584,Z6416,Z1584,Z1584⟩,Z2435,Z3860⟩,⟨⟨Z689,Z5631,Z689,Z689⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,(R u20 Z2679 20),(R Z4862 u114 114)⟩,⟨⟨(R u20 Z973 20),(R (R Z5775 u114 114) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2010 71),(R u121 Z2952 121),Z5193⟩⟩,⟨⟨⟨Z288,Z5402,Z288,Z288⟩,⟨(R Z1339 u94 94),Z6068,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2259,Z3608⟩,⟨⟨(R u75 Z522 75),(R Z5531 u100 100),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6488,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,Z2482,(R Z4240 u117 117)⟩,⟨⟨Z774,(R (R Z5661 u100 100) u124 124),Z774,Z774⟩,⟨Z1836,Z6859,Z1836,Z1836⟩,Z2735,(R (R Z4890 u114 114) u117 117)⟩,⟨⟨Z1023,(R Z5819 u117 117),Z1023,Z1023⟩,Z2054,(R u57 Z3020 57),Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5294 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R Z5855 u114 114) u124 124),Z1088,Z1088⟩,(R u121 Z2121 121),Z3211⟩,⟨⟨(R u7 Z336 7),(R Z5447 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6268,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2342,Z3716⟩,⟨⟨(R Z598 u92 92),(R Z5577 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1723,Z6596,Z1723,Z1723⟩,Z2613,Z4789⟩,⟨⟨(R u65 Z840 65),(R (R Z5691 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z7484,Z1924,Z1924⟩,Z2850,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5334 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2186,Z3328⟩,⟨⟨(R u1 Z404 1),(R Z5482 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1498 u94 94),Z6342,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2401,Z3789⟩,⟨⟨(R Z651 u79 79),Z5610,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1788,Z6664,Z1788,Z1788⟩,Z2663,Z4835⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z5741 u114 114) u124 124),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1977,Z7799,Z1977,Z1977⟩,(R u54 Z2882 54),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5378 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1268 121),Z6020,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2247,Z3469⟩,⟨⟨Z476,Z5514,Z476,Z476⟩,⟨Z1592,Z6432,Z1592,Z1592⟩,Z2444,Z3866⟩,⟨⟨(R Z702 u94 94),(R (R Z5639 u114 114) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1824,(R Z6807 u88 88),Z1824,Z1824⟩,(R u20 Z2684 20),Z4869⟩,⟨⟨(R u20 Z977 20),(R (R Z5784 u117 117) u124 124),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u71 Z2018 71),(R u121 Z2956 121),Z5201⟩⟩,⟨⟨⟨Z294,(R (R Z5406 u114 114) u124 124),Z294,Z294⟩,⟨(R u75 Z1379 75),Z6088,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2269,Z3632⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z5541,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z6508 u88 88),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,Z2489,Z4392⟩,⟨⟨Z783,(R (R Z5668 u100 100) u117 117),Z783,Z783⟩,⟨Z1871,Z6867,Z1871,Z1871⟩,(R u62 (R u54 Z2777 54) 62),(R Z4900 u117 117)⟩,⟨⟨Z1044,(R (R Z5826 u114 114) u124 124),Z1044,Z1044⟩,Z2064,(R u57 Z3030 57),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5302 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5860 u114 114) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u121 Z2128 121),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z5451 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1413 28),Z6284,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2347,Z3738⟩,⟨⟨Z615,(R (R Z5582 u117 117) u124 124),Z615,Z615⟩,⟨Z1734,Z6616,Z1734,Z1734⟩,Z2643,(R Z4793 u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z5695 u100 100) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1934 54),(R Z7567 u88 88),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2858,Z4990⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5348 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5970,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2217,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z5490 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z6356,Z1560,Z1560⟩,Z2407,Z3830⟩,⟨⟨Z657,Z5617,Z657,Z657⟩,⟨Z1805,Z6688,Z1805,Z1805⟩,Z2668,(R Z4840 u100 100)⟩,⟨⟨Z943,(R Z5749 u117 117),Z943,Z943⟩,⟨(R u7 Z1987 7),Z7810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5386 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z6032,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2251,Z3519⟩,⟨⟨Z482,(R Z5519 u124 124),Z482,Z482⟩,⟨(R Z1602 u79 79),(R Z6452 u88 88),(R Z1602 u79 79),(R Z1602 u79 79)⟩,(R Z2452 u79 79),Z3881⟩,⟨⟨(R u7 Z713 7),(R Z5643 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,Z6817,Z1828,Z1828⟩,(R (R (R Z2714 u84 84) u114 114) u124 124),(R Z4877 u114 114)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z5795,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u71 Z2023 71),(R u121 Z2960 121),Z5209⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5413 u117 117) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6108,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R (R Z2289 u100 100) u124 124),Z3651⟩,⟨⟨(R u28 Z558 28),Z5559,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1672 1),(R Z6524 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2505 u128 128),Z4640⟩,⟨⟨Z798,(R Z5673 u100 100),Z798,Z798⟩,⟨Z1888,Z6883,Z1888,Z1888⟩,(R u62 (R u54 Z2786 54) 62),(R Z4946 u114 114)⟩,⟨⟨Z1051,Z5831,Z1051,Z1051⟩,Z2076,(R u121 Z3056 121),(R (R Z5252 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5271 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),(R (R Z5839 u114 114) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u57 Z2086 57),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5427 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6160,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,Z2295,Z3691⟩,⟨⟨(R u75 Z576 75),(R Z5566 u114 114),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u65 Z1698 65),Z6572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2547 121),(R Z4747 u117 117)⟩,⟨⟨Z803,(R (R Z5683 u100 100) u117 117),Z803,Z803⟩,⟨Z1902,Z7375,Z1902,Z1902⟩,Z2825,(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5315 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R Z5866 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2162 u46 46) u58 58),(R Z3260 u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z5462 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6306 u88 88),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u126 Z2386 126),Z3758⟩,⟨⟨Z631,(R (R Z5594 u100 100) u117 117),Z631,Z631⟩,⟨(R Z1760 u100 100),Z6636,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2652,(R Z4811 u124 124)⟩,⟨⟨Z864,(R (R Z5705 u100 100) u124 124),Z864,Z864⟩,⟨Z1959,Z7628,Z1959,Z1959⟩,(R Z2872 u117 117),(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5361 u100 100) u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1197,(R Z5988 u88 88),Z1197,Z1197⟩,(R u75 Z2233 75),Z3386⟩,⟨⟨Z452,(R Z5503 u117 117),Z452,Z452⟩,⟨Z1580,Z6400,Z1580,Z1580⟩,Z2430,Z3854⟩,⟨⟨Z680,Z5625,Z680,Z680⟩,⟨(R (R Z1816 u67 67) u100 100),Z6708,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u20 Z2675 20),(R Z4853 u114 114)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5770 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),Z7825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121),(R Z5053 u117 117)⟩⟩,⟨⟨⟨Z269,Z5396,Z269,Z269⟩,⟨Z1322,Z6056,Z1322,Z1322⟩,Z2256,Z3591⟩,⟨⟨Z488,(R (R Z5526 u100 100) u114 114),Z488,Z488⟩,⟨(R u28 Z1612 28),Z6476,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z2477 u46 46) u64 64),Z4197⟩,⟨⟨Z758,Z5651,Z758,Z758⟩,⟨Z1833,(R Z6838 u88 88),Z1833,Z1833⟩,(R u54 Z2722 54),(R Z4885 u117 117)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R Z5811 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,Z2047,(R u126 (R u121 Z2997 121) 126),Z5222⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5287,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5848 u117 117) u124 124),Z1079,Z1079⟩,(R u121 Z2115 121),(R u126 Z3198 126)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5439 u117 117),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u28 Z1406 28),(R Z6252 u88 88),(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R (R Z2319 u46 46) u61 61),Z3710⟩,⟨⟨Z585,(R Z5574 u114 114),Z585,Z585⟩,⟨(R u65 Z1704 65),Z6588,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u54 Z2566 54),Z4784⟩,⟨⟨(R Z807 u79 79),(R Z5688 u100 100),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1921 u117 117),Z7472,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2836,Z4978⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R (R Z5871 u117 117) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2180,Z3321⟩,⟨⟨(R u71 Z369 71),(R Z5475 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1495 u94 94),Z6328,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2393 126),Z3763⟩,⟨⟨(R Z646 u79 79),(R Z5604 u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1765,Z6652,Z1765,Z1765⟩,Z2659,Z4831⟩,⟨⟨(R Z911 u84 84),Z5731,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1974 u118 118),(R Z7732 u88 88),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2877 u117 117),(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z5371 u124 124),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u57 Z1242 57),Z6008,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2244,Z3452⟩,⟨⟨Z459,Z5510,Z459,Z459⟩,⟨Z1586,Z6420,Z1586,Z1586⟩,Z2438,Z3861⟩,⟨⟨Z691,(R Z5632 u114 114),Z691,Z691⟩,⟨Z1821,(R Z6795 u88 88),Z1821,Z1821⟩,Z2680,(R Z4864 u117 117)⟩,⟨⟨(R u20 Z974 20),(R Z5776 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u71 Z2012 71),(R u121 Z2953 121),Z5195⟩⟩,⟨⟨⟨Z289,(R Z5403 u114 114),Z289,Z289⟩,⟨(R (R Z1340 u92 92) u94 94),Z6076,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2260,Z3610⟩,⟨⟨(R u75 Z529 75),Z5534,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z6492,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,Z2484,(R Z4297 u117 117)⟩,⟨⟨Z777,(R Z5663 u100 100),Z777,Z777⟩,⟨Z1837,Z6861,Z1837,Z1837⟩,Z2738,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z1032,Z5822,Z1032,Z1032⟩,Z2055,(R u57 Z3021 57),(R Z5231 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5299 u114 114) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5857 u114 114) u117 117),Z1108,Z1108⟩,(R u121 Z2123 121),Z3231⟩,⟨⟨(R u7 Z337 7),(R (R Z5448 u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1410 28),Z6272,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2344,Z3733⟩,⟨⟨Z599,Z5578,Z599,Z599⟩,⟨Z1724,Z6600,Z1724,Z1724⟩,Z2632,Z4790⟩,⟨⟨(R u65 Z843 65),(R Z5692 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z7490 u88 88),Z1925,Z1925⟩,Z2851,Z4986⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5336 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5958,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2187,Z3337⟩,⟨⟨(R u1 Z405 1),(R Z5486 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,Z6344,Z1553,Z1553⟩,Z2402,Z3806⟩,⟨⟨Z652,(R Z5611 u114 114),Z652,Z652⟩,⟨Z1790,Z6668,Z1790,Z1790⟩,Z2664,(R Z4836 u124 124)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5745 u124 124),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u7 Z1981 7),Z7801,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2888,(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5382,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),Z6022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2248,Z3472⟩,⟨⟨Z478,(R Z5515 u114 114),Z478,Z478⟩,⟨Z1594,Z6436,Z1594,Z1594⟩,(R Z2449 u79 79),Z3868⟩,⟨⟨(R Z703 u94 94),(R Z5640 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1825,Z6812,Z1825,Z1825⟩,(R u20 Z2685 20),(R Z4874 u124 124)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R Z5785 u117 117),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R u71 Z2019 71),(R u121 Z2957 121),(R Z5202 u114 114)⟩⟩,⟨⟨⟨Z295,(R Z5407 u114 114),Z295,Z295⟩,⟨(R u75 Z1384 75),Z6092,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2272,Z3635⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R Z5547 u117 117),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1659,(R Z6512 u88 88),Z1659,Z1659⟩,(R Z2501 u128 128),(R Z4405 u117 117)⟩,⟨⟨Z795,(R Z5669 u100 100),Z795,Z795⟩,⟨Z1874,Z6874,Z1874,Z1874⟩,(R u62 (R u54 Z2780 54) 62),Z4924⟩,⟨⟨Z1046,(R Z5828 u117 117),Z1046,Z1046⟩,Z2070,(R u57 Z3032 57),(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5307 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5861 u114 114),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2131,Z3254⟩,⟨⟨(R u7 Z342 7),(R (R Z5452 u100 100) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6288,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,(R u126 Z2377 126),Z3739⟩,⟨⟨Z618,(R Z5583 u117 117),Z618,Z618⟩,⟨Z1735,Z6620,Z1735,Z1735⟩,Z2644,(R Z4795 u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R Z7582 u88 88),Z1951,Z1951⟩,Z2859,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5350 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5972,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2220,Z3375⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5492 u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1566,(R Z6360 u88 88),Z1566,Z1566⟩,Z2413,Z3833⟩,⟨⟨Z663,Z5618,Z663,Z663⟩,⟨Z1808,Z6696,Z1808,Z1808⟩,Z2669,(R Z4842 u100 100)⟩,⟨⟨Z958,(R Z5750 u124 124),Z958,Z958⟩,⟨(R u7 Z1990 7),Z7812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2928 u88 88) u118 118) u128 128),Z5048⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5389,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),Z6040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2252,Z3524⟩,⟨⟨Z483,Z5520,Z483,Z483⟩,⟨(R Z1603 u79 79),Z6460,(R Z1603 u79 79),(R Z1603 u79 79)⟩,(R Z2453 u79 79),Z3882⟩,⟨⟨(R u7 Z714 7),Z5644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z6818 u88 88),Z1829,Z1829⟩,(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R Z4879 u117 117)⟩,⟨⟨(R u20 Z982 20),(R Z5800 u124 124),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2024,(R u121 Z2961 121),Z5214⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5414 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1397 28),Z6112,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2291 u124 124),Z3656⟩,⟨⟨(R u28 Z560 28),Z5561,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),(R Z6526 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2506 u128 128),(R (R Z4680 u114 114) u117 117)⟩,⟨⟨Z799,(R (R Z5674 u100 100) u114 114),Z799,Z799⟩,⟨Z1894,Z6928,Z1894,Z1894⟩,(R u62 (R u54 Z2787 54) 62),(R Z4948 u117 117)⟩,⟨⟨Z1054,(R Z5832 u117 117),Z1054,Z1054⟩,(R Z2077 u100 100),(R u121 Z3057 121),(R (R Z5254 u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21111 ok21111)
