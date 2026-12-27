import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s20665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7114276875) (lf 57349) (lf 57349)) (node (lf 12282290339) (lf 123151745499200) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 7231952430489609371686) (lf 5436465227) (lf 5436465227)) (lf 16712122612)) (node (node (lf 221195) (lf 7896161310237346398232) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 9150548947436481200212) (lf 16174686381) (lf 16174686381)) (lf 48934106603593) (lf 3326241)) (node (node (lf 14295474323) (lf 94566456229932) (lf 14295474323) (lf 14295474323)) (node (lf 104465551409306) (lf 6789149491433807593480) (lf 104465551409306) (lf 104465551409306)) (lf 7181492323) (lf 3539291)) (node (node (lf 10537361549) (lf 954863182198341686) (lf 10537361549) (lf 10537361549)) (node (lf 127007486189767) (lf 7010456384819777716246) (lf 127007486189767) (lf 127007486189767)) (lf 61030076833871) (lf 900814488306286603))) (node (node (node (lf 1597573) (lf 131949851967499) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 1117018059967332416) (lf 12416491657) (lf 12416491657)) (node (lf 53331750395977) (lf 909820590197129258) (lf 53331750395977) (lf 53331750395977)) (lf 1040481)) (node (node (lf 7527046286980976582794) (lf 9150593950447406153752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 169328549208114) (lf 117656200626262) (lf 169328549208114) (lf 169328549208114)) (lf 53332287234073) (lf 3309873)) (node (node (lf 954862087519273092) (lf 94566456573996) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 13356277955) (lf 74773770731528) (lf 13356277955) (lf 13356277955)) (lf 1099008066820260036) (lf 3359083)) (node (node (lf 18144022470681) (lf 954863185017077814) (lf 18144022470681) (lf 18144022470681)) (node (lf 57730333745223) (lf 891795196571336726) (lf 57730333745223) (lf 57730333745223)) (lf 16175186156) (lf 954862082686615563))) (node (node (node (lf 9463472261) (lf 774702707247513624) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8265105225299742343240) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 882809987549134910) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 1187857) (lf 85769021030428) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1026943868799320160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3162439)) (node (node (lf 18143619768329) (lf 1035926877187342388) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 7231862344203410636812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726941351) (lf 3449251)) (node (node (lf 123156108083344) (lf 109957203165248) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490503876) (lf 747685506053357600) (lf 13490503876) (lf 13490503876)) (lf 2023603) (lf 109960491499584))) (node (node (node (lf 1368199) (lf 1026904284635594776) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9150539935839179931724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 6980042832) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 792721505079361672) (lf 1080949680932519964) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639129) (lf 134699570364428) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3391829)) (node (node (lf 12416458905) (lf 1116991671688183860) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182341) (lf 828739302619283468) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098570) (lf 1080947480969019403)) (node (node (lf 12148056227) (lf 116554273030208) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 6789149506826970382372) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 8456241163)))) (node (node (node (node (lf 548869) (lf 9329164378) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 131948912263232) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 828753596807315494) (lf 5302214727) (lf 5302214727)) (lf 16712106168)) (node (node (lf 1269899) (lf 963853889181499416) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (lf 66526963769431) (lf 3227943)) (node (node (lf 12147957893) (lf 918828890439909420) (lf 12147957893) (lf 12147957893)) (node (lf 12685058221) (lf 828737105206640648) (lf 12685058221) (lf 12685058221)) (lf 15504007363) (lf 3514795)) (node (node (lf 103914654638221) (lf 1026920777310011446) (lf 103914654638221) (lf 103914654638221)) (node (lf 7896134315035445444742) (lf 6493992586751244533782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131957436235982) (lf 94564040146955))) (node (node (node (lf 1335435) (lf 6641530511643681980440) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 126452293746752) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192777) (lf 882806687403638840) (lf 62128917192777) (lf 62128917192777)) (lf 991297)) (node (node (lf 253963) (lf 1116976278525526040) (lf 253963) (lf 253963)) (node (lf 12416622757) (lf 1035945570495938646) (lf 12416622757) (lf 12416622757)) (lf 103972048106303450790821912) (lf 3424565)) (node (node (lf 84023517438318590189256710) (lf 7822239241346715402292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624729795) (lf 7231799293808627335180) (lf 13624729795) (lf 13624729795)) (lf 1099008066820014244) (lf 3506539)) (node (node (lf 53330676293661) (lf 9150593966940080570422) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 1071939182069088278) (lf 57729796874309) (lf 57729796874309)) (lf 16175169712) (lf 98963160465419))) (node (node (node (lf 1155205) (lf 7527082313574408159256) (lf 1155205) (lf 1155205)) (node (lf 1351106279510409228) (lf 1117002666804461640) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 104460584681534) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 5435957261) (lf 8265042150715703230492) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813337) (lf 1080987064327864416) (lf 31339772813337) (lf 31339772813337)) (lf 69825498701915) (lf 3293511)) (node (node (lf 48929945346057) (lf 98964502741044) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907571876035) (lf 7453232280287582666764) (lf 125907571876035) (lf 125907571876035)) (lf 1071983720075411622) (lf 3187075)) (node (node (lf 15235063971) (lf 1080973869248479296) (lf 15235063971) (lf 15235063971)) (node (lf 13490503816) (lf 792721502327144480) (lf 13490503816) (lf 13490503816)) (lf 1108019663920054450) (lf 117657073008704))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525181976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 112158642487372) (lf 16040468655) (lf 16040468655)) (lf 122609976631495) (lf 3195163)) (node (node (lf 1269907) (lf 810742499382820908) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 1103503965503078436) (lf 16711622837) (lf 16711622837)) (lf 53332689952801) (lf 3539285)) (node (node (lf 10404098780955983101962) (lf 9150593965840568942644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670170696942895236) (lf 7453367388276404027404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177957) (lf 819740897712504843)) (node (node (lf 12148121765) (lf 116555346772032) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 882795692287361060) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130775) (lf 109960223506504)))) (node (node (node (node (lf 286739) (lf 123153758814219) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1035951066443415616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 891803992664358950) (lf 13893198023) (lf 13893198023)) (lf 1941725)) (node (node (lf 42334217805837) (lf 1008889885857890328) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 1035944470984310868) (lf 12148170915) (lf 12148170915)) (lf 66526426882073) (lf 3375405)) (node (node (lf 14295474309) (lf 963864886713696300) (lf 14295474309) (lf 14295474309)) (node (lf 12819292335) (lf 882780299661443080) (lf 12819292335) (lf 12819292335)) (lf 57731139264581) (lf 3457381)) (node (node (lf 6375612447) (lf 1116992771199598646) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 6494019608349008805910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407076245678) (lf 1116987274648551468))) (node (node (node (lf 1597603) (lf 8486204919017992585240) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1117024657037197376) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 909828285704781880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3187075)) (node (node (lf 1187979) (lf 8264916049926136627228) (lf 1187979) (lf 1187979)) (node (lf 93696104730989123407855638) (lf 123153758814298) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1558297154224275482) (lf 3359031)) (node (node (lf 118209782161559) (lf 819754096684089396) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235375299) (lf 6272586616372495335436) (lf 15235375299) (lf 15235375299)) (lf 57731273252903) (lf 3482023)) (node (node (lf 87046201075363972919787536) (lf 1035927978309894198) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 7453250302382673575962) (lf 57729259970569) (lf 57729259970569)) (lf 811059) (lf 98964502642699))) (node (node (node (lf 1613957) (lf 8855256894083166552088) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 9150611991234194735176) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922882998340) (lf 107758045757508) (lf 186922882998340) (lf 186922882998340)) (lf 3162383)) (node (node (lf 5436088337) (lf 8265105201110486532124) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136281) (lf 1117018060370149476) (lf 66524279136281) (lf 66524279136281)) (lf 105785658228184424664121374) (lf 3391821)) (node (node (lf 48932092846089) (lf 8265060178308352278580) (lf 48932092846089) (lf 48932092846089)) (node (lf 117111747322053) (lf 7453250294686092181516) (lf 117111747322053) (lf 117111747322053)) (lf 62129454243941) (lf 774702701744422923)) (node (node (lf 12013887651) (lf 963882476215304256) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 882793494874718240) (lf 113813212455107) (lf 113813212455107)) (lf 2007221) (lf 125351036977163))) (node (node (node (lf 13490004101) (lf 8265042148516679974936) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 9150621000632472748108) (lf 12819226791) (lf 12819226791)) (lf 135804653068439) (lf 3326235)) (node (node (lf 12013723795) (lf 819749698637578284) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 6272523563778688778248) (lf 12819259563) (lf 12819259563)) (lf 123709958095008) (lf 3227993)) (node (node (lf 1286173) (lf 1035926878798266420) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 891789699013197836) (lf 56630687899719) (lf 56630687899719)) (lf 15906676909) (lf 1080949679992307723)) (node (node (lf 15369412773) (lf 117653784674368) (lf 15369412773) (lf 15369412773)) (node (lf 121509793800333) (lf 891802891542118436) (lf 121509793800333) (lf 121509793800333)) (lf 16577650871) (lf 1117004867103031372)))) (node (node (node (node (lf 1106053) (lf 1117018060974129252) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 123153758814272) (lf 11879637129) (lf 11879637129)) (node (lf 16040714439) (lf 8781532978078582079530) (lf 16040714439) (lf 16040714439)) (lf 8523604031)) (node (node (lf 112710479126669) (lf 8412724187497681911832) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 1117009264277127252) (lf 12282388627) (lf 12282388627)) (lf 66526426865737) (lf 3522861)) (node (node (lf 954848893111255172) (lf 9150593961442522431532) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1597507) (lf 891787499989942280) (lf 1597507) (lf 1597507)) (lf 1603336999258325028) (lf 3408231)) (node (node (lf 4228112407) (lf 900819989488533558) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 7453367393773962166294) (lf 57729259987013) (lf 57729259987013)) (lf 62129856716849) (lf 819754091852234763))) (node (node (node (lf 4630585349) (lf 6715389545532692463640) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7896161336625625464904) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1071957873766629432) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 1695883) (lf 963856087936139292) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 136347495776346) (lf 105015642841239) (lf 105015642841239)) (lf 15101305045) (lf 3178821)) (node (node (lf 7896026202252887867526) (lf 963869282075672628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 46734412161093) (lf 7453205258689818394636) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526599) (lf 3506547)) (node (node (lf 88521156264080) (lf 1080963974583681078) (lf 88521156264080) (lf 88521156264080)) (node (lf 57730333745161) (lf 738678306798600224) (lf 57730333745161) (lf 57730333745161)) (lf 2007251) (lf 1026920777309929483))) (node (node (node (lf 319495) (lf 954846689523925016) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 1117002666804592712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 108858631127110) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 11879456909) (lf 8855446047466539712540) (lf 11879456909) (lf 11879456909)) (node (lf 66524816023577) (lf 1117024657037197418) (lf 66524816023577) (lf 66524816023577)) (lf 15034212566) (lf 3211601)) (node (node (lf 10268893321) (lf 9150539922645040398388) (lf 10268893321) (lf 10268893321)) (node (lf 117111478853765) (lf 8781415867995595816972) (lf 117111478853765) (lf 117111478853765)) (lf 66527500755017) (lf 900803497686532120)) (node (node (lf 55528357404707) (lf 112157300195392) (lf 55528357404707) (lf 55528357404707)) (node (lf 112163810721930) (lf 8781541979780278698016) (lf 112163810721930) (lf 112163810721930)) (lf 8121147447) (lf 131948912050187))) (node (node (node (lf 13490135177) (lf 8412634115505134338072) (lf 13490135177) (lf 13490135177)) (node (lf 1369129474381414416) (lf 9150666036628746534988) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1108007568553951382) (lf 3522845)) (node (node (lf 10537345171) (lf 94564040310828) (lf 10537345171) (lf 10537345171)) (node (lf 104466222563498) (lf 720650714149552136) (lf 104466222563498) (lf 104466222563498)) (lf 1859683) (lf 3391835)) (node (node (lf 156132597514252) (lf 1080962875072053300) (lf 156132597514252) (lf 156132597514252)) (node (lf 98531217821735768226848774) (lf 909804097522712588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129856929895) (lf 819749693805658123)) (node (node (lf 56628540137507) (lf 117654858416192) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464460) (lf 90165859713060) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147449) (lf 1117009265149542484))))) (node (node (node (node (node (lf 90117) (lf 131948912263179) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 125351037190208) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 7305739406784581795878) (lf 5436465223) (lf 5436465223)) (lf 136905708437688)) (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 963886876946251860) (lf 132503030833297) (lf 132503030833297)) (lf 66526426882133) (lf 3195173)) (node (node (lf 14295670931) (lf 9150485875051465343020) (lf 14295670931) (lf 14295670931)) (node (lf 1548469) (lf 7453250292487068925960) (lf 1548469) (lf 1548469)) (lf 15504023779) (lf 3162463)) (node (node (lf 10805813389) (lf 963870381587300406) (lf 10805813389) (lf 10805813389)) (node (lf 127008023060679) (lf 7010483406417541988374) (lf 127008023060679) (lf 127008023060679)) (lf 13503584177088541540430) (lf 918828887084204043))) (node (node (node (lf 1335431) (lf 136347898544139) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 125352782102592) (lf 12416589961) (lf 12416589961)) (node (lf 62127843418185) (lf 891809490222497840) (lf 62127843418185) (lf 62127843418185)) (lf 1040449)) (node (node (lf 7527046286980775231620) (lf 1008889887871205400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 169328347856932) (lf 9150593984532266614870) (lf 169328347856932) (lf 169328347856932)) (lf 66526963769369) (lf 3326257)) (node (node (lf 1237015) (lf 1080958477025542188) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 6051207673089068548108) (lf 13624713411) (lf 13624713411)) (lf 1099008066820260004) (lf 3391851)) (node (node (lf 18143888220177) (lf 8486466144289054965814) (lf 18143888220177) (lf 18143888220177)) (node (lf 48933166964745) (lf 909809593470238742) (lf 48933166964745) (lf 48933166964745)) (lf 132507124990128) (lf 963869282075574283))) (node (node (node (lf 1122437) (lf 6715425574329711493144) (lf 1122437) (lf 1122437)) (node (lf 1351106279510458404) (lf 9150548940839411433544) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 891817185193279550) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 1140957193) (lf 1080949679992602652) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1035951068054077536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3211591)) (node (node (lf 31338296188951) (lf 98963160563764) (lf 31338296188951) (lf 31338296188951)) (node (lf 97926681079912863791333380) (lf 7453223273088327909388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805189808295) (lf 3473785)) (node (node (lf 2617548835) (lf 1008916274136809536) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 7453250305681208459296) (lf 110514207752328) (lf 110514207752328)) (lf 1859795) (lf 112155286831115))) (node (node (node (lf 1630343) (lf 1035911484024553496) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 954875279644983372) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 122052770775128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 1204243) (lf 1116978477951549468) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 134700509888538) (lf 16711622839) (lf 16711622839)) (lf 53332690018385) (lf 3424597)) (node (node (lf 12416393353) (lf 98964502954036) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167502018) (lf 828739303156154380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1630363545429098538) (lf 1116976279800709144)) (node (node (lf 15369281699) (lf 1008922871206674496) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 7453250307880231714852) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 9329164352)))) (node (node (node (node (lf 155659) (lf 1026943867054456843) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 136347495645248) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 8191183122324250886182) (lf 6375989319) (lf 6375989319)) (lf 2007277)) (node (node (lf 1400971) (lf 8265105198911463276568) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1008922873220038740) (lf 3691421747) (lf 3691421747)) (lf 53332287348761) (lf 3260711)) (node (node (lf 14295441541) (lf 9150539918246993887276) (lf 14295441541) (lf 14295441541)) (node (lf 12685058205) (lf 7305766411889671651336) (lf 12685058205) (lf 12685058205)) (lf 15504007331) (lf 3375461)) (node (node (lf 2214846491) (lf 1035927976698970166) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 738672808166719510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131957436235950) (lf 1008900880973791243))) (node (node (node (lf 1597579) (lf 702645109048705048) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 131948912394304) (lf 101166211170440) (lf 101166211170440)) (node (lf 101553310987325458780586000) (lf 891813888269008952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 925793)) (node (node (lf 647179) (lf 1080947481909264408) (lf 647179) (lf 647179)) (node (lf 9002857885867424759972) (lf 1080981566769725526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103972048137830297449857048) (lf 3473717)) (node (node (lf 84023517546408279848181766) (lf 8264961099116549947444) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161600707) (lf 7453160222693544607756) (lf 14161600707) (lf 14161600707)) (lf 1892455) (lf 3539307)) (node (node (lf 53330676293657) (lf 1008906380545622070) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 7010483408616565243930) (lf 44535120437257) (lf 44535120437257)) (lf 974931) (lf 1080962874132037643))) (node (node (node (lf 11074117765) (lf 9150395792063801491480) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 109959619231816) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 891820483728162884) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260685)) (node (node (lf 2214731785) (lf 9150485866255372320796) (lf 2214731785) (lf 2214731785)) (node (lf 66524279136309) (lf 1117015861346893920) (lf 66524279136309) (lf 66524279136309)) (lf 69825498701911) (lf 3342663)) (node (node (lf 48932092846103) (lf 8265042163909842763828) (lf 48932092846103) (lf 48932092846103)) (node (lf 117111747289283) (lf 7010528436916257636364) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 3219847)) (node (node (lf 11476983971) (lf 1117002666804314176) (lf 11476983971) (lf 11476983971)) (node (lf 13490487432) (lf 828750297735561248) (lf 13490487432) (lf 13490487432)) (lf 2040053) (lf 6040322059))) (node (node (node (lf 9740205138888510980100) (lf 83571339952152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 9150593979034708475980) (lf 11745452199) (lf 11745452199)) (lf 122609976631447) (lf 3244315)) (node (node (lf 1466515) (lf 819749694476828716) (lf 1466515) (lf 1466515)) (node (lf 16711622809) (lf 1103483074916057126) (lf 16711622809) (lf 16711622809)) (lf 53332287299617) (lf 3359063)) (node (node (lf 10404368998033136959498) (lf 1008905281033994292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172895966150788) (lf 8781532961585907662860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177933) (lf 85766202163211)) (node (node (lf 11611185285) (lf 1080980466318344256) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 8191237164420267802660) (lf 121509793849541) (lf 121509793849541)) (lf 16712130743) (lf 1026932871938015243)))) (node (node (node (node (lf 548883) (lf 123154631475296) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 123152416636992) (lf 11879637157) (lf 11879637157)) (node (lf 14966972619) (lf 91266445148198) (lf 14966972619) (lf 14966972619)) (lf 1941693)) (node (node (lf 80999653353768227677749252) (lf 1080947480969560088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 1117009263874359380) (lf 12148170899) (lf 12148170899)) (lf 53332287332425) (lf 3440941)) (node (node (lf 14295670941) (lf 1080958476085837868) (lf 14295670941) (lf 14295670941)) (node (lf 12819284142) (lf 882780300735184904) (lf 12819284142) (lf 12819284142)) (lf 57731139018789) (lf 3506533)) (node (node (lf 2080595991) (lf 100064014368822) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 828744800177422358) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 1116987273641295883))) (node (node (node (lf 7158066364012550996100) (lf 702645111867277336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342096881098178570) (lf 131949851967552) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 101553901350691461164236816) (lf 101160975990840) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3195139)) (node (node (lf 1433745) (lf 810733699129049116) (lf 1433745) (lf 1433745)) (node (lf 93696104703966975552176150) (lf 1117018059967332442) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1558297154224209946) (lf 3408183)) (node (node (lf 118209782145171) (lf 900818886352961588) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 7453178237092054122508) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3359091)) (node (node (lf 123705863938201) (lf 1116992771199942710) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333810761) (lf 828746999737548826) (lf 57730333810761) (lf 57730333810761)) (lf 679987) (lf 98965375664180))) (node (node (node (lf 13221798021) (lf 9150404799263056248856) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1026930674659786824) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916741) (lf 107759119499332) (lf 14295916741) (lf 14295916741)) (lf 3211535)) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 35737953542169) (lf 1117019159479009382) (lf 35737953542169) (lf 35737953542169)) (lf 105785658228184424395685918) (lf 3457357)) (node (node (lf 10330573028833030774806) (lf 9150503893848021368884) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125907840344261) (lf 765688907835981836) (lf 125907840344261) (lf 125907840344261)) (lf 66527500755045) (lf 819738698689216523)) (node (node (lf 15235113123) (lf 112156226453568) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 7453376406470775062560) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523817079) (lf 126450682822667))) (node (node (node (lf 10268844169) (lf 9150485864056349065240) (lf 10268844169) (lf 10268844169)) (node (lf 16040583343) (lf 1035940072937799756) (lf 16040583343) (lf 16040583343)) (lf 135804116066455) (lf 3375389)) (node (node (lf 14161207443) (lf 900814488306450476) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 7453115184498247565320) (lf 12819259547) (lf 12819259547)) (lf 123709958095008) (lf 3277145)) (node (node (lf 18143888236557) (lf 1116991671688314932) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687948871) (lf 909804095912099852) (lf 56630687948871) (lf 56630687948871)) (lf 15906480301) (lf 1116978478823964700)) (node (node (lf 15369281669) (lf 1008923970718318656) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097464516) (lf 891802892078989348) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1117028512710705334) (lf 112158642372619)))) (node (node (node (node (lf 1138821) (lf 125352782102539) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 1035953265466703936) (lf 12416508041) (lf 12416508041)) (node (lf 16040845519) (lf 909820588586516522) (lf 16040845519) (lf 16040845519)) (lf 69826438225983)) (node (node (lf 6346382602072256233604) (lf 8486511163792654336024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 1008923970718351446) (lf 1466531) (lf 1466531)) (lf 48933972287513) (lf 3178801)) (node (node (lf 954862087519273106) (lf 1008900882987483180) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4765294659) (lf 74772696924168) (lf 4765294659) (lf 4765294659)) (lf 1603338648727093284) (lf 3457383)) (node (node (lf 6375596055) (lf 9150503894947532996662) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 882787995705966614) (lf 48933703852103) (lf 48933703852103)) (lf 7584161873) (lf 98960341893131))) (node (node (node (lf 2483134469) (lf 774702703086764056) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 8265096218100487585864) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 999900279326097464) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 1695879) (lf 1008892084880932892) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 8456585306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305037) (lf 3195205)) (node (node (lf 963870386017198214) (lf 98962086821940) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 55530505183301) (lf 720652911562194956) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 3252619)) (node (node (lf 1008894837687255184) (lf 1116992771602710582) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99135754527527676485877828) (lf 6789149504627947126816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2007219) (lf 1080963973643681803))) (node (node (node (lf 581639) (lf 963853888912883736) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 9150666034429723279432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 999907975236354118) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 12416639157) (lf 131949851967594) (lf 12416639157) (lf 12416639157)) (lf 15034212558) (lf 3244369)) (node (node (lf 12416393367) (lf 954862085505450036) (lf 12416393367) (lf 12416393367)) (node (lf 125907571875973) (lf 7453277316283856453644) (lf 125907571875973) (lf 125907571875973)) (lf 62129454227529) (lf 1008889885857349643)) (node (node (lf 55528894341157) (lf 1117004865827602496) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 87967910199328) (lf 113263322349706) (lf 113263322349706)) (lf 8523800679) (lf 136348502523968))) (node (node (node (lf 7379382255801213173892) (lf 8486421091800106762264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369155862660481040) (lf 1117004866230616140) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1108003719927611542) (lf 3178785)) (node (node (lf 12147957907) (lf 1008900880973955116) (lf 12147957907) (lf 12147957907)) (node (lf 104466222563482) (lf 7305649318299359805448) (lf 104466222563482) (lf 104466222563482)) (lf 6913040483) (lf 3440987)) (node (node (lf 156132798865420) (lf 1116991672091082804) (lf 156132798865420) (lf 156132798865420)) (node (lf 118210990497987) (lf 8781559983183671934988) (lf 118210990497987) (lf 118210990497987)) (lf 69826572574827) (lf 94562295316491)) (node (node (lf 1324087979878400006) (lf 1080981565829988416) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854107422429315212) (lf 6789167522324991524902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121032793) (lf 116556688949259))))) (node (node (node (node (node (lf 155653) (lf 136348770959450) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 126450683035712) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 7453313359374526644262) (lf 6376005711) (lf 6376005711)) (lf 136905708437688)) (node (node (lf 614411) (lf 9150539907251877609496) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 1117009263874228308) (lf 16174686353) (lf 16174686353)) (lf 48934106603545) (lf 3162407)) (node (node (lf 12147990681) (lf 900814491930394668) (lf 12147990681) (lf 12147990681)) (node (lf 1548461) (lf 792708308187611144) (lf 1548461) (lf 1548461)) (lf 15369789635) (lf 3318163)) (node (node (lf 12684894365) (lf 100061598449718) (lf 12684894365) (lf 12684894365)) (node (lf 127008023044291) (lf 720658410730946582) (lf 127008023044291) (lf 127008023044291)) (lf 132507192058063) (lf 954857684640038923))) (node (node (node (lf 1597575) (lf 136348771008632) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 1080990361923141696) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388905489) (lf 855785091249979448) (lf 44535388905489) (lf 44535388905489)) (lf 991345)) (node (node (lf 139275) (lf 1026904286380720152) (lf 139275) (lf 139275)) (node (lf 169328549208100) (lf 1008923972731666518) (lf 169328549208100) (lf 169328549208100)) (lf 66526426767385) (lf 3375413)) (node (node (lf 47832447000599) (lf 1116987274044571692) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 6272568601973985820684) (lf 14161584323) (lf 14161584323)) (lf 1099004218327990436) (lf 3441003)) (node (node (lf 35736342732825) (lf 1080963973643976758) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259986953) (lf 82469278318614) (lf 57729259986953) (lf 57729259986953)) (lf 132507124990128) (lf 98962086723595))) (node (node (node (lf 11074084997) (lf 810731500105793560) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458380) (lf 963880279876485192) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134467) (lf 891817186803892286) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 2214731789) (lf 1116978477548437532) (lf 2214731789) (lf 2214731789)) (node (lf 1515577) (lf 123153758896224) (lf 1515577) (lf 1515577)) (lf 1826911) (lf 3227975)) (node (node (lf 48930482233367) (lf 1080962874132135988) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681115943860034904068) (lf 738667310608580620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1108016365720846534) (lf 3506553)) (node (node (lf 11476967587) (lf 1026930672914726976) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 7305703374689027883040) (lf 110514207752328) (lf 110514207752328)) (lf 1859763) (lf 116553870213131))) (node (node (node (lf 1122313) (lf 83569997774872) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 963882478899740748) (lf 11879702695) (lf 11879702695)) (lf 103367511405016791359471638) (lf 3326231)) (node (node (lf 1812127763) (lf 8264952087519248678956) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297241) (lf 134700912541728) (lf 136901614297241) (lf 136901614297241)) (lf 53332690018337) (lf 3473749)) (node (node (lf 828750302635278472) (lf 8412724202890844700724) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7822338331541218279556) (lf 7453340366678639755276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1630361895557480490) (lf 774704900767711243)) (node (node (lf 99517413499043) (lf 1026937269984591936) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 828752497295687716) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 1008916274136809479)))) (node (node (node (node (lf 286731) (lf 123152416636939) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 8456454208) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 828753597881057318) (lf 7449731143) (lf 7449731143)) (lf 2007261)) (node (node (lf 1663115) (lf 9150548914451132366872) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 9150611997831264501844) (lf 12282405043) (lf 12282405043)) (lf 66526426882121) (lf 3309863)) (node (node (lf 14295670937) (lf 954857687458938924) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 855758702970912776) (lf 12684992669) (lf 12684992669)) (lf 1035953273856082082) (lf 3391845)) (node (node (lf 2214846487) (lf 100062672191542) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 6789149499130388987926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131957436039342) (lf 94565113888779))) (node (node (node (lf 1335443) (lf 7895909108658213191704) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 136347495776320) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553901283135817486237712) (lf 8781541992974418231352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 925761)) (node (node (lf 647199) (lf 1116976278928293912) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1117010363788755030) (lf 1499191) (lf 1499191)) (lf 52232909840411) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 8855256909476329340980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 675616915288408076) (lf 15235342531) (lf 15235342531)) (lf 61029942616135) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 9150611981338590085174) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745221) (lf 738675007189975066) (lf 57730333745221) (lf 57730333745221)) (lf 974899) (lf 1116991672695062580))) (node (node (node (lf 13221601413) (lf 810731504266543128) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 9150593976835685220424) (lf 130303739125901) (lf 130303739125901)) (node (lf 186922882998354) (lf 891820484265033796) (lf 186922882998354) (lf 186922882998354)) (lf 3293453)) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 35737953558553) (lf 1035953267077333092) (lf 35737953558553) (lf 35737953558553)) (lf 69825364451415) (lf 3490121)) (node (node (lf 48930482233353) (lf 9150485879449511854132) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840311491) (lf 7231889365801174908940) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720617126) (lf 3416479)) (node (node (lf 12013854883) (lf 109959619084352) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 828750298272432160) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 123151745286151))) (node (node (node (lf 9740205143287027277830) (lf 7822320290746845429784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 1008918475173527628) (lf 12819226795) (lf 12819226795)) (lf 135804653068487) (lf 3277083)) (node (node (lf 1728659) (lf 7896026213243641315372) (lf 1728659) (lf 1728659)) (node (lf 1116994424628740248) (lf 134701583630378) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 123710025212065) (lf 3408215)) (node (node (lf 10537361555) (lf 1026919679543509044) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172896167501956) (lf 7453376395475658784780) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175177901) (lf 1008892084880637963)) (node (node (lf 15369347237) (lf 1117009263874179136) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 882795693897973796) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975) (lf 112157300195339)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 1080987063388209216) (lf 12416508069) (lf 12416508069)) (node (lf 16040714443) (lf 7453277332776530870314) (lf 16040714443) (lf 16040714443)) (lf 1810621)) (node (node (lf 81000833945388945089052676) (lf 1116976278525394968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499315) (lf 116556689129556) (lf 1499315) (lf 1499315)) (lf 66526963769429) (lf 3457325)) (node (node (lf 14295670917) (lf 1116987273641672748) (lf 14295670917) (lf 14295670917)) (node (lf 35738356162593) (lf 891787498379329544) (lf 35738356162593) (lf 35738356162593)) (lf 1603338648727339076) (lf 3539301)) (node (node (lf 4228112411) (lf 8265042165009354391606) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 828744800714293270) (lf 44535120453701) (lf 44535120453701)) (lf 62129856913489) (lf 1116987274916986924))) (node (node (node (lf 872488965) (lf 8855139800492854706200) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 136347898544192) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 101162049732664) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 1695889) (lf 9150395794262824747036) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 125352782102618) (lf 101717107957911) (lf 101717107957911)) (lf 1558295504352788506) (lf 3350935)) (node (node (lf 819738705199775878) (lf 918833285130879028) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 55530236715075) (lf 6272613637970259607564) (lf 55530236715075) (lf 55530236715075)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 123705863938193) (lf 100064014712886) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852041) (lf 7305649331493499338784) (lf 48933703852041) (lf 48933703852041)) (lf 1666396739890462770) (lf 100059853537291))) (node (node (node (lf 73735) (lf 900803493190172696) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 9150620998433449492552) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 107759119564868) (lf 14832804037) (lf 14832804037)) (lf 3244303)) (node (node (lf 9731940489) (lf 8486511165991677591580) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 9150666050922397696102) (lf 66524816023605) (lf 66524816023605)) (lf 123710025162959) (lf 3490125)) (node (node (lf 10330573028832560988168) (lf 918833288486420532) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 112713432342661) (lf 8191120057635816423436) (lf 112713432342661) (lf 112713432342661)) (lf 57731273498697) (lf 83567178874887)) (node (node (lf 8338730055520019054755) (lf 1008918473160097856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 891800692518862880) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 7114063883))) (node (node (node (lf 110511187435657) (lf 900803496814116888) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 1117004865827848268) (lf 1450033) (lf 1450033)) (lf 1108007568553951430) (lf 3440925)) (node (node (lf 12013756563) (lf 954857684640202796) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 675614716802023432) (lf 12819194011) (lf 12819194011)) (lf 15101313184) (lf 3342681)) (node (node (lf 1279039888305635340) (lf 98964503085108) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98530627489893313900199942) (lf 909804096448970764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1080994217999302828) (lf 85770362912779)) (node (node (lf 125906229436549) (lf 1026938369496236096) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 891802893152731172) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929) (lf 116555346771979)))) (node (node (node (node (lf 1204357) (lf 126452293746699) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 125351439925312) (lf 12416589989) (lf 12416589989)) (node (lf 53331750412365) (lf 909820589123387434) (lf 53331750412365) (lf 53331750412365)) (lf 1040505)) (node (node (lf 7526974222789667537028) (lf 1008889886529028120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466515) (lf 1080981565830021206) (lf 1466515) (lf 1466515)) (lf 66526426865689) (lf 3211569)) (node (node (lf 954862087250788484) (lf 9150620983040286703660) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 5033730115) (lf 74773770665992) (lf 5033730115) (lf 5033730115)) (lf 125909316706469) (lf 3539303)) (node (node (lf 6375858207) (lf 918834387998048310) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 882787996242837526) (lf 57729796874311) (lf 57729796874311)) (lf 62129454063665) (lf 900818886352863243))) (node (node (node (lf 4630618117) (lf 8264916047727113371672) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 9150539933640156676168) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 7305793463174249873470) (lf 5839151123) (lf 5839151123)) (lf 3211529)) (node (node (lf 1695919) (lf 1026906483658850332) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 131949851967578) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3227973)) (node (node (lf 963870385950048390) (lf 1008905279020466228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042054213) (lf 720652913172807692) (lf 55531042054213) (lf 55531042054213)) (lf 127008828350631) (lf 3375481)) (node (node (lf 123156108116120) (lf 954873077803057216) (lf 123156108116120) (lf 123156108116120)) (node (lf 99135754527523827993837576) (lf 7305658338692754096160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2023651) (lf 109955995140103))) (node (node (node (lf 1122439) (lf 83568924033048) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 1080973870188331080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 108858631192646) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 11879456905) (lf 1008892086894460956) (lf 11879456905) (lf 11879456905)) (node (lf 101717107974297) (lf 136347898544234) (lf 101717107974297) (lf 101717107974297)) (lf 123160269340878) (lf 3342673)) (node (node (lf 88520954929289) (lf 9150548929844295155764) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 7231952416195958210572) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738633) (lf 1008889888743620632)) (node (node (lf 10773348923200854310916) (lf 112158642372672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 87967910264864) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 136347495432203))) (node (node (node (lf 1138699) (lf 9150503878454858579992) (lf 1138699) (lf 1138699)) (node (lf 132503030849709) (lf 8265105231896812109908) (lf 132503030849709) (lf 132503030849709)) (lf 1108007568553853078) (lf 3244321)) (node (node (lf 14295441555) (lf 1080958476085624876) (lf 14295441555) (lf 14295441555)) (node (lf 104466222497946) (lf 738665111048454152) (lf 104466222497946) (lf 104466222497946)) (lf 7181475939) (lf 3473755)) (node (node (lf 10805813403) (lf 900819985864589366) (lf 10805813403) (lf 10805813403)) (node (lf 127007083520195) (lf 76972793987084) (lf 127007083520195) (lf 127007083520195)) (lf 69826572574823) (lf 94567328645164)) (node (node (lf 1324114368157466630) (lf 1117010363385823296) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062970472097415308) (lf 6789194543922755797030) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8120901689) (lf 117654858416139))))) (node (node (node (node (node (lf 286725) (lf 8456454155) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 7114276928) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 828753596270444582) (lf 7449747535) (lf 7449747535)) (lf 136905708437688)) (node (node (lf 1155211) (lf 954846692342661144) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 116556688998484) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332287348809) (lf 3211559)) (node (node (lf 14295474329) (lf 9150503889449974857772) (lf 14295474329) (lf 14295474329)) (node (lf 1548445) (lf 828737103596027912) (lf 1548445) (lf 1548445)) (lf 15369789603) (lf 3342687)) (node (node (lf 14832378013) (lf 1008906378532094006) (lf 14832378013) (lf 14832378013)) (node (lf 127008023109831) (lf 6272631657866327261206) (lf 127008023109831) (lf 127008023109831)) (lf 132507192058031) (lf 963864884028997643))) (node (node (node (lf 1204363) (lf 6346382606463792283672) (lf 1204363) (lf 1204363)) (node (lf 101166882275492) (lf 1117019159478976576) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192781) (lf 7453367412465659838520) (lf 62128917192781) (lf 62128917192781)) (lf 991329)) (node (node (lf 647185) (lf 9150620972045170425880) (lf 647185) (lf 647185)) (node (lf 12148170917) (lf 1026938371241181270) (lf 12148170917) (lf 12148170917)) (lf 103971162662587912732344344) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 819754092523339828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 6493929530858903093260) (lf 15235326147) (lf 15235326147)) (lf 9003074083391570215076) (lf 3457387)) (node (node (lf 53328528777241) (lf 100064014581814) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 82470352125974) (lf 48933703852101) (lf 48933703852101)) (lf 16175186096) (lf 1026919677798285323))) (node (node (node (lf 13221568645) (lf 7379508360984463310872) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 1008916274136957000) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134419) (lf 104460584615998) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 3288473613) (lf 85770363207708) (lf 3288473613) (lf 3288473613)) (node (lf 35737953558581) (lf 9150666047623862812768) (lf 35737953558581) (lf 35737953558581)) (lf 53332690034775) (lf 3260743)) (node (node (lf 31337759301641) (lf 1116991671687970868) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111478853827) (lf 6789149493632830849036) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 3539321)) (node (node (lf 12013838499) (lf 1035937872303685696) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 792721500716531744) (lf 110514207752328) (lf 110514207752328)) (lf 1728691) (lf 117653516058635))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969347096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 1117004865827717196) (lf 12819243183) (lf 12819243183)) (lf 103367511432038939215052822) (lf 3408153)) (node (node (lf 1237139) (lf 9150395803058917769260) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 134701180977188) (lf 12416622745) (lf 12416622745)) (lf 6510338129) (lf 3490133)) (node (node (lf 1269787) (lf 8486511179185817124916) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 7305793435686459179020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13355938164155175485482) (lf 810733698323546123)) (node (node (lf 125906229436579) (lf 1035944469373550656) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104460) (lf 7305793448880598712356) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130791) (lf 1026930672914726923)))) (node (node (node (node (lf 548875) (lf 1080987063388209163) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 1026943867054456896) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 8781478932684030279718) (lf 7449862223) (lf 7449862223)) (lf 2007229)) (node (node (lf 1155085) (lf 963853891597418520) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 1026937271729553492) (lf 1482931) (lf 1482931)) (lf 48934106505241) (lf 3309867)) (node (node (lf 12147990661) (lf 9150548925446248644652) (lf 12147990661) (lf 12147990661)) (node (lf 69823350956087) (lf 882780299124572168) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3424613)) (node (node (lf 4228128799) (lf 1080963973643763766) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489772093574) (lf 747680007421476886) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1080995317645164718) (lf 1080958476085461003))) (node (node (node (lf 1597587) (lf 8412417942723020161048) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 8456585280) (lf 101166882259080) (lf 101166882259080)) (node (lf 101553901350691461298487312) (lf 909828285167910968) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 794689)) (node (node (lf 9961593097067841011718) (lf 774704902110019612) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638307581975) (lf 1117015860944044122) (lf 34638307581975) (lf 34638307581975)) (lf 1558297154224275530) (lf 3522869)) (node (node (lf 100615582834835) (lf 9150404814656219037748) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161633475) (lf 675616916899020812) (lf 14161633475) (lf 14161633475)) (lf 61029942616103) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 1026920779055136822) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 6789149501329412243482) (lf 48933166948361) (lf 48933166948361)) (lf 811091) (lf 1116991672963498036))) (node (node (node (lf 1351813) (lf 819738699360550936) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 1008916276150272072) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 891820485338775620) (lf 186922681647172) (lf 186922681647172)) (lf 3326221)) (node (node (lf 5435957257) (lf 954848891365916700) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023607) (lf 125352782151780) (lf 66524816023607) (lf 66524816023607)) (lf 105784551419033653416149022) (lf 3375437)) (node (node (lf 48932092911641) (lf 900818889976905780) (lf 48932092911641) (lf 48932092911641)) (node (lf 125908377182403) (lf 7305676342096147333132) (lf 125908377182403) (lf 125908377182403)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 15235080355) (lf 954875276826345536) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 828750299346173984) (lf 58829979623499) (lf 58829979623499)) (lf 2007253) (lf 123151745286155))) (node (node (node (lf 10268778629) (lf 7896107267041817853976) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 9150611993433217990732) (lf 16040452267) (lf 16040452267)) (lf 122609976533143) (lf 3293467)) (node (node (lf 10403111059) (lf 9150404810258172526636) (lf 10403111059) (lf 10403111059)) (node (lf 12684976283) (lf 134701986283568) (lf 12684976283) (lf 12684976283)) (lf 15101313244) (lf 3178841)) (node (node (lf 85772310036618) (lf 9150620987438333214772) (lf 85772310036618) (lf 85772310036618)) (node (lf 1630279) (lf 891789697939456012) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 1026906483658555403)) (node (node (lf 12148056197) (lf 116556688949312) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849485) (lf 8781532974780047196196) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943) (lf 1080976068271767563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989262411497483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 1117015860944044096) (lf 11208532105) (lf 11208532105)) (node (lf 14966972615) (lf 7453367404769078444074) (lf 14966972615) (lf 14966972615)) (lf 134156258083004)) (node (node (lf 81000834017446539126980612) (lf 83571340165144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1080980467258097748) (lf 12282388643) (lf 12282388643)) (lf 53332287332377) (lf 3506477)) (node (node (lf 810733705035399300) (lf 94566456442924) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362477601) (lf 891787498916200456) (lf 4362477601) (lf 4362477601)) (lf 1603338648727339044) (lf 3359079)) (node (node (lf 6375596059) (lf 8855337975369133785142) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 828744801788035094) (lf 48933166964805) (lf 48933166964805)) (lf 62129856913457) (lf 94566456066059))) (node (node (node (lf 2483101701) (lf 9150287705672744402968) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 9150503904843137646664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 101162049798200) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 1433739) (lf 9150404801462079504412) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 126452293746778) (lf 135802505339063) (lf 135802505339063)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 963853893275631750) (lf 954862082686713908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55530505150531) (lf 7305631306099873546252) (lf 55530505150531) (lf 55530505150531)) (lf 108203214755541699262988326) (lf 3424627)) (node (node (lf 123705863905425) (lf 9150666024534118629430) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 738678305187987488) (lf 57729796874249) (lf 57729796874249)) (lf 2007267) (lf 1008906378532012043))) (node (node (node (lf 188423) (lf 918817891968090136) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 1035937873914544200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269653364932) (lf 108857557385286) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293455)) (node (node (lf 10805715085) (lf 1008892085552283676) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119897) (lf 1117019159881777254) (lf 66524279119897) (lf 66524279119897)) (lf 123160269340878) (lf 3178833)) (node (node (lf 10805780631) (lf 7896161325630509187124) (lf 10805780631) (lf 10805780631)) (node (lf 125908377215173) (lf 765688909446594572) (lf 125908377215173) (lf 125908377215173)) (lf 62129454243913) (lf 83567178874891)) (node (node (lf 1351717) (lf 1035940071326974016) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 891800694129475616) (lf 113263389532298) (lf 113263389532298)) (lf 8121147479) (lf 131948912050183))) (node (node (node (lf 13490069641) (lf 8265060162915189489688) (lf 13490069641) (lf 13490069641)) (node (lf 62126769446957) (lf 112158642618444) (lf 62126769446957) (lf 62126769446957)) (lf 999917328870719638) (lf 3490077)) (node (node (lf 14161240211) (lf 963864884029161516) (lf 14161240211) (lf 14161240211)) (node (lf 12013887643) (lf 675614717875765256) (lf 12013887643) (lf 12013887643)) (lf 15101296800) (lf 3359067)) (node (node (lf 1279039888305635340) (lf 9150666023434607001652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217785703672605851654) (lf 8191264172823892541452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 810742494416699403)) (node (node (lf 8412526040113556504708) (lf 1035945568885194816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 909817290588504100) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147481) (lf 1080980466318344203)))) (node (node (node (node (lf 1335429) (lf 131948912394251) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 1080989262411497536) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192783) (lf 8191264189316566958122) (lf 62128917192783) (lf 62128917192783)) (lf 1040497)) (node (node (lf 7527046280383705464964) (lf 8855446045267516456984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112869924) (lf 1117010363385856086) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 66526963769417) (lf 3244337)) (node (node (lf 954862087519223940) (lf 1116987273641803820) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 5033746499) (lf 999873890375893000) (lf 5033746499) (lf 5033746499)) (lf 130307497435301) (lf 3228009)) (node (node (lf 1318945) (lf 9150539923744552026166) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 891795195497594902) (lf 44535120453641) (lf 44535120453641)) (lf 132507192107185) (lf 918833285130780683))) (node (node (node (lf 4630814725) (lf 9150359763266782461976) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 954873080621727816) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 882809985938522174) (lf 14430150867) (lf 14430150867)) (lf 3227913)) (node (node (lf 927837190414745734) (lf 1035913683047809052) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 9076653869361651925142) (lf 136347898544218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3342661)) (node (node (lf 1253401) (lf 1026919677798383668) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 6272631652368769122316) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941383) (lf 3408249)) (node (node (lf 123156108116112) (lf 963880277192015936) (lf 123156108116112) (lf 123156108116112)) (node (lf 110514274869385) (lf 747685504442744864) (lf 110514274869385) (lf 110514274869385)) (lf 2023635) (lf 109960223064128))) (node (node (node (lf 1237127) (lf 1008889885857677336) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1117002667207360584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 111056580640842) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 11879587985) (lf 9150666010240467468316) (lf 11879587985) (lf 11879587985)) (node (lf 136901614297269) (lf 1117024657439916144) (lf 136901614297269) (lf 136901614297269)) (lf 14967029966) (lf 3375445)) (node (node (lf 10805780617) (lf 1035926877187555380) (lf 10805780617) (lf 10805780617)) (node (lf 125907840311429) (lf 7453313345080875483148) (lf 125907840311429) (lf 125907840311429)) (lf 13282196226605860028488) (lf 1026904284635267083)) (node (node (lf 11611185315) (lf 963886874261880896) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1071944679627227168) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 136348770959424))) (node (node (node (lf 106507) (lf 918817895323631640) (lf 106507) (lf 106507)) (node (lf 16174686383) (lf 8412679184486756958292) (lf 16174686383) (lf 16174686383)) (lf 53332287348821) (lf 3277089)) (node (node (lf 12147990675) (lf 1116987273641459756) (lf 12147990675) (lf 12147990675)) (node (lf 103366039781530) (lf 738665111585325064) (lf 103366039781530) (lf 103366039781530)) (lf 6778806339) (lf 3490139)) (node (node (lf 88521223397517) (lf 918834384642506806) (lf 88521223397517) (lf 88521223397517)) (node (lf 118211393167559) (lf 5903651740395191353366) (lf 118211393167559) (lf 118211393167559)) (lf 69826438324327) (lf 900814492534374444)) (node (node (lf 1324114369164140550) (lf 117656200593472) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1695823) (lf 7010591501604692099110) (lf 1695823) (lf 1695823)) (lf 13872496543862660726840) (lf 117656200593419))))))
set_option maxRecDepth 524288 in
private def p20665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3619083908e97071c0fb47498c7e01aa12dc6370d49095e12d861304ad06260c4809a8e8309cc05f473b8c7e198a39cc32106cd1cde190836884f309ec316827884ab0c9c19285c884a7095412942c38be20af215dc2bb0b820b0a036c05500d918c602d863083cb04240f24733819e339a398c0d318dd1cbe0c68ce0824f0634093472d80fe3392393c3b5192101ae02a806a80d301540344169810205a20fdc05903f5025e03f809682d702040b5437780b60dda049c07f01250dd602d837486f3016c1bc41ff80b207fa096c057025904a602b81288257015c095409580fe0252300c5cb0c011c7e3a087368e1f1d0438746d18e9a1b42384c73b0e3d1bc639d86f08d6f1d2466346af8d6e1aba34cc6b70d3119e635b86788dff1c2437f46e78e121b9a36ac7090da91b3638486cc8cef1c2433b47218e621c9a38dc7310e351b4e39886d28e231cc438846378e9e18da38bc74f0e411c1e3a787168d6b1ad438346f58d6a1bd236ec6b50db91afe35a86be8e0b1c1439746f38e5a1bca33fc72d0cfd1aee3a586ba8d071d2c34145b58e7216d231bc7330b69005e31b80168c0b17a43024c9d811632a2135c08b04d5181e2e586068a47013c64e40a3810e028a04fc087013d0f662e6852287ab02341ea4211811a0f62030c061042108de04582368717018c1c5413b80be04ea09ec05f027901ee02e807a813b021c04e409b810e026a050c087014104e602f8138826f017c09b45218b9a1482294c5cd0a5114962e685248a4f173429344578b9e115a155c5d1055503de04480f682df02240b7438d80c60e321c7c063071d0e2603183889a1f179c6574c858ba23212640c329190131960308c649a1b105c26e425384a6185a685c14d03591a2e02f81570d1501b627583b500d93426073813580be04d2683c2471a0b1aac34ac7310d29340e2b786168c0317a43004abb8ae60fca1c8c0630721281e55d8a069a0300bc1b54cff8c5a06c267ec03106d533ee5588623140133e61c1847a99ef09bc2c841fd80b207f267ac621118d33ce11c8cbc99e309fc05f4cef8b3210b2676c6c10c7533ae0458263017d0f5e04683d699d3037c05f4283850602fa666c0b5038102be0578ccd02510f6e04683da99cf0eac215406d80da333c0d84ce5806a025a671c6d70859194605786510e9218ec0354ce180aa050409446598cb202ba23ec4e908f9337e31f86da9577188c55d4cc78ca202ba39ac74d0e6a16d2033c05500cd331631f869e8d1b032c331c05500d9019e01b8066824f05040658055024e1c1434681fb0022001c662412780aa190c33181268cd702bc66381b08ca7197c3354633802e02bc32986328d1f1c143474cdd84d2164235ec73b0d791b2e35a86ca88fb02bc218847d0ca1336e13485a099b318fc3244233810608ca66bc65f0cf9335636e86b50c9d193634787050c991b2630f8a2e849f021c06c824f0d9118e631c86e68df31d3437c4ac58c5e2b1232bc657015d1b863a686e095b718b456d4cd38c522b7265ec0d7197918d606a863499a318a448046898e761a22667c67d0c7f1cec31f4ccb945a18745174c8d80863232323c74b0c8d1a6e34d827a8d93012c04d4685818e090413d4635810e010404d46318d0a1a3431886350c761b2466546558caa02ba665cccb00d51b1639d86c4824f019c00281268d3b191c3a5869c8cbf1cec32f4ccd8cbe1cec32a46a18c6a1a82665c00906ed32f604381831979196e3a4865a997f02bc65f863a8cdb1cb43364cc199821a12664c183037119a63a586688d831d2436046538e96194a663ccbf0cf51a2e07381348cc31984396868a998b049c0338cc38cb633063a4863a98ff023463f47238e9a1c8a34dc0af0d3632fe3a48650997b012404d4cbb882e137a65cc41709dd1d162e78351097e115a302c5cf0c09073e0e681cf0b9118e631c8744996f04c416046a78e9a1a9a65ac1c700651ac63a786b0996710e422642b1824a0ac239bc7370b691bde33a86e38e821b8a339c6f70e9e19ca301c5cb0c051b7e36f8cb18e9e1bda657c5cb0c011bae3a786ea995b19d4354c7410d5132ae016802f0a1932a60e9826f046d09ae1358236994f1734290861108ad32962408ca3886e112a650c01d005e0d9264fc2fb05fe022c0e2826d046d327615380eb022d31be201859d18dd0f4e19483d299370234208832907b532660ab8b1781ce045a58acb1516360e7458b4b1599222c741d08b14992f09ec34287490d35325618282fe9927105c23784d699230ecc1cd8b18991f018c1c585ed0711323602e80db02be01ea645c009000a0004201839b08be0dd40948c898d8e321e3968660990b0c0c14782aa990702e405d8032838f071c0e485c89903018c208838898ff104c1ed4c7d8b4216a41348c7b883602fa63cc4bb07f131de2de85c308f131be0048001073a0dd4637842c8c0f179c303442f880210ba381c7490e0531d60ab80e7023131ce25d83fc8c13172c3044c71885631be360847d8e921b5a0f2c0fb03ca00ca1e9c08d08220f4a23bc47d0b7e11da0fac5d103e214a20f3c1f503ce00ca636c4c30c2d1c363a6870c98d712ec30b4c69879e12d22dcc5bf0b720b9430240f781ee05ba633c441088600ca632c1cb04d60842214c4c7087612ba211c423085229aa1ddc3710775) (ReplayFast.packedGroup 6 0x1ddc041872b0d321e8428982468f4315a43d387a91aa61c9438784fd0ad61e7c28a87290dfe1844040808506660cfc3d087a508ad38562df8cae8f63187c3d847a5886a12d43d2418981ae0622318c5c70581001e00386309c27013c08f4e11867e3662707c5e10bae177456b4e0181be13d2636c5f10bde0e3258acc6d1629092e17f824b193d211e423893305ae2152423c2d505b2211a393cc6d163a1c9c5904c6d9c0231b2706c469197537a61da84eb086134fe06a8d3e9b5f010c0738159023134f62e4825504d7142c01941cb839609aa664c0d719910d0e01f83a90a260d0a3a4c4bd061a36ba2c5c021064637a41468748856b039c15a8d3c8b13162405e858a809b013404d4d5d874e0f9401e80c908060c6c6ae88290d861b1435d86db0682125c2154d5d874e0f9401e80c9090a122c1a08d5d085514ce29981fc9c1710e42254b4980fe02145a44e09833611840944e07855e049a702c241012d37fe37486af054937f66fe8e011bfd380e0ed82a519f2146a700c3a3074a0e7c6304dff9bfa018c6364dfd80c6017458a8b1900c6017458a8b2100c6017458a839b163936be2b6861698db31b41da83b718b931b662b83b918b118e631c85fe80171b1c3628c870caa002c09448198a060f622a6c5c30b7a11ea05dc5d118d900962a685bd0a91005605d802500291eb60c98dae8f231e443d681db103135160ed851a802b15ac1ea4007802a001c6a24dfb8ad214826fcc4fb0a2937de31d86c106e9351e6a380949beb18ac21642e58bd60b943014df39736361a662ccc504f50bae17586089be31a9c1504c6d861631b26f7c5030a9537b632086c7073e0dd400480688c6318c40fe41d58b86171c0ea482b860a0bea414c31b072e0dd23a4c11d022e130422b468f88561d2436d466f8082035403d466d99060e2a326c83710560b544144233816a02cc2c8416987da024e19183d4802308f40498169000a004432640938cde19b4347864b0466001c0494deb860e31b2096c19301ca04b26f4c445066217226f3c157026d379602883c906cd1d1e39086fc8ce70f342b045118d4a1abc31b87470a2217fa0bbc67302ed1bde04886f69bc710fc6f0c5f10b91377e2f582e30c05377619e8dc189fa14522d6c5f108f116ae2d585ad1b81376e19d855d0a293766024809e9baf140c2904dd58be211d21adc4c9095d0d261a4835b00651bde0bd86f7089d340600e8d009ba701340514d6f89fa145c5cdcd6f0e292cb62c885a696532e6c59683df16512e6e1f083e3173535a61998d689b9712ec6e548138c3a204a6e8c33f0b6b16d46e7c6e70895372e2b58dca9b9b145c67cc7110d551c1614582a08caf17b467c45838b061c1432b4dcb811a021c1fc4dc989fa145a6e3c3cf095d0ac62f282b09b8b10dc242844c9b870f3c2b24dc1889a36fe1508dbd8d5e1ba2412c7df0c4620926ddc7110a2936e601a806919b21cb26dbc6290c3a1f8a6dac5e90c0536ce026809e83a307440e985c89b6317240e982fe9b5f03940574dad833a19526d5c419071d36a6022807a9b4f0cf462a4da58c3a18a45144da39b3e368c30f86231461368e56f862d1469368654c862313d9367e312861d0c5228ca6cec4bd09dd366e1bd80329b3313f428c4d9798ca08a26cac03507c20252326c23d0c992e761da83ab17391936049864d0465364e0c980e502d1363601d8d8c9b23099c18940af80ae02ba6c7c5090bde17221bbc40d0a5a0dda6c6c3e10482025c34e827a9b17105c1c74d79882235e26c4c25101b2027a6c3c4fb0a2d361621b847f0899360e383870a9b0312e430b4d7f8972115a090c5eb0c05046e090801d023535f62e185209af709b41894d7986520e2a6bbc2e90c1135d615185b10a311b3e2b485a886db1b3c1f4436386c600841b64d73809a0fb419183649ae332bc2de83d89adf1abc14f4d6d851e0bfa6b5c6e10e1a14542d7844a896f133425b4d698dc6112a6b3c7170d2135961ae8526857f17c409882be9ac701e41e546cf8e2e1b3a6b0c5f1026211e2653c357194d357e28380329abb1aec36c42838a0e1414019427d84fa0a0a6adc3050c2d35660da80be9aaf1a641234d55838a08da6a9c0850106207627e85648fa71f4c311881c9aa3067c27b4d4f887212d26a6c08701ae02fa6a5c04d013935261eb83db064631ca6a3c6470d8535161bb8ced00d5350e01c80cd076201aa6a0cb7b0a662db269fc041013934f60ad81349a77032401e83e5012d14fe01780eb01da0e4429cc5390a7e172269cc6130b4134de26086169a6b039c237813686570cb419585c89a670c2c1554cc1998207f2698c25506c934be2b585a09a5b10fc22b4d2b8df612ba0fdcc7d09dd019e0e18067198207ea694c28d0555349e20b83909a4b101435b4d23806a0eac1f280691a43336404a4d1f809e039c154815b022d346618983071a3133260ab8cc880bf017c05f4d1d89f6146268dc4070d6d346614a82fe9a2f10fc3a24d1589d610aa689c31b06e904f6073813c98f7014c1b2466184e631ea0ffc66103fd34463318cdf0855339e1da84eb0cc6333c0d64ce587ca0252671c53116f1338627581ac99af02cc1894cc78a3e185a654c32106c9325e01883669923172c30b4c6f89ca11740d68cd70251165e2978597192e07f23a7c6b719c5)) (q (ReplayFast.packedGroup 6 0x3292364c6c90c462b6a364c6c914551f9e3f387f58c462b123f3c7e714251fce16286028fdb0b1c38247e78c4228ba3ecc7d90c3e18b44a447d992f2188c4a247d18c3a18944bc47c3850201f23d8cac90c4628523d4c85b06e2218a3d2c1a710c11e5e65682a48f2737fc228478f8c5e1e364f7878b8c3a27b23c4c61d14451e16317862112911e0e074811e88ff124c24a847f14851e06249847f10dd1dee544861d15151cb630e88dc8d4718744b54697928e1a4630e89488d1f033c3474619832231ba29fc0cf19cd01b6067806c896f033c6f444b3882a0f6a1bbc0cf1bd90c5e02c8dac84c7032c6854251883214fa126c03b1c0902ae2e78de28153032467240a5887612da03ec56b0b5101160648d22803315446c3401581861cb2006c56d0ad6003405a809f00420842006c56b07ad001e3c28081010a01fc041800d008a00545bb8b511666001c17a8b650c322082003c045010201fc04280151666020c5a8800d16ee1e7c2b6856903962d2400380bd046e071417a8b4316ca0064042807f0b0a10645bc87d30a622db200ccb7b0c36206c0ed8796800f011400a800700fe01140418085002a2d442b681cb0ad20204599879f016608dc0e282f516860a14131400780fe02145b9800716da018c03f8083010a2d4400c8ceb0b4d001e03f8083010a2d442b681cb06de2d24042807f000e2bcc02e80191a8200943e9401980fe02140418b5100fa1ea2003c0a50156021403f839f19c6001a00ac79f0f0a0034054878307ba18440408085062e00543c785750fda1bf440182111a9e0c8c19784570fed00563cf8785001a0c5c022878307ba01fc0418569002a02d400c83d500620084191832903ee2d345a78b3f16a60e541288077078900562b4879f0f0a003418b80450f060f7430880a5001e000c03f8083049a1a4400a841508222d4c5ac8b4f0d2e2cfc259837715e11a5e03f808316a602045988b5502fa2cd427984e90f16076c4054377873e01ac31d86c106ee2d5a00ac045010601fc3cf878307ba00343c283170d222d5400a856900fa0f540188021064602fc0fb8b4d167e09fc03f808316ae169c2898273103618645a5469187ae02f411b803104210936126804500fe020c0408b310a9303a40b744b3843e169a1f3c2230b4d09463f381db0f0109363cf8785001a0c5c0e580a90f060f7412880bd04de0f54194824c84a3072c3c183dd046e00c41ea8415082209362b48085010600943e9824d0e561a643c486230f6109362808564808b1e7c3c2800d0c2212cc12880d709e601143e8880e808b094430880d709e60364054824d010a01fc0418569008a307c60d8bc309d21e2c3c9880a808b02cc0e58237038a0112128c0a9049a1e0c1ee8dd8849b1e0c05280ab010a01fc04182390ae215b4128824d102e307c60a8d530e5209ec36a86a307d20f9c36e833b0862138c60e44b38f3e1e14006878307ba12cc05a83d689671e0c1ee8dd9062f02a43c1856d0096203c042807f0ada15c440b8d530e521b541f384e70f8502a63c18611010a01fc041881f0f1a15a440a81db048e1a4434b8cb10daa0fa4199833f0fea012c4068457087e1e92025c61109dd006605980b5046e00c41ea400d8f0a1e7c040808500fe020c262800d103e1e342b4881503b6091c3488cb109662002006c79f0f0a13143c183dd0102021403f80830f861f643f9800d17622d4400c804b0302028a00cc085010601fc5a885690f0613143e183dd00fa2f8c05480d91b12308460d8db30032010460b8b030756144c3f383c504fe105c05f40a9898a1f0c0428083182a01fc5a880a50152152406b80d518362f0c5818c1d062e053403645498106021403f8b5101022ec43c183dd03020282006c7f30f3e1e143ec84c50f86072c00680b3046e071414280458ad20204042807f008a2ccc5a182f504c71dec06d8228808b0354114400d8f3e1e1426287c303961fcc3ec8569001a021403f87fd1692098c5ad8d57038a07dc11b8b79008a014c1378af316d22dec6a1852f1981098e03f808503962d242cf826316f22dec11b852f0046074c3e98ceb082e15226abc07d045201742d38b3988361ea613780be8ef7021403f8b6516b62ce418a87a90ef51ff60e5878307ba027c00f8041009608dc13182288fe71e7c3c183dd0fdf104c1eb47ed810a01fc04186950da61c8412383e90aca075c19984f90a491fae68787d28fb3208431187d88fa3188441047c3810202142b8856d102e354c39486ff0966200a3c6c81f0ada1e323d8c07f01061dec3c387d08f53076c3e847a5810a1ff421488008f1301fc041879710361e1e0ed82468f0b187c31687e08f071e0c2b4856f0f121fba3c1c7830fd615ac40b861f10351e0e03f80830f0a1e1c3c1856b103e1e3c3c9cd5303b6355c39547838f0e01fc041878303b61fb41238d671aa51e1e2b685730fdd1e163c387850ae61e2631687c28f0f020c03f81db048e1a4438b8d530c5a1f523c2c7a50f021e0c3c68d530e4a1ca437186ff0f0a18943c947858f121e1430087871b8a1d4617587508f1302040428745086a12d43c447a58f4a187c3cb85730fe51e962ad807f0106076c12386930d521c3c28b85b105451e7e3cf87b10f551e866ea868a8f3f1ea42b487a71aa61ca436a808500fe15ac3cf83e90ada) (q (ReplayFast.packedGroup 6 0x14a24d4c2d5130124ae49e82cf125524a6545849f147d212e4f1849f1379211e423894d10e60b4c4e5484390a6210c42282cf109521be4ac8937059e24a2410cdad135111fe540847f104221ba544ce1705f12a065448e1d15012a2653e8a89091a28ea70ec483093229026f9c089005209b2429c84f10a637ca540ca4d09022a8a437ca81090e28f2251c37d00490bf617d82fd0116385a244c4a30912127c4374e1b82da09b270cce19092212945204e1990e212344454e1785360a740194e058bb2175c4c1485385aa0b1c16988529be726441648868909f0b2c16b82d5109d26a64d482c7142d37b617c8c9d0b9137a62e6829b0a0e17226f1c5ef0412140c2a342a18b660a826d6c2cb05aa261a6cec54b0a8e356e20c8388966b17342b78dea959f10ec59a4a77959e0cfc53b4d3d80660a6c69e4b7382fa05ba599c04901350aee2b68d5a8417082c18882ba801b00345b983d7082a2ccc6c4c6110b412cce0068b73166608425b9c56b097e2dcc1ed8b33865e2cca6a0c35d08ad31be26684c9154509b617f82fb04da08da625ccb10851306614a80aa97df12e42774bed87660eb41d08c4a97d71aa41514be98a0e078c1ec4be78ad2375a4b2c9dd012224024a8c33308ad0fbe2f685c8831333746cc400d87de25944a8800d0ad6062440543ef92ca15ac1f74b6b8ad216824b2c3d7001a35045b9495f8b960a542f585c892a300343c548e586260be2463c28b1ba122ee37b8dc0907f10dc19e8ddd0def373c38944e788721bda1e6c2d3107d0d6e3138629141d003645d861109de0032198ccf116a500363f388bb0ad6084419883d7082a326c36f88c70ada02f40188237004215a40fb8323001a0f34273835b0c46188440a8a1111f627542bf81db067e2fba1adc35b0e1618844b288e512a231bc19f8e11183208fc5b544e78ad6084419883d7082a326c463856d006200842b481f706461e1440a856b0ada36240ed84e714da2b0c19f8be717de14b45f644e78c5e277419f8beb09ce2fa245dcd9d0b9622ec4af84bb1ab6062245dcd9d0b9636b44af8deb11750d6e658871706b5376652f8621149936766d686df1b3a2d526dfcad10c4628826b5c33f1ad536ce03c83c883132dcc0c483d69b5b05c45b983db17c700bc5f14d89920218bc48d4d85812205ea6b3c23705f1259e06b809a83132dcc0c4495f96e60f5a2b2ccdb0ac906261ed8d49097613cc648802103110d6e5d8895f06b6259a6afc62911ea27944f3898103b6154c14582cb1be5355e16286089a871a5439082490ac209d42bb85a69a83012c4054d23951e188c4f2481d846220724ecc62313b1342e6df845099eb2d6c6cc4cf18c5227725accb590e2533ae10e85a899cf0a2c2f1863699cb15544b7435f8a520f641af8d5e99c70a2c14f4cdd99f20a9266dccdb0b51334e66e85a899a30a5446ec5ef058122ee46e8cf511752376311862f11b9332e33b8728998336fc6e24cad850a33c25b2cb65129131be4b5857f12cd308614582c7053d307e14582c703b60a7a5cdc33f03b613ec14582c71736146260ec5f50f15306e1658b9b1c21305e2fa8b02982b25d431189429233249431089188427206401282130b4d2f8e010811e978718746684bb18a0215fc2b04b7b81220fa25bcc6af05452dde0ed88e985160a8a472c8e90c4223924a8c9550c4225424b2c96d0c4225925b9c4150b411cb6313872c96d333e41514b5596aa206e314881a96b71c4c38a86af0dce2d6c1514b658afe25025adc5b3089d2d66373845096af175c4ff4b5591c6188c4624b5393b6188c53d4b519a7e09825a7c2810b512bc61e080470791159620a859087df159418283ef060a2bc21f7c3ef169d10a6506842913fd2d3e140825c969b18bc31087e08f431e8423b4b4b816a0f6a5a4c1a9034a22625a1c08d18ce115c1918b3f820200ca59ac4cd095d1e963d288bc906706a44194b338646115a598c0e9022d1efe6fe87be95e3185c2e584ef0dbd1e3e3c786230c3a282a3c7ca0d0c522afa2b2c565060a202c25d8c910f171e3c311878a8f1f27bc3148a988ef71e3c3bd462b8c5618b4314862f158d18ae31586270c4a2852315ca310c56285a2b2c30504622bc42b28b15897613ba581cccb0c46334a2b2c7e70aca1b7e36f87258c4e18a430e8a188dbf1b7c311862f15951b7e51a8621142d15961e686010dbe188c3178ab1154a10e46878ac30a0217842b287250e3e0a2c6ef89aa8dbf1ff421b86df1432280426684af0dfa1c84687856714211b7e31086df14192bc63c284bb19222b6e56d86918c521a4256dc97b0c46251a351cadb0c4e1a8a56dc9690c5e251a564c02f00420472562c13108ed2b062278a978dce1c4a54ac5c30b7a11d2519c3330a4125e6077816e8dbf10a436f8d84918f179c2a24781892e1e02410c489093e28e21adc43906b5207e22385c88e4f2c54393444b8872353c36f844a90371874463474f81a61d3a40bc5cb1b4504f609e8164902b2054311862f158120565118621141d203e40789ef0c3e27aa407c6230c5a2a5a405c80b101b188c3178a8a9017278c31089ee9007277c3118a8290032a5431189e88acf14042bf85668f632004316862f0f61200640086210c3e2852400ca330c5628623fec9ff0c4227ca3c2c78512d6188c49e47f7867a) (ReplayFast.packedGroup 6 0xc46c982110ce22fe45fb86dd01920f842174a199c82096a440c8811b45281e18389f982fa0bea440c88113b3377c4e9c25b097a38ec4a3c17d09ed1b8e4a381db0dc5251e4a381db11fd241e48381db12a526ce190838c859b214c166492f845a36a411342cd9086251c166892e9357044c04c495f8e7e17fa225c439086e2a7204cc0990bea2c0c2258295051e16ec144809909fa26cc3148d9f1226257c4e98439135623ac4bf81db1431274e47c898513a6076c60d495f9276249c49a84390bb23742225c0990bea2c0c04c86290132112c30e89008897257c04c89b313b2096c2fa830715b6392c22549d98c5217444898307089717d430e878f089627724d9cc1d013126ae27e851092eb0a2c71b495f9b3e02624aacd7b05552486314862511f9231e21c843713e11bde312862913d5026604c88810dee231a484c33f1c911bde2dd8913052a0a3c6d08adb0dee1e3c44481db0e3e0cfc5a946f7923e29d455c89b3145a0cfc37b48c7813222046d146f7983e36f470540bb94ba188c4e440998132180458188c7013202ec30083070ded15d62ba86168def1bdc3c7844b0c46276a463c0990c021e2a05dc0990c0202ec444c8ff0dc7188c49240bb9b46096c2b589130176393c56d81db0dc5200652f87db8c46272a38fc8891c151b8e573825a85bf0b8c6da409981320b7c37146f7957e112c53d46e3860e1e2c3c78b0308962d4a2dcc1b309ed0b7e16f81670b7235dc50388010e3e1bdc21c84cd09621bec3718e0b067e276238fca77124225d470581db0dfb1b9437487110d5e35d237bc62313f116e612d8307097a32442ba8d770dee16e4401844b12be29922dcc4fd05be059c183843b0b72133437e844b09621bec3118ddf12fe1c7c49a46fd9bbe10ec31189ab126d16e621d84fd05be059c18385b9089627744848955134a377c4ce46f78dee1f6c55046f789fa1bdc37e8ddf086e177431189d3130a231c49d46f794d2245c5438963067e10dc0ed86f692bf188c4e847db8c4627c237ec62313c116e627e890d14c6394c1e78c690df61bf43878d9906660cec51f8d4307ca0f0464d8c5e85bf0c1c64f826d05fe38ec0e9895f0b72389c16f82aa813335a41838df304b612f472a8da30ad6244c05d8e4f01321e3c56d86230fb623fc4fe84cd15d205fc63e84f295d3076c6f98c9f18fa2ba272ac25b124a368c2b580bb12f6392e0ed8e4f04b6244c573c4bd1c962b9a727c56b18f200342098d4895cf0c1c64f8ae69c8312f427b4d699c9e096c7208caf0bd610e425e830709de13dc26282fb09be059c0bf841309620fd46b486fa9c830c1c12d84bd1c82203a729c1d703b6256c17482aa9ca302d426f4e4f84b60c1c25e8e411c9e188c3168abc9c9f2834726c61f1411392e0bf84f69c930cf451b49ab939e27a44c089df18d213f44d549a58bca269460f4b6983b62da46cc4e478bda1724135c50904d5390e2b5835107e514462ec85109c37142c101854a9b1f28d416988ac9af707840f780329a5717bc104850906fa152a625c17d193d2a2e1c183c084b7096c36f4a6d867e2d647084445888a363a51cccd50855286619f8e11152e382a288c28b059618dc2da85110e7a0a7c28985fe93571c7c37d4987850a169a4a8c6e10899244e2b58dea912736f42274815886a25423fac8970fcf0a2c1648cc088532a5c708425b9af6205430087f51c3610a43f38a3919f60f3c6ef8cfb04b6224c311843b13e5224e27e878519f6096c31189f3130e1334536425b84b628623fac6010226224c3fa88930c4604141478e1b08520c1c4518aa5101612144d548939516044c21481051c36284c14783071225222654b8d98885318843178c4b098234ac50689dd0fce24041e78e471292076c2148605058a2222214c6210c5e24044a481db08521bec4498ddf132534ae62584c1060e34aa625c62f0c42386c4058e43141a27744a487e712020cfc1e784fd03b614643008c4b0e15390e70d862f0c420c1c14781051c851bde37b8e109c370c1c2618d2b9c821ec2545c5e90c0529b638f8d2a93572ac4536844b1515096e558825b123525ae183802d1c35096e27e89ab154a096c4b5491393c627cc489848510bd096e0ed828b0876179412d8c2097d7105c01249a58516096a489ca0108962752449c28b17d5207648989a5103a224a38fc28b0bca1c7a723c105051e0c1c0898e429c8b13046964e4393ba2834517886b13de125c22548899a5a0ccc0c4460385d2180a264c4c909962222720c56b192138fe27e8562848f076c1238d05054936c66d8826c9c7b1a6438a4e3b860e0bea71cc1110696385a71bc1db1add1d1e35386668ac31d1c2b04e35889e2a5c6e04d878aaa361a40ec2c90e43076c67140178d6a005a225c3cf067e382c22586e502ce1c8440e82fe9c670cfc705851b952e146a718c33f117535ee6bd86de9c5f11e423d841709b535ee3d88d718ad235c4675cceb0c1128e64ea862314d922062e08cae90db220451c848b10d929066bd8a41090a21c2716c37118b938ae07981389c5311142e44d7b8902126c4454881890e128444042fb85fe35ec17d4e27803e00b408e4bb1879e2ec2712c41307a9329619c8ca49c470e0c1e44e1d8bde3872710c5691031387e2b485289c3b0e0c2a54dad803e00c41b24a8183e6)))) (q (q (ReplayFast.packedGroup 6 0x34de2e7830d1a6d0f6e1458d6e865f0cbc1ed4c9591fa00ca5f8c23519292bf657e83a317e1325e00f8c969c3701240514e198c52217a6a0c0db03752e2e25f8d40926324c40194a8988362e2a0d7c4e9035d008e01880290046007c1838a889c1f10fc2f8813108f532de25e816e813f130465b40418082027a705c43f1ac137ce25c8de780a2115a6e3c43b1b8d09e612080c70d121a7c13c4d2985b634a26f0c61d10d5376e2f68e1b070a00ca6ebc0c300d519660c780d10cb1374610482269b7b0cec28a4db18b6611926d4c03700d13686016811691c3187431288e09b1f03940944b81831e2e026bbc45f094d235601a8068917f15b42b58903012228da418c8d5106206ac45f4ce181a2338258bc043162d35d6021811c9173036c0e0441188220ca41c8482d917206ac0d4882c9173216c0d388b89a2b0e6c68a4d69864638926b2c6130b51350e0988164998b0334662806a99fb014c67e81f699df10042164cd380a607da1c2c509070a152a0fac56903e22fa40fa83d9064e014407d8032996f319c22b49ab80a626aa658c4ad175d32a60698cee8ca301543284c9187be0d0a414c40308be20a218fc409063e0dd2272c4e50322098a63cc3571bf531a62b483571bad0dde201837698c712ec27b4c5f897e390a62dc56f1ac90936063824c8b17039c6f343f7865e162a005c05700150fd61fb861107e9312e1d5803900d11eb604087ac9863286412d4c1b850207a41174bf7897213da5f2c04300f52ece18481e905552eb62908be90691185e1848616972b01441b24b8b84d233a25b2ccd30b4107ee2d4828503f50fee043808d07f511e6099847b135211e258fc5ef0412250e09982c0874b318c62d83a5163d24c648a8942856f0adc2e447df9262264c1658948825f04bc16047af84fe161c2d34763892a18743b187df05a61eba5a2c5ef0412367251ac9bb146a0b1c4bd409f81aa027a5a1c505069e1482574c61d092924ae063801090a7208449542cd859a214c3714931859e0b54498444b889621ba573c56906c22a02517ca290a0228ba55cc5410b912abe21c844e953f15a440c850304122a740f98ca890db188c4364a9d8bde152a425c5cd0ad2212a53bc0510239132e63784cb155d29a628389d882db00cc0b682fc94c70a543c84a4f8be238a240ece0f10390a7614e8483093226fa51fc61d0c5221aa50cc3070d91207e2f6881e940f022404582fe93b315a41ec49ab811a26aa4e9c2330b4502a601e80a881df03bc09a49ab864600ca2c8c137058109ce13985909353105c1c5412797ba2c845d381271825263623087ac92e70a346f0484b860e212a4b5c05f058112262448e1881e70b0407985c8928717c440f492987b21714155492387b21414283891f81fe00ca149c291052600ca48ac297053200ca29fc14d0a7d132e2658a9e912326342bf898a84872d944a141b5836a090a436c89110da24a2425c617097a1b7a3c8c5f1196d12563c884951b1e25ea3c8c86b146a0b5c4a4449585aa1e42249c495139627b42498a16892b212c24c84951385224652f8a9909262b2a436c499092a293a264c4c91122133444547818f0221b2447c897098e223a489c4bd192123f607580ed0b9120762ea8aa88d9312f430b4699860e312c15544b1912e126c52542438d3227b20dac6c909061b2424e885a82ff096c25e830704860a546f9881d0ad613dc27781b5096205fc136802318f922ae4e6848d13fd207612187ef9bbe368a3bfc77f0c5a188c455477f90ce187c4354717882e0f22364c9df092221621e8c3d118f11a664fe848510d1090e12d84bd060e090c2b5891309ee13bc2dd82fb02fe12c61fc83d19a920f4463f444b935217d4165886e853b26f424689de8487368c121829d0c46187c47e429d924618b448042438486180412d84bd13a6171c14d829d0222115c1a58c83085d090e30085750d92203c12d8307097a32bc27b84ef0b82179c0d984c51c76059c0bf84df017a104c18983f505f20ccc11887d903b63664385871519621c5c34c86af1c7e090c3bf881d089612c23bfc2770af615e4514477d83663902338c5ed0a8d164e447862310b515d612d84bd09ee0a3c503442f89be13ba04cc099085e1fbc14a8107122a247c04c842f0fde096c25e85c708ae041c48a85f513560a54176829b022207dc4278be503b61df414e830702e20e4c1a38c8307aa30c42ba859309ee30cc0be81830d1610045d98b63172a364c06483e10ce21b7421645758b9e12f42ba477d86a21df43bf8e388efb18a43be4881826a11ea3f7c42f0bea26ac04c85cf060e220448989150c3a18a4581878f120227743f781db079e2fdc64f817d14311fbe3f7800c923f17d4427861d0c522c0c4c98901139a0a2c2ae8e36922b10bc2fa89ab15b5241e27e8dda90870d443a28441097a13dc277818318fe0fd23bfcdfd0efd1e464a482d910991b8e2fa884305b20b44493442f935602642e7825b097a2204489842f0b8e0a242e0829b052a115c0838111066632bc0fb82ed059a2f943c88907168630c4371891f03b625ca371c3cf12c22da448a442f8132173c12d84bd060e10bc21f89d30be2251c6d8442f8132173c12d8881122625ac4d58a19036604dc4ec8adb0dc6096c2c984e1060e05c40c1817d193e09b45d68b451716) (q (ReplayFast.packedGroup 6 0x3252471c04706d5237e471861f11bd16662038598856f245415b4c8999122302439c459091229342458872948318442dc457b8af629021fcc4bb0b520fe406c804c9d2f0cfc5ac8e88948712244468a4309422a8a74ac5c10b8a151a026c3f9009a0fca0fdc6150c2607ea745c415012536f62aa84fb1b7939b62c584f69cbf3a542a74e0b9afe358c221811697172e2c2e18c5a9be70bac42c4deb887e115c7078deb1c151a76126869d0d0937ae19089a89baf10fc7078d810642115a6ddc2810d9d2d3e5a78d8e9973185465c4d8f8c02368a509c9a90a991efe03183c90f7d26464c9861d132107ae0ef81eb0065235e6508cee916b06e427b48b3887e35fa44fc39300d52276300878e8c9b180436f412b833204aa16bc64d05ae22d416c88b285af193416b82d3118918163028a1311ae069444e4835913e219c0d488349b1b132c55f4d8181fa042c01949b7831626da667c039199d32a62e78e6c819b0334331492b880e32a204cc50f013121960ca892a8b6f16dc4324d138806344a0ffc08d03fd2c5e0ac8b1691ab030c46a4d37806a375a1c2c5ed070920762fa881c99bb060c7454cb5887e37ca1fbc5f107ed05b6183816c931b102c4c640f3853203ca4b9c0c71b191a66147869880db0534036484f8ba225ca40ec5d310391b8e42786e2970f041c0b74adf809e32d24dbc0c51cbd23060c98d8e8c6309bc6aa4619828a186230dc5bf0c61160e0ce861b0b05084e2b485850702084a432c5bd0b8a214a088c111020209aa419c4fb0aa6120c4db46058c0a069c0d588c08c0b20cc43240ab8156181256ec56d1a6d2b5656a825a95b315bc1ae8b431bf6141c0888b3e95ab15cc6f549b7936e328a569c3cb0e9a0f2254fc9b70fed29f61a38456946b2a7c5f34a318b9e36024dbcdbb0dc925de1998be682b7056c63282f8925b26dc4a28977059e24b24dbca31131e0b544db4a31858e0b2c518457b8af62b542bf8ad88af715ec2be8ad28fbf1f7c51a4a4195ae2b7c2bc8adc947717b423d488f860a0982441c88f0b511e063c08a411476220c2478a7c964b12fc22b423b970e08ec59243ef8a060fba3a3c47b01ce2202159c12505650ad609287468033337400c427197762e340a08b0082b709c403040ab887e115c0288367005e0c9c190847b02b604d415a80aa9c9f076c38686a71c9e145a15ec2bd0a8d366e0c681ac99573a142868cab003e045a5ccc5ad1baa04cc6cd4b9196522e625c3c08f04762e1c1208b909d2b0cac1c44e93803e00b408c4dad816606e21afc02d006236b41af836881ff043c07f826a9d23035c0504ccf875e13962728ccf1cb137de73e84031bed38d619f8e349d1f135427a4cf799ee09cc17c4e8d86f617c421f85cf06b2245407e8791039e00ca745c0d718d7012404e47478592054c3a3870490a70cac1c6482190a620824b4c4cb159520864108968975b15ac6354b45887e11045a24a81975a2fa4141834915013a2619f85149d0f0e0c10480249d0b00bc01081169d07023420980be8d3701fc11e869a994f10fc5c546178ba2185a60dc2e71835304e2de85bf194d0abe60982af174d2dce0748b72857b17142de82bc8ae315c40f688189d03017459f4d2581a23492269c4e909a539fe1908388964700e41d58b229cfb0e7c59141ff882a07fa661ccc302512ae629d8ab8905720ac0e5830088fb064423e4e7b880e195272cc0cb029a01a270cc2190049002e00583749b8f324427b412b855e04aa6c9c02100f5344e1ca8d129987330c3314c918c2216a25c4c0cf0ca1037e20c839080bf037c02f45618b3a15820ffc269171104ae0ff812a8e9f0c7464845998b321d3a23ec40508f92e2602e80dd017d2c9e04186549647033c035465381a6167421841fd8a6207f21ebc41507ad0cbe209832e825b04b43298d9292a701c41e548499092254c16b82d313b5254e49a82d912a5246e3138e18923315b41408e58847f246430e8627123508ee591823f04762c9a591cb23047a2e22257c43b095d273e4f089cf1b8e277a73cc4c307e5212643e884905aa215a73bc1831ce539d6029836a9b73030c6dc4e738092047a677c051023d15861ef8cee84bf158412f4cd599aa10b2057c0af001639c600983749cdf253c311893290ab188c42a4c578752315a1f5c3eb1ad12dae2bb8b6a9cdb10fc1f74e6b841208b2226c43709061132733c56f1ccd39a60f88e209afb0d5c6be8d7e9ccf12fc1ae83fa9ccb0d5c69648138c4e204a2b0c01b0052158205bcdb7016d158614081f6895f0f3c2b084ae9cc710ec6734e618036009c08b40b79cc2209405b8cae9cc3377c41240b78b8202dc045808906260c0272fc173035919663658658802305cc0084d6d811602241818d6c86bf15bc1af4b4f8c262d3a72ecd7907f1396e140856d0b51396618481e904b136266c484ee9caf18944fd4e3d849238f428c4e558c1616a2729c61d13fd393e2d8829e99db33b418f4e4b915a392631188689c73183471c80be8d731b0435c4c7198e20c7a721c4fb19cd351e064831f07c2351a625c0cf189521be1f0868e8897112c437899f058e27b271dc5cd0b9e1cda71cc4d509dd172e2e586de9c6f01dc1e44e298c462ab2713c27f040a08b2451c60d0c1607ea447ca890b411326264888f114537b617b80f71bd9) (ReplayFast.packedGroup 6 0x8a2694c8fd023130a62818def06423672519c2850d9d111e2238478903335fc1a6844108861b2227cc4f914650b861708d9e8d9307cc0f180328a5320645f481f30065149664d83c086bf03b453b434d8a4a14a42e18c2886571414283860c85c30cac2b48725069a336c2d085a9016e2fa4540802f0d920b846eb81f106be34a45b28615083613ce5ae84f29baf0cac2b48725069a16a405b8cdb0d920b846be85cd1ac3286408d42e185c21d32364c285042602fa185c30b0d913526314896510350d361a6832b0e4a15a42d0854518f712e451ac41b09dd15162b480b70b520a1466d80be869b0cac6dd8725065617d44258d610bde2f9c2818209146a0d346ce8e210ad216a412785f10a06151463d8d4907f136064ad82d513dd083e2f78587041e151a6bdc0df0b4111e62f884789ad720c40d281a9113531ee2b48dfb18f60f621b0c0e7022e013c1b0400d9c4a00321b0c0b70a520f641b082829ac318743148d60942714145094d61945215644e646739a5e15ac33983f89ab3374c02080a101460f144c3802101bd0cae1958d4d8c521e226a1cdd300820f2a3a6cdb31ac61d3420b84191b110cae31485530656187451445659a5e15ac2b283f89a7b34bc62f86738aee19ca661cba304512b8e1a38ae2995b10646d945458b0a0e1c2a24c95992a169a188c311017d325672a8ab88c1b0454306450b897e142c22b834b18ad142e2208c568a13142c2848c5699233244277496b816e220e2b58b151106318a195c32b12d50d9e65a836711650cae6cf832b04120e0c7438cad0b0e02dc71b80be86570cac4b5c6290c3a3252195c5f506562b6c314896b058a367c3928e5b041232b4661861d13de27fc511890103b637fc2264ce9897a272c27b4cc389be2fba4b5cd9f041232b43d78d2b0bde02dc4b58ba31cd525ae0388077122a25aa656c58507020092195c2db065532564e6855d144530be20883c485c30b8403c8d43036e30bc1028a62985f02dc05f8a9d86fe36ca306c10300650af62f7826704d20af2097c299025d044605b8111185d0cae64281ef0606174414a80b70bde082416080e70c1a09ac1958a9c990725b416a8a2298ff039c160459181e61642617c2091c390b7620b80be83cb0c2414682dd03ca0aaa614c61108ad309e074811896bf200456ec61d0c52273230bc4bb0c2d12d656e825a82ef05dc25a4b05960a0c5457c4b5d816a06e21f1c3e316be0f841ef8b5c96bf309c1f28b5e87c72d8461783e3185131f6115822701ba01ea5a2c5c31689319e2e185c71cbd16e626085b89673036405042b5834a0ad202ec05d167124c602e893098bb01746eb4adf80ba2b7a0f5c05d03d5315e02e8d80856f017415b41fb80ba07ea088c05d0221220e02e888295b3017456c4ba380ba32b25ccc05d1d192dfe02e8e8284d701741354b3f80ba391a07fc05d01fd2bbe02e8b98935701744d5474180ba1d02576c05d1c710a0e02e8282813f017404f4ae580ba376a451c05d114507d602e81f4951301745444a8180ba2a020b6c05d02d9248e02e892295c7017459f429380ba0a4a48ac05d12292b8602e8d7a953f017470b42fd80ba0bf2527c05d1a790d2602e834894870174674427d80ba09f251ec05d1a99272e02e8d588cc3017433049c380ba31f20f2c05d03c9079e02e81e6817f017405f403380ba00ca4afc05d18cd1c66391871881f3174407c49558e92026248fcdc505a637fa30bc5730c2d24260ed8cf490e710dc2f084fb0b6920ae6b5895e8fd33764314862713851efe026809b004231fa336ca3d1212294207dc0fb0c1b01744aa460b90e6290a303c56b18e5150e0be81b88a7b01740438e730066319c1c5c34b16490d7e02e810f123d0bde0738136842f0c6c1a041cd867a13ec54f406388060dd202ecdfd00c601740e683c90fd1073631181cc839f13ec2a88514839b01743df40f986062eb2030c2f70b910046030805d00de080c00880870066073464081cf0c1618341f980f91a7d073e1018011010e14f42a18c94839b01740088087040e01cc1c380be8023081c039805d002202dc05f4011991a056410c820300de320c1c384170172081c104821b0a7a150c02e8c951b0203a430384f5039a11fc18981cb15de2b945708aed15c62dfc00841cd8c1e182c10b821904c101861df80470642085c02e866d149e073c1c580b9017a018401681cd06be2e1c189882a839f293c1df80470642085c02e89cb039e02e41018d80839f0c844e585431c760e2421f80fd039e02dc0194a4f877e011c71d832100f602c405a8c8f071614f41018c9493970da41b2856f103119b61df8047139601ec02383bf04020c84104866d1366111c4d48d6093970c841df80471c76017405880b5122a0e2c1c4820d0a7a24c24e4c39918ad034e62a8c5d072a3182057c0af139218944e540af8c5218b452d400f81a6293a005c0af001e002a527c0d1178900460628010881b10341bc4931949e24c24c6c0811319168e2b685a2972310ec4f04b2b82e205ba594cb2917222cac1f28ba2975715cc6394aab8c462aaa5c1ce1319de149a1f8c3f11a9503860db80e0970305246614b7f96fe064c0c6819917552dfe5bf818b032a2e0a5bfcb8116fd158606983a90ac12ce60458b389d3311744604a13942631da64ac05d0086))) (q (ReplayFast.packedGroup 6 0x35341498098834718744ee4017983a18a400b81a185a2378200bc0170f12128c2ec85ff0e7e1c346e0833311661c9200bc6291346189400b81a1058a1b8c16782d10212216448d886310b6068c6ed81f11909068e419833f01f2215a0d0c61d13fe128c70285ff0e7e1b8400b85f5089a1e2a087c13b174d01660878922807f174418540178bea2c0c00b89a30c3a18a4168886a802f005c2518b3f0c4e18a42fa834d1b4615a45a1838d007e01641818a30833b0dc45b5853480b31fa44f98e2d142100fe25185f505da30da00bc9a309462cfc1ae85ff0342068c0ec8add1a9a128c59f835d0bfe1cf437586b10e861c6c39f87230e1a187431286270c5237246e08907066a00fc00b88bd1449005e6a984fd00b2219c4fd87d70b020dc429b81f9002d01666a984fd022620bc02c80f913a101662c083710a6e01640fc80170ce6215a00bc12518be1194233843d0876067400b84d083b3128c1ae85ff0e7e1a9c314824309fa230c0ec89410592218a0ecc7430e360a840ec89328487286c46c893e83b30dc4121853483471cf4375873f0e1a189c31485f50fd20d6c42f89f314223704483812506e20ccc4ea8465086a2c920d0c35d0bfe1cfc38681a103460ccc6e08d4c834735fc22083c11a4e2fba0d0c7430e361cfc39186a70e1a189c314835d0bea18ac1ad885f13e61f3c3e68a111b9213f46e081250b0200fc69e89d5066e24f439681bd05921a8c2ea88fb03b202446ac8b3d165e06840d1813901c618ca49ec113054224f246cc50105410d361ab83cb069a088461b48c390b60b2449c45d59a7a17522c0c5010b020dcc29a42a18e7e1a9c39e82a119cd0cae62d8e67065522f607c89d6905f173c25c82ba8f4b230c0d588d889ff20bc5a487a5141d03ee14780fa849f13fc12742bd8a06284a132c2650579134e20284d28d37034445e41af81a206ba1afc45306bd0b26164870485eb0bd46f643f7805e0fda055c5e90155031e063869a96c7011c7404ad9873e37da469c1911a49134e0c884d2917b100c68a41af832206ba27fce6715b10cd619a84ff0a2920be45e882f0356234a5aec61d1a912cfe0848ae18bea0bb437184a3186d254639f843712a124662b68a308583046407482fa82130424149ce5b1b3d04ce5d981150b8e0e2c1494109821217d40f88e211b4504260848ae1051a17bc16d8209058235b409941099232367c392810d021225ac56e84a306c617d43c58d4d0932369a084c079079636cc1be810912d60daa578cb631afd24666cf8725167e03e457887251b3e03e459f84a312322d7456e4af1894617d4578861d0c521e2c6a68b0313fe277421b8e3098cb01f42c28ba296bb17d4314861d0f1635344d1886b13ba12642ec82d1105524661c183c10792246403b856b1b96270c58a4b3f8e4a35b4181828f1462040c0898bf705b2012a081c5d1087e32d40818b3e90a319cc4ee42d996ba137a167c2d9059e0b4443342d9931e0b644284ae185b6321418181e1051a0414222c54904d904ce64282f7051a17bc16d820905821744099844515c1317e0928db105612e465c889de96c70d1c3064b5193ea11344f240fb85ce0c0c07d4b0b82be13da101c20312bd144624184370a2124666808e230bda0e0c48c88e2840708d41014af18bea18a40da44a38bea128c6d14a7d86ae387a2d1c2810b4529b653e8c5693d30e0c57249cf8e921b7a48cc32511011756140856d0612246463281e916a1128e72d84a28a8b273c4f4435d8baa0d72251c4a30a8a29b42b48725097a28d62d08a3516c90d261a48dfa8a8b1514251872514da15a42d08b65083236cc119841b037213d2536c4a30c3a18a46a685531451149611989868947151425180b70a4a1c923d7c1070e8f17b41c18583887e1d1a101c20303a914963d78ce90b0a0e042d38e190791128e2928e690bea2d5431487250a4a151417085f5094603e41738af10b0606d430e8a6c95e30b9c181828f016e2fdc5ae82a917460bec0dc80f7192a01dc1144a6d92ca27745118303051e27bc19f84511d261ba413686791615160e05b83831c462a2c578896b04363404572440f881e160a251c0b7051e0c0c64282f9193e03a42c3820709462b8217cc313051e0c0c6428d5505f126d6010809a8a4b1a442a285251c42075c5f3833318d217d462f82cb0bf615666ec878a8a4b1a4462f82cb0ab214942a282e10bea18742fd86df1a922fdc6a18b6302c20bb23c9c04f03ed156660e86910ab20b2c29289b50bf618a430e879314460cfc4ee49b585961c1435686e7089a15142fd828b0596187468583330a262a2c55345598a4a156417085fb0c3a26bc4da8a6d13391566170861d11e2076c4d745258a8a15642924def91ea076c4f245258bea1e2c62f85f515b60b2c14587050d5a1b9c2268525066617ec68545258a8a149431a83c5070631ce3148e5298bf0b844d1c6290baf18744c945258a4a0fd22acc3510a4a317a1aec5d70bb2268a127c56906ba01f4639824f1c3d151656e85450ab23692585c16702f1151656e85451b3d0e861d08b0a8abb10fc1c58c568a8b15742b485a10b0a15126edc2cf05a221826ecc79315b5265631089948a8f0b2c2a34dd78166081c497455d8aba35322a3c2cf127d09ae1358546870f16141c380249b3b02d41434b5196a2) (q (ReplayFast.packedGroup 6 0xcf4537429d86760cf4530429188460a720f7c291190a07bc16042a7834e069450b4143974e050c61b429185f20a440f081ef07b60a9c03b837c854f1824153832d01620df60dc8bf6865b1744306895f068e0df419683c6855722840d4886885230aac14885c705f2111c25c8af1016222d2223c2ab0b82180c36f42f987b60be45f28c8d01ba371c21ec6091b45109e1ca8c4087330e741cc8c3e884318b43118a5c85830a3c16042f98c1232140f0828f1766368c17c827f045a375c0ad43db8c121b7a1e8c0bd1b390ec60b782fa875f35ac43143ab817e0e041e4437d868e0dec1e3432d86fa0cb42f985c8873f132c4b48d8d098e2ab20a1c14317b90d9e017844686bb22cc190836686b71a2c23d4353996e13da157c353055e0ee41d683b3161d0d4e1578353075e0e9c58e435396260ed4629433788ae1844293431b974a2e7457a42af86360abc1d483ab16410abe58d83b118c10a7652d8a37084e2932093cc49055e049a12fc29d13310546305848904bd051e0a38c0902922e320a3c151028e2e3a19acb890ca2030c5b0432b865614bc2988c2c8657300c2968c0e82832f745908141174d0c6e62a8c51076e2c42185caff17f20e7c5f94309818a19aa168c02f00420462167c0b303750a7630f89968363032c0d84289882e39fa13ec61f14f5097e12f84a1090e223212fc8a1091e2a8a12ec33d16b23772109c42114f101662bd805883eb0cf428d87f683b30d5c40c41a19afe2fbc70683c0833b137c2c28bea81170f4458a40179346305c3148016805715ac12e401783421c9400b80f91b3d005e6cf81a10056005c251808b03ea329c109835303b217d4249819d0bb217d42ff873f0d4e10f2109c1f50bea212a0fac08b034215ac00b84a303ea084c12ec4bb18c62c540db87bf07a107d604581a1002e128c0848212811736ec0158b4f034215ac00b84a30bea022c3928c63162a06dc26a827d0b4a017412c81d70c3a353456d87df07b506866cf8629002e068408684a31ada07d412f41a19b3e18a4195825d0bb2128c2fa8289034218743c587df12921e3c6a489dd05161c1421c83cf0d561a94369863707d225dc51741a18946005c12e82891b6e0682144c5f50c3a1f7c18d425d8c520a22045c56d0116021c12e42898bea368c25182891b76097e30e85f50f16288c4ee878f087238d212ec25f04b90a26392802b0bea368c2b68b4f1461084e2fa862706b61a8c47d882112e906763138820805718a401541098366318a051c0cf00d100ae6cf82890e4a005c0ce80a3021207c40fa874d1c3e006c0158dcb06c906762fa861d0fbe06720d0c56917d22d0c62b419d85121c941958017094636ec05185d90bea068414e85ff0e7e1d0c353871b04260b3c39186e10ad20b440ce8337194a16c41458673126906764f3850103390b464de893305160cda109cbe71c420ccc0eb8558834315a43a68a3319b6084c6db80be81470a242b487251afa005c5f48b4318ae1f243e0848d05122b9c251832b0e4a36ec12780a30341068e2b481a2859f1c1449c428985123532165c9b507e90a2630e8289059627fc2fe8017094610dc1a688bb06162b72165c2d118390a266a682d10bb2128c31282cf002e0cac39282cb05a20a2430e85d909463074184873f0bfe120c4ff43098c3a13f438687231d122142144c6250bb2128c14482cf93d627ec19a848312a10a262ec84a305121cfc2ff845105390a26251870d1b92075c18486f90dc213f4251835d0e6a0a24155816118c613d426285451c6a0b3a1aec8c717210b46165810d002d0b2e00b84a30bea119c16882cb0a8e112c49c834d086e120c45d893306170ccc6b142d188ce0b441ae86ad0dce2d42168c4a308ce17d4168830b15b613f41458d6f0a2237ba168c6250bea2b6c27e82d10a22396c4fd44678bea119c1658ada85370c1414d44678e4a1764251846715ba1344185848d0bfe1cfc35385f50921134631284d10972173c2ec852509f2159415d8a1e8acb13f428a88150c6d13e62ec87150e221abc3a184f88a4b1764352873d09f31c142ff848d1271119e00b87250946119a268c4b90b9e0a2c15d894488cf17d42688d4d1b820ccc23344d18e2a1abc248c70515b5119e25c84f702be0f2a228c0791835113605a8ad2887b1c14351435386a6358a14dc29b046a0fe62a482fe86bb1c1449f434d891a20fa19bc6e1086e328c27c8734866b17fc2418e568657005c3be872485a3396c4f542cf889a274200bcc17134618a46f082cf0c52378431482d1002e1294248872509720cac7328adc865726fc1ab8d7f0b8637ec6cf42d18c52005c252849105a20a4c251861d1b3e2b743928bf70636044c0dc89ff0e8e149218dc61d0bea2b6c6a6897512010c2e49c88f712ea27d2167c017093a3072150ce5b1b45090e0d388fa83f306943d241d98ad2372c0d1c3f900fa34bc66d8285082a02fa00bc629002e175a01fc31b15b1005e60b8d9f0c5200fc570801703e2387c19981091b76068c25181d90c3a206c2b289651ba62df20ecc5d90bea1dec48d82d10c7211420d1cdbb03e22b9c19580a30946068630e8d4916f901662c48c38807f17d46d180170ad22b840f8803f1026016200bcd9f1a9a07641498017094618a42ec81a109fa17fc415873f0e461c9433981a283b3) (ReplayFast.packedGroup 6 0x2c0a266c20914c50b564b882d5145107a62fa861d0c5207a456e41f18bea07c2265c0bf15da13541bf8aef152a171c498409f95c6027a257c95f14d912466178e78891301e40b2447984ea01f2212c4bb06a22fbc6bf84f7065e32f41fa43bd86a206821ddcc9719a50bd645982f509a1019e00680671a99097626684ae80cf1224392861d0922005c12e84f30bf217f4006810d08f20b142fa8da300ce11f43a64067801a132c6db8629027e0b841568add00ce17bc10485090a962d141c3406793fe28a427d8dbd06e21c2c38987070d9a14dc1dd83bd084a01940338bef1b160c2a23cc2c51166134417a87e305aa1eca12ec62909e6187424882c5002e0b842fa85fd09f2082423c8add0f16097458144f9802e0b842fa878b145213ec74b44f38c3a12442fa8071092913c619f844e89a30d747074491891201c400b82e10bea187424885cf0d2218a46d186df09720aec4808e03099717d4199833b098e2b72248c01705c2187431482930921131e0d086de8923252448089ef067e380a244c61d19e1120e038869088fb082423cc079045511460ed80911681111e03c83aa871711041c54445982632ba17acb991c1d0bbe17782f486c30d8408d43e980e21d2a1ccc0490a790bfe068847c822304443d742e9868e2d8a119ccf91a89038632c837480eb01d407040a19672028411985a6850f189431486f7194627ea101ce211ba208246f1822b01ba0a1a006c00d1c42367a006c5f5001a1b7a0e5c4bd128e0bfa006c5f51b46003425e8569146900366cf872500e2080c1cc8e1f0972173415d834f001a0ba42fe81cb16ba2dd2101c5f51b4617d436f83e9073229f400b8071069a080a1f4c5f50dbe187470f8cf1073212e42e682bb0946111440e85ff0e7e1b4419981cb16ba0fa2222c39914fa005c03885f50dbe0d3625c8deb0699108e30e862903390ec62fa8ae8873301c41cc811a874f0af44ec4399873217d46d185690b4232b45b243998bea368c70f8d9f002e17344ec85c50b7a14141a48d31071a011c3938adc86a710fc2f881311c5d0d3665a843f1d0a11e408b434982620af2196c8930e090c3e30a826084f3070c13c853286072984048890a85d33a4427b422988de0f0a07bc0f704d900860108d2683c30a0c1a440fb8dda1192038c1e100e20a3c5d9822901f50b9e38b8ad285b7377c36f42d18242368a0f0c071051e32140f08bb306061112153c74d1b450a761b883a682970a7433641438296050a11bc0371cf908a6181828d190a327c074869906a6096a103c28513a5080e30e86291155056e30e862902b507c630e86290f1628bc74b89dc83d31e2c581834d13fd072e2fa861d0c521e3c58183cf13b906ae71989dc833b27fc24189ee82b721ac24e89ee81ff06ac07f4103985e0fca038c2db00e103fe0d288b0817b22cc3c5409d854e040c0d588da80e303ec1748071013a12242e889ce813b01c40f48303091215b41408261009203fc24880f913a60272038c57501fe01c4147830319ee02f401683b080e312244c380fb05ce0ba4038837d0dbd01c60ce80ff051e0c0c24480fb05ce0aa4749815b017a01c20cec0ff051e0c0c6b6848901f60f9c0ce81f10ad22fa40e5419d81f612241f38491033a08742d3419d891203e407f828f060635b407d82e70396067474941cb82b602f4661419d897213dc6d682fb01ee23946bf8c97046d040e43482a7118903fe07d848905d2174408189cf020612246b685d104b630c407f85870b0a167c4e58dc681ff122414783030396040c12d84bd051e0c0c6b680ff13f219c40ce84f08207122472d810309120a3c18180fb05ce0ba40e582030b0e16144728d5500e21b7c51884b90b3e108c1144203891203ec1738987092216840b3c611116901c614783031ada3a4c1368c27174601c2081c489051e35b407d82e70ba2040c0b381e9050215b4447866f009208a42a08ab90a76080c694416786060a3c24481030b0e239411885850aee005c07d82e7040e0ba40e58d55046e3274710801f00623a4c6548d5b092203e451883d51c36325c2cf822900f6335c17d816705a20c3c2238b2914f50c3e5aa8b03065a05e46658e3e85a329441878398820712242d18489051e0c0c6b680fb05ce17440e58025092203e41688a310972040c2b48451070f12e46bf8de70e710b4614783030396009407d82e705a20a3c181848903960e1c6b68ba30b4d124607d82e90dbd0b4614783031d260b4405e8388891303ec1748da2890f0cfc5608e88840f03bc17d407180e208a20e5c207039623921aac35512a5119e20d84de861f28844d6830f15a102f605e83131acd11462e185bf18ce153c20b84f2888f2ab4456812513750aae155883681f70c0c07d443d9b561682213c04700f5108e03b88b487b702ec30f862d1399053e64684f681f7174407d83db097a10f415d869909ed050e0a18bcf028a2e5a0a5c1430296053c5c24313817a0c4a1d3c4fb0a6a360c28b4399874e0e6461e83a918850e9e6228427188d0a1e134828680e701cc0db816483df289c3118ad681f735b40f780fb005e0a3c1d842c18c3a1f6a069c0d317da0b04629839b189d034e06989c918a20e7462642c1874e0e5c62c429d853a0b0454643c79a9a36fa196cb550c4623fc04889da85f3188c4e242c18672))))) (q (q (q (ReplayFast.packedGroup 6 0x38040dc8c911c0213bc25e826917de36cc20c80bf004e384a090c393024226cc1c6802f02720c6a135c07115b5007e00f8da084cb1654216425d8cfa197c127c8c108b2136211aca450c4626fa117c30b15fa0ed41cd8afa845722dc4778d851335071e2e481c701ea26aa107c25515bd069e09f88311ad6069c50841f98f4a069c0fc8a1480a7014c1ab81f6841335ec1e24207828a052457c4203803a0b320fbc1c500e207da0fac1db1a3907ce2358471038d07a62368469038d076620083df0e65073632d86c108c2102c7388e08839320b444541a382de09b2090c38f071a02d46c941039d0a045c48a8c7e81ef16fc07b407391c2237a00ec073003a0b94050cdb7104901ce0388073003b01c400e40218be2040a00ec01d0fde36ec09080211bbe187405041218fde00746dd8ddf0042288431180a199062b4200ec1cd01420b6c00e82c5099a07640f483670efa072401580670f260d242b481208143073416d82c503b2028403c874d1cd6389c14283aa81430b6c0ec81cd003a07cc2b482130efa10f40d180a105c2187416a862915ba35244ff837116e107ce00e80211a9907ae25c8c5712be0d3c22b41d99b3e00720e6c3b1003903ce1ab8d7e803b0b1411580f3003a07cc101401d81e608ac16d82350ad2081c5f481cd0b522a0413f801d0995073611582350ad22fa407982db1bbe212c1a6811b06920d9c090c22f170503ce11582c5046a15a4090821301e62a02090c22b046a15a416d81210b9a07343a68d60839b08ac11a812105b6377c42581a3041615a4107884b0f160284444880116a62d5410481ee824308ac16d82c503b2048411a82130ad22fa41078b4318ae07ac0ec824f0ad22fa45a18c57108e07341b881f5092a3924423848f1092212c16b80a101222dba11ac2c505a108be25c8c5c845700846ef8dbe844b09f453c420986e2024419c88d716cd03ce2e685ef0412140c07941f383e608241c28915163e1b2210cc7190ac5084e2f78be7041230a2107c5b713661482106c1a511a108162618d0284031e2c581820116a504be5ac8df880df0a34699402180e201bc010807380e61d8a081c299128503de2e185c70b21008601080738bd61fca010c02100e201bc03980f70dbe368c081812f0872396c0fa8adb03b608044418848840310a427841d3974601f20e5c077089901ce36f806f00e2143c16285cf040217c44598073052a306412a850d03a632ac18381ca80e732d421f85f10b9e082403989e9070a2b7c11a4201804201c403781eb0dbe12e42e784950bba08040e684fb1b460aec0fa81030afe04bc12e884915b60ef40ed88470aaa0a72100c06f058a082417b8cd083eb23fc1e688e683d7257444682d313f907364538a2705a625ba097c961112a0b4c5054103982a22a41698a2c81ef22144f682d312b101ce14c80e7020501be037802105ca2092037c2db05ca01bc28782c500e604bc0f54073840a080414a82db05ca01bc0388021058a073409881c9057e01cc1888e8f09aa06cc23b85ad197203da0e6c78b039a07d4672894c83eb1e2c0e681f51206155448e41cd95b607340fac1db03e90736481890f039a2472100c201040b396c102420185ca01bc03880210a1e0814106814b0f162b6c4448909160507ae0f482a6825f01c40f5847d1ac604bc67e41f583de082c10081f5058108366328d2e841738a44fe420194be2ab456b81f58aaa07d20efc90503b6253a0d5ca7b067e2a62037c1ab058a08142dc806f0a16318c100820b0502077c0af822480df0b140d58205041a12e428784d100de15b4140842f18f61692106c07917de2fdc0db8e2705ba36ca037c1ab05ca173c010850f058a134410682010412083c2df85c712be214c03787271001083e16280210356081410682090a1e16e425c80711afe0e1c19983bb041e08640af8dc6841f0b94038822f04ea0a14277872713862534465890314aa22fc0ed84fb1c7908362878071041a083c6bf83bb0455083e25c8510841b12e4585420585ca368a0eac1d508ad07ee1488ac70426296a0f8c4bf07e506ae17286de804336dc010410384122372010c071076201c42fe82c50526008439282e10a1e040c0d584cd0bea368c01581f0835718a430e85f515b61e2c480878f0212076c0d541e9826201cc5318205017e13541bf8ac483930a5c10087908207040c27c855d052e08343c8410385ea0d4a010c0710bfa0a1c0e4829305c21c9408181e915ba01e43a68021066607ea0f4c1e90e4a040c314861d067a083c16a41e98c3a0a1c6c0410383920a1c162812f03d1008625d8103078629042088c6309de0fd40108966825f01e473582650bde0824097896b1b660d541c0858d04d50fe62e98b56850f072414985f5058a1c942dc8da3041715ac25f850b18c62c540db804d16fe055c10541c980e2072414985fd05c218a430e85f50f162b6c48089dd13fe0cfc65181db09e5083e41989fe83d30b840f441fb8fa224841438a971a890726038872509720a4c28781fb00ce0fe402784af0392367c27b874d036e083c22343f9820e0eec6bf85c70882315c0e283f883f71c940fd8d9e8a23186c0ab84f68a131ae410b42358456010c63e4023846a008a0f5c5ef041204bc69581eb08f912be25c84ae89f3345c25f8dea89e717d437287111b92) (ReplayFast.packedGroup 6 0x301c03180ad0806300c2378c09171a03bc580814700e903be19080030162011c54f4075981a000c2e285c10b8e0a5c60380c1016a02cc0588aeb160201d45dd8a3d14862d1c5fe80350b3a2e0466280e5047a2ebc0308bfa80eb2c0460384eb00da18ec320865b0cfe1cbc460826301c62cac5d7406d96020a5c34640639812018c0018075160201b40a6814717760ae43454075800617042e380b1008e01d423d8321153d01d600185c10b8e0ae4078846f02b22202036c06308b2000c14b8c07160201b45dd84eb01de2e34078846f180601441bb867f0de6129c224818f031601d20c7cce102e201c408f40ef980e01b45dd84eb0182063407086650cbe1b7433e8cff096d038622c80e1000501b622c8003052e02d40598a3d168e235431d865b00da2e34070c8c100eb0bcc5d7406d80060ae466b406388b2000c2e285c10b8e0a5c60380b5016602c45758bff00da2d1c03a8bbb01b6290c58080e1032a06645d78b8d08de300c07788d50c761b04031831f0632301471281c707ba01da077c13f052a03ba070cb01006a01fc14b80c10ca101d65ff82371602011c6048237160203745fe8315031e01b45a3807f08b2000c14b8c07016213ac03a813f028a2e342378d091806245402d831901c101d603f83090f9a1ef403a8754846f063c0368b4700fe0a5c0608055006a302465f8e5880db301c06a80d901ae2c045fe8bbb062a063c0368c088007000c11b8b4680070a745808c090006301c12a8c01054e04fc0a38d5d1a6a300a153c2cd016202d405982bf1776290c5fe829d16020a5c1534255859a02c405a80b3057e2eec5218bfd053a2c0414b8255054f0a9c6dc42d58802301212ac2cd016202d400180b3057e2eec521829d1602301c575813f028e0bdc073847108de11ac12a8adf00ee300a166c003180e0f741f083e5180a35a460042bf853a2c0401a8c0900060a5c6038e590c7a191c1668c0105ae0afa166c29d1602302401a82971cb218f43238c0704fe02a214ec0d501b62d1c5dd827f01aa2d1c60382cd18020f9460480db177613ac06e8bfd052e0304054864f0dba0a7421942cd859a300c06e8bfd00060a5c60380b515d60c841df89a9071211a460685390b3a169c05d42cd81aa2d1c6048003180e0b3460082d505af0f741f082c085ab301c20180db1776302414b869b0db61b64362864705a200241ba845905a7117c5c6815905ed0b4606a8b4701b60afc5dd42cd81b62eec06a8b47052e301c06083e5007a1a6c36d86d90d8a1af43238829042e02545c6844902e236ba03bcbfd17c201dc66c824c858335a460242bf818209fc04a426588b20c7a02fc40704c9000e6038c0b0006138c60440039816000c6018237168e017c5dd80db05820afc60242c181b62c0401a8c07080a0a5c3478c07016a0f741f280931801017e03f805b180e101414b80c103220bfc32a805f160203745fe829d8b3a303202fc035052e18fc02f423781b203541164077960208dc5f0406b8c7e34da02fce591811000e6038c0b080a017c5a380d501b2035c5fe806b16022eec60382970182081402a86db0dae18fc469800300d101ae14b82c1180d017e6038c0b080a0a5c060807f00be2e3402b819b0539017e6038c0b080a0a5c06080b5016602c403b8bbb01b6017c5808bfd006a01ac32282c38dba0b063298c0c857f2c0401a8c07080a0a5c43742a78472090411e8be11aaa2fea03bcc0b032201fc6038405052e030403b829d8d6e1b5c215829987ba0a461f0829080ef067c14b8055160201dc27a87e4852f301c604829387663032148c3d318090a1e1dc8c0c84ff05c413ec17304eb15245d7426d82de2eba125cdb9049a08e411e8be1045718c45fd4205829a30220fccd0904e107b60fc8834834f069c1d741a3922a0b0a0bdc5cd061a08120a5c01d0549034e03884f5162a2fbc27784bd01a6184403385a90c2a384c5b980eb0495034e069814b09de1844675414b81a6075c05f8bef162a05ec287814b15b6068c5308cf514e9068e56d8bef162a02fc0bd850f0296034c0eb86fd034613c42d78b5b0a31068e0d187150d5e0a94151801d0516267a0d1cd99152505ee56d8bef01a6075c05f8b150346034c0eb84ef097a2fbc58a84f5033e05ec58a8bef09de02fc0f6826d06662f9c06984bd09ea09d452a822b0e562c5451b8a591762297a13acb1517de13bc05f81ed04da0ccc5f380d3097a13d42bb833914e208ac374871d19660e5c1d68a7514f614042ed853484db2a145338339149107b60f68a0b0c462afa0f6cbef01a613bc58a84f503ae12f40cf822b0dd22abc0bdc8cd04d20a94356867702f607b41814269803a112a115c1d7033e19e435782a50546007414581ed0455068e0a58ab3151a10e422786e90d5e0a94151801d051626b2069c0bf09de12f430a861117de2c540698e1f07b229a46dd8ca10345034e27784bd09ea324470080d305d606e2069c4ef097a2c5427a8c9105023a4405f8bef06c6034c20c82751745068e2e281a281a7034c70f894d14a228dc46589030296114205fcb1509de09f427a84bd066609b40db826900ce18445f7819f1cb616a4175827f1b66106405f87730fe21fe440284e70f2909f66b1826c84eb006c013811e84db13bc25e861109ea16a414281b884d313bc25e84f51922)) (q (ReplayFast.packedGroup 6 0x2bac25384a909c6019c0f48c0a806300946d980250062358a035c3f5157618d202fcd3f07a60f8c2518a6a806300940838c0d0726301c001800106a20d1c6a583bf168e2c0406488d50c8a1b74018841101be301460783e100bd00c61c98b010006235432086f3181211241c084dd1816138c2fd84aa804b00c4035807706ae114c60683931812301c224800308b236d401280b118060f240388b1708ee28ec04f80ad058102c60008d4b168e000c1c18291013d00966da806b00ee0d5c6068c09180e000c01283c91c46027c1e98c0507c22d1c66e8bbb09d6226444d8553114100960808db508b201ac03b834706ae014460680b707263024603844900060efc5728c03013e02b460283d5082a0092056c003063e0f843638b470de6337425384eb1775027e43c887d0aa621ea03bcc09180e000c60083cb07820f4c60283df10ee13ac2718bbb1816105c26b8e451a8101ae68b803080c332046024031800613642648c0a804b303430480250656128c0f7401587460052010c8c1175d005667688d48007301c018800300c2060c5dd400380422e3400a800318022d1c0308bbb00d630240a38b01191a30341c983bf00ee36445ff40779806117c05b809700ae032403f819900ee302c5448c0f065639ec362840c80ef300c064807f09c601dc0ff8c0507c231c203bcc0f06561654207406b827e00040308bbb037205c41568b8d1812051c5808c8d0a860efc5d78c0308be04b2010c0611776162c09f80211a1100c60308bbb027e00040dc4021800630040288021002a2d1c0308bbb027e00045758c0d016e0b840318031064a0c9c1918321109e30146018c9914ee0f841ce8db5013e0d2c51b406380a200842f880330346099c03881b90a860d7c0e88d1880b7116457583f7064230146a38c02808f02346018aeb08ea2b7c03b83dd1ad100565fe8061177604fc0008015045a24bc1138063171a06e40308bbb0006300460483bf1806117c201805b027e30342ce80b700e22d1c575817102fa2ebc0c980c717f607141748ac900d6238c1ee8731008d01ae0c38185198d018e0018c01045a000409f892f016e089c0308bbb00e22bac00d40478192335404a401b877e011c2c580e7193204741af87a103e60ba200ac13f00020e4c497400380060ea46064003968e0f9401e8063002a000c035808d180a0c741a080710892009c00d813f023901ae58083e5007a03240308bbb012e2c8c34786450dba37d2001c06316022d1c35f8002802b018c5808bfd168e01ac1f286490db60054126892b047208f45f0822b181d018e021813f000201ec5a383e5007a03246068063043e2f8428980ad181e165402f86db0d7a1c241a2855f093a3022056c0611776303405b813f000201ec0318097168e087c5f083e5015a1af41a1874f063212cc60240ad87ca032436d859b0859025e2038405181e2a246054063981a01c45a383e5066603240308bbb027e00045fe82270b3a018c5d78097085a1b6432380a902e206ec7058782812f100c2008c0300eb326c60240638b3a02dc1f280c900c22eec09f800100c615844958433085a301460784e107fe10143a08c0b17fe2dfc167826f02e221945fd406387ca00f406486db0db21af432380a9012e05c411c823d17f6046c0fb84490a1e0d12030c0ad040a2c0409f800115d6010c073807100f635d408b806100c604d409b8ddf1c8a0d1c60680b705c204440d181ef0cc20caa031caeb027e08145808001008601ec03880e71aea045c0308c03033e302c031835f180e303460484f509d2116c03a8dd51a1101d609c8a9b1bbe0b846378aca80c7039c09f82051602010c03881171aea391417b406189820efc22b8e4501ee38aa02ac071023500fe038811c8007191469b40018162000c2e0807500022d1c06a806302e200fc09f81f9051a0124081403f80022d1c06a8b01007e302c03a8bbb180e0a5c060805500c22fea02ac05503221014593863f0d1901860008b4701aa2c0402a80d917fa00fc60580751776064460384e9080a000c2e285c10b8e0304575806105e22ebc5ff8081062a19aa031c001168e03645fe803f181601d45dd8c0709d2101414b806305861a02031c001168e018c06c8bfd01aa00fc60580751776064460384e9000603040d781ad062a04fc5ff82b903f1000601f8c0b00ea2eec60384e9080a0a5c060807f059a10ac36c86d70c8e035c04a800111a5035e03a827f177501d601f8c0b16e62ebc0cb80b3016a28f45a3807f01b62c0401a8c07007e302c2028297066901b61f28a390151018e603803f1816035c5dd84e901aa03045c682711b3619f431f806c807f39440018c0708b2018c600803f00ea2c04625863b0c821b0432d867f1a26300c2378c09171a03844608bff175e066407a80dd16e62eea06ec4eb1656098a03ac03f00c6300422c8003052e301c06080dd01aa036c03a8bfd168e2eec601807f07ca11bc6048b8d09d6015c0c68599181e010c07786490c96197c378867f1182129c6cd8baf089205c4147878281df000c2e08c0715d602a469d817102e608e411e8baf05de2fea01fc03f01b62eec03a8c0308de02b66048145171901d60318c0101aa2d1c01e8c0707ca116468986c30c8e0b4201fc45900c630046038b0100ea300c01c803e80eb11bc0a3406388b2) (q (ReplayFast.packedGroup 6 0x24603803109d62eec00080d9079100160048c07002a30040188c0909d62eec03780051816105c051845909b901be1c98003014e101c201841d083e025c6078c0317fa0efc58080cd0c7a190c32386a1049609ec6798b468063001460580151802301c004802500062bac03a806f171a00c42018401180630141df808d012e08b2037c05101ce31d40ab868b0b1604743ae85f1051a01bc235820e806300146058c090062116422f8d0d180500c603a80010146300c0448193006103061f08b46814700546008c070012000c00083bf1602033c3d6803180622eba044cc09180e00241c980031916004c31d808901462c02044c0750002036203ac005181600240128bbb00ea03540638b8c80271b0432d8375002604a203acc07177600146058015180200241c98b0100ea02b45a3827f011102b60688003000231ac04ac3dd07da30142008d1080eb2c046038bbb000a302c00a8c0100120e4c0b8808900ea2d1a044c0d1000600d446a863d0c8e02546ca83dd058101d60b88b011812301c0c08baf031614fa002cc09180e009403a8171000a2e3406a8b01015a02245dd40ad800200145c68157038102260c8853e800b01d40b88c07181200241c98003033611740448b010182196c056812917760014272408998121174091807502e2301c27184c5002a3004004839300060efc60184770112222c0af8bba80eb301c60484e3098a00546008051001200940018075177631d45c6845d015a030458083bf02be11dc44540c18726000c06040ad8006196c74c80ac8183033c31d866280eb0024012807500aa067c2444075802a300401280e700bd01b639d86da802b302460380090726009400180c11816138c2028015177601b45c680d51602312c667864502e21b74030873280db034420284e3000601b45d780e51d32186433281710dba0184215406d81d205bc0b8818100da2d1a00ac0ad0182302c6048c07002a2e3422e840509c6000c0cb8e99013e199460186b5099e12b403a4015804a00040ab80d50376005458040c1800203045dd80d701b3057c0e040d7804a002419980c11776035c5c68c0700062c04625863b0cb62dcc1278bae81af162c06a822881830ccc004802501822e3406a8c9307850356073804302b200fa060c00901822c04063c079031a30246038025000601c408d8d7502e203a4670825d175d03060918c07181213ac068819f004a000c0328c4b02ca190433f8d9b02e20152058cb0100061cea04fcc891a25022606884e9039a19ec6cd406180020f741f2805b98d62d1a00ac00302e2060c0228b46801300540048c091802011e1d68c0c802b1fa46da8c09004a0052004c0250012302423f801585d61e02004c459008e300c00180011812018458083a3002a0f7402d8c87180e100c04480cf17760024365864511aa2d1c0c181be80130f740238c0300a200940018001063e0dd460280091ae601a45a3863d0062191c5d78095118205c463a8b8c8113100c1d1869b0db61b1431f83750012396200ac04718060e8c012800300022e541918c05002a0c7c5a386c719ba352c0c0867f177605c45d7818b19c2301a030c051000201ec0128c0905d621b4249405b80060ddc603404780a200945758737008e2ebc02d805f01c603ac0738b8d00c2140c40f88fd0bce11fc604406183260c840018d79071a26a4602845918162304256865d0cd205aa02fc07119dd016e01280510e6e0c841b2817b04b5011e01280510e6e0224074828306420d942b78047098606042948e5c808f014439b832106ca15bc0388b82806305f40df4025800611246038c09004a00c46018047171a0a4c02d8b01019e017c190806110e204340838165129623240cf8077094e1bbc379865b0c82230446a8da90f2e05d203bc45908ba0e2420b8c0a80c300c4601805f0642114c603805b1602033c6048025008e2e34149800300022bac27584e31776302c20b89a90712323c22c8061175e2304643864111aa36a45a38be1010e060c0f48c5703750186028808901d2293a02fc05b1602301c60480250062300c0238b8d052611240018c01189618ec32d806109d6017c5dd8459016101860018c4b0c8a1b7432086f3094e076422c806080b7301c6048025052632345dd84eb181a18242518a4c808f302460382931812301c01280311806324c60584e3000621c4083815900b62c040238c8080b730146058a4712f232c2023cc09180e0ed40188c03004a1124001845908de302c2718871094e055c37786f117761c0c33e819109a6188c0d84031804a3024603844900060004575836f073601dc22c843f0182039c04f84eb09c62eec6058c8d1992055c345847116022d1c3ac81bb006200d400a81711802016c6028063008d030603b843f1812301c1cd836f004a11ec2f487e881632304056cb73175d027e03b84591812301c1cd80250892000c43884a702b21bcc1bb8b0080ef3024603839b004a08d422d84d91815017e2718d0d181500f600188d50c8a1b7401e845b08be302c5c6858b17761a6c1f08e25180900f600188d50c821bcc00a84a7180a138c7128c0a8063344c01e83e50a1100961c98c09180e11240018001181a02dc01281070062345c6da8c6b168e36cc1bd8c5700ee1bcc32088d516020efc0af8bbb09d6017a03bc4590006) (ReplayFast.packedGroup 6 0x4fc087402b821200aa023c56b0115011602180451bbe02bc01a8ddf0fd1011612f8999008600d44ca404385f2294a020c4b9015500fe42c8623110d00f65818b53079e1e3a01ac035007e15a401e80b909bd00fe36784d5016e2e8a01ece51138500d62b480d30b4100c628082190a6900be2828526805b00b41dc83a3188900b61d08b0c804f30445d08bd7188a381c58c40258b9a0fba010c13f0037355c00ac0710405004e1fe809b169607c2005c01d1259002642286231099001640689e2800734fc3a48040800300040028009001630040098c0300062e340738c0700c2006c6d78b01006a00545a384050802021c0248b331ce6302c6028c75023211bc19481e50279006e25c88b31cd9000e60380211602006c0748baf0026300c0058c0100062bac00a8c4b080e18ec607865b04a2116446040218036001400580ed1afe002402a80790026300c0008005001600240178025168e31ac64d84bb00d5006e0058c011812011c0918009000a00845d7802700362c04021807117ee047a00dcbbb001630046048009000a1384001800100ca006c0b286410cfe26dc5a3808700922ccc63581190266045a013c00b18020024002800115d6009c60584ed180e01840168b01006a00545a38407166631ac607861704a6017473b81d5073100b6021815f00e2045a013c021175e3024004800509c2000c22e8e990cca321c37a8641094e11240138b0102be0152013c009000a000c00088d5168e2ccc0138c6a804300242a4401b80723962009c00b18023024004800509c2000c1cb8013089212e422b80ed00362e3422f8d770dde196c460826c8037001400984b90016115c07688b30892300460483970012138400180010b1625e45dd8baf026e05645808039019601a431e86410d7619fc10b89b707ba016a009c009000a000400d8013168e2ccc0108b8d01ce009e30b8e7280430024604800b1802000c22f8c07013e09d200dc001001231ac5a38013980e30240058c01072e002400284e108060184064801508562c0436d80d50d8a20a45c6400b80120014001800100a2004c1f88455168e006c6018021001630141f58c07181613d40648b7318ea2ebc4c68b8c8043001400984bb08aa00241c9807111ad006e00280130976115430a861100a20024190802706d633bc49480b70035002e004800100260fc45a3800508aa302427080030812002c58080d500aa2e340af8bbb018a09f4018400b88120024000801307e22d1c00188d50c8a1b740058c068027004c603401b83ce047a009c0211806302400480030002100c1cd801b007a1b6c36b863f005a301401f8b4711aa2c0406a805502be2e345dd845f031a004a01fc3ed18d500f60108c03003600f4604839b08060014270803f1602033c21583dd07922e5201fc021003600240028b0b00a900f6004807117c5002e00284e1019e002c060842a805b30241cd8009000a138400186c50c7e0c7c22c845f05a62e34580858b11aa2eec0568b468037300c604839b0806002400284e10002006c0178323071630146a58b4701920f8401a842b16021b6c01f86c504c9006e2248c0318120e6c016803f1602033c00d80cf18120e6c201800509c2002c2158b4707ba00f201fc449180630241cd8403000a138400182d3094e1bbc3788c0d0d821b6c329831f06f22ff460281ff065500b62298449180630241cd8403000a13840018459094e1bbc37886c10db60c7c602802d0f4213d2016c4131c4a05a41ee8b47019210aa010c0511812002400284e1000600041908027005a2c041df807b00be05642248b8d00ee301c14984a70dde196c2a48020805b301c0168b47004e0a6401ac00318120ed446a86450dba190433f863d0c8e030c004800509c210ac2038401181e30140b7808d04962ebc5fe89b7012e2eea016cc090006301c0168b01019e0ed4036800a805b00141df814e804f0c840288c09001200142708003000200b401380e301ce03a45c68baf032600d45a38b3318d6301c01f80770252199436e800b160201ec646850b09ea0da42b889a880170024603800118d6302400284e1019e0ed4005403f80060e4c1df8b01019e025201ac0e7171a03a45d781930102015c190800315d600941c983bf1602301c06188d50c76196c460845904a2346c607402581ce2e340748baf0326038c604800509c2000c03b81290cbe321c33e8641136e2eec6468b01050e235200dc0b10db50056004800509c2000c0308c4b19be1cca004c00500122d1c0c18e4080170f741f682d5085500260058015180205c40028b0109c2301c60680350186000c1db800911aa0f741f08645180a1b740498e8b07fe303c2ca8430801700546008005000600045758c09004a301c01f8bbb036605f46468baf07260efc60180b70806006c5c6845f0326002a00dc071191a0354345858b00360d1c0318226807f001425e8d50806306346cd845f002619ea00ac015004b0324603401598120ccc00284bd02e22bac00a8b8d004a2c0406a8159116604ec07b8456804b000c0228c06802b005422c845f08ba300c65d8c0a802b05c400a864b0152301a00ac171000a13840018c870cfe23046cd8baf02fa2eea004c8d501863482002c025180e302400a8c0100a200c42758bbb000a039c0ab803e800b02dc5c68c09000a)))) (q (q (ReplayFast.packedGroup 6 0x1c446c3808c80d71ff44e8809700ce27ec0358e5b11ed01ae04a8d0f013627d404a806b09f6377c4c187210d561a943888ce703ea10d4199833f1afe019204dc0951ae2019c4fd409780e224e204ace5313f9019e30f89fe8007019c001408980ce2552042c067175901de0338a1880af019c15d4013802638543a240198bca0aca009c06700262b54421801386a21b7c2128d7f071615cc5d5829b08860e6408a84bf07f6183414d8012801b0034044878f003235c472640198112280c03b8a090f1e0bac0338089001a015c021801910ba22744f8848f0c42255450040578f1e18043c78057010a003202bc0890032015c04a877d10b902563c78609027e1e3c02b808913e2343c04b800d05c6261409d8125013602540258060812b0254173409b81122814504857d0aa216245d440978112280a04ac46707cd024e2ab8042811b343c035404986660cec0d080428033022400c804905d6282a00cc01901122172045c33d00850066006878f0112006450180859ae2021200cc071011224ec04588f900ae1e3c6878a05004204fc0ed8019054a282435686010dce01444f88dc51ca20df4032408b801a396c04240898c460032042c61f0c462822041ca3f1c950206311806480cf16ec3078a0700cd01fe452862310c1019e2e588a3102d010e0218d0f16bd010e03f804300cd01fe5af8d0f14ae010e5af80431ae20f6a021c071008639bc03f8623010213ec5af8ddf05d618044be801b046a338c3528e631381020603f861f0176188c737804303b6396c479407f9cde010c4e6842100fe396c0ef407f808613ec5af8ddf0c02266411a8c210d4a398c00640678c46271a032c80f1016396c01a806713da01940108df280cb00d44f288f500e224dc03389ed00ca279c27d8ddf1302180439089df0d4a398c4f0406780e2279403289e70aa617d447a893704d2393c6af873f00810196687878c808318a4170801d0c3a17d46d186df0082173c25c82bb00ce0fe403285fe80cf24042e7803514460b8400e85f1087e32d445983e90666380c4a480f900cd0106170801d0c3a18a42fa8da30dbe00d451189ef00fe17fc0ad819d093204c456e8041087202046d284fb0bea1b7c6d1862913de00d45118db7090e277454e81d2810300d432b896b15160c9473a806680ff18a400e861d13de17d42fb80710b562b6a003c007062d01de30f800c80af00343108cfa808b076c6e68c20805b0a2c5b4402783b6247a011c02302d90036506802700922afc0068a4b008a111455a807112c628340168041134e343c55b8caf0b7e35fc38283330d561c440e781f5157a396c48b4045808a2a1a020c0491bbe2afa006c00d008201262fa878e801b1e3c3008d0f1bbe2a8455b8371112e00344d38125011100360068897094a123c55f860115410036006804185d62afa006c041156a202424c849f091a2a1c5588aa1001a32d40f181ea80830e4c2878049112e12c425284a1091e2a1c55f8ab1154212e468785e91166010416f858309de0d2c4d4404985d61e3a022c78f00e2258c3008ddf05d62a843fa89a6805b007416389a6804f18bc558401f8552046c28e801f00da013c08b85cf1a3e398474288fd005a18ac1ab851d0442087410a81510a1e257c2e7805f037a0ab410982b718da009c1708045073e13641d2402d86ae17b41b3805e804f01dc093802700ae00b41d18b050f51001e0038629000e18743f040078092020c3ab80710f36023400386750d520b246ef87b4800f01fc003808102f1020e175808c80930214024808300e21dda041c049010a02343a88049010a001c046808100fe06940ba86750d520b246ef8778809302341758049012601240388785000e0694024808d010201fc0ba86750d520b243178ddf0f6d01260468049012a18b404b808305d6022a041c07f01061e1c6828c1e812f377c1758752812b0124003808d010201fc04181a5004218b412381750cea1aa416480951bbe00d43dc40959bbe1eea024c08d1bbe01c43cf808d0f320bac004862d0f5600d430087a70f460184092879d091e343c3e985550091001e00380950ed2377c0464095800e01c43b3876b010a1d9403f8083012a025c6838c20812f09dc3b881db0ede00d404b4095800e02143b2876b00e21d9c03f8083048a1a4c35487ec810b001c040808500fe0254403877501361fec6a787010cf205e204dcb4d012a20440038775100e0204042807f010e1ffc21d8177033e2fda04ac081010a025439486ff0136353c05286230f8a021c3e3409b8c461f2a04ac08d010a020c04a85670fd5025e317876c812b188c3ea4007800e02363ee86231045001e003808c812718bc3ad408d969a1f3c3118810800f01c400383071225022e3af80350ec1022609d8121173d021e300807b969e193448c8da2806700cc54f8bf080f3027415540778282081c03b40238046096a03bcaf7029a2e1203ac2330e4101be39389b3055d01b601a8da280d72aa431189f680cb01946394069836e2fda032c071091a005c00e84230e4a17d456e83bd1606368c56d84c7006a0ccc6a6806703ae0622031c063104e20ec0d4883c80c703fc12188ae80c316a42d086091a1e088c17380d280bf01c4176405b9cb62104311883a80af215443a400d9716003202ac01d0fbd01460698d888093) (q (ReplayFast.packedGroup 6 0x40168c8d007901de00081bd05b22fba039cd650f6101b6162801680d3019c0e4882d0419018618282fa80bf0c4c26f40598c3e263a005cd7100150156030800a809f1114005404d9c2a002a024ccaf0015011e2f5800a807717a4005403580161804173403380161804046402f8076090434386890d061a7c0ee807b0d0900b6687800a80570194406880f00160204038895b004e2684012845900ca0bac0148887010e0ad2014c00b1a1e01840e58166804f377c005402590060076300800a800b122c2428004802b12e43d8800b0c12000430885a9003a088c00a401d801618442d4860904460072010c2eb001500760058caf0bce000430885a10792106456940178c12002a00ac00b195e179c01e400b80da1b7c0388adb002e027400e800b002a02c200ec2a10189005e150807100160f1c05786df015a1a5c00b8049002a00744c88b03005a0f1a00ac017078e01240ed81891605002e36f8da30f8601c41e380c5002a0264010805515b6007400b84bf1606002c22b8623066600b44c8400b802e12fc30f800b0ad62c54034832f0099008656d80c5078e00845814015818a2c0c00a83c7004a008434b40258c462c0c00a83c7015202ac010c02b1b45007e21b85dd0c6d005e6d1801f004201c456d86df0f16188c00b803500aa1ba41e386af054202540624017802e0364060401f80ca0a8400f8067086e02b4038869700421b7c01a83c703b62d6c061844e8043008403286df006a0f1c19f896b015d008636f878b006a0f1c72d80710042020c56d80c5002e009c0604021866600d46b180d2803f368c00bc01701ae1b7a000c601008e028c300809b087e00bc01480730002212c01a8457003e020c01081bd00f22f3c5e680cd00bd0006653804f00021804014851f00ed000630080730106008401480a3087e148c048834f003e147c00080a1006603340128058814302dc07381e706c1024603986010146026c45980bb00bd00060418021003e000405d8c3480e700bc696834f0c0203f401480a10d9100a66c7802901460e9a02fc01500be06f403c8bca80672e4c6198149028a2c1c6468bca8053026c01481071a1100a604d8d09005e00a428380a68053026c68480e7170e1804581802f01363424696834f0216056465380e7014610fc05380291bd200cc23884731ba6003410880c7019202444ec8072819327640644091879e02445ba8af301a22db2063c60117de08fa053cd2d069e02dc62b404f9a5a00be21f86110c2a1154053804f066e00bc2e28507013634245038c56809f029c07384550c2a184402785210b8a281c14140a781460af40538601097218aa053c4551bf5028e21f8d8f014603cc7328c7914fa18542e28507009e029c63b854d06fe136a053c0e7140e0782051c601008d026e6ef809b00db01b436f409b85be011a04cc6df0136029c04c409b80e2029c1e380a9013603740ed83311606028c063818881472c0c0248188813300340588099078e005c060409996060f3c1e380a30132037422c8acf0df61c3c31180e115b6033c0828d99009206d2070c3c703b638446cc80490f15029e05180a681bb028c062407780ee1b7a051c0a30dbd036621b844e81af00d41e340d381160f1a04fc09f011621ca047c62300cd006e03889408023025467c81f48003006c61a80011612023c61b4001803630d43048083084e036c0008c3709ea050c069846f1855000600d8c35000230ac0698c36800326cc73f8289187602d42958419064230d461b84f5011e2c24213801102ba04fc0008e9511ba2e5c189845d02563092021c395008503561ce804281a70e6c02140d18746010a066c3b3008502f624d8042811f0ed40214087891e010a042c371008501ee2ad804280df26bc3118988808f005c1e3403d80de010a015c1db0312025419986ab0c0e1a5404784790491005e6d1803d0dbe021c021850f017a2c0c6cc87130daa003401580b1002e011c3c588b300f60d745fb80c5191a2dec1178b5502260eea023c0bd007a366438986e7155d00ae581800d017a00f436f80870086318c02380cd0f161c7c24d808300562d3c04240cd80f632f205ec6df010e010c199833d0179030e28c86e90b622de201ecda31606075c0438043019e03142b68b4f001a0a0412c82610462023c01e807d0161021e36f80711b4600340688adb12d6030c04388b301aa031419980cd03ea1c5435782a5054601542d9862301a5030e3c5843901850356459833317ee10fc1c185ed16060d6c00e818881a713ec0fa870b0e2a339c357814b132103466d18e5b018a033e0ed826a807b13f41e78dc306760db200bc017007901e600b8078819b005c0f740c9802e089202cc01700b1031e00b81aa818b005c44440c3802e0802060c017041502ee00b81fa8163005c5a940af802e276a056c01711fd02ae00b89248153005c4bd40a7802e05fc59a8dbe8083155402140178e4a367c01a8d4d1b3e396c00b848303b62f0a00bc071002e010439f86a70e1a0b8400e85f50a2e16c414f8ada814b01c44b640a3897a015c6d1409f8902010a04ec62300a9026e3be8014812f373c356409583b60a92035c611061d019e033802110b60bac04a406793fe025403389fb1bbe260c038893900d615ac04d89f50c4227cc03087c3008623dc0ed87210d56) (ReplayFast.packedGroup 5 0x6c3e1803d0666004401888f0807b003c03e8285011a15ac3e1801d09220f1410484110595006e0138009007a004419f801a807b003c01880271cb623c2018c00f0c46009c72d88ea805f009c00dc99d0c4625fa009c08b008204ba006c02100b5002e04580a280131e14000802102360084004801b003a004c007800b001a022431180a480371e14007801d005a012401a80550b82014420d861319ed0036018802f004e249c4a485df005624fc00e8067003613ec020800d010a14546c1853480631e14015893f0042002400e800f002e00a60448028805f00043c2802b127e019419f893512d6003a015c00b001d006e016801a801f00840074023800200ac467400f801e1dfa00bc00100ca12140334013800202f40438956801f003c03887d8801f009c0098017001e016200bc6230025005600080808027003c00980271325004e007862d004e26e2007c28b001e0004032809b00ed003e000880f0fda1ab43738dc5003a18b45554001805a004c5fb80230122008c0468023002a020c3378001002e0e3c01e800f00d2069c2f08047010a2fd45b88c230482018c035825700ae181411881ed0af200c2007c023002a020c3378001002e0e3c0098043001e2edc5e38bd516760254017400f80460054041866f0002005c1c7801301aa2cdc5da8bc5001e09042ce8095177a070c34e89730b2e0f745e983d717b1010e0118015010619bc0008017071e004c5ed8bd717922ee459e804317a2109c04a80b317822cb413c858f17bd00be5df81c3005e07f2023c093008207b400584fe802f005401180b500422f9200ac023002a01340468457068e379c00b803d012201c4598807305f9005e0118049008e0c4c3d88273002d00f625a87b0804700f40268001002a012422b8de7008e17041a38ad3079202e418980df0046152417d8d390092011c18985c1009a005422b806106020f44029805e807b000401e4013809a005422b801300f10036311800c806b1684025801700690036006852b004e2242006c071001a15fc60a400d8c460074033800d00da390c35280a6801b10ec006406d8afe188c0368a1c80ef0074033406d8c4615f42bf800b1455017e0138d9680270d1c000802d00f6004c1c88d2717de3332009c34700f60d6400980db004e150c03b818500be2fbc45c405f8002017c17e401180da004203ac06d00e900660368018815301b419640a780da1c12051c06d1a15028603682b0813b01b46f8409b80da330200bc3e7002d02660368152812b086c00b409182c6005a046c223002d020e110801680f7058400b404f80da0552009c07900260d1c0278de480f3))) (q (ReplayFast.packedGroup 4 0x74003800300ce005c3118a83092e2a9472d896b12222e6c5324003800e004c27d800900220a2c00780210006121421b8005003e188c0114005801e0084004886b1cb6269442040038002003c003852b003a072c0088027004200544438005024a396c01a805512d602fc486859f02760b9c02e8083000608ea003c001002600440108009000e00fc007801709f60a2c010801b10d6007c011ce5b0d4a2ddc41d401b802e13ec2f18623086e0a2c01089a50b6a210419f87c310fd005e00e80210b25001e007801d002600440048017000e019c311801d00ce008431780291549005e000800f0026019431180170045006672d890c802f0004044880a80270004008802b00420024009801d002e01fc00c80071a4500660478aa6800f178c1458437024a027433386b30dda013c04c80a10032118c23280cb06e6001c31f889f006e00e404b88e8802f01fc00080170c462a3c2428aa680270004015801b002602f4043801d14fd006e015802100fd004e000802b1a460024008802b0026006c00e8aa680370024008862300ee004e2f1828b086e0494042809d01f50046013802b00de009c008800101022682008c52b00220ccc045833f007a00ba008c00f1cb6004c024803b001200440138021107212144764013801e009c29580090026) (q (ReplayFast.packedGroup 2 0x12001c071000500060008a90800b00040328003001200b4010802710c6262c3f3807680070024008828b0026000c0208005013e000427d800f00ca00540228018800b00140008024800b004c001801100120014009800300820024008808b00ea00340074005817a0a2c00540038002004c008800f0012) (ReplayFast.packedGroup 1 0x1c4002802d0006188c015800700022b3456180710012003c013803312d626c421b8a73067e02a2003c0710c5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20665 : (runProg 6 (evenMask 217) (s20665,get4 s20665 0) p20665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h23 h64 h74 h79 h84 h93 h96 h104 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4635 u109 109) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z945 84),(R (R Z5625 u96 96) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z7589,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),Z5759,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2244,Z3475⟩,⟨⟨(R u74 Z473 74),(R (R Z5246 u96 96) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6808,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u57 Z2518 57),Z3741⟩,⟨⟨(R u74 Z683 74),(R Z5433 u96 96),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1797,Z7179,Z1797,Z1797⟩,Z2837,Z4207⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4727 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5641 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2041,(R Z7676 u116 116),Z2041,Z2041⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z297,Z4887,Z297,Z297⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5795 u109 109) u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,Z2260,Z3550⟩,⟨⟨(R u74 Z492 74),(R (R Z5309 u117 117) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u65 Z1689 65),(R (R Z6879 u108 108) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2607 u116 116),Z3801⟩,⟨⟨Z759,(R Z5472 u127 127),Z759,Z759⟩,⟨Z1826,(R Z7276 u116 116),Z1826,Z1826⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4275⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4783 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5673,Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z7774 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨Z334,(R (R Z4987 u96 96) u117 117),Z334,Z334⟩,⟨Z1391,(R Z5842 u127 127),Z1391,Z1391⟩,(R u126 Z2393 126),Z3642⟩,⟨⟨Z551,(R Z5347 u96 96),Z551,Z551⟩,⟨Z1734,Z6951,Z1734,Z1734⟩,Z2657,Z3861⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5590 u96 96) u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7421 u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u121 Z2957 121),(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4832 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z5715,Z1128,Z1128⟩,⟨Z2207,(R (R (R Z7844 u104 104) u108 108) u116 116),Z2207,Z2207⟩,Z3427⟩,⟨⟨(R Z386 u104 104),(R Z5055 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1428 84),(R Z6086 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2454,Z3708⟩,⟨⟨(R u74 Z584 74),(R Z5395 u109 109),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1758,(R Z6996 u104 104),Z1758,Z1758⟩,(R (R Z2740 u54 54) u61 61),Z4039⟩,⟨⟨(R u84 Z892 84),(R (R Z5609 u96 96) u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z7491,Z1928,Z1928⟩,(R u57 Z3032 57),(R (R Z4467 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4648 u109 109) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R (R Z5629 u96 96) u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z7593 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4868 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,Z2248,Z3501⟩,⟨⟨(R u74 Z480 74),(R Z5267 u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u126 Z1544 126),(R Z6846 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨Z692,(R Z5437 u96 96),Z692,Z692⟩,⟨Z1813,Z7204,Z1813,Z1813⟩,(R (R Z2872 u117 117) u127 127),(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5646 u96 96) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2047,(R Z7743 u104 104),Z2047,Z2047⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z308 7),(R Z4899 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u74 Z1328 74),(R Z5810 u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,Z2266,Z3566⟩,⟨⟨Z515,Z5317,Z515,Z515⟩,⟨(R u65 Z1698 65),Z6909,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2612 u116 116),Z3808⟩,⟨⟨Z774,Z5492,Z774,Z774⟩,⟨Z1830,(R Z7292 u116 116),Z1830,Z1830⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4788,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5685 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,(R (R Z7792 u108 108) u116 116),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u7 Z338 7),Z4995,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1397,(R Z5851 u127 127),Z1397,Z1397⟩,Z2404,Z3649⟩,⟨⟨Z555,(R (R Z5351 u96 96) u127 127),Z555,Z555⟩,⟨Z1741,Z6965,Z1741,Z1741⟩,(R Z2662 u116 116),Z3866⟩,⟨⟨(R u65 Z847 65),(R Z5595 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7442 u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R (R u121 Z2964 121) u125 125),(R Z4436 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4836 u96 96),Z163,Z163⟩,⟨(R u71 Z1165 71),(R (R Z5731 u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2226,Z3443⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5207 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1435 84),Z6390,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2463,Z3715⟩,⟨⟨(R Z620 u29 29),Z5401,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1762,Z7010,Z1762,Z1762⟩,(R u126 Z2809 126),Z4063⟩,⟨⟨(R u84 Z901 84),(R (R Z5613 u96 96) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7541 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3047 121),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4671 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z5633 u96 96),Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z7616 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z267,(R Z4876 u109 109),Z267,Z267⟩,⟨(R u121 Z1270 121),(R Z5782 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2252,Z3527⟩,⟨⟨(R u74 Z484 74),(R Z5284 u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u93 Z1590 93),(R Z6859 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2563,Z3780⟩,⟨⟨(R u7 Z714 7),(R Z5441 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z7227,Z1817,Z1817⟩,(R (R Z2877 u117 117) u127 127),Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5650 u96 96),Z1023,Z1023⟩,⟨Z2055,(R Z7755 u108 108),Z2055,Z2055⟩,Z3318⟩,⟨⟨(R u71 Z318 71),Z4930,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1364,(R (R Z5822 u109 109) u127 127),Z1364,Z1364⟩,(R (R Z2318 u46 46) u61 61),Z3572⟩,⟨⟨Z529,(R Z5326 u127 127),Z529,Z529⟩,⟨(R u65 Z1704 65),Z6920,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2623,Z3830⟩,⟨⟨Z783,(R Z5502 u127 127),Z783,Z783⟩,⟨Z1834,Z7337,Z1834,Z1834⟩,(R u57 Z2946 57),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4810,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1118,Z5696,Z1118,Z1118⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z7808 u104 104) u108 108),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u7 Z343 7),Z5022,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1404,(R Z5862 u127 127),Z1404,Z1404⟩,Z2425,Z3672⟩,⟨⟨Z566,Z5366,Z566,Z566⟩,⟨Z1749,Z6976,Z1749,Z1749⟩,Z2667,Z3983⟩,⟨⟨(R u65 Z854 65),(R Z5599 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z7466 u116 116),Z1898,Z1898⟩,(R u126 (R u121 Z2998 121) 126),(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4842,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1172 71),Z5745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2234,Z3449⟩,⟨⟨(R u65 Z427 65),(R Z5221 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1484 93),Z6719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2503 u108 108) u128 128),Z3727⟩,⟨⟨Z652,(R Z5411 u127 127),Z652,Z652⟩,⟨Z1773,(R Z7020 u116 116),Z1773,Z1773⟩,(R u126 Z2816 126),Z4111⟩,⟨⟨(R u84 Z905 84),(R (R Z5617 u96 96) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1968,(R Z7547 u104 104),Z1968,Z1968⟩,(R u121 Z3060 121),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R (R Z5637 u96 96) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2022 71),Z7666,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u64 Z3221 64)⟩,⟨⟨Z288,Z4883,Z288,Z288⟩,⟨(R u121 Z1277 121),(R Z5788 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2256,Z3534⟩,⟨⟨(R u74 Z488 74),Z5296,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1659,(R Z6867 u116 116),Z1659,Z1659⟩,(R (R Z2585 u54 54) u58 58),Z3786⟩,⟨⟨(R u7 Z722 7),(R Z5453 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z7266,Z1821,Z1821⟩,Z2888,Z4255⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5663,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z7765 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R Z4982 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R (R Z5833 u109 109) u117 117),Z1379,Z1379⟩,(R u126 Z2386 126),Z3632⟩,⟨⟨Z543,(R Z5343 u96 96),Z543,Z543⟩,⟨Z1723,Z6940,Z1723,Z1723⟩,Z2651,Z3840⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5507 u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1838,(R Z7409 u116 116),Z1838,Z1838⟩,(R u121 Z2952 121),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4828 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R Z5703 u117 117),Z1124,Z1124⟩,⟨Z2189,(R (R Z7825 u104 104) u116 116),Z2189,Z2189⟩,Z3390⟩,⟨⟨(R u71 Z363 71),Z5039,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1413,(R Z5869 u117 117),Z1413,Z1413⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3690⟩,⟨⟨(R u74 Z574 74),Z5380,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1753,Z6981,Z1753,Z1753⟩,Z2674,Z4004⟩,⟨⟨Z871,(R (R Z5604 u96 96) u117 117),Z871,Z871⟩,⟨(R (R Z1922 u109 109) u117 117),Z7473,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z3022 57),(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4853,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1203 u20 20) u23 23),Z5750,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R Z2238 u108 108),Z3458⟩,⟨⟨(R u74 Z467 74),(R (R Z5239 u96 96) u109 109),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6791 u116 116),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2507,Z3735⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5416 u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1790,(R Z7025 u116 116),Z1790,Z1790⟩,Z2826,Z4195⟩,⟨⟨Z932,(R (R Z5621 u96 96) u117 117),Z932,Z932⟩,⟨(R Z1974 u104 104),(R (R Z7557 u104 104) u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u64 Z3078 64),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4639 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),(R (R Z5626 u96 96) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z7590,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z5760 u127 127),Z1224,Z1224⟩,Z2245,Z3489⟩,⟨⟨(R u74 Z476 74),Z5256,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6823,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u121 Z2535 121),Z3750⟩,⟨⟨(R u74 Z689 74),(R Z5434 u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1799,Z7193,Z1799,Z1799⟩,(R Z2850 u23 23),Z4211⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4731 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R (R Z5642 u96 96) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2042,(R Z7716 u116 116),Z2042,Z2042⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z298,(R Z4888 u127 127),Z298,Z298⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5800,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,Z2261,Z3551⟩,⟨⟨Z493,(R Z5311 u127 127),Z493,Z493⟩,⟨(R u65 Z1692 65),Z6903,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2608 u116 116),Z3803⟩,⟨⟨Z769,Z5476,Z769,Z769⟩,⟨Z1827,(R Z7278 u104 104),Z1827,Z1827⟩,(R (R Z2926 u116 116) u128 128),Z4279⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4784,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5678,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z7777 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u7 Z335 7),(R Z4988 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z5846 u127 127),Z1392,Z1392⟩,(R u126 Z2394 126),Z3644⟩,⟨⟨Z552,(R (R Z5348 u96 96) u117 117),Z552,Z552⟩,⟨Z1735,Z6953,Z1735,Z1735⟩,Z2659,Z3862⟩,⟨⟨(R u1 Z814 1),(R Z5591 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7428,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u121 Z2961 121),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4833 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5716 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R (R Z7849 u108 108) u116 116),Z2212,Z2212⟩,Z3428⟩,⟨⟨Z387,(R Z5056 u127 127),Z387,Z387⟩,⟨(R u84 Z1429 84),(R Z6278 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2459,Z3710⟩,⟨⟨(R u74 Z586 74),(R (R Z5396 u109 109) u127 127),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1759,(R Z6997 u108 108),Z1759,Z1759⟩,(R (R Z2741 u54 54) u61 61),Z4044⟩,⟨⟨(R u84 Z894 84),(R Z5610 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z7506,Z1931,Z1931⟩,(R u57 Z3033 57),(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5630 u96 96) u109 109),Z954,Z954⟩,⟨(R u7 Z1995 7),Z7594,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4869,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5773 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2249,Z3503⟩,⟨⟨(R u74 Z481 74),Z5275,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u126 Z1545 126),Z6849,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨(R u7 Z707 7),(R Z5438 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,(R Z7211 u108 108),Z1814,Z1814⟩,(R (R Z2873 u117 117) u127 127),Z4227⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4738 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5647 u96 96) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2052,(R Z7752 u116 116),Z2052,Z2052⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z310 7),(R Z4902 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1336,(R Z5815 u127 127),Z1336,Z1336⟩,Z2268,Z3568⟩,⟨⟨Z518,Z5320,Z518,Z518⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2613,Z3809⟩,⟨⟨Z777,(R Z5493 u127 127),Z777,Z777⟩,⟨Z1831,Z7298,Z1831,Z1831⟩,(R u57 Z2940 57),Z4303⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5686 u109 109) u127 127),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7798 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u7 Z339 7),Z5000,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1398,(R Z5852 u127 127),Z1398,Z1398⟩,Z2407,Z3651⟩,⟨⟨Z556,Z5356,Z556,Z556⟩,⟨Z1743,Z6973,Z1743,Z1743⟩,(R Z2663 u116 116),Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5596 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7448 u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4439 u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4837 u96 96) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),Z5736,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2228,Z3445⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5209 u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1440 84),Z6410,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2472,Z3716⟩,⟨⟨(R Z625 u29 29),(R Z5402 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1763,Z7015,Z1763,Z1763⟩,(R u126 Z2812 126),(R Z4071 u96 96)⟩,⟨⟨(R u84 Z902 84),(R Z5614 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1955,Z7543,Z1955,Z1955⟩,(R u121 Z3048 121),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4672 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R (R Z5634 u96 96) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2018 71),(R (R Z7628 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3208 126)⟩,⟨⟨Z268,(R Z4880 u109 109),Z268,Z268⟩,⟨(R u121 Z1271 121),(R Z5784 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2253,Z3530⟩,⟨⟨(R u74 Z485 74),(R Z5289 u109 109),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6861 u116 116),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2576,Z3782⟩,⟨⟨(R u7 Z716 7),(R (R Z5442 u96 96) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z7252 u104 104),Z1818,Z1818⟩,Z2878,Z4247⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4747 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z5651 u96 96) u127 127),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2056,(R (R Z7759 u104 104) u108 108),Z2056,Z2056⟩,Z3319⟩,⟨⟨(R u71 Z321 71),(R Z4939 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1365,(R Z5826 u109 109),Z1365,Z1365⟩,(R (R Z2319 u46 46) u61 61),Z3574⟩,⟨⟨Z535,(R Z5340 u96 96),Z535,Z535⟩,⟨Z1712,Z6926,Z1712,Z1712⟩,Z2632,Z3833⟩,⟨⟨Z797,(R Z5504 u117 117),Z797,Z797⟩,⟨Z1835,(R Z7358 u108 108),Z1835,Z1835⟩,(R u57 Z2947 57),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R Z5697 u127 127),Z1119,Z1119⟩,⟨(R u74 Z2171 74),(R (R Z7810 u104 104) u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3384⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1406,(R Z5864 u117 117),Z1406,Z1406⟩,Z2426,Z3675⟩,⟨⟨(R Z569 u10 10),Z5371,(R Z569 u10 10),(R Z569 u10 10)⟩,⟨Z1750,(R Z6977 u104 104),Z1750,Z1750⟩,Z2668,Z3991⟩,⟨⟨(R u65 Z856 65),(R (R Z5600 u96 96) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z7468,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3019 57),(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4847,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1175 71),(R Z5746 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2235,Z3451⟩,⟨⟨(R u65 Z428 65),(R Z5235 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),Z6725,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2504 u104 104) u128 128),Z3729⟩,⟨⟨Z654,(R Z5413 u117 117),Z654,Z654⟩,⟨Z1782,(R Z7022 u104 104),Z1782,Z1782⟩,(R u126 Z2818 126),Z4116⟩,⟨⟨(R u84 Z906 84),(R Z5618 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1971 u104 104),(R Z7548 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3069 u127 127),(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4691 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R Z5638 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2023 71),(R Z7673 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3231⟩,⟨⟨Z294,Z4884,Z294,Z294⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5789 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2257,Z3545⟩,⟨⟨(R u74 Z489 74),(R Z5297 u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u1 Z1663 1),(R (R Z6874 u104 104) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2586 u54 54) u58 58),Z3789⟩,⟨⟨(R u7 Z723 7),Z5462,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R Z7267 u104 104),Z1823,Z1823⟩,(R u64 Z2895 64),(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4771 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5665,Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z7766 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R Z4984 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1388,Z1388⟩,(R u126 Z2388 126),Z3633⟩,⟨⟨(R Z544 u79 79),(R (R Z5344 u96 96) u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1724,(R Z6941 u104 104),Z1724,Z1724⟩,Z2652,Z3854⟩,⟨⟨(R Z806 u79 79),(R Z5508 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1839,Z7413,Z1839,Z1839⟩,(R u121 Z2953 121),Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4829 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,Z5705,Z1125,Z1125⟩,⟨Z2194,(R Z7827 u108 108),Z2194,Z2194⟩,Z3422⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1422 84),(R (R Z5870 u117 117) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3691⟩,⟨⟨(R u74 Z575 74),(R Z5381 u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1754,Z6986,Z1754,Z1754⟩,Z2678,Z4023⟩,⟨⟨Z882,(R Z5606 u96 96),Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z7481 u104 104) u116 116),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z3029 57),(R Z4462 u96 96)⟩⟩,⟨⟨⟨Z189,Z4854,Z189,Z189⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5752 u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R Z2239 u108 108),Z3469⟩,⟨⟨(R u74 Z469 74),(R Z5240 u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6799,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z2509 57),Z3737⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5417 u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1793,Z7026,Z1793,Z1793⟩,Z2827,(R Z4203 u96 96)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5622 u96 96),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1975,Z7568,Z1975,Z1975⟩,(R u64 Z3088 64),(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4644 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R (R Z5627 u96 96) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),Z7591,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1227 84),(R Z5766 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2246,Z3498⟩,⟨⟨(R u74 Z478 74),(R Z5257 u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6837 u116 116),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u121 Z2541 121),Z3756⟩,⟨⟨(R u74 Z690 74),(R (R Z5435 u96 96) u109 109),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1805,(R Z7200 u116 116),Z1805,Z1805⟩,Z2857,Z4215⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4732 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z5644 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2043,(R Z7739 u116 116),Z2043,Z2043⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z302 7),(R Z4893 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5801 u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,Z2262,Z3563⟩,⟨⟨Z503,(R Z5312 u127 127),Z503,Z503⟩,⟨(R u65 Z1694 65),Z6905,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2610 u116 116),Z3805⟩,⟨⟨Z770,(R Z5485 u109 109),Z770,Z770⟩,⟨Z1828,(R (R Z7283 u104 104) u108 108),Z1828,Z1828⟩,(R (R Z2928 u104 104) u128 128),(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4786 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5679 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z7780 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨(R u7 Z336 7),(R Z4989 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1394,(R (R Z5849 u117 117) u127 127),Z1394,Z1394⟩,Z2401,Z3645⟩,⟨⟨Z553,(R Z5349 u96 96),Z553,Z553⟩,⟨Z1738,(R Z6955 u108 108),Z1738,Z1738⟩,(R Z2660 u116 116),Z3863⟩,⟨⟨(R u65 Z843 65),(R Z5592 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7437,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2962 121),(R Z4431 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4834 u96 96) u117 117),Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5724 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2213,Z3430⟩,⟨⟨(R u1 Z398 1),Z5201,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1430,(R Z6334 u108 108),Z1430,Z1430⟩,Z2461,Z3712⟩,⟨⟨(R Z597 u108 108),Z5397,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1760,Z7003,Z1760,Z1760⟩,(R (R Z2744 u54 54) u61 61),Z4055⟩,⟨⟨Z895,(R Z5611 u96 96),Z895,Z895⟩,⟨Z1937,(R Z7527 u108 108),Z1937,Z1937⟩,(R u57 Z3034 57),Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4659 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z5631 u96 96) u109 109) u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z7595 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),Z5777,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2250,Z3505⟩,⟨⟨(R u74 Z482 74),(R Z5276 u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u126 Z1546 126),(R Z6854 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2556 u117 117),Z3776⟩,⟨⟨(R u7 Z710 7),(R (R Z5439 u96 96) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1815,Z7217,Z1815,Z1815⟩,(R (R Z2875 u117 117) u127 127),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5648 u96 96) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2053,Z7753,Z2053,Z2053⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z315 7),(R Z4903 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5816 u127 127),Z1341,Z1341⟩,Z2310,Z3569⟩,⟨⟨Z519,Z5324,Z519,Z519⟩,⟨(R u65 Z1701 65),(R Z6912 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2619,Z3823⟩,⟨⟨Z780,Z5497,Z780,Z780⟩,⟨Z1832,(R Z7316 u108 108),Z1832,Z1832⟩,(R u57 Z2941 57),Z4306⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4798 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5691,Z1112,Z1112⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z7799 u108 108),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1400,(R Z5856 u127 127),Z1400,Z1400⟩,Z2413,Z3658⟩,⟨⟨Z564,Z5361,Z564,Z564⟩,⟨Z1744,Z6974,Z1744,Z1744⟩,(R Z2664 u116 116),Z3875⟩,⟨⟨(R u65 Z851 65),(R (R Z5597 u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z7449 u108 108),Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4839,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5737 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2232,Z3446⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5213,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1443 u96 96),(R Z6478 u108 108),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2484,Z3718⟩,⟨⟨(R u93 Z631 93),(R Z5407 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1764,Z7016,Z1764,Z1764⟩,(R u126 Z2813 126),Z4095⟩,⟨⟨(R u84 Z903 84),(R Z5615 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,(R Z7544 u116 116),Z1957,Z1957⟩,(R u121 Z3058 121),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R Z5635 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2019 71),Z7637,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z269,(R Z4881 u109 109),Z269,Z269⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5785 u117 117) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2254,Z3531⟩,⟨⟨(R u74 Z486 74),(R Z5290 u109 109),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1614,(R Z6864 u104 104),Z1614,Z1614⟩,(R (R Z2581 u54 54) u58 58),Z3783⟩,⟨⟨(R u7 Z719 7),Z5447,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z7253 u108 108),Z1819,Z1819⟩,Z2884,Z4248⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4748,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1054 93),(R (R Z5652 u96 96) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R (R Z7761 u104 104) u116 116),Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u71 Z322 71),Z4950,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5827 u109 109) u127 127),Z1370,Z1370⟩,(R (R Z2320 u46 46) u61 61),Z3613⟩,⟨⟨(R Z540 u79 79),(R Z5341 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1715,Z6934,Z1715,Z1715⟩,Z2634,Z3835⟩,⟨⟨Z799,(R (R Z5505 u117 117) u127 127),Z799,Z799⟩,⟨Z1836,Z7404,Z1836,Z1836⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4826 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5700,Z1121,Z1121⟩,⟨(R u74 Z2180 74),(R (R Z7813 u108 108) u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3385⟩,⟨⟨(R u71 Z361 71),Z5037,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1407,Z5866,Z1407,Z1407⟩,Z2432,Z3677⟩,⟨⟨(R Z570 u10 10),(R Z5372 u127 127),(R Z570 u10 10),(R Z570 u10 10)⟩,⟨Z1751,Z6979,Z1751,Z1751⟩,Z2669,(R Z3997 u96 96)⟩,⟨⟨Z859,(R Z5601 u96 96),Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z7469 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨Z185,(R Z4848 u127 127),Z185,Z185⟩,⟨Z1182,(R Z5748 u117 117),Z1182,Z1182⟩,(R Z2236 u108 108),Z3454⟩,⟨⟨(R u65 Z430 65),(R Z5237 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),(R Z6760 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3732⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R Z5414 u117 117) u127 127),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1787,(R Z7023 u108 108),Z1787,Z1787⟩,(R Z2821 u117 117),(R Z4119 u127 127)⟩,⟨⟨Z910,(R Z5619 u96 96),Z910,Z910⟩,⟨(R Z1972 u104 104),(R Z7550 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3071,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4707 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R (R Z5639 u96 96) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2032,(R Z7674 u108 108),Z2032,Z2032⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z295,(R Z4885 u117 117),Z295,Z295⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5793 u109 109),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2258,Z3546⟩,⟨⟨(R u74 Z490 74),Z5305,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u1 Z1666 1),(R (R Z6876 u104 104) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2596,Z3792⟩,⟨⟨(R u7 Z725 7),(R Z5463 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z7268 u108 108),Z1824,Z1824⟩,Z2897,Z4267⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4777,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5670,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z7769,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3352⟩,⟨⟨(R u71 Z332 71),(R Z4985 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R (R Z5836 u109 109) u127 127),Z1389,Z1389⟩,(R u126 Z2390 126),Z3635⟩,⟨⟨(R Z545 u79 79),(R Z5345 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1726,(R Z6944 u116 116),Z1726,Z1726⟩,Z2655,Z3858⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5588 u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1842,Z7416,Z1842,Z1842⟩,(R u121 Z2955 121),(R Z4421 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4830 u96 96) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R Z5706 u127 127),Z1126,Z1126⟩,⟨Z2196,(R (R Z7828 u108 108) u116 116),Z2196,Z2196⟩,Z3424⟩,⟨⟨(R u71 Z366 71),(R Z5041 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1423,(R (R Z5871 u117 117) u127 127),Z1423,Z1423⟩,(R (R Z2452 u79 79) u127 127),Z3696⟩,⟨⟨Z577,Z5388,Z577,Z577⟩,⟨Z1755,Z6993,Z1755,Z1755⟩,Z2680,Z4024⟩,⟨⟨(R Z887 u20 20),(R (R Z5607 u96 96) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,(R (R Z7484 u108 108) u116 116),Z1924,Z1924⟩,(R u57 Z3030 57),(R Z4463 u96 96)⟩⟩,⟨⟨⟨Z194,Z4857,Z194,Z194⟩,⟨Z1212,Z5754,Z1212,Z1212⟩,(R Z2240 u108 108),Z3471⟩,⟨⟨(R u74 Z470 74),(R Z5244 u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6801 u104 104),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u57 Z2512 57),Z3738⟩,⟨⟨(R u74 Z679 74),(R Z5431 u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1794,(R (R Z7032 u108 108) u116 116),Z1794,Z1794⟩,Z2830,(R Z4204 u96 96)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5623 u96 96),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z1976 u104 104),Z7578,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u64 Z3090 64),(R Z4607 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4647 u109 109) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R Z7592 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u96 96),(R (R Z5767 u109 109) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2247,Z3500⟩,⟨⟨(R u74 Z479 74),Z5266,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6843 u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u121 Z2542 121),Z3757⟩,⟨⟨(R u74 Z691 74),(R Z5436 u96 96),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1808,Z7203,Z1808,Z1808⟩,Z2858,Z4219⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4734,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5645 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2044,Z7742,Z2044,Z2044⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z306 7),Z4896,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u74 Z1322 74),(R Z5806 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2264,Z3564⟩,⟨⟨Z514,(R Z5314 u96 96),Z514,Z514⟩,⟨(R u65 Z1695 65),Z6906,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2611,Z3806⟩,⟨⟨Z771,(R (R Z5487 u109 109) u127 127),Z771,Z771⟩,⟨Z1829,(R (R Z7288 u108 108) u116 116),Z1829,Z1829⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4291⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5680 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R (R Z7789 u104 104) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R (R Z4990 u96 96) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1395,Z5850,Z1395,Z1395⟩,Z2402,Z3647⟩,⟨⟨Z554,(R Z5350 u96 96),Z554,Z554⟩,⟨Z1740,Z6961,Z1740,Z1740⟩,(R Z2661 u116 116),Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5593 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7439 u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2963 121),(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4835 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5730 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2214,Z3433⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5206,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1434 84),(R Z6386 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u64 Z2462 64),Z3713⟩,⟨⟨Z599,Z5398,Z599,Z599⟩,⟨Z1761,Z7009,Z1761,Z1761⟩,(R Z2745 u61 61),Z4059⟩,⟨⟨Z899,(R Z5612 u96 96),Z899,Z899⟩,⟨(R (R Z1948 u46 46) u54 54),Z7539,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3046 121),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R Z5632 u96 96),Z961,Z961⟩,⟨(R u7 Z1997 7),Z7596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z247,(R Z4875 u127 127),Z247,Z247⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5778 u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2251,Z3524⟩,⟨⟨(R u74 Z483 74),Z5283,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1560,(R Z6858 u104 104),Z1560,Z1560⟩,Z2560,Z3778⟩,⟨⟨(R u7 Z713 7),(R Z5440 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1816,(R Z7223 u108 108),Z1816,Z1816⟩,(R Z2876 u127 127),Z4243⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5649 u96 96) u117 117) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2054,(R Z7754 u104 104),Z2054,Z2054⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4924 u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1358,(R Z5821 u109 109),Z1358,Z1358⟩,(R (R Z2316 u46 46) u61 61),Z3570⟩,⟨⟨Z522,Z5325,Z522,Z522⟩,⟨(R u65 Z1703 65),(R Z6915 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2620,Z3824⟩,⟨⟨Z782,(R Z5498 u127 127),Z782,Z782⟩,⟨Z1833,Z7322,Z1833,Z1833⟩,(R u57 Z2945 57),Z4308⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4800 u96 96),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,(R Z5692 u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7801 u116 116),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R Z5020 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1401,(R (R Z5859 u117 117) u127 127),Z1401,Z1401⟩,Z2423,Z3671⟩,⟨⟨Z565,(R Z5362 u127 127),Z565,Z565⟩,⟨Z1746,Z6975,Z1746,Z1746⟩,Z2665,Z3881⟩,⟨⟨(R u65 Z853 65),(R Z5598 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,(R Z7451 u116 116),Z1879,Z1879⟩,(R u126 (R u121 Z2997 121) 126),(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4840,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),Z5741,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2233,Z3447⟩,⟨⟨(R u65 Z424 65),Z5220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1481 93),(R Z6518 u108 108),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3725⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5410,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1765,(R Z7018 u108 108),Z1765,Z1765⟩,(R u126 Z2815 126),Z4099⟩,⟨⟨(R u84 Z904 84),(R (R Z5616 u96 96) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1959,Z7545,Z1959,Z1959⟩,(R u121 Z3059 121),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R Z5636 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2021 71),Z7661,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z270,(R (R Z4882 u109 109) u127 127),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5787 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2255,Z3533⟩,⟨⟨(R u74 Z487 74),(R (R Z5291 u109 109) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u64 Z1626 64),(R Z6865 u108 108),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R (R Z2582 u54 54) u58 58),Z3784⟩,⟨⟨(R u7 Z720 7),Z5451,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z7255 u116 116),Z1820,Z1820⟩,Z2885,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4749,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z5661,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z7764 u108 108) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3327⟩,⟨⟨(R u71 Z325 71),Z4964,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,(R (R Z5831 u109 109) u127 127),Z1374,Z1374⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨(R Z541 u79 79),(R Z5342 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1718,Z6939,Z1718,Z1718⟩,Z2637,Z3837⟩,⟨⟨Z802,Z5506,Z802,Z802⟩,⟨Z1837,(R Z7406 u104 104),Z1837,Z1837⟩,(R u121 Z2951 121),Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4827 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R Z5701 u127 127),Z1123,Z1123⟩,⟨(R Z2183 u108 108),(R (R Z7823 u104 104) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R Z5038 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1410,(R Z5868 u127 127),Z1410,Z1410⟩,(R (R Z2449 u79 79) u109 109),Z3689⟩,⟨⟨(R u74 Z573 74),Z5373,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1752,(R Z6980 u116 116),Z1752,Z1752⟩,Z2672,(R Z3999 u96 96)⟩,⟨⟨Z864,(R Z5603 u96 96),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7472 u116 116),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3021 57),(R Z4457 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4852,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1197,(R (R Z5749 u117 117) u127 127),Z1197,Z1197⟩,(R Z2237 u108 108),Z3456⟩,⟨⟨(R u65 Z431 65),(R Z5238 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1490 93),(R Z6762 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3733⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5415,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1788,Z7024,Z1788,Z1788⟩,Z2825,Z4191⟩,⟨⟨Z915,(R Z5620 u96 96),Z915,Z915⟩,⟨(R Z1973 u104 104),(R Z7553 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 Z3077 64),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4711 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R Z5640 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2038,Z7675,Z2038,Z2038⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z296,Z4886,Z296,Z296⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5794 u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2259,Z3547⟩,⟨⟨(R u74 Z491 74),(R Z5308 u117 117),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u1 Z1672 1),(R Z6878 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2605,Z3795⟩,⟨⟨Z758,Z5471,Z758,Z758⟩,⟨Z1825,(R Z7274 u108 108),Z1825,Z1825⟩,Z2908,Z4271⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5671 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z7771 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4986 u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1390,(R (R Z5837 u109 109) u127 127),Z1390,Z1390⟩,(R u126 Z2391 126),Z3641⟩,⟨⟨Z546,(R Z5346 u96 96),Z546,Z546⟩,⟨Z1729,Z6947,Z1729,Z1729⟩,Z2656,Z3859⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5589 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1848,(R Z7418 u104 104),Z1848,Z1848⟩,(R u121 Z2956 121),(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4831 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z5707 u127 127),Z1127,Z1127⟩,⟨Z2198,(R (R Z7833 u104 104) u108 108),Z2198,Z2198⟩,Z3425⟩,⟨⟨(R u71 Z368 71),Z5054,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1424,(R Z5872 u127 127),Z1424,Z1424⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3707⟩,⟨⟨(R u74 Z583 74),(R Z5392 u109 109),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1757,Z6995,Z1757,Z1757⟩,(R Z2692 u20 20),Z4027⟩,⟨⟨(R u84 Z891 84),(R Z5608 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,(R Z7488 u116 116),Z1925,Z1925⟩,(R u57 Z3031 57),(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4858 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1215 84),Z5755,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2243,Z3472⟩,⟨⟨(R u74 Z472 74),(R Z5245 u96 96),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6802 u108 108),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u57 Z2515 57),Z3739⟩,⟨⟨Z680,(R Z5432 u96 96),Z680,Z680⟩,⟨Z1796,Z7173,Z1796,Z1796⟩,Z2836,Z4206⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5624 u96 96) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1977,Z7588,Z1977,Z1977⟩,(R Z3095 u58 58),(R Z4619 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20665 ok20665)
