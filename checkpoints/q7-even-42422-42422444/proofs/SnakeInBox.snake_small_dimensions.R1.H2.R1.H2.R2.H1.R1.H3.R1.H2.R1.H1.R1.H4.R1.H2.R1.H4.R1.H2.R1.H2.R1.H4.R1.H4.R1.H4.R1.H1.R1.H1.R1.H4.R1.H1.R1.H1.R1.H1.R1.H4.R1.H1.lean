import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34523 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391797) (lf 972859989864153110) (lf 155653)) (node (lf 53330676293649) (lf 7084252369413516525592) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663250566) (lf 864790090273521716) (lf 126457663250566) (lf 126457663250566)) (node (lf 123709958062288) (lf 1103492969447112726) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155211) (lf 3441009) (lf 118758262374436) (lf 1155211)) (node (lf 10994520702001000833034) (lf 8412670144302153367576) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793800333) (lf 8486367065097252634678) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040878251) (lf 7305577260705321746440) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013707411) (lf 1026906486276390940) (lf 122059079008326) (lf 12013707411)) (node (lf 132504104607889) (lf 1008892084880883740) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 1144034160575987770) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 936823496263729160) (lf 811059) (lf 811059))) (node (node (lf 10330573011789929414664) (lf 9328836666) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117039) (lf 981879282807029804) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610379350219) (lf 1144030862041071700) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 765693303332274196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3162443) (lf 108861986488346) (lf 1335435)) (node (lf 15235080355) (lf 8486276976612030644248) (lf 15235080355) (lf 15235080355)) (node (lf 5973254153) (lf 9371864822732938641460) (lf 5973254153) (lf 5973254153)) (node (lf 57731139018789) (lf 16443031590) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 3219847) (lf 114360350015526) (lf 112711552966797)) (node (lf 97318390243469) (lf 9371927857734559154200) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 8486511180285328752694) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 747672307484590088) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321931657363) (lf 1035922479140667403) (lf 7305793463174249873470) (lf 86321931657363)) (node (lf 134152566751380) (lf 9371864809538799108124) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002017000365523092) (lf 7822338327135587500096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 84671790792716) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 105562445103168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953567408) (lf 7822338316140471222316) (lf 12953567408) (lf 12953567408)) (node (lf 15101305037) (lf 1117015860944044118) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 118757188632596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 909820588183601184) (lf 4630814725)) (node (lf 15369412773) (lf 819738698957897752) (lf 15369412773) (lf 15369412773)) (node (lf 13893214411) (lf 8412697181293080428596) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 16443375696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 810731499300257799) (lf 111062083518506) (lf 1433739)) (node (lf 4228243495) (lf 7822194192156302082076) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 1008911876090232890) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 8191102041038283653128) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6641530511650192507012) (lf 1008905279020367879) (lf 7453376426261984362564) (lf 6641530511650192507012)) (node (lf 1107989974220161190) (lf 9150593952646429409308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288983) (lf 1116998268757917760) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 93467883945996) (lf 17114783975) (lf 17114783975))) (node (node (lf 10477894764999764770828) (lf 126452897726550) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8338874188302428700867) (lf 1116987273641639980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364418591) (lf 8486529217773582450784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227927) (lf 7453178242589612261398) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3490145) (lf 909835981346619424) (lf 1122439)) (node (lf 15503581351) (lf 1143997876692008984) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920104460) (lf 9150666023434607001652) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108016365720617126) (lf 1103503968992739416) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 1116976279532273688) (lf 108864402407486) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8412526031313100505116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322190992) (lf 1008922871206674490) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657386792662138960) (lf 7969849198544423469064) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 711652314142883974) (lf 100064618528822) (lf 8191327255104513048646) (lf 711652314142883974)) (node (lf 434205) (lf 8043591158634331406380) (lf 434205) (lf 434205)) (node (lf 123709622493337) (lf 1080976068271849548) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089087) (lf 909804097522712588) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 1117018061242564708) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 8486322028001467220020) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1843297) (lf 1103489669972656136) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 114359276273686) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3211583) (lf 10335027226) (lf 286739)) (node (lf 87046201075363972919787536) (lf 8486204919017992585240) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047012421) (lf 8486367063997741006900) (lf 7047012421) (lf 7047012421)) (node (lf 6778806339) (lf 1103489671180615706) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 3359091) (lf 7453367401470543560740) (lf 1155085)) (node (lf 783720904639398026) (lf 9371900836136794882072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 9150503894947532996662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723052202) (lf 8191020976244990836744) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14161207443) (lf 810742494416699403) (lf 118760812511306) (lf 14161207443)) (node (lf 3959873587) (lf 1116978477548388380) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 1117015860944044090) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 119307280490633) (lf 125351036928011) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 1080958476085575724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 8486529211176512684116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3342667) (lf 10335617050) (lf 1597603)) (node (lf 1351717) (lf 810731499703140376) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 8486457135990288580660) (lf 7047094281) (lf 7047094281)) (node (lf 1603338648727093284) (lf 1103512761730449446) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 130853024677926) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 9371954879332323426328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 8855464076158700388406) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574799) (lf 909801896485847048) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 1116987274916986924) (lf 882809987549134910) (lf 117108525670547)) (node (lf 34638307581975) (lf 8855392004271011168284) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 8412634137495366893632) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 1035933474257109003) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 8486421102795223040044) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1117019159478976598) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 882786897804951572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13288128544) (lf 13221568645)) (node (lf 125906229436549) (lf 9150404799263056248856) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893198019) (lf 8412724202890844700724) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798918) (lf 1103496271069052996) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 83566776221707) (lf 855777394668585002) (lf 1695879)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 1116998268757737530) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 96766150443016) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957683957892) (lf 1026919677798285323) (lf 8781541999571487998020) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 9150611967044938924060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 8486511185782886891584) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 108861046964236) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408724) (lf 139647037456470) (lf 120956816408724) (lf 120956816408724)) (node (lf 6778626117) (lf 9150611975841031946284) (lf 6778626117) (lf 6778626117)) (node (lf 140202833862875) (lf 9150666047623862812768) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 82470351667222) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3391845) (lf 999910174259494944) (lf 1122313)) (node (lf 11879637157) (lf 8412580072309605793816) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301387) (lf 918834384642457654) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047274597) (lf 134706147213416) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879456909) (lf 810733698323546123) (lf 122058542137406) (lf 11879456909)) (node (lf 106114751783085) (lf 9371756723147742019612) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 1144030862041055290) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192107217) (lf 7969876220142187741192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 1035927978913873974) (lf 8781650089261079969866) (lf 1253401)) (node (lf 69823350956091) (lf 8855247897879028072492) (lf 69823350956091) (lf 69823350956091)) (node (lf 123159866671256) (lf 8855446073854818779212) (lf 123159866671256) (lf 123159866671256)) (node (lf 1720444884563509310) (lf 972854492306014220) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819095707) (lf 1117019159478976523) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 918833285130829876) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 1103500665089097736) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 7453340372176197894166) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 909811792090497050) (lf 1138821)) (node (lf 2886000675) (lf 6641602569237720039448) (lf 2886000675) (lf 2886000675)) (node (lf 5436399625) (lf 7822338320538517733428) (lf 5436399625) (lf 5436399625)) (node (lf 15369789635) (lf 134703328296992) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 93469628776486) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1035911484024733720) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1008906378532274230) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 82472499068936) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 94561892663307) (lf 118761215164496) (lf 1220629)) (node (lf 12282388643) (lf 864776896133988380) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1117018059967332410) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 118757524684936) (lf 126453166161978) (lf 118757524684936) (lf 118757524684936)) (node (lf 9371810785588483047582) (lf 7822284272944942678060) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 999920078253801626) (lf 9371981933915436531796) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 7674737332057157451802) (lf 1409359877)) (node (lf 11611185315) (lf 810731501582188568) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098593296392) (lf 981883680853770292) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1099008066820260004) (lf 1103500667370799146) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385031) (lf 83571943604235) (lf 7969885243834116915238) (lf 385031)) (node (lf 1433647) (lf 8855473066865280729112) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 9371981917422762115126) (lf 14966972619) (lf 14966972619)) (node (lf 13503584177088541343790) (lf 7231862342004387381256) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117108525703317) (lf 864790088797028363) (lf 7674755366246876266558) (lf 117108525703317)) (node (lf 11437512784544503578646) (lf 1008892084881113116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 8412670166292385923136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 855760899175350284) (lf 8523800663) (lf 8523800663))) (node (node (lf 981871590588432522) (lf 1035940073810214988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 954857684774584364) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034767) (lf 8486511200076538052698) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 891794097059708948) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 14898937888) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 954846689523875864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 9371954894725486215220) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 1103496271203270726) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 981868287690473483) (lf 111062486171696) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 6715425576528734748700) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 981896874993221690) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 111059801817096) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 8191327254005001420868) (lf 30238650343447)) (node (lf 532539) (lf 9150666010240467468316) (lf 532539) (lf 532539)) (node (lf 8120901717) (lf 8855464081656258527296) (lf 8120901717) (lf 8120901717)) (node (lf 206716307046488) (lf 9396092940) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302559) (lf 1035951068658057312) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 9150666019036560490540) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612367) (lf 9150621013826612281444) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293467) (lf 7969741119849947774998) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10268778629) (lf 3359079) (lf 122052770775072) (lf 10268778629)) (node (lf 96768164659336) (lf 9371810764144247308312) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1026920777309962294) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 6124949611188743929864) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027202705) (lf 954848888546885643) (lf 111063828348996) (lf 14027202705)) (node (lf 12953460909) (lf 819740899860201500) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 126450683002938) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990160) (lf 7969885227341442498568) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143619768329) (lf 105557411708939) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705567) (lf 7084369473998944649260) (lf 69823216705567) (lf 69823216705567)) (node (lf 1794139) (lf 9150666036628746534988) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 6125012668180596998164) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966841503) (lf 1144040758518464614) (lf 14966841503) (lf 14966841503)) (node (lf 6912860231) (lf 1008905279020417076) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401054597152) (lf 1103490769752735756) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162411) (lf 8191246163922941165590) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 7453232287984164061210) (lf 1138823)) (node (lf 12013838499) (lf 7822194189957278826520) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 8412634130898297126964) (lf 5973352517) (lf 5973352517)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 3473785) (lf 104464745218086) (lf 112710479126669)) (node (lf 26941055082509) (lf 8265123213309972791320) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8265123229802647207990) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 693629111553441800) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801187861) (lf 981879286095626284) (lf 122060286967896) (lf 46732801187861)) (node (lf 3557072917) (lf 8855301932278463594524) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 1144040757645852730) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 7305586270103599759372) (lf 1728691) (lf 1728691))) (node (node (lf 32437673615379) (lf 136347495383051) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362592289) (lf 8486367059599694495788) (lf 4362592289) (lf 4362592289)) (node (lf 14832853205) (lf 1080983764853276758) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 972862188887408666) (lf 2483134469)) (node (lf 12148121765) (lf 8486313005409049673752) (lf 12148121765) (lf 12148121765)) (node (lf 12175202411205714526218) (lf 1080962874132316212) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892455) (lf 16443228222) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 702645113813434392) (lf 96768432144426) (lf 1302673)) (node (lf 7449485359) (lf 6641602571436743295004) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 918839882200645690) (lf 16040845519) (lf 16040845519)) (node (lf 17114734831) (lf 7231871349203642138632) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626117) (lf 98961818288139) (lf 936853183077679166) (lf 99516339626117)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9371900858127027437632) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 972854491231813644) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830107) (lf 1117009264881107028) (lf 2214830107) (lf 2214830107)) (node (lf 14161600707) (lf 9371900847131911159852) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 9150612001129799385178) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 999880488116797460) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3375457) (lf 104460584468512) (lf 73735)) (node (lf 11745419427) (lf 1026904284635545624) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 9371972909123995729972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846534) (lf 1103503968053215306) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 130853695766576) (lf 3288473613)) (node (lf 16040583343) (lf 7822230220953321111580) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1117004865827602490) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 9127657480) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 100064618299446) (lf 7674755370644922777670) (lf 84023517546408279781031942)) (node (lf 532533) (lf 7084360466799689891884) (lf 532533) (lf 532533)) (node (lf 6510288921) (lf 9150666030031676768320) (lf 6510288921) (lf 6510288921)) (node (lf 2007277) (lf 7305793435686459179020) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 1035953265466703883) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 7527091336166825705524) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144037465621479582) (lf 1103458883646619656) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 104463671476246) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3309935) (lf 107763145932836) (lf 106507)) (node (lf 11812520072) (lf 8412634115505134338072) (lf 11812520072) (lf 11812520072)) (node (lf 130306155323589) (lf 7822284278442500816950) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960227) (lf 5682263782215928414216) (lf 16040960227) (lf 16040960227))) (node (node (lf 1812111379) (lf 1008892087498440732) (lf 13154189380) (lf 1812111379)) (node (lf 132504104607917) (lf 918820090991296540) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1026940568519524410) (lf 14295916691) (lf 14295916691)) (node (lf 132506990543024) (lf 8191264170624869285896) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 48930482233365) (lf 112159514787898) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 864785690750566444) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275482) (lf 1026937269984608340) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 7231817312605183361044) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732817) (lf 6346382606463792283672) (lf 35736342732817) (lf 35736342732817)) (node (lf 127007486173379) (lf 1116991671687921716) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709890961617) (lf 1103489670777962516) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 8191264178321450680342) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 999881587628425238) (lf 286725)) (node (lf 87045020344130017658339344) (lf 7822122132363240767512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 8043645206227906461748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709823844560) (lf 1103500666028621846) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1269899) (lf 3457393) (lf 11006705700) (lf 1269899)) (node (lf 10994520702000933650442) (lf 8486457120597125791768) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 8855301946572114755638) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040681643) (lf 7453151213295266594824) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161191059) (lf 1035913683047514123) (lf 13288407110) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1026906483658801180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 1026943867054456890) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 119852807700491) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 1008900880973905964) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 9150566961834990714964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 9932374036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3195211) (lf 111061009776666) (lf 1597579)) (node (lf 12013887651) (lf 8855211858086892765208) (lf 12013887651) (lf 12013887651)) (node (lf 7046995977) (lf 954862082821095476) (lf 7046995977) (lf 7046995977)) (node (lf 1603338648727339076) (lf 1103489671985922086) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 118758396592166) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8486511163792654336024) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9150593966940080570422) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 9127067656) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 1035922481624170540) (lf 7674728344649111994430) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 8265096193911231774748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834291348) (lf 918839882871832640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007221) (lf 7010456379322219577356) (lf 2007221) (lf 2007221))) (node (node (lf 87421711769747) (lf 981890281211904064) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581246) (lf 918828887755554860) (lf 1581246) (lf 1581246)) (node (lf 15101304989) (lf 1144037459110920278) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 122055723565076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 909823886718533664) (lf 9463472261)) (node (lf 15369281669) (lf 7084369463003828371480) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 8855419039062914973748) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808365639) (lf 16443441240) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695883) (lf 810731505138958360) (lf 114360618450986) (lf 1695883)) (node (lf 7449468967) (lf 774704903586414620) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1026926274868150330) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 8781397851398063046664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822122132367603810436) (lf 1008905281637974068) (lf 7674737355146901635140) (lf 7822122132367603810436)) (node (lf 1107989974220161174) (lf 9371954881531346681884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769431) (lf 1144019866924793920) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 7453250294686092181516) (lf 17114783927) (lf 17114783927))) (node (node (lf 86322065875085) (lf 126450683002891) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1144008871808516140) (lf 1613893) (lf 1613893)) (node (lf 105784551419033653416149022) (lf 8855464099248444571744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 10066591766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3514795) (lf 999907975236206624) (lf 1237127)) (node (lf 15503646887) (lf 7822284261949826400280) (lf 15503646887) (lf 15503646887)) (node (lf 1495237412451287052) (lf 9372026952319524274228) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870067985174806694) (lf 134704670769240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 1143997877296545816) (lf 111063425695806) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 8486313007608072929308) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080978823360118928) (lf 1035944469373550650) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1657386792662138928) (lf 855758702970912776) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 819738705199775878) (lf 100061329932299) (lf 972886378143219782) (lf 819738705199775878)) (node (lf 368669) (lf 8264952087519248678956) (lf 368669) (lf 368669)) (node (lf 136903762026649) (lf 1117004865827684428) (lf 136903762026649) (lf 136903762026649)) (node (lf 69826438225983) (lf 7969930265536739541004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 1080990361923141643) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 9150404814656219037748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018385) (lf 1103490769484300296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3244351) (lf 855768595756744730) (lf 548899)) (node (lf 1335331) (lf 8855139800492854706200) (lf 1335331) (lf 1335331)) (node (lf 4765294601) (lf 8855301945472603127860) (lf 4765294601) (lf 4765294601)) (node (lf 6778806307) (lf 1103490770692259866) (lf 6778806307) (lf 6778806307))) (node (node (lf 42334217707533) (lf 3424627) (lf 7453376408669798318116) (lf 42334217707533)) (node (lf 1417261) (lf 981868287690981400) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 954863182332723254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129757540335786) (lf 666607518621007880) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12013756563) (lf 810742500255236140) (lf 122059347443786) (lf 12013756563)) (node (lf 12282405043) (lf 1144000075715264540) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1144037459110920250) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007251) (lf 81373255860236) (lf 2007251) (lf 2007251))) (node (node (lf 84122707067016) (lf 125353654517818) (lf 84122707067016) (lf 84122707067016)) (node (lf 1144019871287656622) (lf 1116987273641410604) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 120410684874907) (lf 9150611997831264501844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 909808493555613716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7969849208440028119066) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 7084360455804573614104) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159817) (lf 8855392017465150701620) (lf 7047159817) (lf 7047159817)) (node (lf 125909316706469) (lf 16443064362) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7231979452087373643814) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 8486529178191163850776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 9150611981338590085174) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574767) (lf 999873890375434248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 819754091852234763) (lf 7674737351848366751806) (lf 117110136283283)) (node (lf 65425170161703) (lf 9150539909450900865052) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 8855355995265201438784) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 1116998270033264704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 8855355984270085161004) (lf 5033730115) (lf 5033730115)) (node (lf 8265136760400524181660) (lf 1117024657037197398) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 13556596768) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 9371765728147973521432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 8486511179185817124916) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 1103500669115629636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433759) (lf 83572212318232) (lf 7969930282029413957674) (lf 1433759)) (node (lf 12819243183) (lf 8855211860285916020764) (lf 12819243183) (lf 12819243183)) (node (lf 7584096337) (lf 1144019866924613690) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 104462731952136) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230220957885309060) (lf 1026919680415924276) (lf 909834883848290372) (lf 7822230220957885309060)) (node (lf 4228341787) (lf 9371972895929856196636) (lf 4228341787) (lf 4228341787)) (node (lf 66526426882073) (lf 9150593972437638709312) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264484952) (lf 111060070252556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120956816408716) (lf 1008926172358901850) (lf 120956816408716) (lf 120956816408716)) (node (lf 6778691653) (lf 9371972904725949218860) (lf 6778691653) (lf 6778691653)) (node (lf 123710025195679) (lf 9372026976508780085344) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 91269531746326) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1677795333) (lf 3424613) (lf 111057654333472) (lf 1677795333)) (node (lf 11208532105) (lf 8486367048604578218008) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323595) (lf 954863182198292534) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 810733704162213916) (lf 12751536190) (lf 14026940557)) (node (lf 12953460911) (lf 819740897981153308) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 119852807929914) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 882780300735184904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768341) (lf 1035927979182309430) (lf 972891875701358672) (lf 18143619768341)) (node (lf 69823350956087) (lf 9150395803058917769260) (lf 69823350956087) (lf 69823350956087)) (node (lf 136354006204568) (lf 9150593979034708475980) (lf 136354006204568) (lf 136354006204568)) (node (lf 140204310388959) (lf 5682272796012252938260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 1117019160754192486) (lf 14966579355) (lf 14966579355)) (node (lf 5839052867) (lf 954862082686664756) (lf 5839052867) (lf 5839052867)) (node (lf 1585320401457315920) (lf 134699302060040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260711) (lf 855766399552307222) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 972862187813208090) (lf 1204357)) (node (lf 6644097059) (lf 774702702684110872) (lf 6644097059) (lf 6644097059)) (node (lf 7047159879) (lf 918833285802065972) (lf 7047159879) (lf 7047159879)) (node (lf 15369789603) (lf 134703730999328) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 7453250308979743342630) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1080947480969527320) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1026920777310191670) (lf 5436465227) (lf 5436465227)) (node (lf 1941709) (lf 7453160220494521352200) (lf 1941709) (lf 1941709))) (node (node (lf 29139004497941) (lf 94567328596012) (lf 122059750096976) (lf 29139004497941)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 1144039658134208570) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 7969660049559096819724) (lf 2023603) (lf 2023603))) (node (node (lf 118757524668552) (lf 131948912001035) (lf 118757524668552) (lf 118757524668552)) (node (lf 1144019320927797406) (lf 864785692227010604) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 990912328639266970) (lf 9150666041026793046100) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 891797395594592282) (lf 2483101701)) (node (lf 12148056227) (lf 8043591147639215128600) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593280008) (lf 1008905279020646452) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1099004218327990436) (lf 134701583761450) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 123154362793995) (lf 891803992664358950) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 9150620972045170425880) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 9150666024534118629430) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332299202606) (lf 6272640657369000624136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190661) (lf 918833285130780683) (lf 909831585313407038) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 1080949679992782876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 8486457142587358347328) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800631) (lf 882782497342226444) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 116554004594699) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8265096202707324796972) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 8855446081551400173658) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 8781559987581718446100) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 852000) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 83568655548440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 8486529193584326639668) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 1103500669249847366) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 1008889888475185176) (lf 114361021104176) (lf 1187857)) (node (lf 16040452267) (lf 810733698726395932) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 1008918473160097850) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 114358336749576) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447000599) (lf 1116991671687872523) (lf 972885278631592004) (lf 47832447000599)) (node (lf 483381) (lf 9372026939125384740892) (lf 483381) (lf 483381)) (node (lf 5973385241) (lf 9371972915721065496640) (lf 5973385241) (lf 5973385241)) (node (lf 16712122612) (lf 7453340366678639755276) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214846491) (lf 1035951066443415563) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 9372062976718496792620) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612319) (lf 9371981942711529554020) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326235) (lf 747680008495218710) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10268844169) (lf 3457383) (lf 91270471270436) (lf 10268844169)) (node (lf 11812520100) (lf 7822338305145354944536) (lf 11812520100) (lf 11812520100)) (node (lf 121509793849485) (lf 1035927976698921014) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161893) (lf 76974940848136) (lf 7584161893) (lf 7584161893))) (node (node (lf 936845489248239752) (lf 85767678558219) (lf 114362363281476) (lf 936845489248239752)) (node (lf 11879686289) (lf 8264961085922410414108) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 131948912230458) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990128) (lf 8191246156226359771144) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48930482233367) (lf 105562444922938) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216672815) (lf 7527091331768779194412) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909840411) (lf 9372026965513663807564) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 999903581552459926) (lf 1117024658312331376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912925767) (lf 1026919677798334516) (lf 6912925767) (lf 6912925767)) (node (lf 123710025212121) (lf 1103496267310956556) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 891795196571336726) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 93468823470106) (lf 1204359)) (node (lf 15235063971) (lf 774702704563159064) (lf 15235063971) (lf 15235063971)) (node (lf 7047094341) (lf 8486421107193269551156) (lf 7047094341) (lf 7047094341)) (node (lf 1859779) (lf 1103490771363348516) (lf 1859779) (lf 1859779))) (node (node (lf 112711552868493) (lf 3506553) (lf 107763280150566) (lf 112711552868493)) (node (lf 97318390292645) (lf 8412697165899917639704) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486484158687564480566) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 6125012661583527231496) (lf 16175177901) (lf 16175177901))) (node (node (lf 83417800140907063963435012) (lf 1008900883859898412) (lf 14496366680) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 9150449837458353291292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 1117024657037197370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019663920054450) (lf 7453160222693544607756) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85231410240267290920763402) (lf 136348770959418) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 8855301941074556616748) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 1117012562409111638) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 909817289648668704) (lf 4630618117)) (node (lf 11611185285) (lf 8855247886883911794712) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500821782538) (lf 1116991671688151092) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 61029942616163) (lf 16443277380) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433745) (lf 702645106632753163) (lf 7453277332776530870314) (lf 1433745)) (node (lf 3154468903) (lf 774704901707366428) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 954868679756480570) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7453232278088559411208) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670533) (lf 98965375336500) (lf 8191327250706466537534) (lf 117108525670533)) (node (lf 135802505322663) (lf 8412724189696705167388) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 1008911876090413120) (lf 5973401685) (lf 5973401685)) (node (lf 17114800375) (lf 91268860657676) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 119855827861590) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 981879282807259180) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451415) (lf 9150666044325327929434) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 693636808134836246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3408225) (lf 891820483057057824) (lf 188423)) (node (lf 12282290339) (lf 1035911484024504344) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 8855473082258443518004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108016365720846502) (lf 134703731245130) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957261) (lf 1035911484024225803) (lf 7453340386469849055280) (lf 5435957261)) (node (lf 1450033) (lf 810733700605444124) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1144026463994478650) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913457) (lf 130851011411976) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834835) (lf 100064886734902) (lf 7969903275824812474438) (lf 100615582834835)) (node (lf 532525) (lf 7527082324569524437036) (lf 532525) (lf 532525)) (node (lf 66526963769369) (lf 9372062987713613070400) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 7453367388276404027404) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 1035953267949748324) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 7822239241346715402292) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371954918371161129118) (lf 1103472077786349576) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 107762206408726) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3342703) (lf 108862657576996) (lf 221195)) (node (lf 11812503688) (lf 8855355973274968883224) (lf 11812503688) (lf 11812503688)) (node (lf 114912724033677) (lf 864791189785149494) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960203) (lf 666607513789169672) (lf 16040960203) (lf 16040960203))) (node (node (lf 1812127763) (lf 1008892087766876188) (lf 111063962566726) (lf 1812127763)) (node (lf 12953460881) (lf 954848888547131420) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1035947767908483130) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 8781559980984648679432) (lf 974947) (lf 974947))) (node (node (lf 48929945329673) (lf 116553870163979) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 918828887084318764) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154224209946) (lf 1035944469373567060) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 6641530511643681980440) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 1144013269854797876) (lf 113263053914246) (lf 113263053914246)) (node (lf 1013431976714764496) (lf 134700107366420) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178801) (lf 909809595080851478) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286731) (lf 3424567) (lf 747682203089240090) (lf 286731)) (node (lf 87046200935750735069642768) (lf 702645110525100056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436399685) (lf 8265006135112823734324) (lf 5436399685) (lf 5436399685)) (node (lf 1859683) (lf 134700241584150) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3482023) (lf 7969849213937586257956) (lf 1400971)) (node (lf 11745468587) (lf 8855392002071987912728) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9150449851752004452406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723248842) (lf 7674512142180183867400) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10403111059) (lf 1035913685531148316) (lf 130855172161606) (lf 10403111059)) (node (lf 1466419) (lf 1035913683047759900) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 1035951066443415610) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 972852293282758664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307280507029) (lf 119856096297018) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551833775) (lf 1026915279751823404) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 9150593983432754987092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 855765297221861396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3244363) (lf 114359544709146) (lf 1335443)) (node (lf 15235113123) (lf 9150359763266782461976) (lf 15235113123) (lf 15235113123)) (node (lf 7047159889) (lf 8265096207105371308084) (lf 7047159889) (lf 7047159889)) (node (lf 1603338648727339044) (lf 1103490771497566246) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 122056931524646) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 8855446045267516456984) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 9371954895824997842998) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 882780298318970888) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 1080958476085461003) (lf 7969876249829001691198) (lf 117108257235091)) (node (lf 134152566636692) (lf 8412670146501176623132) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232775721031) (lf 8043699256020504772672) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 1026926277485690944) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953567408) (lf 8265060173910305767468) (lf 12953567408) (lf 12953567408)) (node (lf 14832804045) (lf 1117018059967332438) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 9932963860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 12751192096) (lf 10000343173)) (node (lf 99517413499013) (lf 7822239225953552613400) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980291) (lf 9150566944242804670516) (lf 13758980291) (lf 13758980291)) (node (lf 61029808365607) (lf 2007144) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302663) (lf 819738704125280280) (lf 118758665027626) (lf 1302663)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1035933474257109050) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735759) (lf 93467615510536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957885309074) (lf 1008905279020367883) (lf 7969885260326791331908) (lf 7822230220957885309074)) (node (lf 1107986125593821334) (lf 8486529180390187106332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 8412697187890150195264) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 765688909446594572) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 136348502523990) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778560579) (lf 9150593961442522431532) (lf 6778560579) (lf 6778560579)) (node (lf 105785658223678075989245982) (lf 9150612004428334268512) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 855766396733489174) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3539297) (lf 936859778536783904) (lf 1368199)) (node (lf 127005875298467) (lf 864774697110732824) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 9372062981116543303732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454243941) (lf 1103512765085892696) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 1143997877564981272) (lf 114361960628286) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 8855247889082935050268) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966672) (lf 1080980466318344250) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792661942320) (lf 7305793433487435923464) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 819742003801809030) (lf 1008906381149601846) (lf 8781623065464292442182) (lf 819742003801809030)) (node (lf 1564735) (lf 8412526040109193527340) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 9150566957436944203852) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884563640414) (lf 936825695286984716) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 1080990363735162982) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 9371765743541136310324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332690018337) (lf 1103492968507588616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 122055857782806) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 882790193923620890) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9150287705672744402968) (lf 2617548835) (lf 2617548835)) (node (lf 5973352519) (lf 9150449850652492824628) (lf 5973352519) (lf 5973352519)) (node (lf 15504023779) (lf 134700510019610) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3506547) (lf 7969930278730879074340) (lf 42334217805837)) (node (lf 26941055131685) (lf 1008889885857857560) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 9150539923744552026166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857051963562) (lf 8781316786604770230280) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161240211) (lf 819749699509993516) (lf 13556842570) (lf 14161240211)) (node (lf 12148170915) (lf 7527136358968959959068) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 1035953265466703930) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219))) (node (node (lf 972861642219094152) (lf 126452897726522) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1144019871287656606) (lf 1144008871808286764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 999920078253867210) (lf 9371972926716181774420) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 972858889278324756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3440973) (lf 855768598575562778) (lf 1089541)) (node (lf 10773132750418740527108) (lf 7527082313574408159256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532535098593296452) (lf 9150539922645040398388) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 130307497435301) (lf 1103489672254357546) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 139275) (lf 3473791) (lf 7305793449980110340134) (lf 139275)) (node (lf 1062944631225090188) (lf 8855464059666025971736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 9371972910223507357750) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291535) (lf 74773770272776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 86321931657349) (lf 98959939239947) (lf 7969885257028256448574) (lf 86321931657349)) (node (lf 65425170161687) (lf 9371900838335818137628) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 954868679890862144) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 765688905285763084) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590655615114) (lf 1144019867797536832) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 1144046255204073558) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7969885233938512265236) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 13959299104) (lf 11074117765)) (node (lf 1368103) (lf 864774695634288664) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 8855446060660679245876) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 1103503967650562116) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1695903) (lf 83571944112152) (lf 107763951239216) (lf 1695903)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 7583965201) (lf 954875276826345530) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1035926877187244043) (lf 7969930296323065118788) (lf 1237015)) (node (lf 3959775259) (lf 8855473069064303984668) (lf 3959775259) (lf 3959775259)) (node (lf 6510288981) (lf 9371954901322555981888) (lf 6510288981) (lf 6510288981)) (node (lf 206716307161192) (lf 114358605185036) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8855473077860397006892) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862863) (lf 9372063005305799114848) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 7305658333195195957270) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1677860873) (lf 3457381) (lf 1071967769371164704) (lf 1677860873)) (node (lf 11879637129) (lf 8855301930079440338968) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 100061329965110) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161895) (lf 5682227753418909384712) (lf 7584161895) (lf 7584161895))) (node (node (lf 11879456905) (lf 85765799510027) (lf 130854635290686) (lf 11879456905)) (node (lf 16174686383) (lf 7084369465202851627036) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 123151745466426) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 7453376393276635529224) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 1116992772475125814) (lf 999913473465630800) (lf 13745439023113)) (node (lf 69823216705591) (lf 9371756731943835041836) (lf 69823216705591) (lf 69823216705591)) (node (lf 136354476007576) (lf 8486529206778466173004) (lf 136354476007576) (lf 136354476007576)) (node (lf 140203773386943) (lf 82473304375316) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095703) (lf 1144040758250029158) (lf 12819095703) (lf 12819095703)) (node (lf 6912794691) (lf 98961818337332) (lf 6912794691) (lf 6912794691)) (node (lf 1585320401457315872) (lf 16442818572) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7453223280784909303834) (lf 1335429)) (node (lf 11208532131) (lf 7084324427007554584600) (lf 11208532131) (lf 11208532131)) (node (lf 5973270537) (lf 8043699249423435006004) (lf 5973270537) (lf 5973270537)) (node (lf 1892579) (lf 16442523680) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 96768163708966) (lf 81000834017453136398098442)) (node (lf 3020251149) (lf 1116976278525362200) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 1116992771199778870) (lf 5436465223) (lf 5436465223)) (node (lf 1941677) (lf 8191029983444245594120) (lf 1941677) (lf 1941677))) (node (node (lf 46731190542357) (lf 954857688331354156) (lf 13959495760) (lf 46731190542357)) (node (lf 819754100241744018) (lf 8412580074508629049372) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 121510599237781) (lf 1080990361923141690) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 5682272791614206427148) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 131950724382778) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 1008926169741606998) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 7453250299084138692628) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 15369281699) (lf 8264952076524132401176) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1026919677798563892) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1103500667773452336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 126452897726475) (lf 972868785957175334) (lf 1187979)) (node (lf 3288719399) (lf 9371981900930087698456) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 9372026953419035902006) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 91268592222216) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235077) (lf 954862082686615563) (lf 8781560010671462629438) (lf 117108257235077)) (node (lf 105015642841255) (lf 1116978477548617756) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215052822) (lf 8855392024062220468288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 891789696731185164) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 1008922873824018516) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001999) (lf 9150593986731289870426) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326223) (lf 936830093333495828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 909831583300042784) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 981868287690752024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 8855464075059188760628) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 134703462809670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 1026904286984699928) (lf 118759067680816) (lf 1140957193)) (node (lf 12819226791) (lf 7084360458003596869660) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353743) (lf 1035940071326974010) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762097385646) (lf 118756383326216) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84022336846697872777953286) (lf 1116991672963498036) (lf 999906876395864132) (lf 84022336846697872777953286)) (node (lf 483373) (lf 6715425585324827770924) (lf 483373) (lf 483373)) (node (lf 66526426865689) (lf 8855473088855513284672) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708437720) (lf 7969849200743446724620) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 819754092120686644) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144037465621479630) (lf 9150666049822886068324) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391773) (lf 7453250300183650320406) (lf 3391773) (lf 3391773)))) (node (node (node (lf 684626317392527492) (lf 3162479) (lf 7453232293481722200100) (lf 684626317392527492)) (node (lf 96768164659336) (lf 8043699234030272217112) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871693) (lf 1116992771199549494) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032805) (lf 7453115184498247565320) (lf 8121032805) (lf 8121032805))) (node (node (lf 1204243) (lf 981870489734168604) (lf 118760409858116) (lf 1204243)) (node (lf 16174686381) (lf 9371765730346996776988) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 136347495612474) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 891787499989942280) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48929945346057) (lf 112159246352442) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 819749695953223724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 981901273039814740) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203706269886) (lf 84672327663636) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 35736342732825) (lf 1144046255204073483) (lf 35736342732825) (lf 35736342732825)) (node (lf 47834057990211) (lf 1035926877187293236) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025212113) (lf 134699570495500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244331) (lf 7674755344256643710998) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 7453250302382673575962) (lf 1597575)) (node (lf 11476983971) (lf 8264916047727113371672) (lf 11476983971) (lf 11476983971)) (node (lf 5436383241) (lf 8855355988668131672116) (lf 5436383241) (lf 5436383241)) (node (lf 1859747) (lf 1103500666968145956) (lf 1859747) (lf 1859747))) (node (node (lf 95118293049477) (lf 3539321) (lf 108862791794726) (lf 95118293049477)) (node (lf 97318390292621) (lf 8486484142194890063896) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9150566945342316298294) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 84671522357256) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980732527781374738436) (lf 1026915279751708683) (lf 14899019870) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 9371810766343270563868) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 1144046255204073530) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 6125012663782550487052) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 139646432919563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477601) (lf 9150449846254446313516) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 1144034160575987798) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 111060607123476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 11140382752) (lf 2483200005)) (node (lf 15369347237) (lf 9150395792063801491480) (lf 15369347237) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 1144013269855027252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029942616135) (lf 16443293766) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 702645114081869848) (lf 107763548586026) (lf 1695889)) (node (lf 4228243499) (lf 7084324429206577840156) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 105558888153146) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 7674593206973476683784) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 981883680853491723) (lf 972881980096708670) (lf 117110136348821)) (node (lf 135802505322647) (lf 8486511165991677591580) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 1026926274868330560) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 7305658327697637818380) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 123154362794070) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1008900880974135340) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451407) (lf 9372026973210245202010) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 84672461881366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3440993) (lf 972885277557686304) (lf 319495)) (node (lf 15503515811) (lf 1080947480969297944) (lf 15503515811) (lf 15503515811)) (node (lf 12248998395249496195084) (lf 9150620987438333214772) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071983720075411622) (lf 1103500669920936016) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2214731785) (lf 1035911486507892760) (lf 855780693203468336) (lf 2214731785)) (node (lf 62126769446957) (lf 8043591149838238384156) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 116554004594746) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 7231979435594699227144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 864791193341919286) (lf 7969930297422576746566) (lf 100615985504407)) (node (lf 532509) (lf 7822230229749414133804) (lf 532509) (lf 532509)) (node (lf 8120901657) (lf 8486457149184428113996) (lf 8120901657) (lf 8120901657)) (node (lf 1941725) (lf 7453376395475658784780) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 1080989262411497483) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 819754093999734836) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144037465621381278) (lf 1103475376321282056) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 108861718052886) (lf 3244321) (lf 3244321)))) (node (node (node (lf 352267) (lf 3375473) (lf 111061680865316) (lf 352267)) (node (lf 32438747504683) (lf 954846689658306584) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301325) (lf 8265006136212335362102) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960171) (lf 6124985639985762959368) (lf 16040960171) (lf 16040960171))) (node (node (lf 10134659219) (lf 1026906486007955484) (lf 114362497499206) (lf 10134659219)) (node (lf 16174817457) (lf 85767678803996) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1080983764853276730) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 7969930263337716285448) (lf 974931) (lf 974931))) (node (node (lf 48930482233353) (lf 116557561364538) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372703) (lf 954857684640153644) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558295504352788506) (lf 1080980466318360660) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293661) (lf 6715317487938654404632) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 7527136372163099492404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709958095064) (lf 16442900502) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211569) (lf 8781559988681230073878) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548875) (lf 3522871) (lf 765696601867157530) (lf 548875)) (node (lf 87046201075363972919820304) (lf 8412417942723020161048) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973270597) (lf 8412580087702768582708) (lf 5973270597) (lf 5973270597)) (node (lf 6913040483) (lf 16442933274) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3506545) (lf 855774096133701668) (lf 1663115)) (node (lf 11611234467) (lf 9150539907251877609496) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723248810) (lf 7969660047360073564168) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12013723795) (lf 1116978478555529244) (lf 114362765934666) (lf 12013723795)) (node (lf 3691421747) (lf 1080949679992553500) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 1080987063388209210) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023669) (lf 999873891047030792) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507017) (lf 123154631229498) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551833759) (lf 1035922479140782124) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 9371954912317672259668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 882786895388737556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3260747) (lf 118757591285786) (lf 1597587)) (node (lf 8338730055520019054755) (lf 6715425574329711493144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352457) (lf 8412670159695316156468) (lf 5973352457) (lf 5973352457)) (node (lf 1603336999258325028) (lf 134701315325990) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 11140923430) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 9150593950447406153752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 8486529194683838267446) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 891787497707929608) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339626131) (lf 1080958477897957420) (lf 8191237178713918963774) (lf 99516339626131)) (node (lf 1499191) (lf 8486457122796149047324) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 8265060184905422045248) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 7305604284502109274124) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581232) (lf 8412634126500250615852) (lf 1581232) (lf 1581232)) (node (lf 14832803997) (lf 1144039658134208598) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 855765300040679444) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 13153894432) (lf 11074084997)) (node (lf 125906229502117) (lf 819738700836945944) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698520779) (lf 9371927873127721943092) (lf 14698520779) (lf 14698520779)) (node (lf 61029808136231) (lf 1103490773510832196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 83571943882776) (lf 11409358890) (lf 1433735)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 1080969471201902650) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 7453250292487068925960) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230218758660702340) (lf 1008905281906409524) (lf 891820485338775620) (lf 7822230218758660702340)) (node (lf 1107989974220062870) (lf 8855464061865049227292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901719) (lf 8412724209487914467392) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371723958) (lf 107761535320076) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 86321998758028) (lf 136348770959446) (lf 86321998758028) (lf 86321998758028)) (node (lf 5704884293) (lf 8486529189186280128556) (lf 5704884293) (lf 5704884293)) (node (lf 123710025195727) (lf 9371981940512506298464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522841) (lf 909809593067241494) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1630343) (lf 3375461) (lf 972888576092618784) (lf 1630343)) (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 864791188308705334) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755045) (lf 134705073422430) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 774704907143184412) (lf 118760007204926) (lf 9731940489)) (node (lf 11879702701) (lf 9150395794262824747036) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898670224) (lf 1117009263874179130) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1657386792259289136) (lf 7674728314962298044424) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 819742003734659206) (lf 1026920779927552054) (lf 999907975907491910) (lf 819742003734659206)) (node (lf 35738356244535) (lf 8486313016404165951532) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007636) (lf 9371927886321861476428) (lf 136354476007636) (lf 136354476007636)) (node (lf 1720444884563640382) (lf 8191327223218675843084) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839556) (lf 864790088797077556) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 10067181590) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3309887) (lf 891797393312579610) (lf 1106053)) (node (lf 2885984291) (lf 9371648634557661675544) (lf 2885984291) (lf 2885984291)) (node (lf 7047094343) (lf 9371810779537410097204) (lf 7047094343) (lf 7047094343)) (node (lf 1876195) (lf 2007072) (lf 1876195) (lf 1876195))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 972867686445547556) (lf 80999653353768227677749252)) (node (lf 3288703019) (lf 1026904284635775000) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898083468) (lf 9371900852629469298742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974509) (lf 6124994647185017716744) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 94567060160556) (lf 130855440597066) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7822284264148849655836) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1080989262411497530) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 118757524684948) (lf 126450682773515) (lf 118757524684948) (lf 118757524684948)) (node (lf 1144019871287591070) (lf 7527136367765052981292) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999920078253867162) (lf 9150621005030519259220) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 81370840039444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3457357) (lf 7305793443383040573466) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7822230218754297856024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535097922191368) (lf 9371900851529957670964) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1099008066820260036) (lf 1103490771766001706) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 3506559) (lf 882796793409601574) (lf 385041)) (node (lf 1062946280693858444) (lf 9150611964845915668504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 8855473083357955145782) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 90169080578056) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339658901) (lf 98965375107124) (lf 891817186803892286) (lf 99516339658901)) (node (lf 11437512784544503578662) (lf 981870486714236956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 8265096213702441074752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 9395503116) (lf 8523800679) (lf 8523800679))) (node (node (lf 981870491076804746) (lf 1035940071326973963) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 9371864818334892130348) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 1144050653250650198) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 14496235552) (lf 13221601413)) (node (lf 30239724199971) (lf 918817891968040984) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 9150593965840568942644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526599) (lf 134703328591940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 83568655269899) (lf 108863462883376) (lf 1695919)) (node (lf 11745452199) (lf 9371720694350722990108) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 112155958018106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114718415) (lf 108860778528776) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238247673875) (lf 1080962874132037643) (lf 936856481612562500) (lf 30238247673875)) (node (lf 34638576050203) (lf 9371981903129110954012) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 8486529200181396406336) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 118756651761676) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120956816359564) (lf 1026943869403299936) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042021381) (lf 9150620983040286703660) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202833862815) (lf 8855473108646722584676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 118754235842592) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 9150449835259330035736) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849541) (lf 1008906378532044854) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121032807) (lf 630578716770140168) (lf 8121032807) (lf 8121032807))) (node (node (lf 14026940553) (lf 85771235573788) (lf 108864805060676) (lf 14026940553)) (node (lf 132504104607919) (lf 7822239228152575868956) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 125351037157434) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 7674737322161552801800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48929945346069) (lf 1144014370239397942) (lf 999917871512141912) (lf 48929945346069)) (node (lf 69823216705583) (lf 819749694074175532) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454554264) (lf 9150611993433217990732) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204243271902) (lf 675621314945531924) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579351) (lf 1144040757645852683) (lf 14966579351) (lf 14966579351)) (node (lf 5839118407) (lf 981883680853540916) (lf 5839118407) (lf 5839118407)) (node (lf 12986944728738332016672) (lf 1103489670241091596) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326247) (lf 7453376400973216923670) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 91269800181786) (lf 1597573)) (node (lf 11476967587) (lf 7527046284777389129752) (lf 11476967587) (lf 11476967587)) (node (lf 7047012361) (lf 8265060178308352278580) (lf 7047012361) (lf 7047012361)) (node (lf 15504007363) (lf 16443015204) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3449251) (lf 7453277330577507614758) (lf 95118293082253)) (node (lf 3288703013) (lf 1143997876692238360) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 1144014369366655030) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 675614717875765256) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801155093) (lf 94567328825388) (lf 130855843250256) (lf 46732801155093)) (node (lf 1482805) (lf 8486367050803601473564) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1117019159478976570) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 82472767504396) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 136348502523962) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592305) (lf 8412580083304722071596) (lf 4362592305) (lf 4362592305)) (node (lf 15101305051) (lf 1026940568519524438) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 104463537258516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 8191327230915257237530) (lf 1409392645)) (node (lf 125906229436579) (lf 8412526029114077249560) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 1035926877187522612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099008066820014244) (lf 134701986414640) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1187975) (lf 702645106632753159) (lf 999890383721447462) (lf 1187975)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 9372062982216054931510) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 7010510420318724866056) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136316053) (lf 98961818288135) (lf 7969930293024530235454) (lf 117110136316053)) (node (lf 105015642841239) (lf 8265123215508996046876) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 9150539929242110165056) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 909804095509102604) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 1035944469373550603) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 8486529214475047567450) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 972858890352525332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3318163) (lf 972881979022753824) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1008889885857628184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9150611980239078457396) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 1103512763877933126) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 1026904287253135384) (lf 11812012080) (lf 2214731789)) (node (lf 16040452263) (lf 7527082315773431414812) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 1080976068271767610) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 122054918258696) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 1144013269854748683) (lf 1071964470836527172) (lf 84023517438318590189256710)) (node (lf 483357) (lf 810742494819418156) (lf 483357) (lf 483357)) (node (lf 8120967257) (lf 9371981922920320254016) (lf 8120967257) (lf 8120967257)) (node (lf 16712106200) (lf 855760901994168332) (lf 16712106200) (lf 16712106200))) (node (node (lf 4228128799) (lf 1035953267681312868) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 7084369478396991160372) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926708908190) (lf 9150666050922397696102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 7453277321781414592534) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3285391) (lf 93469494558756) (lf 1138699)) (node (lf 11141415048) (lf 8265060162915189489688) (lf 11141415048) (lf 11141415048)) (node (lf 121510062301381) (lf 7527136373262611120182) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098345) (lf 5534689829625983565832) (lf 8121098345) (lf 8121098345))) (node (node (lf 1543675923) (lf 981870486713761803) (lf 122058944790596) (lf 1543675923)) (node (lf 106114751766673) (lf 864776894657544220) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 139646433148986) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 7674755336560062316552) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143619751945) (lf 112155286781963) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 9371765739143089799212) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224275530) (lf 1008922871206690900) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148553160883421374) (lf 7010456383720266088468) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53328528777241) (lf 1144050654123114616) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1080962874132086836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 16442884116) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260715) (lf 7969903249436533407766) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 7453277323980437848090) (lf 1204363)) (node (lf 12013854883) (lf 8412490000317058220056) (lf 12013854883) (lf 12013854883)) (node (lf 7047159877) (lf 9150503893848021368884) (lf 7047159877) (lf 7047159877)) (node (lf 1876069) (lf 134701181108260) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3187075) (lf 111061815083046) (lf 112710479093893)) (node (lf 95119232770189) (lf 8855419023669752184856) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 7453178234893030866952) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 1026915282369413164) (lf 15972810856) (lf 83418980840614172431630340)) (node (lf 134152566751396) (lf 9150503880653881835548) (lf 134152566751396) (lf 134152566751396)) (node (lf 9002984002601856041108) (lf 1144050653250650170) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897477251082) (lf 139647305891898) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 9371810775139363586092) (lf 12953567408) (lf 12953567408)) (node (lf 15101305045) (lf 1080987063388209238) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 114359142055956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 909818389160312864) (lf 4630683653)) (node (lf 12148056197) (lf 9371756720948718764056) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 8265123228703135580212) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616103) (lf 16443326538) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 774702708119928856) (lf 108863060230186) (lf 1302667)) (node (lf 7449468971) (lf 7527046286976412385308) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434573) (lf 981890277923356730) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 7969741112153366380552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 981883684142137396) (lf 999903577860980798) (lf 117110136283269)) (node (lf 855784546461073558) (lf 8855446047466539712540) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 1080969471202082880) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 7453232280287582666764) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830101) (lf 125353654517846) (lf 2214830101) (lf 2214830101)) (node (lf 15235375299) (lf 1080958476085805100) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418639) (lf 9372063002007264231514) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 7010456384819777716246) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3473761) (lf 999906875724562464) (lf 581639)) (node (lf 12282355879) (lf 1116976278525132824) (lf 12282355879) (lf 12282355879)) (node (lf 12248998395249496195084) (lf 9371981916323250487348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1108012517094375590) (lf 134704133898320) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288473609) (lf 1080947482781679640) (lf 107764890763326) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8264952078723155656732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898670284) (lf 981901273039798330) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129454063665) (lf 7453340364479616499720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 954863185621057590) (lf 936857581124190278) (lf 6715326495144419672198)) (node (lf 434221) (lf 810742496698466348) (lf 434221) (lf 434221)) (node (lf 136904298930389) (lf 9150539935839179931724) (lf 136904298930389) (lf 136904298930389)) (node (lf 16376496348) (lf 891789699013197836) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596059) (lf 1080989264223535204) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 8412535051706494795828) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144036915530023070) (lf 16442785800) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 111060741341206) (lf 3277089) (lf 3277089)))) (node (node (node (lf 614411) (lf 3408241) (lf 114360215797796) (lf 614411)) (node (lf 10994466657705893576714) (lf 8265096191712208519192) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323533) (lf 8412580088802280210486) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040878283) (lf 81372987424776) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403094675) (lf 1026906483658555403) (lf 118760544075846) (lf 10403094675)) (node (lf 16174686353) (lf 981870486714007580) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1117012562409111610) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 8191291192222633558024) (lf 811091) (lf 811091))) (node (node (lf 10330573015638421454868) (lf 5771837451) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200686117047) (lf 94563771826220) (lf 140200686117047) (lf 140200686117047)) (node (lf 12765570287405265141786) (lf 1117009263874195540) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 7969687075554907602964) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 702645108646051864) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457193447558) (lf 7822284277342989189172) (lf 126457193447558) (lf 126457193447558)) (node (lf 123709958095056) (lf 1103490770423824406) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244337) (lf 8191327228716233981974) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p34523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb63cf9040a5d71a5415552e98d721dd2948d2910f9d203e42b880e90170b0402e81dd255e48843f4888f10154b9e84f92e586523f7a414c81110511fb644f87c88f0f00343c387eca5c703dc0b58154a5c3020c0f592d4a5bf009c00983e4a4ef49dc141519f8092467a129c05d04a54b761aa8af680eb018403a52db81ca125c05952d98cda47523d8c7b101654aae02e92aaa5af03c425480d0a5ab03c425580d0a573003495c87a4a5a72bac1b58af6a5a30bac06852cf85da0342966c39b04054b2e14582dea47b48f405952c98576488240ac8151047228441152c7810a0b1c068523f816648fc0ab433986720e4a962c06505920342961c22d06b20b7a960c4ab0bbd4afe14180090335024e0178092a57b49ac3fa52bb867209e295cc88f0f014ade02c817102ad4ad61b38202a5671eac05952b185fa0e92911d22304a54ab695680b2a457016491552af869e0dd2925d26b0ffd48ae019806e8f3f05c406e82b50f3d486e02c921a85cb0e6c172479f80b21e7c42b87ed04a20024001922a8f3f01643cf87c5249548f691e8254a55b1ec4406c877101948061659200a55703ec0ed807d069e0ca40cd9297255349043e65231801a02cc918877ca54f215c3fc52a581fa4a82951c0cf09cd4a8603181ef02c14a7e10b82aaa53b1eb40595233869e02cc919819aa53749b41015299a4d61e9294bc0fb02a94a5627885af0af14a4e165838ea52321dc3fb528f811e4a363fc88570f5120de04080e90542496a3c5c78b106d1e1e42b8786a51713bc2aa92088f231e44420528989d217b2943c7270e992136451884c912b225c44a47b38f6602ca942c84b10c622ba41dc8a31075470e3f891c305bd495e92b9220a507135c37a52818e6216dc3b4520183d20e4a8c8c6672321229645388a5240149fe25680d0a4fb12e42ed527b81ce493a90cc0b9017e486293cc27f24ef02cc91887f2a4eb227c3f8527383e20342938c17100dd49be44787e8a4db1f74935c88f0f35498e02e9262a4d3016c059923f02b1499e68a835318b549960668392a48b1fcc92282e0a4c700c403747a391421e8a90ed21d05c149868c18866a4bf1894912c705244a219a92ec0eb24b70134051525980fa0174108924d24af09fc3f3925591421fca91ed23d0fd1494e02e924ca4a3074c0db80b301221eac44f87a0a49f020402180a28f6b2b24571822b16891e2e059878b0f691ebe3d780b2902f223c40b524d8422094a91dc0fb2475492e037800102a9492604782df248f1e8c922c8a10ff9490e04384a701a148ee91d80b2a483223c3e0523f8f8248f644787aea4771ec43e181548f7b227c3de477b80b61dea90dc06f0166486c3cb523990ee1f3a91bc1db02a91f9644f87e4a46b22843e552338f9648c645087aca45f1f64102522d81c21e0e10180b324361f620d6c08303591dfe1c982cb074d1dee07d80b30f561eb43d7877b0efe1e0c3ec87cb0f8208140ce85af02ad48ae0aa806f24531ef444f8796a44f1f6c3dcc8a10f71489645388888f131e243f652238fda02cc3c487b28363020c0d85221842209420d8c1050361487e16f921d81661fec90dc89f0f55486602580a2a42f02e490ac0bb0725220e45686e30f1f1e3c441521381ce01d2908c7270ece46168c2874aa41f090418f520d810606c28c4c1f1096a177a1c6c72723110e2e1c680cb0715201e35f87708f27155c265867723a108863c98806843f087c110871aa4171cec3a952098a0e21043a787918f22226a3cac7951149481e0398190a40b07dc2f652038e5219bc3a552018e4e1da2400c8a3100147ee39191fa8f2b1e54448874ea3ff1cfc3a951fd8e6a0fcc29751fb86160c828fccb9706a22e123a9c71d0ea547de393874ea3eb20f428351f38e661da2401c8a7100547c62f591ef9076228c42d51ed826207228f5c59b0ebd47a62a083f322c9479e0a983308eab1c743aa488b91161c1241ec8971079479639d87708f1b1e344028330a3c714bc422c8390603229c42242ef86020bbc06851e18b5202640e551df8e7215148eec1530a61476e3849194a3b30b4414451d78d26166c2238484a3ab1d9437091d3914a229c43e51d18e96473e2f584e9912a225c42e44df89be02f427451cd8a76472e2768504a393004c01383e0a3570edc8d5431f8e460c7a8e3d1c71dfa103c77851c7a37a3c042098eeea38b1f948e1c89f0ff5470605c80bd0bad46fe25a81ef0bad46f6212840d1de90fee03383fa8f8721dc3e1421b8186032401542198432086c38d51bb80ce12bc1fd51b9897203428dbc5a1091546d62d0848ea3671a843af47578e3a1d5a8d8c71d0e761d528d7c4ab09cd46b616686d4a357021c257844ea35317d43af51a78e46090431b519d810e0ec48ce51a58952176603383af07f917562ec80cd0ba9468e25484e6a343018425483fca33f01840778074a33b119c253844ea33712a41fd5199849208dc01551978e1646562d4875ea327087414451918e9a18948c7c89310d3228c434518d8b421d7a8c5c65522f946263a691878ece46164489183914e22928c0c10d03552c6658c835106ba2c1a58ccb1906ae331a8bfc4f709f200aa8bec21d059e099a8bdc5af09e215da8bcc541098a45c28bbc5470aae34ea8bacd410a82352a8b9c4c7099635aa8b8c3f30859) (ReplayFast.packedGroup 6 0xfde02f83f6833f01ec0cf425780ba095a12ac05d04a9055e02d815682ab016c0aa443780fe10da21dc07f0875024603c8090812b01e404a48778992116a141c07d050510f603f843c90eb225c4454849912e2122402c897100921ae44b886a9057228c41547d591461f523c0c88f0f011f8e44787e28f77223c3dd4863913e4aca3bcc89f0ef1208644f88749027227c41047d790261f5a3e3c8130f8d2186431886090a7218c429484b90c6212a420c863108120c64318830903f218c40f4873910a21ca417c885105d2076442881c90db22144364785914e1e12438c8a710e12046408887a90af215c43c47df90ee1f7a3bec8a10ef91f8645087e08e0b2234382478591121c12006c78500191e063c0800c8efb1df400647798ef200320b1c0dd00b2058a1bac34f03ba0af41ba4f9580ba4b227c9c0fb00b648da7c5c5a723d91e6e0e9879a9efb02148ec4f4380ce466a763c0ef2345113e043844e8157020405540a78102029a318c71f0c610c8e3918322901701948c5426780ca099a144c08505111ff604291928a3b1c8428e415f80c6057a0b3c06302cd029604080a48147020405140a9810202a20b0c06302c118be38f862e8c6f1c7c31b46338e3e18ca31ac71f0c69148e39085228a3f1c8428f451b8e42146a290c7210a410c863918320864b1c8c19247f3810646020d5c083035506a604181a8835f020c0d743ff80ce0ffa200c06708011fc639e87548fd30edc8dd47c180ca45f23d6c47f0ebd0e7616c927e816702cc871432b8fba080a172d1c304fd081e0e9839d065506e634e875e816706e410382e501664342140c17d040902ce15b80b320323ca480e901100f20a4410887c081670774140805d01663b1c7a1904101be00bc1cd81b706563e540b187ab82d20ff20b1d29b00dd02ce15b8063042202cc3fc8162850301ec15b90931d7640fc79f834f01be06dc017829105010b9617290d08f3701ec07c81b503350b9617290c08987186c01543fd81fa0fb603181628657037c0bb81b52536498a172c20703720ff484f90230167084402e816900fa0adc03181dd069e0fb414187f50fe6223c45087e90f5a1f6c3fe88091f3a0614884904b1da203741cd820905ca202c92680b306ee130c2f2832b08561a9c8ea43fd80c63e4c1fe8e9f20221e6c84b8f7c8f370e6c0eb80df0422017403e82b7010205dc93187970f36227c44787ab0fe21f743ff80b304fe082410182e505160a3426181b3202a497481a43fd80c60fb484b8f8a87db0adc03e8211069e0a0c3f988a10f5a1fd444787e90f02077402e80f90d5206d475480df006202cc926800d092218e41d483ed07fa41827c5c2b700fa08441a782830fe6228440487fd0f5a1fd444787e903ba01740318e831f16037c1cd80b3249a0b941bb84910c721b5c35387611f661b5405d80cb2086057a7c9c2b700c63aec80c903f01be07741a7839b20ea3e4c84bc0fd02c541d60bb81b505c6080a0b2c06302c9410e07a8013069e01f415b808105061aa43f981b31142028c3fe92ca840f43440dc909f040e43027ebc6a105513c462d481c8840f0adc03e8211040e3c44794901105221f0613f87f311421ff43e04f1184220adc7a5904b01b20a440db87ca8ff303d407e86a90fa31f440db81b51e211f4679b81bb1f151f2e03e834f05061fe442b87a90d52000404747c1856e1f02103d023042201f402e82b703ba0d3c14187f30ff2228442b87ad0fb61f443e586a9033e03d407c82b700c63e74825818301c20e6c103815f016607bc7e7c5b122151f2e07381b3249e0a2c3e54833a09606d47ce47cb8fe622843fe82b720961f06070839b05bd1aa603e81dd069e4bbc0cd42e380fa1f7c3ed887711421fdc3e592be85034a3c14041b98372438c171901f212e42ec7eb807b03ba0d3c07d82c104220ca414187f50fe61fe444788a110ae1f0440487d10b724abc0cd81f520850b8e17186a921823f7c194821100fa017415b88331e520a4492b48338652084403e805d056e0d3c97646a9856e424c80c8fcf1e7e01f40ee834f01f60a4414087f910ae1f4497b819a85c70b8c35490c0901f1a8424246a9a046084403e82b7069e0a0c3fa888f0fd2017415b92e7244116e60ee805d06524a5a171d01905c6038481f42e385c605a4196c04300c2484a171cfcf01f6016c0ee9093069e01f407382b7106606cc927880f05161fd43f987f9111e228442b87c10f5a1ff440487d1252e055c05981a1065a13c42dc857710a6218c457903f07360b8c1bb86a90ec920ce7e780fb00b607741a7807d03361f3444787c125ce4a5a0dcc1b921c51f2607d81db00f61e5c44f87c9069a066a3e2d2db092e179c3d5889f0fb220cc10482dd099d1e7e03d92f083731e7c84b90931d7640647e7807d069e077407d87c5033606e481f4fd58ec21752407c07d01020a0c140820f0516496c83a47cf8fea1fcc44788a10f821eb497981568f8b037c02c834f00fa0adc3e687cf111e21dc3cd87f70506000c938903e82b33f0493481590b7a1f1440783789f8316ec2dc92ad06f11e7e9738fd51d3e407c7e081e10f3e40427eac2c100ba01ec97a81dd1faa42ea97bc1b7207d100e0338402a5eb0d3c10892ed85061fd444787e924413f567ea92ed1d8d4bce2dc80b2a5e30684977d2910505)) (q (ReplayFast.packedGroup 6 0x16e47e387f9030609bc0a0903b062e00e4149822c845f427c15d821100fa017404a822f25b61aa476f8e751d520d3c955808105c60a0c74982050fee495403185e124724a740cf84910ae216c477c81ef237e034477682cd09463bea354cf4b213e438c02182110d524aac07c8fdf25c63e726f2d0e304221aa407c8f9c845f025484f82bb042201f402e81b325aa4b6c1178de51dbe39d4754834f01024b5c0da828305463a0c3fa92550096490494e80a50b721244749806301a207bc77c84971dee188623e875e845f3d2c96d81b30576084403e805d24f60a2c13f9255253a438c03080810922034410882bb036649ec145827f0fea49bc02180a5106e4b9c23d82bb20fa44348788621008208ba973d2e703de442c24b9106a5cf4b947ca52d5a13e025416692d51cea4b5c1518688a5ab0aec10892d51ea61f441a7804505061fd492085b91e364b8e0c18074a5ab06cc96a52db83ba074c82a52d7836649ec0518ea9009606d474152d585ce49ea377c6ef0ebd4b2e06a802f00dd4b2606784e0a57f07c41c452bda5661e5c037800100061aa2959c34f057a1fb493a92b300120a0a95bc6990ebd4ace1a781dd03354abe16581f125a940660f88e3e845f083c13f9019045d4ab60768074a523050c0a58101063d49b636a86150d15434635d80d0812b0254868526381fa059a1cec1ed00c60e728dcc1612327009c1fd5159840a02448a0c7a30fb5025604a90c0a0eb40d41f25041896a100a71fc2d923711f2625a8400897f183c345428f8f761e92103c6150cbd02ce347868a812b408c1038169213e084415a80b3052209fc95387a901b201f402e904b03a606dc94887b32082025401d8ed121e2467c88384bf2325081e811909f04220ad4059829104fe4a9c3d487f70fbe036403e805d2096074c0db82050f66410404a85e10922114425e8ed1220e03bc27040b3a0463d2c825909f01660a3c768820702d205dc0b88f9d1fbe1f160f684c181fa0582103c1d3040e1f247ef81ed01fa13040759107084e44240c28160898341d483e804b04220ad402e84c1220e49a43e280a708fe46ea3e2ce3f246d130607e804b01c201f4260828b014e11443e2910b084e44240c292a090f749b410247c98f9203ac883842922191f26103804b03a6038443d91410516028c05381b308f61f2493190f090f7074c070807d056a017488391590516028c05381b308a21f243e2806f221600d420890f121f61a9e1d783f5896a0fea172d0f108f6441a103c2071f390a3e0738043051e05a403a428f87ea0b9400080e72096427c0598fb303124ab40e980e122120a3c108807d056a017413f919310f61fd492a86d70c72490494e815709221a9c293910f22161db492643f585ca4ab484f904b051e0fd2172c0e705c94ab60738fb303063f7a1fac05d01c201f40e982b5042209fc92a929d09221fd492080fb02ae1e041fa83a907f643ea821c2932085495e92b811aa07f1eec920903ea08300bc06a9040a5531164048529b869a48f294bcf5d0c823d82948c0e1036e0a44820528f8bd20812946c1570f860032938c4a909c149a607581c508fa02928a0c0e101d6084402e82b300fa09fc43d91930fea495431c86d724d64a740378491006a0fc4271847b08024502931c03500dd49761d783faa4b70ebc1f0515983a60384108805d056601f413f887b0982495431c929d09220fc4200915889830acc03e827f23264954260929ca4b31c743af52578f7a1eda917c863245d493616c86d49f9f049c119802a85cb010c82580e1213e084405982e51f6605a49268fcea4a3140c08e4fcf81c2074c108805d056601f443d827f23261fd43fb925524de48e43ef929d1f3a094435381b501f20c9c8878205033a0e2c3b68fce8b6b16d42d8815725520672927c1f10bad4936145917d0145484e9098388a303010c8c0524984a20c9c1c4524583da059291ec19b25220a0a91bc2a50ebd48a62d2875ea4470864125501fa03e1d7a83ac0df05660a3483a4047808e01d2910c76d071d484e16c876ea3db443432090faa3b305a47d951c38952100a8dec47f014d46ee71f875ea34703f40af519b8d2a0aa28c9c2b3248a09fa172c04301ce01f41ca82e523170a2c8c0d27b22fb3c4405351778d261d7a7fac025020e0c8412547ad9c021eb47fa517590961c1286dc0fb03a61e943d392410fbe05541018327072a0e2285dd26b00dd425e075847b014d424e1d783e4a0eb083c019827f257a01ba821c039041e4106047928d04fd40fe08e853b02ad40d61da83b30e35407e02682a50906029a80ec06f24523e4a80cc7e30fe9405643085eaa023051c453c5a703950d1e06c80390532228a059d09f01660c9c1a3909f01660c9c45390c09f67010c03a48a7a046084415a8f950fce4954141834f21c50d1e86d901f21760af41a7821105061fd49378250867f0cfc38983468f8b03943e2415983ca05623e7c1e30f9d1dee0ef877a85cb0acc17247cb857a1f2a451c0792491228602e9222913f017491e489781ae4942447c04500e91aa615e86a8911b45dc8ba488b83aa4b8a444c06725ad22160ea92b6812701e4049487b8576496243cc427237901be02c806e833701ec0cd425180ba094213fc07d04fd067603d819c834301ec0d0408f80f2023a21cc07f0871) (ReplayFast.packedGroup 6 0x23a3bdc04f01490de61a783788ef300dc02d80d70d5a222c3de87a08d5b06f404745bd8c2a1a1225fc5a3039d12f602180a487e31a842464377811e45041024375821606a21a6c1e1065205520ccc691097d02b60d481ad021a163204ad0c1012a0fc404a80ad1da2034c0b48075008612f204ad023033202b40b486ad012a1f14408428383da05820acc5f90ebd025604a80ad213e06641bb90e302d20d343568159019a07cc07e828325b61dec1ba42838576084482a834f05061fd4937878282b305a4260815886eb0aec108834f05061fd43fb926f101a095c1ba83790c7207d43b085bd0dda46b20acd2db01e20aec108805d0ff20d3c3bc828309224a9c3d4815902e23fe425284a11ffa3fbc16686ed111202042718f1b08a200bc0db809082b30d3c15d821100ba01f47e3815920d10dde96d80ad213e06641a686ad06ee07bc3fc8de50f3d380637684e69bcb05c40f7821105760d3c14187f524de12ac7fd92530c7219042008fee89871874261437782d2130425592db057608443fc834f05061fdc91c880d0f3e05f40b88ff70bee37943b0837703ea067c2b885d69bcb17dc419c4ab0bb91e7e10882bb069e0a0c3fb880d1f8e03ec0ba83290f3e419c1bc85710bee3f521a6c2bb0422017403e88332216412c88381d9092e1ecc953834c90671ab40b492a51023412c0b88fde8c9f193c329871a8ff341540b88fe88d5b3e740bb904a8b7b0aec108805d069e07743bc82830fea1fdc9379239101a095c0cf83790b7a1ab48b447ef8b4a1f46390875e8333066476847cf8b4e1d7a0ccc095015a427c0b48199204609bc07682bb23b21f443e7415981f60ca40ac879e8fc71d0c3b747cf9e96410c83e47cb87760ee438d47ad80fa0af4919477980fa0af41a79276833303b444740ada182066405683f181ba412a056d0230332427c04a83f1097a02b4069904b01c6441c0259269237616e615191bc815b02b425ecf4b01ae412a056ced101a602bc1658211015a07b48c0828b04fe1fd49378f95064e0bc41c440ad815a02bc069904b01c6441c137907d1fbe010c10880fb1f3a00f425e87f5231609fa25ec21100ba49bc3c09253075218e48d091ec87e3066484f83f10ef212f42dc8e7501ae3aa22dcc0450b711de61f8909f03321de476847839f2a1dee19383ec8ef3012c87185b9842202bc1a782830fea49bc0698f9525c64b922dac80d06e912f67a980d720a90fc684f88331bc90b8e362876e845f13bc2bb422d8b5e08120e2c30b063d0666860909f012a08b41179023038a077c0e981d105960aec108807d00ba0b8c79b9069005e01bc3cb87e524ea3e549298283064e18e40cc83930ef21db41d4906d0c8e410483042e3838a03a404081df03a60b2c171906900c612f495784b520ca104483041c5838a084415d83f1069b0d3414142e5875e3d0a0e2c2bb00ba01f4172879710c6084493a827f05161e743ef87e51f2a0c9c82581c50b723e720e2c2cb010203a424884bd0096028c0d98203072a0c0c1c481f1038912f603181ed01a107160259219038a029c0d986990ebe384c7008e59040a03ec2da42e5a45601bc016803501d241f441b82a1014e16a4172914b1cb6407a172c42905c908be811822d213e025411780e921c64b6c15d8211069e0fc4141422fa5b6025484f822d0576084403e805d045e0fc4141834f1ea600bc03787970f321e743f288630f461f7c929849120aa06dc048820508a2178425e913109ca1bb489a863f22650fc615d807d00ba1fd492a926b24de4a740379253092200d401783f10c723d6c2ec8f5c845f025484f822d045e438a358c6930d1516e615d821101f206d494d422f8576084403e805d069e4af414181b30fea495441b926b24de4a74915806f24a6124401a83f10c7242242ec908a845b427c04a822d045e408a2d8c6cf0edd08be11780ed1da108be768822f057616e42d846af8c1e18ba2dcc1b7209508be2dc822f1e951aa634782958d721a22117c06103da0b2c04080d109220aec11781d303be41a471f92af096a41b483290610c8e494c3f788110d5e1b64835422f80c207b416580810576084402e822f03660a5482545b99e960204171806105960aec108807d00ba1aa42dc8fc7052a07c47fc877b0f5e1ecc3d8926f254e215c3ef8f9504fe080c102832705160e542f3838b0606441c3b086d70dda1ac47fe477b83e23fe406684a50942125c7fe8fef220e1bb476384e30b421eb22dcc08105c6018416582bb042201f402e904b052a03340f8910b0ef616e4252849704fe443c883828b0dda138c23f8303070649b214ac2bb00fa01740688491052a0e543c146a980860b8c16582bb042201f402e81b325ae0294117828b054607c413f87f524aa490494e8fb30d5238047fc84970c42441a354c0fb02ae412c8858527036a44240c48f9c8b731fdc91c80fb0f9e0672171c1d303b63f1a14ac2bb042201f402e87af24de4922117c06100fa020493d80d10516124493c422da13e0aec108807d00ba025411680ed01d203c474f8edf1d5239d496d8ef7069e06dc171923d05064acc102800124aa1e8494e84bd012108b6811909f04220254117822d0b723b7c14a87ca8b730aec2d8d04304de41f2116c089057608440d981b70fa23aa482a8045069e0a0c3fa92410fc6))) (q (q (ReplayFast.packedGroup 6 0x212442d85ed0bd607fc46d8563136e270c27791cd0e621014297481989ea146a40bc59d10312036347875e88bb0edc20143e79c2627bc03d807f00f2205c4e983e708ba26dc2d28599135e396c4e643e787ce07044f4880d136e146c3888754901b205c4e9880d12420f9c0e089e90e3a15343af86a10d3e1a6c4d784df13b2278c1e484c72299205e45a8077102e240c490835b1352253630185fd074e4abc1d14903902e07044f4871d1ff9205e2cf845d136d0f9e1f38903136e205c28c880d12421a8473a490387ce203449086a108ba39d2428c6970df10f9e40b83e70a3207044f4871d10a23ff4490485186c60d7c481813d12990f9e4d783c300fe01e442889b687bf0f7c00b83e69d8f03ac0534ea9809e11c472cc3b107c1205e72c89b708ba07044f4871d102e1d7a74fc7170c69205e72c89b700fe01e440b89af078e2146763846288bb11744e98ea90b42213c4d7883d078e3a7a22ec07b00fe01e44288789139a166c4d784c5078e1174763c82d107a3a7e8e689c290a301fc03c8851105e3a7c4e6859b135e13141e3845c9d3f213c41e854d0eba07044f484ef0a0a0f0c1e589d90c5e1c3c3aa4e599c2627bc03d807f00f2117c4e68e590b4a167c4d789d31cb713142bd8851105e118272cc51d0e2207043aa89e888bf166427a851c838307044498e5a83830704347884d00f601fc22f89d31d521d7c390904b1d3d117e0e0868f1cea21344158e1313de01ec03f845e838321344158e1313de01ec03f81c11d52274c22fce592085070683389d913c619c4426882b10d2070470989ef0e4e01fc03c845f13a63b1c4db8f530a4214741e1853710ee188c3a589af0c0a2264349878f09961b84351868508e2119c7b24ec7a0ce2764338884d1056070470989ef0e4e01ec03f854f0f1237943a589cd101a26bc44d8447124221842bf83c323ae41ac25d89030bd617c42d681bf1d8e16322bfc83b10d2188c37f850488bf419c4ec89e31056070403f80790afe26bc22f89b720fb0f34231445f909a20ac03f80791ea614841e184c708bd15fe83389d913c619c442688690382384c4f7807b00fe1a4c83e89b71ea614841e186231386181437f857f139a111c34586850b1a0b4c2e386d48aff16ec2bf507da0ce27641e589c30a7a13b441d8504a0db13d429050678d22396c449884d20ce274c75490698e3e1d7a833ce5b1126213441581c120ce26dc834906d078e26ba836c07f1cb6224c426807b038220ac83389b70f1227342cd880d12423a4c835c0a1039d41a603f8e5b1126213403d81c11056419c4db8789139a1a442a78891230620ec70989ef0a0a13ac83489af1fdf166c393860f088e16347f78684a0d3396c449882b00fe01e423150679c2627bc03d807f00f23d4c2bd89cd0b3214841e183d7135e131422e506585fa1bca82ac24106493fbe35185ad0ec9396e70989ef0e4e1d3c2a389c290230f5c31a41c19d26396c0e089cd022204f409789b711b6155481141c183823fbc40841c18382274c825c98f0b2e0d4c4a68ff98e461d7a7f7cfef106201fc03c86930d221a544d789d91242118c1b1835f079a240c4a6813d136d3fbe70989ef0e4e226c34889d90ce21d327eac53d24111f563078684838307044db854f02223f5408887d5038226dc2a78ec72046273403f80790bd616b47f78893105611844d78edf8b363b7a7f7ce1313de07044db854f23ed3b1e70989ef09d6141c4e18865907616dc3ebc85b0bd507060e09055120607dc76341c18faa044470989ef0e4e01ec03c87d70382240c09888db0ab617c4274874e8faf1f5c4328fef0be11f563ea8fef8a86270a3eacfef136e384c4f787271ff21d2c449889b10c21f5482590648fab3fbc4db87d5022201ec03c85e7038241964819055827a396a7fcce1313de3fe482a50618c2600aa82ac4bb1c2627bc393874f1122460c3b286a30db2278c34786f0a0974814763c3611d8d410e4e6857b8b6615ea7a9c07b00fe13ac27a8f529fdf04442a790231fde273281dc89b0e9d408e03d807f0f1213bc8fa884e9fdf04447f7501f8e463ff634a875e9fdf153c70989ef0e4e3fbc25d883b0a1a0f0c7fe91d7135d3ff61e184c9079a278c4ec86970d5d3fee17e83a69ff316dc4e14fef91261d3a7f4c59b1fbf1c7c0dc4fd590b6217441d88950a0e1bf43a74fc7827614827d9c6130c2200aa7cec54f0a0e04440e74f5d89ea16327adc7110b19384e70989d31032168c7494f538afa273279bc4d70bfd3c6e36386c501a23bee26e85fe9df31b1c0684ef7827a0c8a776c1310a393b7e223858c9d8f236c09b894c9d5301ec03f85970b3e3a7e4e68789136d396603f80790b3639644d74e9392060d5c4c74e139c26206640c8e758ebe1c8c72dc94d06a6263a709c07b00fe01e470989030b4e16742d489b7139a26bc3c48851105e396626284609c27384c1ae89a89c27263c40c807b00fe01e41aa83571242240c2d3859d0b5226dc4e689af0f1221444178de508c2278c25d86b905f21bd2408c9e30d3620426f2c07f00f21fda40cc6951021205e3508811924220361aa898e8ff30bc41d047f7899211823fac8950e9d1f1625584dd01a11e26277857c800b017440c88170f121ebc00282528f5316a48f080d10f3f02040e547838b36164a101c2032282) (ReplayFast.packedGroup 6 0x169c2d4859d17d62fa44f18bee959f1a6c350869f17ee2fa443a8bf293871c4c0c083210c860d641ae8ad306b62d5c39d8cf30e7a05fc39287070aca168c3e3875f0c0616b434d869f09762fdc5678bf28c871cec3898181064233cc5f3864313863302321c35f16f20d8457b873f18ce0c1c65e873d02fe1c9438385b70c861d9445488af107621344308b7f0ebe1a6c350869f198e32e466188758cca396a321ccbd0b6e1c9438787070d461a94663869b0d0a1d7c21a85a70b3a32ec65f84ed0a7245ec42788490c8621d25bfc5a70b52167465d8cb9197e278e27685390a0a45ec22985ea93871c4c0c0832117ce0d7c5bc836115ee1cec679873d02fe1c1c2d1875f0d36278a0c0c73b0e4a04440c089c319f62dfc6798d051d260d841ac8af7197a331c09886a51976410c7b28cc0a08727a42db883923061d927b2c1810e76270c67d8b7f19e63414749835913c7331c352835f16f20d8457b87250e0e15942d187c70ebe180c2d6869f0976278c6614e939a0a1cec4e18cfb16fe33cc0c081110e7e1c943838bed17aa2fdc5f3836b0d4a0d6c1ae876716ae2b4c454813110762fac4f484ed17e2142c2d1875f0d421a7c5f483cd17e5341639d89c319f62dfc67981110e7e1c1c6828bed17aa2f9c1b5835b06ba2d5c569869b02621d7c5f585a3131a2fc2682c73b138633ec5bf8cf30302044439f87250e0e0d841af835915ee2de46338cbd02621a6c1838cbb0ebe13b42ce85a3197e33042d789e90a7220e48c183010f0a1d94321c6430a5d33ce6658cd586b22fea5bfccfb13860604088873f0e761cf43928e9302620e8c1d3836505b60b2c1c980b9019a07c43e3840119e60be46828b7f1a3a33547a9cbfb06be2e3268ecbf11a0f0d7c5c14b7f96fe0d7c5f64d0597d60d7c5be4cf389ce341c679866d1a09341e67b8d0b1a3a132c33683f322bd341667986a51a0933ce6798ce519aa341a749ccfb02221cec749836115fa2c2c4d78b0119aa39d457d4e9399f6270c088873b17f62fb473a8beb19aa26bc5f84e5b8d4a396a67dccfb1ceb158c3ab4e5b899247524a6c59f1299384e957860299f706044e18cfb06aa0d4c1ab8e1307ce2ae2709c181138633ec1aa835302221cfc39d83a3074e0d94165839303e21f1c1788b6316be2d744c68b6c9a0b220c3b34cfb86aa0d4c1ab835102221cfc39d87250e0e2d645eb8ad5181e30041b6813117fe263460285650b461d7c2fe86030d361a7c2d684bb1816301c567c6a513c719948ea49c38e26274c18f89c313c60d441ab835504722af24f1c9e315ee0d6c11c8aba93c70d741b1823916f1273657d835d1975270e389831f026e044439d89c306c60d5c4e689e3159e2e345bf8cd591b62632567c713136d27be303862493d313b429c850693c708e45be49cd93860d5c1b18713063e08e44d78b8293871c4c18f813713a60604088873f0e761c941d18365135e270c1aa89e3139a08e456249cd86aa0d944e682391581278e11c8ac293b321c443349cd86aa13b44c68539159e2bd42838247061220e45a586070f09270e57e8b0b15f6263458049af8aca1d5a4c6c4ed1319263e303925e83031cfc39d873d0e2606041ab8355131e274c18f8239159126a643088ae931f0d4c1ab83510222302462f8c3715c62f84098836d07460e9c61482cb09da0e4c0f887c71896263629c92810a0e210e41e88aa8f8f1594109c5a30bf9060639e821317ea0d841ac8b0503023312109c73d042604dc67141818f8e1cf4678873b1a32044439281310746338c1b284ed0a0e20fc41c882f230606043b447c78e7a26344c88537131e26a45fa8d0506c20d645828cc50b4625320bfc17f131e1f1a0bfc84319c605fc4d7856314b5210e10987c797ea0d7c1ac8b87198a0f9e17883a684271c4c190898f19e213b439f8c730e7634640888507107e20e44179183030247cc1b2836b074633120c0ccf10e76346438387110b5a16ec2db8cfb1a0a165c2c6875f086a17fc25d846b19aa0f1c22d417f8e2605fc5fa8903027a270c582417f99e21cec68c870706c20d7c0bf8b05170e26bc2d3855f0ebe341434d869f0d4234546868cd50ce60f9a0bfc9cd0e7e31cc67881530e7634640b4835f170e0d8458287250e0e0704088817f19c6169c09489d90ebe0fb428b869f0d423f6c68683c919a905fe183815309da141c41c884310060c043c287c706620ccc2998531042605fc0c081e506e6128406e88a093b31cfc09483ed1fc527362a48cf0931f14dc38989cd160a274c52d898f19c604f44d749d3825e0c824e6c71313870d8c5c389b784720c7a4d4c53719e214e467189af026e04c44d449af8e22147448185a713532fd41b08b04931f14fc6784921826e0c82481c713064122d62cf875e90a7167c28d43e78b6e13242f5885f10b21e3c8c186e725020b6c1b28397074233120a5c0ff035105160a580130289070674981c107cd205e38a862e8383205c4e68e1313de01ec03f88b5135207044e9857b10a622bc4e188db250107060e089e9102e273445a89a91c2627bc03d807f0abe270c4db87310b761e2442988af0ed2236e1b283a2916b07044f48e1313de01ec03f88b513a6157c4e189b70e6216ec3c48853115e1da41b4898e916b384c4f78537038227a403d807f0b6615ec427884d107a)) (q (ReplayFast.packedGroup 6 0x27a2996c2b511414cae0f3818702c14ca62ce81cea64f005c00e8023005245fc28f5325896e100a991c6150d194c8636586150cb10ce616a8338a63f11c498ec3b1089d4c6e3a187708b0f161c9065319877e1c6a12bc2bb04ad4c5e02983e2a62b04240b353138386052a988c3dd00a218d2987c72323654c3626c85fea617072c25f80ff24194c261bf83a2964b4c249858a07022e2c92985c11302322a02984ca3715c20454613530780c601840c65305912621a431153038d7e4c063a0876ea5ff13dc1f152fd8e7e1d5297dc70106354be62d185fea5ef1d0c1bf8772a5eb0f2433a8622a5e71c9c3a552f18a9a19cc977c3cb0afd4bb63ae92e78396072402580a6a5cb111c24652e38cd2181c311845b25b720c443752d78c6218bc02a8e58a5ab0c3c0958322a57b16cc2bb52b38d42028415552ab8ac2117a953c3a105b61b8a928ceb52136102c84e488190d62202786cf0d032d41560cb82a7810202141788239054d260611c832492fb158c3aa4197832e49444cd8ffb132a256c396891313021d343a7867113160d8c1af88ef125e47d482a8987027a153c4be498192260d8c47791f5130e226c43089950aae4aac9538980a55747d44c380c3018202fc00c80830bd613243d48978a4f349e43a952a78b5a16bc92a8984a5370c0429852798186030404380850e1e1cf439d88be832f065c9289010900f1d04403527785323d02934c4c70dc1497e1c983a0a4ab021c041859d0b21494e9058392a4a3482c06080bf07260e8a924c73d0ea5491e1d69230a47f030c05f808701061c4439d85dd0b29065e1aa81969f7b460c3b34f75810e02140cc808100460044349923e852b1a3c14a4f1f8e0a3c56420850492371a5c3af49158b52122a486c2fd0df122fe345868d0d1e1b520cbc90d032e245445f924892333e0c7ba81b71e15245e2cb8f1e917f1cb48fa891b0a9e1d3c449883b1e29065e4868f7724a2494c7b88919010622fc92388e7032e3ef40a98916a48f020404181cd027a491a929d2510102020c1ab88e702620732928c5a724930d5c473524786a6242a91fc3e509193c5604080830396071c2ce811124662462786c2f124793c267848f0d069e3c5291ec081010a4baa7c0c6770e993cb611e82a690af020404282f9200d1ece0408083038d127e24f86b38d66215c3d94f158102020c78a8f0c9e3f021c04185c90b213c260428f1f1e1206dc0dd8f809e133c7c04080851e1206d4796523389de141a7b8c087010616647b851e78e72479a904c4ed0a7e141a808c35512514016040801f0022020c80881c69ee313d42c94f6b8eba072a78acf7106523dac7dd81bd1e293dc60408083200a3dc40de8f1ca00f1a6c1554f7390da188a78fc081010a020c78f9007037a3dca7c2cf8512de0da44ae4f8586ce0db44d64f31810a02047984295810e021414a4f3185e20aaa791c23905593c360408083113b3c3444e42218e5a0882786cf0d1f0a06ec798478d8f1a22aa44ecf2320150886198874f04422272902c26f074d4806273848aa05740ac82b81b71ea947d604080830b46072a8f6c35113553dde00f80bf02cd3c8e7bb81bd1e453c360da81b71e193ce60dd8f38a3c316cc4c251d9809e029a111c223044a1c6a40ac49b075a0fdc40a843ca0bf01fc24e8862a0bb0b040f287ae8bd304cc19245e3a0ba178c2f4905ea0bb45442f3905ca37b03a414e80a6a3771cbc3b351a1a1ea1074888518b896e10028c0c2c7053645a610b8288a2973d4401b8fa4a283353c1ad8bc6914b229444851358ce218a48c7874ca2631f0413a510f8e5a1d2a885c6e321c71e3c44c50c18d1a1a4c227508b805e115404850898ae610da835c051028d419e32a8266a09748e43d38090a08742ec3d24f65a532023a749c03f24a1396e04282d101a1384e8d58d1d8d261a1a682c10b241933ee02d923e99e701540154b7f8c2e1d1438d428d8566083c146827e85c3491c17049e383ce04140b3445d895e1172454c1e905a20e22151c2a310eb03a405346438b5241aa0c0c4e30bfd05fe389873b0e7e0604190817f06a60d54321887519e60f9c5b1487586aa0d4c1ab83510e260c843838ad516b230143e3c5a31ff9190e39d873f03021c4c190817f06a20d5c1a983550c861cf439287070f8e30246008ad517ae2d642db836d250222a4457883b109a21844f1875f0d361a8434f8c0b17fa21d460349e38b4e16a42ce8bff17fa278c60147c786aa0d4c1ab83e716fe2ae2321cc0f07ce2db20bfc73b0c8633ec1af87c702fe0f9c5c64cfb8e761cfc0c0864319e61c4c1908bfb02fe2fc2679c565031e0e8c1d381ed121f0b2c1c947c78c861c4c0c0832107ce0d7c1b0890f1226347455d85650b461f1c567c3a31c260e9a0bfc64303021cfc39d817f06c20d7c5678abb16ff0e8c1d382cb072602e40f481ed0392071c0c585a90086029a567c3e70c85270e25c91ac82ff190c0c0871306422fb40bf89c315a60d8c1f38b56938716dc1d18365250222a4457883b109a21845bf417f8e2606041908bed0b6e190c39e817f0e7e1cec39287070ebe2b3c5ab836315a60e8c1d392010391190e39e818102fe1c4c190873f0e761c943838cf30c860d6c1ae835916ae2b4c5f68bd506d6270c5f885b7250222a4457883b109a2184567875f16ff) (q (ReplayFast.packedGroup 6 0x19c00e800f139e275680190f293a3007400783e50d3a0f824e7c51707ca0f8434e9364937b019c8808411082e45b42fc89bd0a2e45524ded155136b007400783e51fbe0f82483c71f11f31a748ca48b3893e241c45993571dfe01849a288d99db2102476648b3920e23644598411082e26d48b789d0916722cc46c8eff13aa01844de89d10cde23e478249bd9dfe275406480c5016e019c03089bd1d2a151c2ee8f052676139c8e349b587e626f2459c90711b23bfc4ea8061136a15444e788b313af3ba42048f049167236477f89d5136a154403089cf1e06241c03383c313ae471c45949d7819202dc273806500c23afc78293610c8227424e7c8d91dfe27544da8551120e102c20b89b5116722cc3a849618846458a483c90700ce4d544a1c06700c23b3a483c8d91dfe275424f8067120e273c4a184bb1dfe27540338061136a15442b38960939f236477f89d5139e26d42a885671dfe2754033916326c619bc4e849cf91b2127c77f89d5120e019c4a1c51707ae273c33a916311f3236477f89d5093e15744698131026e23e41b08942920f032405b806700c2007400784e107c2145c4eb89070cc23bba4ebc0c9016e138400e800f07c2145c033806112c31984778490780ce018443c46618cc2109c9a64661a2ba10ac8af449f80ce018424f8e810cc23eac2148fb09167224c41d850c8cc3127c46c806100ce3a047d780c9018a02dc7d8842b1f5a17dc77f89d509ce19bc33089d0893f032405b849f0822102c20b841526be3edc7da8fa91f7217dc99c449f80c23a2424f88b31dfe3e0c2b68e86916701840318e771cf623844598e8691c305cc29488cc893f018473d80611d12018c0c6849f116717dc470449f80c23a2446c80c9018a3bfc45989bd0bba175c2b383f309ea16644e88521093e23868f58e84893f1d8403180611cee07540328e7d019202dc02b84e709c21b5c35f846708f63a347418e6b0586035c24f48d98192031405b80610bc2403c4b08eff11c223647428e891d0e139c27085670bae169427a852107ae01840328e7d00ce3a0474593610c82275c4f348d98bc22584033806111b23b3a470c5e1268d236677f890712c2018476c806112c23b5477f8409268a3b3246ac8e10e9e480c3a8872511b219d446a53678c1a18c24ebc66f0cea275a9b2c01b001e051c0a189b98e4646524a8c81f1135225e03d8896920f155c2a685591372238409b813112a20d84483516f819202dc20a916b22de4d8427353638192031405b806722c2457433084e6a67313844e09338a6c303240628661a676177232ec6610e1e19729afc01d001e1c8438f83e51bf12586033896126b73e6c20b8fa4a68f3bfc9a35359882a440a4b0ceff00c64d640b4855912c2102c9ad856f0a2e4d767ed8171208d4d6e7f18171209d4d6677f806700c601849ab819111c2155c87f841722354d5e77f80670ace145c9aad3550846102c8815355a1de105c87c5353a1fa4d4620590f2a6831bbc13c500f9dfe019c03093411d9e109c80190ff201e3e6c9a2c5170acd403e03080630222062c9a0806100ce3b3c213934521fd3cd6241875e851f06f41474f279e4e403c0dd8f349e4f06f40da8f26a69f1d443c891cca69b10a48b1534b8e4e1d929a4c4470d094d1e2ab854113894d1677f856ca6871a84050848ea683104420780611db14cfe00e800f0d321a5c1f1533b8e824cea74cc3ad086d39e6062801b232a06aa737c5990ebd39b67368e7b1cd606dc73c4e6d9cda39bc0dd8e989cdb06f40da8e6c851f0244147811ca67b400c767523180ce0184767840f1db147ae03380611d16103c74050b78d2e18ba838c6070c45418e27691fc93db0be41d3415180c601844f6414f82a2053c9185003882210748774eff918a01843a98eff267a10442078f069f470d941a44f839f0615242ac89bc9f07234c2a088cc9dff03240628efe9d2b019c03180611e063a542948ef2918b23140308f831dae23147c18067223210548804f83819203143aa8eff8e7617724b4ced502e63a42462d20b12d223124f6c9a713da39fc03180611d5705ac74849ed80c6269c0308ea2934f269c0b881771ed9269e7c1816d1f8525a606480c50bb9238e06480b709c227048f548c5918a238c030871d134e3bfc4b489c10a2a1d7a4d3c9a700ce05c4838841720c527260b890509383032405b84e70d3213824d3c06700c6400c20b8ff092d3018c0308e951d5605ac744495f9dae3f940b68fa2918b23142b188e38a6e47fc92488e312be25a2471d20b249247fc06280c90bba14dc063933d11c60e4487489a70e6e0fcc4e049a7934e0dac4f648e3818a482c06485dd267a14dc3a9873d11c60e8a4e0c0c50192177403289c9137a27042f5885923061d94323863d216d238e1b2933f07e6272447189bca67f27b447189d0a67b019c88048e38e4a231e80a8768918b482c29b80c9018a234c47191ff118a177446383652679231e874836d118d4cf68f99015a02a22ba914c69924514cee03380650d7e198299cc4770ebd235699c88d49d3f16743af4965a3e21412422c531108a14124b0c06700c601847ee8ecf02e24122123c69f048e3a7c18f495f92ca2584998895ea673019c03293378c1a197a99ad2f10fad4cce39a917523f94cc627691fd0bd60c0442c532f822e) (ReplayFast.packedGroup 6 0x1054088806500c6018402b818b11622314442904f1fc6428c007888b03aa03dc884849b075a0072462c061093e0444031818b11621e5c3de8799018e1044018806500ae41347f090a11116075407b815707d60fbc00ec01d0ef92216030849f0222018c0c589e70f321e8c06384110062105406480b71d2a056427088d308a211ec47e88850b5a23148e788d491fb3f0c7448f16910b018424f811100c6062c45887970f7a031c07b888520a2078e0f1852d02ad221624f80f70f2e1ef43cc8031018e019402b8885111607541f5852d07de1df4852801d849e218a007c01d001e23d6233919d11c7117c1f048b98846391a063c067018e41222fac4ff07c1031e06388f5128610a445c849f01ba00c42fa88e291eb178477748e380ce018c7f940c7818e019c87e48b9818e127c0628067003606cc0da88b9035240c245cc01b0366031424f8943085206a40da8067206517d60ea887a851f1cac297884b207506360ea80dd10f5031e06381d500c6019c0ec8ff11bfe250c24f817700c2044414791a90bee17d4705818d1cf2073c45c428f80c6019c0bb80dd0062032405b84e108a23fcc2118fed00de11ec3cc8f190f463a22063c943093e05dc06e80310192031405b8067003639ec27089c108a2238c47a828f0ebe16a42cd847703563c9c063842311fa1e947448f5e91fb05dc06e80312175031e06380c500ce018c7ac8fed205e3a2407b90db0f4a4484920834c851f044403380630e3e1d6c4f38dff1c8e37c40e780f7037a0a3c1e588fc91eb032405b89c109c2019c23d847d0ebe1c8438e8e470842159c72948e3819202dc270894300ce127c03288e31e7a11ec85684232165238e031806700ca3f3407b8e25019202dc2708451138205dc06e8031037a3a2414787a50f4e13fc920903f0fbe221485882050ace3bfc2d7875f11c616a447a4e7b9286127c0bb80dd006239ec778d0bb0fb939ee2f08943093e05dc06e82051c1703140d9801b00ce127c4a18e0b1e4e06ac2cb81bd1cf63a547ac84231ebd39ee0338df10ebd382e0da81b300ce031405b801b001e02942d0847b1c1606ac7788e471cf53bc605b800f014a11b42d0806708423bc43858e530bee1632778c0b7001e02942d08e7a9c17019c7058e7a9ddf179c8074e89837a3a22774c07d04221df2744c0d701213a1601b81bb02393a063dd87cc9397168495b442f837a45621fbc03701ae0a3a005c62f0e2a1482003c74b12a210ba002c641056a038400283f7000e002c996449f9396127c033806111b23b3a73dc75f1cf3032405b847f1d0a138a43dc17110f601ba4e8c6970c1a18ba4e5c49f00ce4d524ddc83b0a111e2e3c584ce936b083412846498d4a19222f9c7910ea11466352836b2375144e4a8842c893f279c24f8ee90a32019c03085130a2e39fc7cd84111f3d144e4da849f93ce146424f8067003a003c3ae851307c2168423b859b08de39e44dd85f321fa43ec81085731396179c82449bb80c21d7400e800f0a260f844f3859b1cf211bc23b85a11da63b4474e85731396179c75145f38eba007400785190a260f844f3859b1cf211bc23b849f00c610447f09107204a14b42b989ba8a33032405b801d001e17cc28c89d11cf611dc1f0859f09c139ee03380611cf63b3c21090ee9cf7105474049d18a3217cc03380611f423b5487f89d1081643d273bc72b0e9d26f6209841f1dc9198677986608be717cc24f496192c24514215914692c310844b045f380ce17cc4f38e7b1166394c2108e469167102c20b841522a517ce2d6875f0bfa270428cc06700c2146443c85f31cee3bba2f9c413082a3c0228cc5191de239da28cc06700c2471c782449f893e22cc2f989bd1d12104420584151e0e14648a885f522993c1e4de8e890be63c1a450c21111413c1e20584151f063c1c7794f8393ce392a783c415082e102c3af8e9522a53bce20a8ef1882e10448b54e898be626f40338661116617cc4de8e8900ce17d47788e5322c6108c77491449de326f42158421116617cc74485f500ce451c72a8ee98ebe3a5606480b708f24cfc2714e8d805e4072744c06722c210ac8b34e7780ce19824dec5f300ce01844de91c71dea019c03091c71e0a019c03091c7081a3c026f4c8a5250d146600e800f0a3216841f049bd916617cc4de80c9016e019c0308e7709c637a47448413083e378c7468ee49d1337a474489e7016e03242718e8da67e46a2744c06700c23a1e77a84071dd537a605b80c909c617d40308de900ce3bc43af8f05267e10247744e85801e3b1c741c69b0ebd39de2f9806700c239dc74189d793ae3bc2741ce7700ce01847418ee5083e3bd2741c0611d03101c2098eea9cf7019c0308de91bc6101c6f04e77916617cc4de847913ce46a2735c6c90ee1279e00e800f0e421c7c1f249d1803a003c23b851907c126f603080671de63c0c2098f068be722cc03089bd0be6273e2fb8ed68be726f40308ed7093e22cc4de89cf13ce01842f98e6b080a39dc2b08ddf1d9a27443af4e7780c239dc775851713a139de7fc801b001e1f440a34e6b939e26f40308f0113cf01844eac40f1da5273e4a189bd916626f42058423083a0f0c03389cf0bee459a4e7c06726a526f6459849f00ce007400789bd0bee17cc4e7856113aa0f944e89068939f22cc24f89bd0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4634b86f0a7430d6c5ae4f159e2a21ba9cbc4ed1b352b5656a835906c24e829cac361272d2b569ca8ad4a79f0d7c5de406380ba018a9bdd37b0e954f36604835b16cd4f1e1ac93c6a7870d7c5624c05a78630129e5c35f17914f261e6857e97970d7c5e553c786be2e729e2c35b16d54f0e1ad8b62a783300c1ad8b60a77f4efc1ac835f173d4efe5b6835b181d4ef61ac8d46a777045451f53b98e0e1c2432c4ad996ba0d8c56c53b786c22afa9dac35b17f91d962db8764a7671c443b9487190e222429d8c22b2323181c3949190a75f0c1c39b8784a0c318dc31883db20c121e6430884b10821cc427685b710f14eb63a28344a7570d6457053a986be2e5a9d3c35b16c94e9617e86f4a59f0bfc96753a38e761dba9d0c35f15792b5655c835b15a94e7e25d86a30de94e761af8acca6330ef498c539586ba4e529cdc35f15814e661ac835f17214e5e1af8ac6a72b0d8c5ac539387c218d29c8c2630cc54e3e1b08b2aa71b09ec25e82aea377129c8dd538b85ea1be29c4c3cd23954e1e27784ed1b2d4e1649a835312f54e0e9c088ed86c20d4c476538191d20d5c49648f186c223c29bfc11920454df62a3874a914700ec451537b912621348bd5379810e45fc28d851d076204a401553398b7615da985d33926154dde066839089d317b4274874a9f8f16941ec8fc68feb1c9c3fa5375853e0a74138537383d20e3a3ebc84d0fad46161a99184a6e3009c00b8146a6df0d445f7536d8a9e3e743a8536b86a22fd28b7cbf106a230128b6d16d06a645ba9b4c35926cb0d4c65f4d0186a634029b1c3591a894d860ca81caa6bf0c1c18d535785ea0aba9aac5bb18654d4e37d874a9f3b16a4449883b1f394d36457876495bb0d5c56e5347908221ba1dfc3bf076218ba9a2c66b25ca442688488aaa6871a943359210a683079c08281aaa67f1c0c283533986c20d6458d532b8ce21b8a985cae706ba3032982c8930ea14b9639786a50ec90a6e13c829b04ed4b8e39e8658a56f046408b8a0ea55313bc95e48798a0a14bc20285ea8cc3198443c52638afe224a918c119022e2802904c5b31bd147ae02a83e4a38f19d46f450e98b7643a27eac4ed1fa946868d08ed4a37712cc37a518586b23322779cef3032145be1ac8cbaa2db2fac1a88bfea2cf22943a75155879647328a8c2f1055d3f5608c872b1fa9442644a9286a2031a948dd50fb86c22cd287ac3cb2269436e449874aa0272bdc8094cf586a633d2860cbf706ae2b9285dc73b0ee542ce1a989fea0cf0bcc157505da06641461b0903b86a62c02819cbf120630d5c56f5021a04240be1a9836115f5408656c835717d52bde1ac836106a62bda80ec7270e5a2f92809d01306ba0d44569501395aa0d5c5f3500f8b464c2a1bbc0d706ed3fd60f781669fdf1a4c7f74fcf847e3f3a3d6c1dd0f593fce07e8ff49147036445147818cce1e02064c0d70191192639786489fe30f249714fed80ba4172140c0dd05010de615e83789dd303bc4474e798e5639e24f3c08113cd3a1607c8e8492c3017477448b3916625827dcc59b25c93ede06d92a88d5b00dc35648d383d6234a744c0371d113ed62d493429eeb16847ba433983da0ce27d7c105265527be33289ee9f5b0b5c8334fab86d647ca2dcc0eb0b71222e02d888a8127035404947d58d221f52086c1eb02191ff609791fa859f0b3c3fe4f83809a092a7b2c4b91ebf0b4c0684f59899217aa79ec35906a625c2492c4610d2a24761a9835f1221221e34a8691123921ae3ae85fe905b0d7c4924463822e4822230c4610d2624ca230c69512121a3c4a784630d2225241e4807f00f2131c230882d10d619cc14b862888c7118c347894e90630d5449644638d22252423186650ce20704924895288c71a4c499869112920f2403c869312661a444a4875d00fe118c4168831112a21ac44386230dce1bec30384bb099207044a2924912a6180c29b874a9e730dfc98d4f2b8e2e197a78cc60f0d2218c2783d0c10d0d3c1638c83449de7059493181929ddf03ac05442578422095a74ac35306a228aa73dc051029127364e6835106ae2c3a686c6710cd6343273cc53d09da14ca71fc36106c62daa00ec01d1e72404a705c59f0a393746339866d0cee37426ffc0e905420c0a46ac60d0cb1198633091c690f3198478088791e09161e01788d4821b04342c349e780c2039c71f49cf830e0cb24e0c20d0582094225ec0e70979250e27a858e91fb07ac0a548e18c3200aa46cc727230a1d9246ac0d51eca01ba3f1c38f0fc60e22469c4b10b12176a466c6930c36111434248c58b463a0a458c1ed0721221610a826690f7013c05147998a7e15142a58d848f2b012403a47818e52181c982874c893f16a40e7442f8b4a1482127c69d0e3e4632101c4ef0a0905563ca876482a306fc10240c9806e10ba063c7e704a502de0ea80e119f5019606b820280af075406e803110f500760de81b51e55003e24f811102a20184007801d24623b4a00ec061001e031c46c8061001e01946ef80c9016e015c23b801d2682139a031c03700f203dc0ea8e8901ae1e943d092410f02218c127815480af032405b84e1003b0184031800f1d22031c24f811103163a8c47088cd1daa14b44e7400f818e105c00780dd20a5003e24f803100de019c9aa87970f7a1e6424f8031018e) (ReplayFast.packedGroup 6 0x4e4e9c987d4aa0f0d7c1a98b82aa0b0d541a98b6ca7271a5c30794e9002a00a49c95503819e0a22a80c0f702ad4f5630786970d0e1a2c35d90bfa7aa113a85ec2f9055d0ef61de844e842b148429187110e3213e48bf8561042a0a0e1a2828306813b1685e8ec5081642faa44c0b92911347e26b8ec6996f347c1b38cb6a9ff183c34b87d50d16085ca745487889a1f529cbd487272e360aa7ec1a50b1d537e37c94df0de5332e1aa835b199553e68cc94e329f132163a294dd0e3531d663a8c84a9f70b2432d54f9824e0c82a7bc3af29c553d634b94e90fa9506e2ab941aa9e70d14084c1090e3553c605d80b9071d53be20784291d9d53b60d381c8a9d718c438b831ea9d31a2c35e8288a9cf18c438b86110c260c8ca72c1270055538e186830f0055535e1ea94d6a9bb0c44a6e5097809e425aa70cbc50a9a2edaa6fc4ad09c15376189802aa9b712ac27051878e4e461a0aac72702a9535e09e94d6990b33241b68c849b3716dc6cd54d999960d4c60754d7a5aa0c8c186802aa9ab141410184ed1b29534e09e832494df34b453741a3834604840e354d189e216ec8fe54cf8b4e45fc01581290a3944262d69108a99b33a41a98c2e922b028448a54cb825e0c926a5c36906d631b269bd4311a6e15346a554318aa250c2a64ca330b7628c28b8c4c722e1531e87390d50736413aa34c36714c12a36a348a990b762a32a25c54d28952a8655085af152d531665d836d18f131d61b5836918e9530e2d1925882030404081871aa983169c0e754bf86260d021f8c5a907e152f62ce858ca97703fc0e554ab898a52aaa5cc5b323e152de1c7833ea96b025c0e554b381a2025c80754b189fa163aa17c74d250e50baa57cbd706da2f9aa56c4c5183952ae1e3854d229952a611e82aca21344249a554a7a4ea1f62a4dc5a30ebd29be5378d369a5b34b429e8d2d0aaa2992a4cc54b150934b6696854b14c53506a4d8553293129be6a0853f14dd52962ae8a2ea94715442ae8a7ca943151c2ae8a1aa93f527c29e85551435527e5d8854b143152762a885471ae9526e6bf8549150d526629d8a94996b1c9c3968cb4a92f199c3388c5aa92b1b743c5549384b60d12a48c3af07fd523e13c804704e5375e3348dd69f471cc47d151dd8b764772a46d42b0e95519e0a98fe297832f04a33548ba8f20c7a8eec4f123b9522605e85dea44b48944f7548789de13c46bf44d989b2134406854858b4e1472a41c089039d28762ae8a1c85df0bbc1d3543f8e2a13dca0248e18c2e238230cc619287d52069f3802a9f470c048c184f10b7614c43b4814d1f45368e2a38da2a8ff0f44290547da50a14c25c9c359172551ee351876ea2cf1c9c8b347f5a5021fd4455529ba5362242a3cc233047e00aa5efc35917bd51de35f93030de64abc378547590261e82a0bc893282d3ef618088908e0b1ce4183870490fb3ef443e53ff813e127a602d3ff18094cd60ca81c890df153499a481f903e21baa39c539271151c62d493f2a8df0d7c5e645eda5020e642f64bc186b22f02a33d467181551b62d985b71b3151ae09885630a3951a62d985b71515519e1af8b9aa66b132c99a5465802a00940a35463827a073a9d4c4b10bad4e9e9d48359274d4ea69d48c06a8c32e3c1af8bfca7fb13c42d793fd2529517e3e58402a8bb131c22d545b860e516639a84ed1e3d461e8c3874ea8af03342705455819e0b4c2eb8774a8a704241f654518e821dc29fbd3f722f5513e1208632a89b14ec2a98a8ca89715042ac8a7ca89304e4124832290cb21948e654478ad21d5a8f8c3c7098a15348f88202907b213c41e8202a3bf13c42d791dea88b1c4c3a95443817a1772a20c3c7239950fe12e865ea87b0c1c198543b8d2e4d9aa1cc6970c6d50de1e38202a39f473c3a75435802a00a41f053c7809209d29e2c2430c6d4e869e393c497ff4e649d08bfea867132ca0354318aae34baa17c72918bd50b6a168c4f0a9a30b2a16c5570aa23092900c081010e02d406192009b0b36142a6855728591e666c2854d0aae2a1c3cc8d7e9b0b36142a8942e9b0b35dc2a38d84a85f14ec6d0542d8a8235faa15c7270e5a1ca465854298c2608d431a47d7a52a16bc3eb53b5a76a2d6aa13c72d0e562f72a12c35b16a9508e5af835b1801508633b866d18b9507e2ac854114615076a0e8c470b5e30f2a0ec5b70b6630c25e0cb6906b6302a2a2ca250a8a2f02a0dc55d0a8e2a32a0cc08301020732a0bc74f282b1cb43958c7aa7c7169c9f1851a99231cac3968c90a827033c2eb5411823a489c102491b8e3e246aa07c6770ea150362d787d722f548ee02d923aa81704c40e754098b764d2a885d10b250d501e352866b0dc1501632f865b280712dc1fd54018b6e150c46c53ff86be0d645ca457d832a15f299cc4f126714ff6427884923bd4fee0a98fe4a7f314bc9fbc849109d4fd602580a2a7e71a6492c53f185da09c25ddc35f17754fbe1ac8d48a7db0d646a753eb86d64a029f4c26d0cb94f169e28c0ca7cf1d1430c871aa7cb16ec2d98da0a7c71484098856ca7c3070c29053df898a17aa9eec35f1731450e212841f0826450a944d2890e9d4f6e71f8ae695930d7c564518fa31e1d2a98bc59909ea146c22f83b1262d4f6630982350c614f5e2cc84f500aa014429053d58d2e0efa9e9c2fd04e5)) (q (ReplayFast.packedGroup 6 0x1d4c3ab873f16e62e8c183863b1742158c2af8a17174a054c746836d16f518ee3a98ba30e7a2ea439f8b730eae14dc392870f2afa2d6c276863b174a159450b8153022e19b433483f317562e9c29986970c5e211c1e189ba8c771d4c5d184ed2afa2d6c39f8b73060e1cf45d487570a6e1c949058baf0b6e4ccc43c863b269955f6abe8bad2b022e9c3a9873d0cd22ea2ac0c241288b511418f557daafa19bc5d4557dab0255f23fac5430fe9560ea71802b02460c82ac0c241287655fe33b8baaaafb19d45d3557b8d2e09049ec91a70c620c8c1da8053024600aaabcc13d23f555de258844ea7a704f422f4b7f8e462dfa2e1c5c3033a48d442a53c38d264962953c4c7079249ce37088810c4546ee1e48622958b098c1c9422b845646ec34a8ac4a3770d54580503b8c5e53a423390b8967f185432d4b3b8b7e1ec235dd1bb0d761a12589c6bb0d0d270626d92728c9b0df41cf451390e622b2182c5130e9508ae589822b11322244439878f23060c149248b3d0e5e40ec59d8607254e193459f86650d4a44044e086e28c9b492459e82fd27a61bcc12686a30c9a0fcc59852a78456224c81d8b3b24922cf4434822913de55e281dc7530e261c3c907863115be08f49e148fb84820712182c30511f527061b289c095e711342c648fb96020d545624305962655ec59f92a716821c9c11588911006460c47d800f05e240ec8a882a9050e2c04abb838d22020d4c3518b3d15be18542de89b7038a0c941828713061e2bcc025832f005609341db8662aaef55dc589503b847240ea1b9c1e506e6125a81dd03b15bd55ee17e8b410e4e08ac44891832af54a9e5a08727045622448c192a7167619c459f82fd2af71bcc35187672aef0d941d052a7aa7a08f4120957b158908ae1f38ac5254e55dc59f822b16824a1cabf8671167a4d9c59d422ba4921d4c59e87130e1e0c7c3188adf167608ac3329082aaef4a9ca9e8b3b05fa0f9cabb86690cea2cf49248b40aaef2b149438b412aee09ec93d8eaaa54f4a9cabccffb167d4a9eabc8b3d04520f9c56286a52afa2cec33289ef24c221a41b2887f254d55fe3359286aaf30f9c5629579167655f6120957b86be2b7aabcd2492af22d02930d10124c227baabcc675250d55de92491ff243f1f04139449781ca125c90f51f385f20e923c6c0552a15191e323863f22051cce399878d23e500361d58041001955d607c81d30339089614482250d090a062f281d9050155ce07785f729b555c63078686aadf1ae4379556d8d721a1a4a1c5991285206e41d881aaad7428c19490e6aad31d242b64e8d8e621e3494040d581aa3a32279c0f709e614c24e4cfe513923b5aab3c4350d093bb62d38eecaacb13b429752898a9e4a22871d0e30e99558e84e8ead8a5a42920b6c16d02d63ab2ab0c6b90fa9557ea9887170691270616d83a08f0f08343c389c086f307741bc54b182d6557a9eac68f27a90fc605083f0a8d7169ca3553c58d2e4f12408c69d1021279e0f889e69f731a4c7dc46ad81ae1ab281fc59d296120662cc8818829f016c0a7448982de40fa243c4890eba121aaafc1d52a015576037800304a5556e0c2950eaab3538c4e9555785ea08e413d42f785ee0ba406854e78b2e539aaaac73b0ede0b6485d55538d461b82aa8c05307c1553e2e785fe9df3158470546c58d8a3be2aa6c43f0b19552e1d1838387060e0406855498ac217f2a73c5c90bfd51267d08ed502da3f8a452c8a525e54e4e2d991f281e71a5c07982410c621c5ca248323027a4e4c2d4879f001e539a079c697217e03cc050823d26ad03ce85f95410b521a5c9ec80f307ae4f9431787150a4204a4a9f9547801e00aaa9fc081010e1232079c69701e61abaa7fcd8513af22cc4eb40f38c1e1a5c31880f329fe1a5c85f953f0c6155160ad83448f3f020c3cf55438e221c4c08740f3a17e1a5c30780f307ae18baaa0c69707b64f12079d0bf0d2e4f64307862f0c620f6ca7f8ea908ce1104aa0800f010e542c0d180d105fe03caaa0c2ed0d7a1bdaa9fc5a91d5236d285fc697217e08f4a9ec60f0c6154ee3a28263280953b607380a6a7cb18441ea862ea17f42e49f285a70d2e183c317863107aa0f7411a90bf001e533c015851729d954e619f82690c620d0e38b870f0685089e12d8226a817169ca05553786d2290285cc6970c1e4b5c85c55358d2e4d9c30682632a62090c92d5533a1fe105c76a55318e8a197a079c07301e554bea1683591a6d535e1ee94d6aa5b13d427c920ca7cb169ca0c8131200936d60e781cb01fe41aa6cdc053028d356e9f28d9b1b6932de65b8d5aa9f330941018c3ea5530924a7c483d907a4aa2a8fc1cf0396049ca8f4b7f86162dfaa95c6bd2a2e1bd2a94c35116ad3aae8418f510526431a2a2c5451789269e4d38ea31d5639fa955c1312555549e1ea84f70a414f5635b8686a17f53fc9ea90bf042e540aa8fc08300554e4ea8f86110c6149de167951aa17353fc9c95077a17249dc83b5525a18a43541488f4eaa4748340e5550b810e542aa90c36b06d22dbaa8fc6310c6e1c5ca2483e0aa3b1c44a02551b8fd21972a58c1a7296154662ee8590aa2f0b1c1668686aa2b0b1c14454578172515aa89c1e702c1544602a862e9f6f00ec7db550f83ce04140af550d83d24832a85c3b1005554262ab855119c1) (q (ReplayFast.packedGroup 6 0x22a4b3c69f01020214a5448559e4e3c3a2e2c081010a3cb2045c08b0b8a21520cbc2f1032d241606080bf12cd215642a89e10ce624144f94967832e0e22482cffb034306844d549018e263caa42ac0c1017e0204010808310aa482c3a987570e7a061c0c481c70726099c4808669120a27c44c895a712d524060408083038e259c4808f091315248e3ab81891207240c3a94855816a004403a47ad810e020c388923f0b2e164a2e2d1ff13c217144f9866513d61d1413182068b8b27840428f210cd227aa21ec0c1017e0e3a0d0c3511335022e045896d034247fcaf841a1a3fe27aa045c96d1d9e271c0d0808b0c821d4c4f5408b8182008413380c3017e02140418eb31d36022c36a83931d6e3fec1a7897312b60dac4cf408b8182008413380871d76126c0408e7101063a6c0428eb300be02fc761863d13d61a2434a86930eaa248c4d88393087a023404587ad1d6d0686060802104ce021c04281a10b8a3b0c31e89db0d5219cc4f245c58c82276c339829513c906860d086410b8906860d085c5a41627aa21ec0831d3602fc00f80f901f639f4747818502bd068600f80bf0182008413381a102ce3a3a0d0c0c10042099c0438ebb075a126c0408e7101063a6c0428eb30ec2017c06180bf01f6076c2e28ec10eda3adc1a788550a523afc4df85d70ae206843e98829087926fe2fb8ebd1d42036c0db87ac90ab19a44df45c581063a6c0ed80871d760eb424d8023002214b42b985c510aa208c21b840908a20f8c75c49c78182008413380bf003e2b1439d89eb02ce271c320863d1d1e3b0c296876b1d812b1638788bf818603040438085117d25b606080bf2b7a25b4562874507252b1630a865f12da56f406080bf158927de0db820492db4924ade89f712da1d14afa496d92da57e4afb89aaabf30dac76555f78ff2065aafac2630cbe1c5c1a055f38bee46baadec7410c2a56f2af8c66913c1418634e9060abdf11748e1848aabdb00a40138314abd71a7431755e98472532aac7c02709f61e0cac7858c887f04c432142e98d420ba417b84d9087e46daaf3c69f20d1579604280870331578e15695e181d20292aefc23905514a9e33992a6abbb171c2ff55db83b2058a94ccdeb2bb6397a049d299012527f65138a45023227f2aedc4111ca9525ea4b8c530cd63152aecc8690c514b6e23292db0c51575e1a58578abab11b407584a709c5574e1158b42aba310847274253856a094aae7c7a31d114ef69de8c48ab5311ec3bd4d3b98660d6469d53ef8aa236023e2c7c51c8936a61a9950899c701248494b2b8e3e1c848494aa99656045c5734aa199c60d4c61449c5a7de312a399c36b0e651f16088871d0e421c8c5508c3b1afe046459a871d138a1c7c6d289c70a6e1d6c38487070e42361433486730bfa180cad48da91b5607ac3e282610d86196a550c5510e3e1c8433a8d7894fb15545474a059462281408c8a7c951b2a345508aa8ab9b1d141a455cb8d2a185434355c98b4a4f0aae3c68f0d721bc48f286f28f9f1c843e755c5820200aaae1c2fb074d53ce1a0834503da53cc0b055c186fe1fe247ec78311fa16322bfc57f21b556fe38c8320ab7b1b2432c522b81be48aaaddc35314ad56e63648f38ab6f08f434f8630ab6b16941eb851a8f631d04364865a8737016406f82b30f610d1e1cd82b7068d3bc6778922a9cdf1c8473751e5a7464abc8f255b38b664d2a8e8c72b0b5e4742a3ec73128fa1da2ad8c4ed0e624a042db853928f953b62b08522a82303dc0ea9410a7ab165c2d181aaa587010ca7651e3809a3b1a806c0530a3540268e584ed23c53c8630a93d48fcf40348048f208fc31f9c93787e10ffe4b0aad7c69d0c6d040e07f81030b1d56b62d38520a3ab1994352872f23a956ae35b85bcab531d6c0e4500d837a3c8278ec1bd036a3c727c6d0e10c824262559cda9156614fc6c74f7f858209527bdcd57198a0db46404f338a5252c231dc29308ae18ea402c4a908011c0e1c187728663201442483310e0614ca797c55f0ea93c9679281bb036a3cca792cf25037a4032787cf2f1e1d3c4e7898f7f036e3e32797cf89036e3dea790cf2f036a3c82804c1bb2011438e87186e6ab4f0db444e496992d205f40b88fe28fa3167c3e855a580460f8aad1c0fb02ad088e1118288ab4307a4056559f872a058aacec4b126393dbe0b88f6eab370a4415982deab330ed41f1524b84463df2778d24b05bd082677882089f7f075c7df559781e2138aacac0b9019a138aac4c0132b11564e5b4959186a62e22ac7c1eb035156360f78164908f015401583d5108d562e91a87da818f0aec0635589804e0f8aac3c0ed074d56162b0818eaaff1a7c317557d8d2a530aab8cb3d141207fc58b55138ce62d329dbca35146216dc51f528f81c64a3a9a6c1052a2542fe0228146975f05941f680b9175b004c03a4b118b6e2c440ff81fd14092c4653281f71621283e5078d4d14e207dc58e4a0f941e2d0c0fa8aa8941f07fc0fe8a0e9757129424c85ea97531a5c83249618d2255c2199c05b00ba0cca063c961018d2e9e1968270974b111c3c14ba38b2e17242c74a17826e0c9231dc63b175a55fc31d8bad2afa2d6c33a8a17174d2e8616b888496e7472c3c88e76942f42fc9db49bb86a62dea423c05504951cfe360865a8c7755f45ad920b175e) (ReplayFast.packedGroup 6 0x346a910c2d903e2488293ec1d504091db63b681f12032020c0e591f50b3a49f2375c6eb0ebd53de0bc8e92a5bb044c08b8b0ea3db183c900869d0c6e3ee4026829f23d91b4e3a085cd0da61dba55ed2dd157a0d4455d52dd86b64b72033c06729ed06a60d481af03d61632b08c05326e20f9283bc089052241da758c02f007200ec758560f8f960feab06c015004a050a95fc2d5257d582e0128029286a41841f2507580a641d24f8c9f12c16045408c8a38ac172a0c0898c28ac131ae479c5213a4261dca947c4a7089d489e0bc928f244e3a4a844c49d211152060e5804b039125b603f896c96ff0c2c5bf9480ac0f1a6c737560580960292b01c7cb07fd24363ae890c9baf283c8274c7b9a9631ea6e6cd5b1b9937466e88dd70cea19bc6e74dd79ba2375c6ea56018b9639f29a4c693269157fe38391b29baf187c6e88dd6abfb491c33a918eabf700a414482d3119957e622386a8abef19c41c6504b8076035c0db904b033957c60c48ee8ab8f17540f88806ab4f3ecc319559d89921b8297dc86910024bec31255998b4a4fca9abc69b04764d5aa9bc6b90ee1548627b953aa1a31af4868551f879a188aa8cc3d9085d53f60e2805123f552a618581330645512611c81c4a7531a8415752798b3e180a748c027002e0502594cb29022a045c5724b299652044c6154cfd99fa0d4c6214dada4f23142680c5af1b59311e6808c469b7b36cca368dbc82f707ac9d4416fa89205bc7b6817b1d2105be0ba816f1cfd51a634d86a109c549ce332860724e532de34787d52b321a12450c2bb114125a64b48cb6a7770f8c9aec04f039d4c8e29e9388a56f0d948c352b58e0e1d7a8bed17d038d49fe1aa8bf0a4f30d4c68552478cea18a291fc1f10bb9480622386b0a3db028c07591d6a38b00ac8bf83d12b59465607580a2922b1a8448a50e98e2e1c3c1a0505f8d3e08f49b34e9582d205144d3482181c220824f5c9eb1d2a0dac1b68a4c868f06f41a3478781ee0ca43c3501183d2071a803c2cd0dda0c0a7c6c6d509661a2a7bdc4411e5b1a4c2de4f2b88ce138a793c06701a2008c201482185721eba3fdc8210ff53c8e34a82ae9e27076482f4ec381e23b0a787c4ab1e1317dc2eb46518ca2195c38d4eff8ede1c3c3424ec3859a49fa760c01700e93afe06684009d7b167c2904ebb83da059a249c493075610e2084c10702113ae63e58f4299e70edc7a14251a06a33ca004c00904a1228603e88a09d6f471412a4eb38542425a750c097039d3356a6c835119a92e765ce835117152f9e34d82f52bbd246672b835506b62f9a3f3c7e7123134667bd8d1906ce32c2656ccad1aa60d9c6894e9b9d3631fc1b68cc29d370dac1b48c7098e73dec1b5836918e52e7e74d8b7116f20db45cf4e9baa422ddc1b38b8c9d2b27aca348a709497221413d49eb93d6292a65bd04f1d4605d47e14c7598ea32da747cc7d06da3302560c35116f928664f28a8893f327e450c8ac1022e2ae250cc113022a2d724fcca1913f204645084e7d8b3a53f2738c6552315395e1ac835f06a62de2714c5a90909389674a8a4d06b228a26a1d35d1d9934e652c8353146d0b8e2e682e299d3014c0a4499b93360ab259fc5e10acd08b60ed87c324721f7c0ab822d03392c9e593863f0c82395a593ce290c7a3892571c04f16552b1694c840f0852378a4f9c6b7167d27c65048b27022e2b8a4f5d5371485279695b93bb15d127861b4836b18dd277e6478ce906ce34e24edccf7192e0d9c6a149ad836e0dda4d5c8430405066e07d87a50f421e9c92087ed0fbe3e4c95a819a934b10442028eea932b106c8ae498ba5ae0f7a237c46f0b025672493c2351e31247e00a802907c9171634791b1052a1ae4ae393a30de216b42fb8efe8117022c49386970b8a0904a7545c58116249c079891f0b8a2b5248fcffb124d022e0458675123d252e09e89de923f262c4a5891f06b2269248fc98b1296249c42b835f123d262e4c5892713560d5448f4927924e276a4b3c26304f1249e4d68967132a249a4efc5a7283102ce04380850165276e04586750cee277a4e3c4c90be1171617a85c4936313b429e8506935b19dc04549138d3a244a4d5c081010a1a6c791492f81020214791401d803a3c4a453c0810106229a473c35f11cd244e2d283d72a7d242e489890b06aa24ba489c35306be244a4cdc0110042266a4cac3551329268ea4f835b1a5900667b880190102008c00f80110042050c0a3859d2a3d266e17a824a92e7030c05f8087010654624b2c0870102122ca9f84bb07862592045c9730115264617a86f292e7030c49dc02307f50a9e35091948117022c8ff82a68117268c04580c1017e00841339055071226ac4cd89731322482c4cf893b1f1926ae045905506a249e44d549a3a4920a9a4d0c087010a4c8a3d6c7130e2e1962153c08b13361eb415391ec8f5b40444cd408b81161eb44aa8353133525be0408085200d2576936868892b741140b88fd892770da41b5895a8f5b26c4905893b23fe26b44b980c1017e0e3c061895d0ea60db43d685df134243a44d1493b818202fc90589b1071e030c4b78359125e0da43a987ad0bbe24ec874893e92df482c4d880c1017e0e3c8ff899f12de0d9c4dfc41721c126c606080bf23fe1d4cafb873b072525b624d924692d71a74900408babca)))) (q (q (ReplayFast.packedGroup 6 0x9241228055009a334c6818b832b5a0f24580808d1e8d59f61868920acf7563492290ba80171a741eb85a500153f3e2d385228037009c00d91fb1f9e0712b3cd103168744542088ed8966f2cdc59885bb1685203e25e927b0b42203ab3bc6731a3559d661383c7183150762ff8566a6ab50749aa8c3eace71c846c28e62ace3361488d566f86a62df2b36c3e507c21a749b3566b8ede0e4a4cac4091329458e8a99163080a45aab34c567031d3ca603c807f1e5148ee03d923a8b0b161425883bc992f1cac64b4809a2fe14821bcc1dd06f20d3c4049235033d599e38d966589fa13ec01556478ee2177a73dc60f2c8e512a31ace7b19d218d2b31c60f2afd57161ab835315cd402e26e86f49f8b02e405d85c90fc61dd27dfc3f310a93eee34a861d050e1a1a0f0cfbb03b607540f0900a9f773eec0e981dd1f893eee7df8fbaa93317dc26f4f658a7a52626b6c0851ec9060605d80cf030135766ae83cb1ad94b4e05c80cd09cd2aa69698aa916154d569aa8c50a9c353845d8c55117613f4e02d805d1fa5018603080452b89598627086f4a6a736147e452578ea615aa323d11f0c8e429a5e9c5c926012f3e8fd838a97932f245e88bd324c22f3a645c61b089a1a32561c75d0d15282e5948a0b023228ea524c3611585291e1aa8acc948b29146458a490a7a291a645c53f0aaa3252522ca451916152c6464f9381ee495c7c95329a652071a1bac1c7039e1674a86410b87124392062c375021603142cd958f29c501be01880dd02ee01ba994d329036143fe07884e6976744449a990fe97632ec45d9565f8e3213dc27c94791ded597638987170cb521ee245887b0909596e29d91cd103610b2b2cc6690c0e46ea113c2870c3a089ab2bc4471e595956b078662902356d438a8810a667150427885af2665594e303965187963c7ab27c4c90dcd593636485bcab4b0044ad25439886a15ea596c4b3089d286611e82f528722144a8e82ae93cb279450c8b2d022630bab25c6751a89591e36685bca5a72aa49694fc99ba2446a57ac231047600aa554caf515522c7218ac21f0ca2098c18a4aa986da2bb2543ca872c8e28a2543c113022a2faa506ca0d155204540898c2c941b2a1c506811914792bd61b4836715e93e3e7c7816d1f91592626b86f8ac8f591c57d811713fd591e08c811314a10af616082bd21213a6e30795b6995b3a6c656564599860d7458150c1a1820d4c1b08b06820f041c75d56438e2e1c4c32d83350ee159060d48592ac7f1d74342410b821606ba67bcc3d06a633dab1ec36d250148a661a835319dd2bf657e8bed06ae2b6a57ec36106a62bf27dec72b09e216bc3a58fbd0a5d31161a98c44992f1cb43938c969b8719d46e144e98e4248a21ccc8a5073213a2acdc2230d190c1633b83049b7f356c6df4125824a04d401549f783a627daa26c6152899144e332851290f314ec43c47658e621d924d2c40f1349563e221958e81b30364acd439b80fa0e6aaffc6972a791aee34786baa8ef1c54a3b533ba676201aa2ac0cb28a93a6624d8e988927114c24952898e124a223f0c0f10fc156ae2d095feab530624447491985162462803c0f1200d51fe2d2947e8f6318543d85575836a55d2ab6c68f2ad942f634d90bca61b16849864f5d8b323d72357c6910d5d54ae34795aa8363079c0d8551d81d656a210ac59f04293c6e2d18f1a891303dc24454e98d1e53a2031c16b00c525362b0894ca8ef13eca8e51dd8e62477299dd33b28ed51561c09454a6f3169c9bc4ff380263fca6bbc68f2a5535066bb8d40a7cf0c449f3563b875e0ee429056398fd20b942455637859e09e27afc6850d1612dc7af4a4b949609e20bdc58902f527de06b89f6ab4705040a2805310310d360ed95a282bf005c013815f017201d2004d24124de00241a65603809e0ec423883e2a6a7103c88d4f2b894e3caa782c1e91cb50b8606c82e1011d1ace3888f0483cb07943b186b2a67b4cf487e52898e1e1c5cb01457f879a153c2bf48958aae4f7c42d885d10d222549a992f48aef17ac2bb84bb086a38a2931d2630ea13e762768f9ca2f30b6c25d86e6903f207c8bc48c7907e1a8c3c7959c8a6316dc46344f38d361f3a195c4ed0e56153c3a792891126224444d883b060221844d891cb0a6213cc2f5803f03aa05ac08d80e30f760caab14d62922a92b3e2d18acea5374a6c3a556358ac23bb2b19c5a30c054cd627792330af2044499a56318fd2203ab17c263067d474e8f18db48dcb1d9c8e986e4ac5b1a94397887ca86f1544a1b54678a96519aa9ad53513a158ae3039389879a4e24b14d3470c45569e11a95a6ac4f0b5c13c55498b3e552279bc5a11e6d38062e493a292b7256c76547e1895a380214cc20d0532036401c87e0815b02b42c854a38ba216c2a26c6c90b7a1a3434a82ce91fb111c47e84fd0286014c0258fb89b0336042aa8a968a27181c97285130c91512e345868505a61b5243ec87d0dc149ce35292729aef151ca514a7fa896513453f85491aed58962d2851aac23145cb08562380a6145c8e48146ac4340f47e581711d69587e848834f2131084616a8266818f0844063561d863e1c4c3aa561b8abe1d5ab0cd2c30315585e1a98b8aac2b1a4431b4bb18a9a15045d85613a1d2196a910c5431ced1db6007876d2b864882630cc6106a6) (ReplayFast.packedGroup 6 0x16a40e6547b87be0f02a09c6cb0d9a0342990c6cb264212bc2de524b8d721a3c9259536900f4c0ca098806a497492ca3d40ab826e02aaaa9c4bb2aa5504e0f89413071143c617382f301a13d2e261868c88b35a1c22c845508a63d1a22cd0f108b23d2ab43cf4d220e115c879490586fe24141c153bb8b9e1dca291c5a70a3a148c27b93baad0b3c5410983a50b9a173c1c094b2ad0704c42d38561039e180c84b8fcea2f345e47da51c59f8e471298bd3171eb94ab613b92ad04e55a0613b827300924ab2b2ad50f0391589e1669626aa431c54a90560d8e2a1c64b2a532fa5f2034407584bea5a307a486d92f908fe3daa910d60d0645202617d92d08f234cbc3c89220815303a4054400f801e20226b6c00f1ad9552e007954aaccb003cb32565f801e597a57ac00f15e9049600781249ebf003c7af4f05801e3c12567c00f159d4b3e00792ceac17003cb0548e1801e23825bfc00f16fd434600790d0a487003c9214251801e0942761c00f1d85471600791c485d3003c1744c85801e32127d9c00f1f654b4600792d08e07003c38151e5801e4792423c00f108d0bde00782f68707003c1c1557b801e55eaaacc00f2ab1560e00795828d8b003c362550b801e542a10ac00f04294aa600792a8a99f003ca6754e3801e538aa6bc00f29ad136600784d8a9bb003ca6e54b3801e52ca177c00f05dd41860079060a6f3003c9bc52c7801e4b1a72dc00f1cb51ea600787a89e37003c78d5019801e4062957c00f255d4b8600792e0a333003c8cc40d1801e03428bfc00f22fd59fe2e48edeabf31a6435c84472bf24d24112870f05a254dab3ec6b925d21dbc388870f0e86163c454956c9eb73d6ca7256778d721724a72867f25d21c443a1956d11522e8a912c6070e6a4892b33c4470b214cd600792f91d860e9a86dd59525f13c562cb93348b6319c42d84eff8d42496237ec7230616583a2bfc3cd0afe1bec37e8f150c4527069e490da92eb1c4c38b830d12df54dc7be956c8d7710d4a95457d801e0a9c17a896f25661c2438386990d7254dc35d82850dea27043b741cd81420fc40e684350af911a64ba86b90d323bfc23486f0a78716a49e156298d420284156561984c61ec2925c2d1044a0ef492549918d362642adfc0e9039551ee354947b2ad951369d4944d0de13bfe007868f0d721bc49d482951dfe1a14957870f2a6d5136007874326364abc3b745b1a7924c122c2d5bd0f6246aca2643bd8e220ef42c285b0ab4f16b497c55a1801e570caa5556f8c2a1b243464e6b8e8239aa988c3dd26221482579c59b088e56842c8402b801e5994579802a8cff165c2e487150e1e163433f94e4aad716642af93348987003c26154e58b921dbaa45c00f2915520e2cd9176a8f3003c11994790c36599aa3dc61b2aed4ea6347956ea66b17242fe5307801e569a96dc6c9260146d634c91b4a48f0f44b1251d1801e04e4a724109821205828c7c6930b423fe2836c5ad04253ef67ac959d0b5a51ea7b9c54323a13bde09e8ef70e3256b277ac13d1dee1c6428e4eed9d463b5c2f38ed29a1316cc99a4d038796181cb144cd98e32382a669c5971019333e2cc906c98db15c40ce4b8b8d3e1f3a5bac13d1f9d2dce05093a8958f20fc3328ac695e314f45b94ac78c0e3dca523d56b1fc5276609e95bf2b5926962cb85fe92fb181c1f9862313b219224bac69b1ff125369a487151dbd248630386650c451fce27a87f28f1b2b2c1b08b6881572484192878d061e02ac28fc00f28f109163398dc881572604490871928fe334c28f8563015609144c089210e3251fc66991fb129a1cac3968b7506c62bc24a6c3251302248438c947f19a6147c29b80ab045225341aa8357157e0f24563494d86aa0d5cafe8ac68f1b04dc8fd90548a3f04dc19283a704de064a123c6850d160b4c111424586ae291a055c13723f63c34055894d0ac24c1a055c9210e2625f41878719026e0c9412385212b5a10bc2cc81af1302090411f80ab048a344466c8b0917160f240468f251e15091609b8325048226044908719048e56b412291fb1e1a147c33a878c8a3f08a438c8137085e147c29b85210b3209044d2830f18da25d46678d0328f131b62628c6c934b33e466884c50cea2692681c72b0e96224c42687170e323ef48bd83e9086a0f02636c9a519f2474467749a5934a31b4667872d231d269639591d1231e33424cbd003134a3bd2123c137130204dc192805523f63c34490830f2cfa091caa3813712421c64a3f83d519a61e365c283631605091e09b832500aa0f0c12291fb1e1a2484389897d04520c3c38c967d048e2e2c4cb878d005651fc6698cd91612131404692db0cd259dca958d16848f04dc19291fb1e1a248418787192cfa091a669c13723f6169c580c1c912b3073c4f19618848f01541e182290aae19d44ac802b28fe334c262824725b6169ca41495996022562669cc6916031cb4afe42478aae57f43968b6f06c62baa122c13723f63c34490871312fa0c94114830f0e3259f40078c6f1a12091439683c300aa00ac1ea8d03048e57f45c185371dda0d8c5804247826e2602122c9210e3204dc187800f23f63c341928c6f0e2625f46848245005651fc669872d0452147c29b967f048e340c8c7c6750792463c923567f826e248438c95ad16020d8c5c14245aa32)) (q (ReplayFast.packedGroup 6 0x28e47ea8a908687022c9dd410f80361a5ca75801b0d2e18c41a1863700165a0412f87170e2a43a4079815b102e3fec0a29373021d4f1676a8fa102ee413a40bc3d7102e56d29ddd5471f660f4c85b50e9811618dc1e9906082b755a4005c01b1b8e08f43a486970016159c0ad83db07a6022c07994dd2af62b5434b82fd17521be487492b09b8f3c6400d46138b5e371a0adc74900361a5c0058567011656bc317870f278a3eccaa2815b04d60642005c08b27ca0f5c005862f0c260492581c4db09a603424e8c2fd10a1099600d869701161d144e8943b0c1a0154132801b160654d2132d3e5280a09945bc4b038036274430683d32a7529f623b891a870f1d0c1c393ba943f2c0c53e8d78940f281c53c808d143d35ee9ea8d7b0a962a0a9eac5550a7a2a429e3d6a52d394f061ac93cca5772e641aa8cc4a56f022c34786b92899473e8e78b16a52751245344b1586ae2c528a0c355198526364c695b1022205340c5500d8ffa29a243dd6651dbe166c2238bf310f5006e337801a9a27344c1a88d52803719d400d900d27da314ca2491408c4f4d1c313527986a20d6c5c3520786b2317a8e7c361181147162cb875ea30f004c05350e986f6193404584ad01a2481c07792baa01b3feca3e4fa380520a22112c2250d113bee27080f1073d39de2b092789b03590407f85929a8b22341a24d3186fa0e8a5f9c0b928852e0e39084f50e352de6390917f19092af62c6875b0e352a261c280d094d32af41ae836306ae2de24d2c35b170523863ac86f8911b0c2c0b080fd064121ae09f96928d870ebca0146c18bba07ac2c945359fc205c4769452f81a24f5477d44eba01a147226ac7270b66473a1a4c055278d006ea3e85351ff60d24275852f238a13542a3801a89ab19d4603401ba8fa14d47fd834909d614bc8e28e77112234c4360801b04c61d14361965d0cb619745448fa30e2a1fa426a86f10eba1a6c2c693c08d871a8c8c383690cea2fca297c2630e8a43a2275c34928fa14d47fd801b0a5e471427585370a7a36046a244eba8fa14d47fd801b09d6098c32e8a8909aa12d443586f089d751f429a83490a5e34c444695f4869351f47fd835911c2151ca3e8ffb06b2238429a8a690036098c3a284eb23ee224436083490d4659745448fa309aa2694b254349a3ee2244180918311c21c9c3a2918728120d94b2583490b2e16342c787e9269a557a360c2630b5a0554351865d096a2a22275d47d1ff60d64470853514d2006c13184eb2c96165ca3b86c10cba2a243f484b50b191b0636186c12bea098c045859728ee4a4c2e596b520314a4e9b9858e9b03098c3a29545011654c2544c2630e8a597432d865d0e12583a39fc55129491afe6c0853d0a962a2229ac2630e8a1afc981865b0cba185c1fa401b84c61d143a4873f256e15b4a0d801b21d2506c8e285352525006e698801b1bad4ade39f82630a5e34c48e29613252719d462451c58cea30d26a2c675184d34c633a8c58911b1a8c95b473f84c61cfc1ac941b14d2223429a88e18cea34f2446c6751a8d14d68fb88910602460c39387f50eca16dc1b286a32cba19741f495cd029a14d239fc35914d219d43a4888d28fa57d41b282630e8a551439f808b1a8e34f469884eb0b6e4a0439095211a8a22bc2cc886127ce4f7c69491c511c20bd4139958f15e9471609891c494d319d46a948e1962a0d8c5cb473fa8fa3fec131874528fa022cb2188e125261cfc33a96b114d14a4e1ac88e18e7e098c3a288e121d30c2c1a0834529e207b4949948e91c319d4874473f84c61d14a3e808b2a8a57d4b4c837d06f60bf44b3807300e20344470873ead33098c3a2947d01165a64b21c6bf26064cecb21865d096a1d64b0756998cea5a62afac2630e8a022c1a095f5067e597425b815d0d860344b5ad2cf00e6259ab4cc52f04c65a62297c2630e8a5514045852ead670d4c65e56b19a8e1e4469e5699ad320d64874cc59189243a461a56999a8e34f48748d52a95307c4068452f8e460c2ca5488e12d3106be07f81ae89d713c43a284eb0b761c5c2975531aa423be4429813511c254ec1d79530a8fb19d4a3e56af86c22d32b56d2f709723ce2195c5b7065543a627685b70a861d14297871721d20d141b2814d2b6114be39387452a62196c1f486a30a5e4a149a556abad560d641a88bf6ad57331c1a98c0aad370d6461c56958e923742b49c12b2a8d51f633b8d0f2d2a5a4a5bfc2fb073d2b86b4d8ae09607152c29e8a8095c32b841a98b028a671d1413195450e4652a45bf44eb8b7613c41a0834506ca0534a3e43498e8a13ac38a87192a620d241f4814d0a6555161899544ad2b1d246e8867700365a52b54c35918695a9e1ac8a68ad2f171c225858c80371d143fe830b0116006c1318282ad2b5a5462a56138e8a1fd4b4b86a306ca584ab52c3592d470d445f956a18252003a5b2cbf306aa2d92b4ed69d19854eae9d58b14ad3f0d741b08c06ad3b0d4c603569b86ae0d845f95699aa621f2ca9d54a9847e52a2b4bc5b70a860552b4ac3531a1d5a4e1ab8b46a0db168c393906d0c060d9425d83a505b6438aa08c16b2821419635b9064ac931a64b245691889a1a12b47c12f031d5a360a98e8cad17597c28e45238a460284a605689abaa12fab43c5a1261d2b3e8fa8acf042541b68368de8839b) (q (ReplayFast.packedGroup 6 0x6e00d851c9847154461154b78aae151c6194cdd8a8e3372a12c0f9018d308e2a38c22a6db5a0c7e7c1311f9d4b3e96786f48a4704c429152ff816a03041814fcf8b46073c04e86432c6a158497f8fce9ea75acc6004b959ea62e5269ecd3d288234a296ed2a9064115de2d78576a4630d6c1ac8a10a2f31bfc9b64a63a4624b745314bd787da269a5c7c13b02523eca594cfb52a162452542d17916e51826a12860917ad282e5058b2915092dee5c7835106b62deaa52cee908163b62a44c2f50d362e9aa12c35928492f661ac8bd885930b24133547f86b228c2a21c72329352856515835f14292bae1ae835115d54f561ac8c80846f090411b4ba785520abc3e08ba6a5531c649ea50618ac22b3a2bfc54f0afd225633a88949af700846bd4f299e52418211bd443129608da8ccc94b233135e61aa8d78a36b135c8da4ef58b4e3bd27b3c59b2b1d3ca63088f66866f01ec7944107866e041a81dc4f728fd25b634b903a85330ad414c478780ba1e1a47ec59b11f908b602f896c83bb03ec116419b83ba066a198c7390661170e0ef85c2891300c4244507785b641da6bdc0152c152ace6bd8ab29de3037c778400d80fe003272bd2a91cad52161fe9654a8fb0d44514460986be2dc21e2c3c50c12188a5cdd0f92206101488a40ab973602aaa3bc053252151362a889cc95830d6c1a88a12894b12941ad8ac0940328041ae835113fd319e453813d2cbe5212576cc6706ae2bb2500ca0106ae2932a21c94b29ad33b62ae8ceca87729bc1a89067a0ce14f42aa8a52a0cf29442a58cdc961b419c65c83571619419e1ae835115f1026e350809b20cd4fbe1e583c914e54fb66a0856b2235144638d90350a22554228fc71909f213dc28f8322a7cf597ca3f8cba99db151c5324b8f99da2e3a4efc9df298a0dac1a88c6aa7c7151c9f753dd847e014c192521f9296487a9eac30d10d65464a714ef7a9c63bda9e6c71909f213dca454ce598560d4c6724bf786aa0d7c5fb53c585e209ea9e0c5a3297612fa9ddd3ab16bb2d741aa8beaa7570d7cb374d15a782343e9ee93cc971334543338d0e839b0f0c0e64b15962a5912583cb89160e0d545654b8986ae0d8c5c44b1586a22c5277bd583004a522a124c08908c908de09e8ef72b5a092411b539b81fe051a9b9c6c710eb0a8443a4e0b87da0ff427c8e0a8da71b4cad04f6587463bce77981ed032117a611f85e89afb3d946be8555152544c625e9130a6d707dc2f84af1879a2bc29b3c19301fa06429abc08b0e2218648bf41759fb205d47654d3fad3634fa99fcc3506b234f26cec66718e526c691989b11b394cde9b58c08998b0d4c1ac8cc4a62f27ac87352bb813a4d5a68cd69f275531ce6398d18a56f30041a88beca4f349e495d526785fa09ec13c888505aa0e82910c1f10745487e09e968a9ea70d546604bd5aa0a3d4a5aacbd506aa0d4c5aa4cbb9cae08fc1198cba9caf0c7c192813929c532ee8e894e306412d9600e8b6496df32ec1ad835116dd32ee633835516e12d6672b89192a522d62252ccbb1721079625281e499770d5465d4ced86aa32e252bcced0a96295a8fcc30d2441473e1b0939a9abb2f9c11c82f5243d2c161b08353160928661e38d5c9413282450c51a78b5a4c5a11bc23722fd46662d3813d2a4e3bd428e84f923314506a4485fea1d318345e650418482532a5cdc241142d2c062d3813116012ddea778ed3082e43f25abc35f16ed2cde59b835106b62e2259bcb9b06aa331a40bc26d074d1e363c68b37102d2aee2cb964095732aec1aa835706a62ae255dcd7916ae0d8455d4d7986c60d7c5694bd597aa0d7c5b74b858a8e15446bc462b81760984a4745cba3f20d6c8a0401d86a60d7c5c2401b8e3e18ac00e400b8016006cb0c92b71e3209042e55037817a0c0a7ffcec71ed53f5699290410edd3d9e1e995ea9e070bcc039827a9baf25840cc86cf089d371e080814297eb026c24546c7809a01440e74385870a1b1c98d4bcd87ae57aa59bc31706be1e32572c4f906852a0eb1a93e2801719dc00d8f190482002c59b8ae515052cde33b8b36970f0d7c5da4b378036183cadb800b15ca0d7c3378bcc95cb006c551c6af0c1e1d141319337075e54ea548d6650b192a0e3378c5a94332d9c1aa8bf494130d7c4e5c353170d18de31b887b96d20d545fb481786c62b9231bc35f2b21172e33b866f24cd0d0e12182352a8d0c6e9b393d90486551a177c74f112620ec400933f063509961d185fd255e180a0adc59702b505762cf891a82b7172c2ff400b803603cc34b8a1900361a5c00580f302b609947fd8ad482b71c7c4e540d592d22a347b38f031ffe035481b410f86fa057419f400b80361a5c005815b04ca506c0874265a7b2022c1858241234e18c4191861110d65542087c01b01e6056c132800b05de19bc0879569209e07f6ab881f503fa2a8a177c69701160bf45d486f928ae12b4177415b80363fec079815b1d362b520adc08b061655ea0aac7490acd043e33791ce803b143c38d400b84ca006c34b93d92a820d0c079800b02b6205c7fd941b0116043c9a680fd1b8e090411e8637278a0cb4023826f003a136c37b86a31bae413c0aa887b16222cda087c01b0d2e03cc005826502b6205c7fd810f0482051431b89a7008e09ac05d80b9296d18de3378a091506) (ReplayFast.packedGroup 6 0x145c17582fb07a20cf4330412b812a05fc119834502560e9a315d35922350d169ee8087076221aa095c09502fe0bac17d812b20aa08cc9ee886b075e0f44013918116ee0cf6aca833c82570bac1348233048205fc9ee8095015647ec98495310256145ca489181235a1a4cad284c30d1a1b54256866082ff2a9404a817f038a0c7c192827b04ee415438c830d027e0bac17d886b04ce195c3f48a7682ff0254391823f04660d1413c817f29e247ec18586b30256021c31546b384f2259c0118081016a030c1ff8dc30d65259e8fd812b06161c8c315d3cd09861c6c19d83a082ff0d1413c8233047e2a9404a80ab12ce18ac82a93cd10d6195c3f48449088a05fc80146578c2a1c8c1e086571ce2566a1a2c233047e025417d8345010e1fa44358a7788921114359c4e320050d1617d82eb04d220dc119823f154a29dc04a8dc3068a41549e6886b0c360f04359951519211ace30d83c1015655a41fc80d10d661d7428d856d244217fa359d5150d150d1605591fb261254c40959181068a34c40b0434586160d14359870f117e32441e0886a9b871a4c0874aa584724f1253bc0952c36572455784df26a118ee31d8aa5098e29da648c7e929552c4e3f4918b0fa92ade589844e955f1d4c3ab87130a2e0c8254ad55f1d6929ee19d827892472adc3398aae90d7538c435463b898a132c53d4265a8362a52087c5a509190256391810f1e0e071418f832520aa1c643898717061e0c340228dc700c23fecac3892303120f9c04a8265048e1124aa583a705d654548d642658eba1a441d3826526a502560878f07063e02543f483a70bc709b44804095821e0f9c93d8f07064a1c8c18f8717008a1c4c6e3818912460714ac38ffb061a0c3c38c9055048e1d743488693074e59040d483df04da0baca8a82650b0a17542ef80951b0a446c31d8d710836178c33b8dc28c7742348a68f630c76432a4d8cd0109963734648874b2422224c6c3883b13613c1e902810e9de7021c2228ef68dfb139c06184ad119a3bda0bfd5c309c5050e34988cd0c360b4c345410f874e043c17882eb028607148fc9477063e0c9438b95152522005c0bf86fd04ce09da37ed2490ad635044eb417f8fd2500c346414385fa043c12081430ad635047e482690f62043c0a1856b02fe415417582fb05fa1bf48c782652ad20e8c2cb86612312180237ec5df0ad6350412086610fd21bf41ef91a08dfb18548c086b08bbf137c96987e124863cb20adc15b0c7e1904882415ba13a18f48544143a49208fc08787530e260c840a18027288e463c387920b02fe08cc17582f105f60bf41d1951524ca0e4c271924d02b63c1a0bfc26904820bf408791ff2a6215ac6a08fc8821f3fec087827b0bd2043c0e29055063e538c186830f0e2e0bec17882eb2a2a0b540c88277288a099c7b28567231e0e8c0bf959503e2400c2ff87e90caa1d742de42d5ac2a542c0cc419187be542c358410f9ff6043c1d3417f8c360b5410880d128260fe42248659119a1c44a3d410f821e55049b3819105d60bec11c82330bd20e8c0f68f7d02fe463c19e86030c021d742cb9545235a1b2c2ef433d89c612b492180c31e9505fe0878193063a1c8c120819107463bcc19e9075046617a49b386fd02fe53fa087c24102fe0bac13482fb046617a43918567231e0e8c08383df02460c740c2810f20aa3bdc26195292af6400c3f487c9231658fc2ff557b8986138c25684492af554a626195290e2255a480187e90c9e55ee8c0868caad3138caca8889095a1972087c2eb04d20bec11c82330bd24c2408783450d664eb47be870f117e3bdc0688449078252ae8c5868c82ff05fc3a94d71a2e635c46c994ab1b91557e84e84112141557634a8683088a578a7c6cf8d0d0d0b4e1698288a35b55148d68f8d0c36086aaa2c6870d12021c26150cf80a60f92083c1070745433693284009d93433c866840b1d9155069848f64aa770f8426f83af0cc1485693292d3242a139aa9ac0df056a0b7c3ff926b24de5572a94d5290cbd54c6185874506820df46a2c30b0e8a3512a94c7cb0436583a37ec30b0e461bf43e5821a820f0c84083818aa9e309e410883a09d0f22cc7435359a6b23b629a8d4f126a210a420d8ecca6a33b6420e90f8a67b011c03a813f0649400e99e900326a23b4a96ec517154f0f4496e4a95954e15642a08a94954f2a9c2a48da085330f5c26f4253841a0a6412955278d3a1fbaa8cc4df1b3f11e43f74d019a02367a435c86b06414e8e3e4918b274551b63368aaaa1ff0f1c78f4b4996920d5c6884dcb898a35c26ded0ff074d367e6cf8dcb0b7636f2680d46d1a0236f25bbcb772cf1400e80184051d9949960679264aa0b07c491f80cf072553c688a8ed3084643caa3bd4770649535e26394d6a9df19b426394eb878e596aa6bc3c71a4f0fccb2d487190e21d32638c56d08bd31be69383cd1a5d31ae16b877095db31fc1a88c7095d72bac5764c6998d631bc638857f18d10e662db8398a45b159c8514bab90d220ec31186ff0a1517c62a785f0938f1324ace89c71eb21b9c5d582b903b248b229ec53d13814d962a889c0839b13bca169233040604440e64b95810a0204156499b8d360214040899b055526965ca8351134932e61a98cb898074d9460154c58d3e1c7c74f54bb93c65a3a316c62d0fa1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159a2f1c4df130e22ca2edc695174d143628689da8b5700640438cbb0b560ec425981e109c203bc15145ab8032021c65d83b113b215a2286cc7b06da352c65e43d38cba401c13c42a98cde19d46c441f387a6565c13c41e183e6450c0f0914f081a451a0f9d163132a4534207914483c31064203915e803329a44db87172b6e29a44db87130ea600620d7c26d2cb9006653481f32d0e29a411c801905ea1a6c9c6401980ce00645348239142e2604088850d07be07cc2f089b7061a0e2c2f48695125e3bdc55d81af03c206bc15481110a1a0f7c1c58b4914de437a0f0c28b02d2374478182c9210e40b48949605030601047ab905903c226b2154c695271a1a5438b8719055216f4243c3b70f590aa6af082f30d2a0aa4088850d07be1784145838b02d2557436594130782138c0e8880b04ee062430085ad090e2e148e393e2890f44947aa90852056415c02083768553578c15441f394d2260400c89b7061a17a42d58b0d035e121c5f386a104720bd42f4892f1dee026c4db830d1302019c1c58ef3119a0a14a9590d104ce09c40c185d503e5121e033801914d208e450b8981022217a42d5850d136e4c3c350892f1dee0c34586809b0e2e1c641c58ef3155e233437e86a3090e424c24082af0bb6270c6e8913f227236144d845db822214341c585e31b0a159c2ed44878782121c405829d04e514366568c7513be35bc33a83cb0a1a20fc420886d11361d2c37d86228ca329bc5758d8a8b5700642f48a690d2a24bc77b8239142e26dc38b869500ce3fe42d5844d0d161a144c0871904720e2c1ef83c110163c0c14d95a90306361432941438ca217a47798f75148a3bdc11981429b3b17a47798615148a08cc3584abb9dee59940138aba9adf31d42a889de8ca3158409b8650859309ec164827699b31c3c72b4a45864a0c7c09987190e261c5c5224bb7889a13ec1e04b0d9b5e3d9c00f95828d631a4c35882d30d092bae1e383cb1add29be1e483cb1abd227644e8bb6948b1c8c7798693048d27265378a4506d61afa0bac17521cd267e6568c75232231ca4c3c26b1201248e0658dc714950a4686490dd05223d5a47eccad1b3a31d245ec405225121ae2078409224519863308922803300644b5832d01da29a411c8f228033019c1c5801910d629a411c89812c3a0ff445e8d4121cd22f64b489ea913b0d54673486b803229a44db871324ad1c6e2d88b0c8cc319dc33a8aac8ca7291c575401994d200642cf901e8ca3336419045dba26e3b84208912c827f1c6c1db86530ca21a348c082788033019c09f80b5087a25ac33080191eee030c05f85db10d6256c4e48f85130e47844cf486b91960d5c45e46619eee020404189a713d6227445e45df81de25aa28ac73d0ad90ab605d8266827f019c534823913021a547439557027e4a44a3b801700960ab4157828505e615a41fe896913d60e2c28a83ff200629fc6df88fd09bd14563f885df0f321984770413f94d226dc38c830d130204fc4358e0104721c4c7438067061e14541f687551b993a1e4b5832d01da3c8a28aca6913021a5428a8ff8979f538cafd8db696e3100c992845d019e089231dcf212a561adc93b42238f3215bc5e7822313d618ea111c3210e261c6439189a712d609bc13580bb298e291c111952516e139b67f983ec9caf1a3ca7486849c03009c2cc844d2c8137361c582650ada25a44f58dbe9b8f032c05c83029b8707f45354dbf8baa2a3489d463b89be15bc3cc863b226d29a60338a689b7b1004a818c909b6f1c5c55794e29b5f3d9c2cd89732a8d356e1448f8c9577113455d4d05895e1a324dec5d513792dd630d954504361b52557c4450d612a9e30d868c937b26f488c4aa58ce219ac5558d89251636da53bced920a605c47f349bd9ab637346df85af1b5d26e6a15874c92d7011c03a80450649259e7f090e506524282459c3df200521562b781068d67056426f4661a26e107489245539f1e05dc7b743d38cc2496c083c107234210ac20f84251dcd0a8e4eb88b3137a3a1a0bfc8551cda102c7928f0b02fe06dc7bc417f9f0e102c7c44107a342041c21084191e01041e7758427229d02aea4f8bb70aa62892033c0670156481419240678156019c09781392b8601d2055c0ab23fe019c7fd817f01560a8c08383d30ad20e8c1d382cb24160e4ca61865783e24b421e9c94b25ba2762151c06707a60a8c1d385a3064a4dcc25f42a3815647fc033813901560f4c1d183a70596168c1518875039607a492942a387460e9c8fa831f29860a8c7b581e91a0a243c70085c926690f4e03380ab020e05fc2b48345955e2762055c17f00ce1c8c05591f50b460e9c083856b027a27640e793dd29364b7415140ab8ace02ac2b6417f8eae3fec033817f068a16a4567865707a625ac72b465782fe1acc02a8067068a195c4a5813d154d1ace03383450b523fec5678325024e1acc4b58f288d6705fc9ee80671dea0d1432bc3e5075e198423c89b8868b05fc033834523323fec56793dd2a750d160b6921f07bd0cf634e89b882ff019c567806716ea041c6a091a100ce2dd40838d411ff636f425489d682db169c2d483de820f04bc083409582da3a5a033c0950156019cae1933c825700a4186948a80cf3fec04a8aa502fe4f7409592d5038a0c7c192827b20aa0c3403394e32a2a) (ReplayFast.packedGroup 6 0xa8e1518b9c890f462c40286f087f34f6416443d388ba2dc4014865282eb54fc0ba43c19eba2a32111c04704de088a154c651055219bc50c422389ba1be20afc61d02bd064ea87958d128505d628f852082db2aa42868fbf18e5057e26185df010a5512093d2552cca163a00cc15f0032168c391880d024d050e339813f8cd22ac2093c067071604fc00c8143063e274c190822904820444093813d07da05d40b68cbb016a0f4c4b5895a82db00640a18321027a057c0b6831f0482530c34983df046626dc09f861b1b7a2edc033801902860c8409e815f02da0c7c12094c30d260f7c09f8233136e186c6de89d30b46064c11f8127124648347ff9002832725ac774914082eb277c65683cb032505b600c8143064204f4093831f047e0904119822913a6019c09f87230e8e0fb40b6821b28be267c0ba416d824e274c3a3813d063e09040338111047e08a44db8723004640d498c9479078205b411185e287a7237c47288dd24c2235a0b6cc75285631d447e89df13d615542434143827e057c00c8717117e32ec00b816d2bd204bca658143063b12fc187c875014e4b0c41e416d803204fc38b88bf1976057c2d18017061e0ab411c8bcf063a05b46458623230258da187c019027e1c5c45f8cbb002e05be186816e8447088c33c8ab31afa1afc3528754855b0c7411c8291861e073c5e781c9014e02e4906416f85924ab4156896a82db04fc033816c827f019c0af924900320e2c0b789b713a60c84907813d027e32ec0428081016a03040458f7506060f4c63a829112510f4e045838b21d6325c0458f8513be32b44e489c112f10a8e1aa835b199105d61c58d410ad6189c1fc8ee902e904fe30b801902de0c8409e89b7063e483c4e98e6d2492019c39182a3077204fc6a0856b0cc10a8e30b801902de0c8409e8127136e0c7c90789d3047e08cc92482a304d61974366828907a512ce59b86710b95121e3a5864f11250f4e2b581911dd20782151c617003205bc190813d024e0c7c11f8233241e26dc03384b307a60b3c0c882a287a709e41e99181090d12ce00c816f064204f44e981afa49215aa0b7c15f0032168c0b795e9025e12fc0e489e303163674961416f82be00642d1816f0f3e32ea0b7c30f07da057c92480190b46019c0d78325048212ccb1d8d410ad60fe40b7866184de1982259c1af02be00640338325120209ac18783ed071617840d989a713d612cc4df8eca89673b8c82c8feb00ae3e9a0d7c017061e0fb4186871724920064033813d063a12cc1d7944f1a8215ac95683f91f5a19840d789688eab35f450f95f70d7d19e64e48c748cc30e2ca6393170716446c8738c75195a14343389467190512ce0338717061a0c3c00b8901003204f418e92491e320fb46a0856b07f225a4743896b01de0b3c243c19103c10fe61c589eb0cc244f21ddc0cf26ed05b633c896b0965057e00c816d19760214008801f02be1e7c3ae954482db05b40af868f0c360eec34289b7090e35721ddc017004e00a4466868f0ca6551422482892a2a02ecb30416d82be23341fc816d07760064358802902be21aa1fcc16d07760064358815f07f21d52435c6850d2a36f23aac017004e008c0148685154e1d7434a82890176032c3aa419393be14344f5853f032520f605d8a4a82db005c01380230052057c00c861b02da1a14553875d0d2a0a2405d80cb019e1d5605395230bba00aa0b6c16d00320ec44ec883d0a6e1d5438989d314fd20f626f8019076227642268435200620f411c95e91d0d20f626f81f300ce0e2c41e88b310d6448420d912a916744bc45e9138907b32b44ef8b9f07960d541ad8ccb134a20f465f416d876205b400c480b9ab20d4468d4223a856088c5528b368c9f20ec65689df279248cc6928cd106d2359a111d48d1126172c25293c916f505b64ec84df0ace07820afc01902da1ac40af85a90f3e32ec1d783c082bf00640b686b102be32ec3cf8085018212dc3ae926d2a56100a0afc01902da1ac401483bb02be54ac72b82392bd252220afc16d02be12dc924840082bf05b41d7815f03e70904b0a415f8032057c09795e90e4605b435883bb0772274c38982470eba07241d789d90ace52ea0afc16d00523eb400b815f04724ab20afc01902da0ebc4ec80291f5a0ee400b8067096e1c8c2b78799255a07cc961815f1f92088c18e864e8d63021c1db8cba8c4f44b489b840f227914260148027076a1ac411c8b290fc22dca1e0c6930b5254fc1f883459976186cafd8aae82db00640b685a90e4645da0c9ccad13be31cc28684ed0c0e189c284416d82da56040c98019068a17a44e9812f0e321c5ca3583df078255640428ac328311eb66858d4d06ce32921a2c16d2b0200643d6834507bd1eb64ec94468cf302ec05e86d48bbf130c340867901822dd20b6c0190bbe274c38b95e903260c3472b816c8bc72f2459b85cb24f24984665416d8032177ca65812f2bd241044e981930bc60f7c0b689591f15188e96181ce8bc71c5c38c83c10bc622fc65d45e393b2178a2efc0190ada177c31146538c36395a2efcc6701e60f7c15185df03c1188e00c856d18ce137c0f083df0b57090478c44b3ac4e1b5481b8a4a832700642d58193025e240a0c9c0190b5604bc0438cbb076212cc31181e109c201cc0c946238032021c65d83b113b2)) (q (ReplayFast.packedGroup 6 0x4b3a11fd10321f252945cd41f3a892047a0dbc3df09be1e642b78554826f5124151412f808e019c09b812f05221c8c0f9868f052a3a7c65d8029048e25d40db831e83e707cc097830f008e482c17941f3825e0c3c148804700ce560482087990ada202c26f9173222104be0238067025e04de00c944923fe0a8a097c2910b461c8c406830f008e0d14a4d86950d2204dc097920b03e504de1908325047e04da187c29129a608fc11c85a7027a55e418781ce8523019c148929300310cde6bf83f31b1d0c8e55b8e56861b096c12f8d5a85e70f7c6c2856709be155216ac68b0d0a1b448b44291a41605ba0dbc86b0ffa06da123c2f5275107ce2b581f2846f099c1088c6a83e737441ef8d410ca2454a0dbc70f2ad906b62e7838882df011c03386cc82670a247be80cb019e1b440994137a8320a42099d6470eed047e03380470545031634386890c36113a030c1ad03d207ac3b940478e46011ca24823900321a5449780c50d921d0430a964d26763eec18f8981023e026c8c688cd08824aa4a71806100a604cc3a484e710a9047e023823928921a5400c80c52c9a1d04364892f0f6256f499085850d624e3417992c50ba64c02062c04728921a54497823905161d24391811f02de026c8c68247063e260418682372bd204cc09b8ef71de636dc06283a90f8207cc14e83370592060c0c48dd10dfa3f4c6c2908f20de42d481c8f69200245ac106803901b606dc04780fb257108de0238239063e0c3438b8713130205bca248695125e1c8c11b82d5059201140308db7252211141e8829d021d0b5602382392892176a123c047289211a400c42378e46011c34a918d047224bc09cc0a12c520a1c24f813923a22334222850907e107ce0239449047209cc3e086be82df011ca2481f304720c7c4c08139299605ba0f9c04703e60bd402380671302047c11b8247026e178ca1883512a11091e0239449047207cc179831f061a25ac1644237808e07cc1798239063e0c3438b898128921a544978019048e04cc77b823721e2173c164818909c61802123c723008e019c34a88b5023e1d24a1d85e28483174c73e423788921b3c34241f3808e512434a8239055e44c435f411f808e08e478c4047808e23ec023811f067a29a208fc047048207cc00c8a69046e50d48e482470272047a123c1f3048208dca1a86910c1e57941918713048e1a1c7be8770848f1c8c19187130e32091c1d886830d9e3a7c3a3411f85aa542c14486d10fa9011e08f80470d6e1a3c4d0933b003209c63a2826313e5011e13885df008d09c6138804700161d249f642718bd2011a119c2690de503562ea80d48257008c1f2953e8247551404284c32d22551a023c11f00321ae434782710de208fc11982950e461604023917f09d221ac095870f0ca60ec4224956d22d212cc7be80cb10a63c249744047823e048c13880190d721a3c378823f0e921aa446684d709b60f941e980470f3215a44eb46a98b0208cc00c872310d6223409545818466006435c80670e4659dcafc880d0ffa55b4354870f0b021dba3fec6b90d1e1bc48b48f7d0176536c9744271823e00644ba831e82571a3c35c812b10d61bd438795152ad9048e08f8019024604dc4ba83208247019c138812329965132138c11f00321ae434786f104661c8c13887fd10d604ac446c70f0ca622ccab647fd8d72135c26984b32ada1c3ca9b924f0edd12ce8b48f7d0196175c9744271846609c4226865284e308fc11982952b0504ae435928f19b1048e08f8019052a1ff40958019052a1a3c35c806709660c8c09981232a8a130caa382cf1efa5454afd86850dea09c421a84bb0306531c5238c7f19023fc463b47fd852a1ff4095c02502551ff634786b909660c8c09981890246551416793f1051112ce389871712dd047e08f85df0ffa12cc03389a28ffb047c2f4c0672019177eabc8a688967047c1858a690ffa12cc2e5c74504c64eb41a081ed111912ce08f830b063e08a40058067260a21a459b85cb13de49e2252c4b928950c768ca8484823f006408f80670e460ab453485a30aa60c741a284a5027a27644a585df06410d162d185c9122e40fc65d8029002e00aa18ec12f299617a418e42ad8e821b2430a930128a20ab42e7866307121fa4168956e823f019c534811f096616a43cf8344855b1b243a092db257e1dc208fc11f14d2169c09e94d313b2252c19093dd055905d66868b88823f13fc3a48019062e15c47b8859909ea22f42288693088e593445f93e702ea31c4b20949102d203d46e8910d1f4a440c74c88250f76047c018914b24f63b6245fc4f50b3204f46c048bd8b321d24534813d27a6072431189e3031615b2459c68f0d724ea4378951500524a3a435c6b924961dba1b3c30906ce08822d8c5c92cfe2bcc9d944a5966e172c252855316f6268c2d844b3896626942e584a50afe2dea3d6c7ad13c23a3a046c08d172d20f61e18a848fdf16b4351894c8eab28841ad8a6a8e8f177c2278ac28e37580406846cd8d9a0d441ab8b1a8bc7178c58c46cd96120d7466446bf8d2a577a33cc7c125123242330c6930fdd193e25495968c4f34b41ad80aa8c2f097413a45e3939a1c6c58a446b82b217dc235858c8aa716848bb451d8a3a1c44a1f40958aa6025474545dfa6ba0a422aacd710ca2453228fc56d18cd) (ReplayFast.packedGroup 6 0x12ce036875111264bbc5ff43c59db2024c7a8439396b201b600c806c8057167481f802a8683028434991510b5236d2036c67500d90c162e8954c85d316a424f81cb0242543209dc77f0745026609d93fe80db0264330806c852f16a424193e082ab039406f8ed2813302643a481552ce1088694387510e9a1cb4452406582d2446c82990eb1ea206240eb8065005e3b6209ccbf102722fea109c5a9088e06942c8413997d634245f7411f89662d8204cc94b00da16a408f8099014256ac0e5821303d604e48074099929616a43499177232e1c1cb3f82130b9a173c0cb83a5120a02648074213a3ea4be498684d10e05047e1f3811e827316a405081cb03d61a848fa82e90b124acc1d282d10271047e08f894b042614dc2a8822106be2ed48368bb8844314dc1a0906d185d084e03682130ea2224c1af883b12961a4c8ed822112961a4c8cb8edf06a62df44ac8b808427252c036869323b640743a58893113220ec3c7821304430e8c0f8839305a20b6468e4213929601b4349919723b6047c2d492f9261a3b7c25d84d112de438c37082db0d460e9468e86851e0a57540e5411f929601b479b84d70d3247d417e93a5074a406404c876c80db0f9c110894b0a8a01b429b82130e920d7c14b8b01023d0a5e29b8bb10427084c1788296844301b429b85451296088417894b7052f47d4b424221929601b42a28537296e084e10996331e2a17342e78197074a201c807414f8d2a1f3a036c3e7029e26547fd894b0a8a053c1108b0116aa1cb43a8889306be224440188990f1e20744348761072a0f24b2c95fd052e131c934830521c610cc25182b91de201b435a87fb05bd0a5e1838a23177e51bc4ba91e684431d4444993c92755053e4a5899f0f9e1a541e9894b1ff61d444cf887b284e1f3c2308891100622643c7881d112621a41ca8b55078a0f2497a9659098e49a421684332bfa1c0430590e30946037c01982db074a0d94110832f052e0ae40a79534933f0f9c1e9875111264f245ae49819136218444c878f112620ac6f289c68a8b0f9c5ea8545250e226c4308899103a224c4158869117a1b444c0899586be26ea4c0d2871136218444c881d112620ac434898106aa2d6a2a2c3e712963fec1d382fb0a8a265448783a2932b07ac86d498789ea1c6a2aac5450aaa48324c0cbf10da22fa2452c55719491fbe90887ef114925e6265936a8f071a842cd844729061c2c384858d0f064d240f586bd21a22c0c5fa497586ca39aa2edd5b30bb64af24b7cc4312b230aa4b5c4f512d34d2476f86a3221125661e582a2929700644a5494d8e5614f24a5c8d7202524be1c3874303421dbc98d85cd1511142e1e6850a9253185464249238b5a4b6a3cfc79f0eed172e1a985ca9207006457048fd95d20d5c5fd48fb8d1e4192358c3cb0d61239653c83c71501237e5af836315b5237607784e2832f0bec175819701a1235e1f38532917f24141d248bdaa0e0e22093c59d024d215627a8e008043005401043298d222152004c329001122d627b9246862b006418a452f810614ba459c0192445079616281e48f0f00f43c341fd872a07f2446d46b150521de8fa933490eb19cc681402b8d7e00aa010c021260d076e0ed923a90d71c74b394855819e39ea298c7310a610b060d98a8680130b04004481583a6412a19ec33d2ba5202e38894bc900f03ac7638545002654323fec36106a62c2a38dd1f50b465a5c38d47b186a633823cfc36121651e663968c8e8e731c8439c44d5ab664e7c26a477793f60d5c514474795ae0d5c5f447398d2a22d2368d6590da11bf635292688da3155c9ef84c5079216cc2db845b102a10b2367ceaf081641ea366c2b929291b26af693188d7f020c04385908d6315449a746a98aa23372329d50b1521188e96181c68c371d24a9745e9825a4d722f1c35117f9177e934945d0bb71a8cab341259032333c092856c8b970d8457c45ab8d460e322c2c715171e56b22c0c5571b45156e2d3813b039d15568c3900e8a8b168c973453380322ae228fc1890c450cfea5f92a1067d142600c8b5489d300645ac44b386aa2fba234c71f0d22526a224c4cb09a910f61a98b8087a72d6c1aa8be8871f309460b83c729f10bce44c878f112620ac1794389a4fe2d8a1a2d1cf15b10d062a88c2a867b0d8c1b08b62864b0d84590409381264b2a190c50d07e631ca18fc01920250bce43b959d086a0bca187d41302450bce35187d4854715441014291878e40220f9c72b2535047e08f8544836f12b4255877483431b4436780d0826f1ce409b404d809a21d20b7c4df222104be0978a56826f45d48ef412f8ab6150c529411f943a156c2a18a1a808f51548b44019825e492409780670e46011c00c830b0e8a098c9d6834103da10f41c780cf05b2047cb068532823f0c2c9d687450341011e097804702de16743cf8cbb0052009c00b811f0d921a540914047826e011c033816f2bd20a8a09bc12f026e006418585ca83430a441a04137808e019c09b82f303e604bc0238067100e05bc0d08cbb025e011c2d586c9119a06da179c1f30a3e05ba148c1ed1a8907ce0f98067025e006408f81ad8d92572c96d9451050a06b2097c12f23fe04bc90580188473132c693413989b246da097c16f025e1c8c2a9811f0b521e7c11c8138848f1a6435c82951606))) (q (q (ReplayFast.packedGroup 6 0x27b408740d9a3fe03640b741258e860dfc19f92f681b326f4307855a8037026400d826b1e31006e00d809901b2051498480f31d36098c30786910619036604c91ff0e3e0494005825b0b3e579c06c88f910f5036604c91ff04c60494005825b0b3e579c16793090036097c78c82690296057406c414b9db2431c193864d21ae13040a580df05663f9c8148a7703b5096e2b682652235049604c825b024a04d62cf95e7026904968ff856d04ca4c2440889bd0b3213d440c84eb07aa533c092816f863a05ba00dc09923fe006c2b58d411f420aec8ff826304be096c506930901e6183c3488e9b1ab5006e04c83130b3e096c19c83a1066a0cec13d824322fe006c007433984d23c62189d1ff0ada099422f9309137a0aee005911a85071fe455c42099f42419c1a9873e81ab1c4440f4099a6120e8c06a874501320f9c7be826306fa0dec1d382fb133d03561d1837d01aa47fc19383e704120cb41d382fd05f609bc6e8807520a63d4400a8013008a3df40b08fa51d561de47f3420984120df419383a705fa20246e88491214e09dc76c905300ba460406e90c700fa3e5415d926f0f5e07540e98fe7269a40a2104c817067217841d3839505fa09a46e890531db23f9c53b908301ba00cc0ea820884af0094009824a8273427425090a481b3124420086d52206128c88f40d5a3fe15b413280d50b6a0df47fd8fc90c721d14131809901b20cb44ca93ad06260dd485f85a70505036682780d921463b541d380dd05e2545440490c50922228206cc1d503a63f8c9a6902681ab47fc132856d072a0c9c06a832d1e9e1f941bd904f01ae0e3431c874504c6026485180d905160bc486a82b5027103661ca83270512431412b926f0ffe036486a826f2102446c149800b12010e362b6826507191f96132856d0b6b16d49588fc881ab47fc132856d01aa0e367fd8fc88537002c1c640d58e8a098c04c85b501aa431414d8f7c81ab16d41be826321463b541938f950fca1e5c827806f1f42201c260814b0282568c02580d48b6b098c8518745013218e41ca832721ce58bc1cf8f7f269a0bc4a8a87eb204e16d4862496d9416279435289f0916b1cac9be48a589964cc242ac987230a2fe237ec71d054d0a461f982908d034a1497243238cda1bf209ad1ff0d19043e34b93d905fa2ea4428868101e6043c34b93e517524f6409a95270c1e0c8a087c10f02491a06307896c826b1a0434194f4824b1a5c17e8ba910a2537c25688551df603bc53d410f89ea1a7440883d70ada50a4667888d024a04d40874443a5ee0dfc45281ef2a721932087c443021d058e01a8162902322d44088ae52b69271e3079348938716dc4d4c5eb13524b924dfc6a525b126ee29b91a686870ebc1a1485589ea1664348860f1706215498894dc936f19b4b1649b19696316408c8d8c935b542c24544b38e8a12ca252c695089a129401549a38d1e434437849a19c7e4e724cfc615282603446828662932b1304994498786a20d4c6064975959a044c51244979e720dfc24b8b7f034125be74883fe92032f1451281f715992296b5685d725ed125e2e992f6844f0c441134371abba20221b7c36f06e2125a43dc3a70746570c175837d130e155240fc7150e3253ca3fdc3cb182114761e4881f2cb10a0ea9087450132098c28e87fb0a36201c1419547075e2402403c31301fa15123fdc01309d61c6414144db87ce570c26d85548eff14eca2c46a9ab8a2fe41b08b088d1b1a345b5835517f11a361af96168c37132c29845138b6e144a305c54d0e5e171e1f985b7201112363f496390919161e1508276863b45cc6e58dc8844f08c4113410f8b4a0c74087455b9dbe4d249008ba517e607ac6b6454584c64eb2028c0510495136e1d382eb2b86034456785a307465a5c2e3871525f221dc26884a70a3e1a341678f7d042e09da259d3ad01fa0a0a247c28700550aae042808105550e4eb328ede85c302742ad422187960f2469041718b4e04c475041399d6e0b7a095c01102550266012831104b60a0a032c94b0966028414580990dae16a403681b30e92187c00c82f52576266c5b992b304520a142be838b02e2135c26d8b030cea0884449806500ea3b6486b8f5121d60adc1704065909a20ec0d981cf0396044409881a525f650b409c835100c90b8601782e082e312cc04c894b05ea4acc48a86830ded02660b885370726252c30f848f013200640b88c2306a61aa2247c66100da00640b8855117fd00e601c83c581ae456204ccfcf116a00648028643013204a4a678af5050e58a20b8c1711296182c259417192961a4c3e7894b0966028400c839300da1a4c2d4861f0c86072c07f955b078a06b424790bf1b363ed47dc950d02b238e47078dfd1bbe05c44f5448f81420a2c34981b302d2151424781591bda161c6ef43c5929612cc3a4856b0e92187c33a83c4891f1a4c2d491b7091e12fc22290ce8abb584411f44b380da13a2252c4a50d090e4e00c8675096601b41c9855d1c490e4e259894b07261a4c3a487cf0c351ad666293368c3715bc305ce43054d148e118823b2d422bd2259c94b0c3e12cc29b860b0a4601b430d460b896652dc2a38557279d12ce0b4894b036612cc14580a1054e398c6f685870a8a377a259c66109650f161e28fc90a8b062432143c581420a2c0b484510789) (ReplayFast.packedGroup 6 0x18b63168717213a367c71096250e221c6475c476d8306467a38bc62d0e27428c37bc413214d1bc61a690168c5b145c84d84b3abe212063338eb4876b101c84e402f805e40f21bcce210ebd0d3e2408f34833f03f418241278836429a017c1690c7600bc75a81271f9605ac0cf412782d24d34093419f911e3e42093c02f1d6a05a431d8127033d0c4631d819f975a4a848528f910c761e5484d803f202e06d41968f3b01ae0ed484f90a721361fa4204909c824f00bc75a81690c76223a017c16900d205dcb108f9101fa00bc09383ed02c212cc75f412780d205f485181771f2258840b4801901fa01a41829250805f01a40be90a30c5a42940bb8f912c4203740b481271e76067c18580fd060a426c017806924a210743f490a11e864d3484f8e91202e06cc1da419f80d205dc7c887ab2c41051e00c8146824f01a40be90a30c5a05dc7c8962101ba01640b486f107fa079c80b81ed2132032c0258081214a076407e832706220c2ca6e8141028e06cc09385170dee424415e834f033e33ac2b9909f076e49420cfc34f00f63f041a7807b033e0de491c8b3a8def4dd414446f18e2e1c4c710816902125882375c6eb214118b681e862d1d691bae36f90a68c7718ec85080bd0dd6429c20d925d21351bae31d90a1213a1b3e20790a68d7b074c0ea90171f5e3f2a356c1871f951a2620b90a68ccf108c853463b81de03c413c44c1830a1302316c1692c4205dc9528f90836316240d845499bf61d7a128c0a11f72123c22386a126923eec34487150e2e1c243878285174a15241288f228bb7006461344fd801637a2247c1a709fa2e9204ec695055e466c04e848e87b747b43079201050e3fbc1ed966483ef07dc6e1453b8a76418a2dace5b1ada591a2aec169012515262d4891525c216322a2c5a5001d14fe68b83530a7d150e4d59392821f0bf4b24810e8a7f006462e452381ba48ba28ac361167113ae2a491fc89cb16dc80a876489b7467c0c7849f809e02048cf847b2a3a425c090813107be3eccadb44978b1255da221c7a706be1ab21dac3ab08ae4224a3a8090860b145c6cd42fb989a199462442978a7e14e451a42259d8e4e6c0e7421b8ce619a462d41e1981228e40ff8c4a817f143c1f2409f89d6150c17582fd05f6110c275851504de0bc404f81e1017e4b0ca058f1907bd02fe04f84eb0eae0bf428a93e9017e241c6e840bf89d60bf417582fb0886027c88a85152206103417e82eb05f6110c28a8bb2813f13ac1d182eb05fa0bec22180710a2a0bc427293e909b602fc10d809f0312127c06685a905f60bac906810d060a1c6c93291ff0ace0a5c3e7409f85d60bc4272821b0d260bac17884e505fa0bec221821b004e16a483487cf013d086e28f875d044902fe05f826f092e086c0c4917c8437063c0f08121026235ec10d83b50a464bb431883de8a472b3c3ab85a91e52072c6e8848310d61d7a26dc2eb05fa0bec22180710a2a136c05fc083004602fc06188a70f661ea41f0818903c1145613682eb05f60bc425a83a303e2148c28a44eb8a8a12d449d84ea8a8b0bf417582fb16ee110e1d181f1255e47d422145438746148e4f3876c8a2b3c9c404965d01063c3424b854489d712d426d44e5810e12c426dd221101112e62b885d4892f060c78881830c45110e04180c30f5213921bdce9b0886249c1bd44438d22579400f849708850deeaf2801f23fe043c55186910c1e356c1bd951707490df6aa394dd29250dc62b985c2803f00641b8801180360dc400c8011003e47d40a0837d247a0064485437d8102020c00c82f10fce239c475437186e247d44a54371874e0f9c1d1837d06f600641b884d909b62ae21b8c3a306fa202427583e706f600641b88225097221dc55c437187460df417d83e700321d7434983710aaa2ae2275c3a707ce0e8c1be837b00320bec404924309624be455c444593424f6a1d0c7d5235623521c6c5a31b690dbe33393450d4a1b84afb836f22150cfe30a952b0fd24b8a19ac0870d2e0cd41df833f089e02f406689a2867f0cd442883350e3e0cfc375890d0d2e1c7c74f831e867f1a5c19a86f0867746043794339a162149c7e643358d2e183c35784a7263a262c2cc891a862b0ad44da41fd839e072c07f90be83ef05a4ab881fd03ee352204fc5a9091638a404f83e4843b19d4059c61501661adca958f210b4e187ca8d821d0c760bd495d86f726f245fc2538315088a2dcc2338522862b1c8446280190b4e13840b894b51d42145407f83150ab90c4e7688ed70ae63a72186c2170512460435e868f0de5076e0ed840908463a9a15dc2170032092a152c54326f50a0e33983c924d22204314419983320ca48b442658fd22014a48848484bf04c425f425b826253b211fc3611681088e8f182a5235108564498891109a460c2ed42098f963f520edd05b082e3a920b7c0bb259105768e091ae829710041ff80bd1d8104d67a48e7308163d1a092cab507e62a5a06cc6cf20f1006e00d8125013247fc06c813502ba2a8c0a5856b1a822b3c0a2820913e22794505934306ca0a0a0aec6972bfe0bf41118278829703640058099026a167caf38aa31e32090c7ef887b0c5a08544b7823e826b036400591ff04b5036604c871f0036035409280d923fe04d42b58d41159e05145068fa081b347fc2b6826501b2)) (q (ReplayFast.packedGroup 6 0x3e44017834d2136115c06485e102710d367e58001233e0b940c7909d2ae63ab209cc63b027109f608d80011f2206f406b802f0c761e943ee8e8924fa11442f08139a4e2536cab1411b80023e4407b81bd006e00bca5887bf0f861ee4221811a80bf114421a846708da0ddc84d8f3b0f4a1e9c3d1807901ae1eec92087df0272405c679805e8273035c0008f91037a127c29b84bb005e03e44fb88151d0a13fca06834d1f96061c2b4405f80be07ac2c48f0e80bf427402f80011f2200bc31d90a5027207641da929d2a020ac47e581e7248506ee84e84a70c7638840dd84a11d6a55cc27184e1214a09f479d8043014e231425e44a180023e4403480dd09261e743ef84a1036606f479d951d24a11286253863b09c2127e01785e10bee08140ec90a4892700040378f90837742740008f91202e03e40da81d30376127c3ed9235033a124c928449fa13a06ec75a80dd00023e4480b81d3036a129c017863b040a178427041bba02e129c000863b2ae6138485285f903763cec02181c90149055e0008f91036a03e401790a302ae3a4c75a828121350dde0008f9108a211b47448f3a85a318ec92184a700023e443e6879b05a2425496382cb2c3d0b460008f9101f2074c3e6819d0ae218ec9218489215200bc1bb909905a2127c84e83b71c2618548e1449f83a601ec02f84a31041122601782cd05b242541bb909885030ec402488f482af0a0421090a521361a9c0ab445383a600047c880f91f96114c75a848908421f3484d819d092715c48ce4453800214dc0c78fcb1f2203e4017919f21363a4c3db87bd1e661096679909c86ef0384966427d8bc240f403c84a100be00047c8802f0c76076406b81bd245e081415887dd248649040f38fcb0a5a54020ddc0011f2200dc03c84a100be178401780f903be06ec81e80d713ee0ddc91787db05160ac491a819d0f3615c413e928f1f4642421dac52d01aa4d347e5439b8c76021480c90a500023e4401784ad207a3c1407081d9202e06d42b982052b1655d21a1cfcb01ee078a06ac5250a5a1ab4851403b81aa0ebc01d804907ca1fa4a0187d4807700ec850418388a211541f0804f1e75035606a909b214240f438b80010fd2060c7e58faf030e0c420c1d09b2142427c22980e30bc200047c8802f03aa032479d880f036649f43ed8823092504060c391b881ab426c85084192145000600083430306427408080d50c0212d48c943438002009c0c18f432139056620f90a68003060c84e81592136035485180010202106421090a11d6a011400c81490b3e146c27b8f4282b3056484e818381aa1c4a0acc0d521460b94090c42521410356080812102b2035484d80530a2e0ebc84995510b421a74246403b80763ad20acc63b0202000471093f52c0a1a840c181592141060e080863b000258142d093f5024212ec0c185172c61060e25d81010c760004b0285a127ea0484b188183009604841d7966d2921060e080863b000258142d093f51c4248da090d09d0c7656a407dc6891d69000600081010b46180c090909b0f520006090909b0902000479d81c3202e012c0d981010c763884af890a3068612a403a81831f9603ec05388c509c503ee07d85e11c4211b423f909f235242942b98527093a170a1a1d5f1214604840a3c3b5213504860008f3b207a070c80b81d3009606cc080812105ca051c24f8eb4828f42742f0802f1c42037410287dd0fbe49ac0a390732456105484a90a3044716e40ac4147a12e11ec7108eb3053e088c84a909102720e6a090c1010b4618ec0a38eb50242180a0a3d0a1007710a48534001820200ec84d8001028e000475a803b21360c6e172834282af105484e4147a5f21a9c54a400180024284080803b213618ec09090a30112168c0e58147081a42720a3c053063604c403a4001820200ec84d81470c76048485181b30bc200bc3b6919f1f9604c481e927d0fba4904000909d075e0c6c3e586f0800300ec84d876d1f9606cc01781010bc2051c81e927d0fb61e8c3ee92410fb2075402d919f026218ec0908acf214601e42d1852902ae00041bb809105161144aa883df0762246c84f84e30936033c2568863060618b685482b9212900ee01d814781ae40f201dc03b2146035631d95a9090100ee1e181010b46388429b803b1f96108475a81470306382c06a851a807700ec0d9862d0f4e101c7db8091213a42842288457213e46ac25481010c76388466984e28c5b06cc08085e1005e1f7c93e903c828f03f40228183028d12ce333909a820318ec31695a91d6a040484d84b3083a4282259c101213612cc316463588a249c2080c1010c5b18b485187571b09040631d81211d6a04041a1c689213904860c487948203014c3168e21212604841a194910c1a040439e8d8524590d0e00c8ce88243048404590a682430ebc31d83430242223c75a90a707f612a421490a0868718b40299093075e551c1a18d7a8637014c849808301fe3ecc1d783e10d3a18d42d481c3063657ba31ac05321260ebc1f0869d003218d2316c62d21421eac3f2c42521451f2e29383f52149109621290a68f6751fc53247ab8a2e426c31687a9a14218ecad48717883a3ad2316c63b0c5a1c5c84d92710f5257c492847a9a13a101c85147798dde425238bc62d0c76014ca2b816f09be138492184ad196d) (q (ReplayFast.packedGroup 6 0x47c8863b056200340588eb501aa42742548f430802008c1dc80d1015e428c0c793270fe2140c0f390170b2a15cca4e8d82815f02c475a800d0c76035484e8f43002e01d415884a90046034402f909f1c42061c057901704fa07a479d9099056e0b1484a90a904461f82057c0b11d6a00ec006863b01aa42747a1801700ea061c7e580af00be427c05b909b075600047c8802f036a15cc0ee9575104e1fb484487d908a2127c09c40d5807600041da852d01aa0672058c0b70965003605b909b0902046c7e581b1212a0ac405b909b00023e4400680f501f2405c04181e7111242740b084070103061c851400d82363f2c0d8909504de41cc05880af016e426c01d81d900be427c0008f91005e18ec0bd9091057a0afc1079099215200341ce87e10fbe020c04085e11e3a08120bdc11b1f9606c484a82b1016e426c04281bb21520b1484c81ed111205ec84e41bb80be427c01d849d00023e4476187e103ce178480b81b506e106c631d82b705660ae484c9091215202141ce411b8162017c84f80b721360eac0008f91007e00ec24e81d900fe00bc07b94b1251a1efc41181b11d6a046c79d81d3212a0acc0dd909104e60a7c18641d38086017c84f826f20e6083c84891bd08a210e20ddc05f213e18ec15b82b30572426484890a9073612b42f084e683631f0c3ce8492816f06ec7e580011f2200ec0e994b124821f740d8802f016e02bc93e85e10c76046c79d847b212e137c27082f5095a18b205bc03b03763f2c0e980011f2203dc02f909f093a076403f802f1c4233ec05b80d701ba425479d8eb5008611ec84b84db0b720bd435941d38a5a12820ddc1bb06363ad20ddc4a1233e061c38941b180023e440d981bd2a3a3cea0c7c0011f22428c281805f213e00bc7e5818f01ee0cb40a3c1211e7500ee01d90a3214a06c40a3909a836300ec0acc1592145051e35386f72139048622b83f68123573c94e403ba14a00ec84e8377214a00ec84e809101f705ec84d4091a14a12ac2fb863b09c2139c34c845100be427c01d909d093614dc0008f91005e11dc23d8f3b01ae06f474487a50f76490407d87950d7a061c0648fcb04fa52c4295809112ca3a1206dc0011f2206f406d403b8c7600040a386a7096a0fec1dc81211d7a00ea090c7c9249204820abc6c10ba9048609084b507f60ee400b863b0002051c35385670ada333cad691bf014a062c28d8f3a82431f2425a83fb0c7600040a3903b007604820a3c4b50bee138427383fb0f92110c2cd963b024349242b3405f8fd2048479d903d00023e440de80db02ae051c0dd805f24a1066e017805b00b222dc7e581871d6904860e9819b024242820cec3111f9504860ab909b080a04820cdd03d028e18ec71081bb23565754669927082f71024853415780023e440ab8f3b02f6036c0de903c82f7051c3f4834c82af013c31d8471014a47641d883e11716580a0a3c00102ae3cec0f580430336051c84d847108a9051e0bd81b303360edc2578147202e06c485281df00023e4407c81571e76428c0178e930f6e1fb40ce8571089e11b48509227207905ee0ab817b1e75066e851909d03d60004203909b0502066c85041eb886a10920d8c1b102ae3cec0e9c47508e60de20d8c1b12136055c79d90a303a6010c2108eb483a706c484d81571e7618ec05281b3207a00047c890a3028e405c07c802f1d261eec0e9922721420b440f784528363055c79d863b1c4247642378ffc828f051c850819b214505ee21a8425097a11cc93d86a106f1051e0ab8f3b1c4211b40d88583028e06cc7fe8eee828f06c42c581571e7605ec23690a3028e39f425e951d08be3ad20a3c63b2486252c0d881571e7605ec852846d2146021c21a903f207a07640a384250562010c961954705160a141058fbb212209fca538488828f0ec41db81468363055c79d846d094e428c98f91ab028d05ee236858903d6125c013920c82af428c0008f91006e40f406b81bd084e036c8528157202e16248ce909b0a0606c47e594110bc205ea0abd03d084e42940008f91037a036c85180f903a6114c0f782d10f7653dc0ab909b0fb6467491a8c6c85a31f741684427886a10940008f91006e428c017863b1c42035c0ec81bd0bca456406d84510502426c203909d095e46ac2718cd309c11096851909f1d6a109421390a0884b428c75a842508ce117e210909a884b428c22f909b080e109222fc001233a117c258868f1316183c1ef44b18c763caa250c2e5213911561d888e32355066e20681218fd2427206dc0db0242428a06dd0a101b600047c88037005e066c75a8455213e410c845445583361fa454a419b8942428406d80011f2200bc31d80490f2a40f40c38fcb0a36427424a8455213e0ec40cd81d5006e0324a0884510be9066e04390a101b617842f390a5096205ec80b84c50123016c0008f91006e00bc31d8091112e066c15894a92131115624a80db006e11541d680910f42204c21c451b894240f431d8795030e3f2c0ea90a100023e4401786a7214a1fa42f3909f08aa0322250d0a1024e426a221c7c9096a571c2eb43778d9e42821a6c467037640f213ec0011f2206f401b84bb005e3f2c07b81d5023609f43dd811d09fe0d342288e8901921e842f085391026428c2b387d71d3242749248804869b3f2c08d81d50002) (ReplayFast.packedGroup 6 0x28b40df8a37037628e451881dfa2aa4d1cb2c41bf82b602da06bc1bf01ae28b20dfc1bf0eed077635b833e837f566451e80f3014a28da06bc0d7146a056c51b80a52c3628f206bca3f283e11440df8a37098a28c427286a3066a1f5205bc1dd145e28c414b8761276e28d42b48879113602dc51e920301ae28e205bc879115e1d9435187f11472182c99883cb097602da0eeca2f14620a5c3988761276e28d451d84cb0f2626a451e81d3a49228e20dfca2d0c3e06ec51c86690a3a28c20ddca37036b02949248a3c8363157c0d887f1147106c651887310b3e26fc2d685fc81ab02949058a3c814b036c7128695118601b400580d51476029451f9287112606c451996070f0628bc5168777129a0f349e48e9f0f8a2eaa0d8c06d0016035451d80a5147e4a1c449883b23e60d946f485b3146a256439c8a2e81ab01b406a9309147d03560da81b10ce2036c94386951126226444d8869105620744308a290eee06ec51980d50da228b20ddd2871122460c449884d0b6656cc9728de90d4628e41a594390b790356461825101aa16aa0dac06d1c4906c651a801f1c49012e7dc84f5199e012c5d241ab898e389492487f914720d944db419f8eee06ac44c878f033d06ae33b88b51461067e51684c70cee3c6437381ab033e28aa0d5c2dd047a28420cfc677036623041ca8469296e28d44c0940e833b151c5184081a3fe02020cdc9f107e628120caced92206102c87c418f860e1dfa0c1d5110c6105ee11e8ab882c31374362415b849e246c307859f2b6e42e20acc68f067625820a8c15b0c8d051e0c2819e828300645ee4139979a0f5c4898584822704540898bda824f59ac2aa81218e221c6a08ec32d03f9046e277821482035aac5fb83e716d103ee27a848f12d63f1c261404b809603fc0e1814081eb16849f940db94220d5451440d791f651f451540d594520da41b68a2b144e230c00d40b7a7a228da058c3f3166902be39488710c9502ae0148017049502961bf91f2812300643d88c248103221416b823280bf543cac694530b1d00ee2d1894a805f1724a7282d90ee500361af80aa800340f40008f91005e18ec01d81d9001a428406d80e30bce3cec048909b014a11443bd81b3040a1f74920805f213a02041a1405f801a428406d8f3b0122426c31d80a508a21dec02780a700be427c1d7818317160f8a052c00d01b63cec85080a500b601647e58eb5065a061c3f240a58076003485085e701c6017c84f849d03b201fc0008f91005e02940df922e814b024484d80a51f96020436190a9057202c484a4081801a036c79d90a1213a2a54206808106590296006803b2142179c07181d900023e4401780a5212a02c485480af24821f740a840af80023e4407b8091213600ec01780ae8163003406d8f3b0122426c0278e21057e42441a791bc814b00047c880f70122426c01d800d2142179c071805f213e12740ec807f005e1b3485480a5099e20d492080af83c61b0c84e40a5801a1baa048c00d024e4282006c0b1001a02dc84d803b03b2017c84f80011f2200bc04880af014a3cec06b84571d1204843d287a10b5e490478980d52962016484e8fcb1d6a12a40f38100815f017c84f80b7213600047c8803b093a02bc79d80a581ea18ec71080a4815f0eac22b8e8928ea10da052cf43002e12a40578621095202bc938949b014902be23f94691d8d0246048805f213e02dc84d83ab007600047c890170ae655d43e98829078e4222048c0011f2202dc84d803f0076017c84f802f0122405c07c81b50ae602bc08e4091816202dc84d803b03b2017c84f80011f2200bc71080910bc2048479d80fb01ba038475a90950086088a07dc02f00023e4402f909f0076076405b909b012217840908f3b016203ec7e589cf0235048622b80c8823702c42fc85e1001a02dc02f909f007612740ec85ad00fe00bc75a80590a4606cc9a0858d24a213ec7a140fb816202442fc85e1001a00047c880b7213600fc02f909f007612740ec807f005e03dca088cfb036614b484e8f43004e0ee40d440918c76024427384a901eb427406ac0b701f5024605b909b00be427c0008f91005e388404880cd03ce515c7e580f702423cec23e80d501c21de206ac0011f2203dc02d8451001a017c84f80b721360eac01d849d03b216b403f802f19f64a742968823213a10dc7a184010b5e16ec81d93031b0d024604180b72136035408d80f5027212040488f3b0dae02c4006805f213e00ec24e81d900fe12f44e7927b16063f2c14582e700b6487484a413981c207e40fd909505fa34ba07ac0d5016e046c59180f501c2080484a82fd161d03d601780b70236280c058819b001a017c84f909b075600047c8803f007612740ec807f0c761ebc94e87bb1046047407a80f703563f2c2b88187086e18d492840918162003405b909b00be427c01d849d03b201fc0008f9101ae06f422b819b0121046e84d805f213e00047c8802f0c76333c3f981ab085e004c07a80a5028d035605b800102360354a9695ac823700340008f91016e426c01f805f213e00ec24e81d900fe00bc75a80dd243503560ca80b1016e426c02f909f005e035425684d302363cec22b827d030e29ca08dc99125850356058863b09c251c42b340b1816e056484d40af9d0255d2006c0b7213600ec2d6805f213e))))) (q (q (q (ReplayFast.packedGroup 6 0x226c43080b314ba081453085b728024f7c26586a3149e3dcc4e38a548167294c1028a6114be07e4104889b10c202cc0ad8095025e16dca0086a30faa10d40df8a55138e4f7c52740b381b6067452c80b3003e067417c869b14b207e410488912306294c1028a6114be025409784d514aa06dcb038214833b07e45298a5f040a29843938a4d033a02540978398833b1a3c52c81f9033a284c7128a5314be3fe4b43859f042b293c4a68a50816707e410488912306294c1028a6114be29044a5806500da1a3c5278a4d129a4fac52880950e4202cca2188c514b602949d88a1283f3297c0fc867514b1084e00c8e2484130814530928714bd081652f801903f229647128201a61201b20fdc00b0e9907e600c81f5814a0d7c74d8a1283db00643cf41eb86a6296206dc01901b5079e2db85390bd9078e1f9915c83b7132c4e141d390821c120e6c72d287902fe1d980be837f1cac15241bb8cd214720dbc8570f0506d633886e08363169c12d4021804a00820ccc6cb1ef5064696f819082bf19b48b841598d7e194a0a1c61502bd04d62b28ace824f002c943412182b23c62084c353012903668b780d9189a27b445e40d981b2312c924810881b30364624812122de313c075806c824345bc45e8121115a1fe41b2910118a246c429b905d0e3a048441f88bd0d2a4f0c3e78142824304d48b78c4f01d601b406c8c48821345bc62780eb00da049c62440eb989e45bc45e809501d6312cadc8c5120be3124084835702422b7a075d16f0c7203ac1bd8c48826b04d49e19032826b22f409a8e9b189104d660b88bd0d2a04d40b0c78f105e21b48dd83c90c0a177a0a1ce9f071d04d630f86d705f649246254127a0be22f2075c0eb2b8222f2075cc4b001650bc44c878f012a40c48c882290e9203ac1e18109001622f40508a85217a3132090c38900164a1c44891831126213441d8749128e09c430a8127187e04841708c3328121a8c4668fbb16f104863a481cd01210426627800b02424c246289287112621340844121982e1a3c138809518960d5c0758adf079a1f3c0484109989e0e544a08945189a22f408480950516312c090930918a10426627800b18661cac3a688912306305c29e80912b7222f404a8c51021230fc9aa84f12bae1da2093cc4f00164a1c44c878f11263134084809120ba049c60b942d2791049e22396572aa62452090c00b250e22643c7836e82131a5473740eb8f02313a06cce9b1179025600c8bf1012a00645f883e71a0d02b6490886910fe219c8c186a5220249cc972851906e61b8a04ac3591981023696b8198805f1a94335910a805b00b42e492da805b049c0568f150b2e172409094e7005a55ac48b802f0cfe42ec06c955509b2034407781b101d6159438e873b02124e8c9978ffd0032023459289f9036a0d6c04a8a63145502361ef8f0b026a076c0a181b502c207d40468d2882c305845a241b58ce619a4b57821a8287050c50341b18d2249620d5c1612a262d120b0c6690cda2d1a06cc1e92cce5652056d4e70b9202b40939595042616c2056c0d929ce245c0b080ac826b3a2c7d4840b1f6102b62e4813501b2165c056867b238a1c7c0c0cdd11c8904d606c85c9122e3c6c01694e70b2e04d43b987112d12163209ac0d90b92245c01694e7005e0b6499740d98b921dd409094e50e222e8c0f487e30b2e1724388870729ce3c5423592b50d1e0602017c5c90b2e129c2568f5a805b252c78a94e70b92165c01687110e0e163423592b529ce129c09085c90b2e59f433d8fc509c500b678a94e72be2165c2e48103122e00bca7284ad005a16345d196010a5e136422e844d0cf6526c92c87d10e3e3744aa880d39bd6023e72a840b1c9d00b6a7394e5095a00bc2e4877303663c54af885970206048448b870b0e2a1c6427a84fb041206c40f481c31d3e136476180d124261444069867d25d606ac00c822520d600b4764813501b241dc04787a124ea0a3476241b18e1653942e485970b2219eca4d41ab825a06141be4127acee048609383e70b924bdca73812117a61dd4482838101e203bc52541218b924b6c2e481ab0176539c077812125ee292a0d5c121024e0f9c45f41218242539c09386ed01e216c42714121a9ce17240d583a50ee61dd416680f1024106aea73812707ce241407883a6824f0f9c2e492f70b2e033c05e80cd29ce129c26881b7095a049c056419fa7ee477a06ac35301a906761af80d481eb0d4c52d40db814a0d7c50940d786b2035600c80a5814a28dc05bc0d50095029678c823d01b5012e02581d3147e035c51d80a5146a132c518941f1385029602580b701ae28ec51f855f014a28dc07a8a39033a1c444298a31078606ea0cec04b1e5e02da07ac73d1e5d029605b804b0abe035c51d8a3f118606c440884c71459012e05b80d7147628f40528a37033e43a40ce83d71472012c07a40b7947e28bc05b8a2d035628dc1e680d71476131c93981b5147106ae0df81e303a628fc06b8a3b016e28b426381ab142258b41ad8365074628aa0f1c1bf01ae28ec33681d2837f28f405b80d7033e28ea05bc0b7147a029451b890713f60d8c74d8a10816f28fc05b871d0aa506ee339897c81eb28c406b8a3b147e28cca64868129a1035e51f80d7037603d40df8a3681eb02dc05280f5147906ee06b8a2f147e) (ReplayFast.packedGroup 6 0xabe08b902306c223da152c281050e1d5c2af806711e224d214bc92529850a061528281050e00643ab853700f60abc15882b7119e13c42d79295109e21248fe8296856f0adc492807f057a45ec3ab85690f9e0d8447942bd909e21241a99249038225fc27885af09d50ade03d80a5127213c42d79295109e21242758296855f0abc158c93d06a6260a157c7570ac60abc1a982b6855f0abc427884912720ac449a42b7855e213c424897b12fe0ac62d7853b052d0abe03d807f0f1245ec4d942a58032042214bd24903810a3674f828c851f01fc03c92971e7d0a361ab88e885130d4c1aa8908850f0064143428180320a04143c95306a62662140c0190e3a0a042308e9f27010a0600c89250e3a3a7c476408590ae02120a7c94b04421c842d38ffd00da26940a7806d04422dbc39688950b5a252c03682810b4e19d41e484c50e9a224c44c889b10d220ac40e886108ca1b440449463277d0a0600c83c90f024b6c68a414f80da01945bd894b029e088212dc4f909ea13dc11782e12a8d088633a825b00ca01b407d87491a6e0a041108d21172231e41e486950e5a19d426287810e9e34cc44988991056058422d86bb1a690886032806d0cea0884931428180da1d2469b806518de024433a926284ff32f41a98019180109f62a5815306cd09c600c8c1084b700641a8835900ca03645f4806d0afe45b2128c01922d902762ce809d0d8e00aa100c6750d6103ee00c80fb0402096a07dc27104fa0944036828b2af222f407d81271136218444c881d112620ac434835f00160a2c36883d284fb0a2c29940fb803235e4128806d06be09c41459579117a03ec1aa8bef0b6655e42d287270e4220343c98bf681f7094403682710b4a002c100897301f509c600c820104e20a2c9df827106c60d7c06c828b06b6508c1958bfe84e30d8c1458395003209c41af88bd06aa4eec1958bec84e3080400c825b85162f52100c20104a3006448c41cb96be0d545f640e78b3646ca060cc55186a309ca6b8c18810f1a649414085810a021c06080c312b901d603a80e70395092e94f82ae846701b4570422f80521a5430e8287044b1a1c596868a844730541a98cd0843737dc3af421792ea2daa10ac4f52581084e05d92a2841715644bc4209aa3e1bfc285411393fa044c577811715a1081623c84de83f3150430d41f5969e04646c841ed80321d246d4942c8213042406c41bf91be0d7c524419f8032040209bd3fd033e15d409b41b78d8a03443b882cb0de906d6332962a825f1a6c9c5412386b20362081c73d0741036e2a081da816702cc0f68a5b01b6293c0978a5d28e2017a06dca5b025e2974081809501b61a8c0908a590376294a06dc103012a1314081809501b62984091853709ca294a097c103012a036c530812f01b629840818095033b1cbc26589be825f16dc52941238eae017a081c21300be1c7403380a50f3e0d7c2d18ffd1425036e06d809500be040c052879f06be55f4509410381b6025402f8067149a2804abe8ac081b707b402f85c501b6297402f873b02061c7434a82a71d3e1f3c5278a5514a213bc8f883c70a9a16b428288c70edd040e00c810303ea2962081c0b30cd2296a059d24900bf297c0598a5d0cee02cc52e820514c2232c08181230d4a296c30a805f0e8a04bc0da8a51033a29545c1830b013106765298205033a29820dac0b314ba081453081230d4a296c30a86a3020629641048893109a20ec5298a5f2646293c9a48f2d14aa10d42dd822e825f02cc52e820514c2048c3528a5b0c2a1a8c0818a590412224c41d8a5314be29340da8a512646293c9a48a550b7604ba0daca53040a29840da8a55033b16ec0ce41b5816629741028a6102461a9452d805f0e8a18545c1830b1c49067652f820514c2017c0598a5d02461a9452d86150d46294c27887450a8e0a3c1f49390825f294c278805f064e040c52c82091126213441d8a5f14a2419c1ae8203246607cc2bc8359079e3e4a02fca5f0206296410488912306294c1028a61148201940368a4f149a27ac1c5894d27d63eac52880950b5a16ec2cf8a5500be3d747ec852d0fd24382091c12f020629640598a5d14be08145308727226a048c06d412f8166297452f820911321e3c0818a59036a12ec1028a611122460c529940914aa0f0c8eb83c9149d048e52f80b314ba08240818a59040a2984448918314a6502452a88990f1e4cac16d934b0b5a08a404e894a8207082444c878f112621340598a5d14a60814530819d149e49a435187d5086a1fa4081933914a9040e78c80b314ba082444c878f149e49a43518961042e1f54097809514a6224c41d944114a2167c1028a610646296c348860f1056232ca4393d716f2048c02f88d502061624aa181290e7227fc1b18a128207293c93486a30246040c66783c30bbd0676307812f012a297c529854704122244180918311321e3c0598a5d040a298446588c908a216840ce8a55138e1fbc22392011fde1a8c19484f509f62364528856b280616b42df85c10b224d340db843b104a07e414482cf037e082c73c8fd10dc21b8c1f984cd265907e648383da837f294c29682cf00120ce20dbd15b0a5a3fda0ceca5f14a6151c10488910602460c449884d040a29842dd940929a21a8c52d87d5086a08bc8748a50825f297c52985470412)) (q (ReplayFast.packedGroup 6 0x159c589807b1b5636ec6e4810f87e61c3c2d782a5086a043c8b0421982ba1cec09987410a7e1d0c11f8dc9196636ac6ea82191b7508fe11f86930e764e5c09987410a7e02743a187250e1e1ae4ab685670d0a1f0421a845d06220fcc18490b122ca328c17b8dc4862332546d283072ca50c261f982a523d242c46dc8c9d05ef19141e583071e3d08fe099873b0e8214fc3a180911afe32346c18d8b04330c1c11f415d8e7604cc3a0853f013a1d0c10c80911afe32346c1830702ba362c11fc607266505760488d7f1b0616bc36b8567066e2c4c265916102ba457210cc73b272e04cc3a0853f013a1d0c3928219192a08fc6d2890721f508fe18386070cca4ebc4c788390632141a10cc73b02661d0429f887504324f2c39d809d0e8214fc099823f120e0bdc28a423f920e1cec11f813284331cec3a0853f026621d410c8dc5120e08fa10cc73b0e8214fc43a83091b72598c336821886131cec3a0853f013a0bde2d788a485ab181c1838705244a210418c89e885371c3c38893490ed63b7a125cac7239509063878239ab6e035210cc3c3047104ce00c873b0d1a1cec00c8c2d013a1cec3a0853f00321c3cadb8c570c0e30ec276874317c61c945fc83092ca1027639d8d84808f090474d82410032011c4838ab8808f011c120871f013a006478c93090d22183c16a83bd0d9208640998dd6808f14cc120846900322ae412089071e321a44387809d05aa011c1df8dd684834c24119c06d03430f9c17e409d813a0a6c00c82412b8208ca04fc09f074d02762ce809d0ba61744ae182410d2a3cc495a81a107061dc2120c09d0ba2570c48283a2813b006497b806d05360c4418a824116ca025e05c92550d2a0bdc04b824b0139090618a925507061c0c3ba87110482068218ac44b1016528a188d2f700da0a6c48142fd80322d9214dc71f05361a4474f429b80323a6c55c408181020bf414d42e782d20c145eb408182b61a5c37c808101de537c3a9870f14fa42da040c697249209e4040827a85373a6c27440af80320c8c61b402f8d4a1d843328607064e0c440579345005e464414d8899062a21cc3c7926f0c92501c24a80e505cd0cd648390128653178c5f4432386a633c20fdc31103f61ca4395832306a60d6465e95b919e10c8e0fd831100321ca43958c372b720c6e00c92b68623002c3a8928727c60064005928703f61cac61e835f17861d4439c858080ef01dc946430f80ee48ba0f2c07703c90c3603b8786861701dc90d42fb80ee1e2a17cc07726590b9e03b8fec85bb01dc3be42d980ee218a168c0770f5d0afe03b889e80ff269c0c5807e857b132ca5642bb877648fa15bc3c90ff50ac676191e4852f00649b7428f803233f2146d20b033d0a2667f80191889047e0dc811e850f31041a98cf88503006460141c3817602f4a5941c1822e0bba007c5a7001d06e61af843c833f0064623412789be3f82090c4672aa1026600c8098822b045486c86df222d045636c86db21a5043e3b5868481ab1cec00c868c815b166c0dc407f81aa017a03ec077015901ee35c812080f3120c7b581cf01fe0c1203bc07900320a5c03b407986b201de140807900f6045403b806d024e582416c407780ee0ada03cc287022a01ec140807713ba01b4093930913e901de00c828700ee253c74d882c80ef070c140811513a22ea474d8f1900ee002c35788fb233a469484b81c117420a3a03bc28113a23a6c78c8ba900fe01e403e807723c63d143418f6080ef0a0408a8e9b0e9201dc087819e850f045403d8f81022a0a0439687270e5207041438289003256e44ab4289803224aa143c1150e561cb44b183530502045439481c10e4e56e44ce41c3822a0a0415d806d0032070c4a484610e3e3a6c74f8ab88387045414082bb00da0ac474d891c833f01ec08a828105fa23ec9d489b880f70a0444982bd0512067c03d8019051a581c143811500da0b140e1428d850e4e1408a806d2c121a3c005882b27063a7c3858709051a0afc1a9899d12d225da15fc11512ae25a4499428d80fe01e483e407b9126006415f87211126213400c807b00fe1a3c3e782d12c121f441468983133a15ec04a42d1822a01b44a4836111fd0afe426807b00fe0afc16e835305a10b76426897b06a60afa0cfc99306a6067a144c28911250a36449835301b21184426807b00fe255c2bd828d12790a2600c82dd05120064488835f12590b7600c93830d3e0064426807b00fe1f3ca6282bf06a625ec168c78913050afe03d807f057d0af6449884d10560a0408a807b00fe0aec03682d10516221c00c82b727060af43e794c506a60afa16cc01912ae0d4c4ce42d185a20064484835312210b461af801910610afe49a878912790aee08a8281057e0aec162c01f01f50aee14082bf07ce070e30f807b00f201f44888353121253f40e291fb05763d0480d93130386486215fc37b056d0af638f8907293625dc6f28094856f006414342b186a62622152c5af22f613c439a83f30a824fe208ac11505490abe2368ec682871a540d38143034a00a418784a4854b006479e8931052f0d44496428793120d4c4a4428192e20d4c00c8930822b0a041438067052e0a04143875700ce159429b82a5055e118405288e924b204542cb902312790abe3ab80670aca14dc38e8925238a0abc45d937f11a1) (q (ReplayFast.packedGroup 6 0x107420c8deb129606dc73141918322105c20580c31c9d064672280890eb61c7c39087590812103c0c88e491bce070e1ef92df1af601244d64191882610241f480890eb61c7c38487070e4603c40618de11c32392c13695a90cbe388c6fc81cf1c2219040de87b481871c846bd9514816b02243ad871f0e121c843ac80b507be123406181df082e35ec0e180490321070e6ee82931bb502d6044875b0eb202d40e1848d018610240ef41c38e121d640e180c30fd21a2a0efce1f052638ca0e1c40708160a2c3ad871d0e42252c0e182931c3a06dc6ed41c38eb61c743908e311bba06de28f856a8187386c1498e2e8047008c391890a816b38641498e2c8047030c01183fb0e421c7c3ac875b0256022c05a82f5172a138c1379298836b105c71e41ad883638ea0c7cdc725fe1c2438380f11d8653ec181415d883a393a099c4291c91006e00c801a821f10fc04c40d58fd23d7c30a92888163090c78c407b80f602c2043c35902b901ee0878e9b010e01ec1108047013b00649e3407b810e0274087857d00f6011c00c8132813b011c00c809d066a011c00c916d013a011c00c80d516b2021c00c80d903f6011c0508f9d0635035604e8087008e006406a822906a602542a781fb11321e3c00593c716b25aac41e926281ab07ec4498869001604249e38b590c4a02848bc409d808e006407380d50032021c084854f013a07ec44d886111321e3c005804700323ef4b5541758032039a099c109278e002c8b6857f01cf0ca41ac8cb8810f02c408791f501ce02c4043810f0266168c7228ffc8267168c02381ad2bce5a52073c387005a070c49740c5a8460d7c5c9408781620274043810f070a0e1c04e82e302b600b400c899b2965021e17185a3005a011c35c9537052a1a3c043876f018a173c45485b52b7e402a043c6930b421ae426b80872a9e0bfc0db40b1808e0c7a04ec0190e0e0274099804701621f1c80940b18266011c04e870701620306348801929362b52058c133018202c40738741003205d40578c1b15e2314a0bac133008e02c400c80c101ce19bc9d393b5129a508a0aec35b16b504ce06080b101ce1d0439d853f0266006460f8c3b03be315a099c73b016200643a080e7013a030429f8c3b183e056c080942129ad02c604e870701621f1c4a540b18162043e02384e881631d04099810f013a1cec348815b0a7e039c383949b06c22cd45a88b1f016253ba099c09d049e043e04e870f02ba1ae43478685021e168426b84411aee553c123410f8e760274016874102ba1a3c38786b90d0a11743a1956d0f8204cc9cb853f01ce19441ef83f3215a47348a4864510724ebc08781df19110576099873b0e8214fc07387431ba20fcc060865107be47348a3883f231619e44369157215e41c4322810e82671cec04e802d272e1d0429f80e70e861c943838c951b4a0c1c303878510ce04cca8f85531ac504ce3348da4821f32ac0c78da481cf039c39d80d51139039e00c873b013a035461687070f8e4e3a06ac04704a1030604e87070aa5027606a804704a21d0c06a82210e82006407381330dae043c04e94970182314a04ec01901aa011c3a18221021e4ef406a87430442043c1a98cef01aa1d0c110810f06c204cc392809d0e9e039c0ae83530dae1e440ba8c691122200c1838333036905d63a08174836b0d644c0415d808e0d64694410f80321c943a0809d01aa011c099874f01ce1c3c08780d9036a057419441b58cd656dc68a415d878e0bca087c0e701aa00643928741013a011c099874f112620ec0878f19045213b405782ef0cd6140469d835905e6348a099c74301aa088409980470032040403d96a3180d04ce04e80d50e86088407383590e86011ca0b8047107634f4023807b06a6331a087c50507861aba073c74301aa011c349829b0442027400c872501ce1d3c449889b10762134430810f270e14141e18133267e15dc68c41338e860354110804700324d8c620410f80321c9404e80d50e9e224c41d829b0d5e0f0c10191cb18620d844838b2e81cf03543a180470536027439280190e9e224c41d94d50786043c00c80d5008e1c3c073410f84424ef2073d57f1809035608781330e0e039c06a41338e761d0c3878133191a32240ae82391955057639d8743192a1d040ef853e82671cec3a0853f013a04cc0488da11ad605746e48241036a37120aec15d021d04ce087813302bb1cec383801901aa1a6c74f86a882670574099873b0e8214fc00c824103c613b41a98c6105aa34420f1c73b02660d4c673415d82661cec67a410f82661cec3a0853f013a1d0c392870f272e05740878d7f1ac60f1c1888505107e1a4403d882f0f1e36ac33685de821f057439d87410a7e02743a18725021e32346518c9d191216bc148410f82ba1cec3a0853f03c6043c10c81bb1ac9086639d87410a7e043c30381e3043204ca087c1e302ba1cec9cb809d021e360c6c58d5f0b5e1cec3a0853f054a47f421a88492ac221747ac8d92821f078c0ae873b0e8214fc0878db91aca13141f994eb0cda01ec6dd410f82661cec08783531a21043e0f186910e761d0429f809d0ace2c4c08741e38266057439d93970e8214fc04e8725012235ac11f86071b8a01ec2b38b1309be0c740f1423f860e43fa10cc3072665057639d87410a7e0274349815d0432) (ReplayFast.packedGroup 6 0x47fc007405586b20a5a021d6190559003e00c804326de003c9b440438032300c007c01900aa0a1c1448047033e00fc0368089001e0f9c1d383a32b8634c440483650aaa1344ad384fc801f0a2402a8019001e06e4021400f8032003c06c801901120a2403681fb1136218444c881d112620ac434800b00aa011c0cf803f01261b4460a409385e20064087834101420ba41cf400f81120a2403681fb112621a4005803f012608a4118823b06a64bec04a8111001e190c668400f807e15fc3148cdf0786003a049c2f1051201b40fd889b10c2226440e8893105621a40058047033e00fc5b98353012a1b446684089803224fc1a9898480ab3a6c00c811e809351cc421963c80872d8407d8c408083365c0408d98807f006401f835315b900fe57f836117dd00a600c8c588047008c0218e3d08263912011c02300521c743908e43030e15aa011ce43008200fc01480230eb2010c3798049007e4ee401187590de61c7c38e87211ba239a47028e371cbe395415c849900b61b7407284051c9e0f7c2288e1503aa2cfc17d404981de57ca021c7e90eb200fc05a4041808600fc01187590de600a4077871f0e121c1c38e8e451ba2196432d84a90082138a021c043009200fc01187590dea1c1c3b7875b0e121c343858e651c6a17ec7308e5d1ca61b7468087e91579012601f83e92772010c7328e031cc2398c296863d015d010e3ad871d0e42507201fce45007e1c7439080431c7a104c0444043807e1c7439080431c76107c044403f80521c7c390803f1c82391420d840f1c76338c71e403f8e421c7c3ac875b005203bc256805509c604ac22885e10e121c1c38e8e451ba200fc71d80930092467c59581691c7a197c20982d71c860344af881d104360324707403f8e3a015438f8e451ba218e401480ef095a138c011875b0eb21c8c204841f1c7a390c32a95f1000209cca47821b030e00fc7a1848d1bfa0ea4055829f01ee031c71540558e3e1c74390805509ae39141ef8e3b0d6e0aa2047c0dd061502262b38e4280c3002c0fd89510861015601188e080871c8438f83df0eb61d64571848c80831c7c38e8dd10caa1c243ac80412baa1a12020c75b0eb21232019c1f1072100a6014802304f500a60148ddf1c7601547228b2b036900a66ef84231c89008e3ad871f0eb21c8c011803300860b347228089011e12dca01925d005237840ef88890dda56542468277054202aa014c043011e500c1d48017004e12dc92e918b0c721fa404482cd0eb61c1c39087590e4609bc05480290dda1f8446e83f1091a052414e926d005a018471d80011c56385c703821b00825092054ce410086023c25b925d035a3912047c0891c8a010c019871f0e121c1c38e865f1ba20bd4376808f1bc6394413781330385023e021871f0e3a39146e886ed081e3902044c0330111010e0198043011309b46ef404381121c7c38e87590086121c0c040438112010c38f871d1c8a374459382f50a7e19d45e3408981a64ee2019c1070186108c04787590fd21d6c054848d15c612147a180270e1602241f8829d03520a840198721002e1c8c0a483a904ca18e432a8e270a923834a128e328187023c3ac87e90eb602a42468ae3090a3d0c013870b01120fc414e81a9054200cc39080170e4605241d482650c72041c7168df91c12195407c80c71c45022604787590fd21d6c054848d15c612147a180890e3e1c8c05580c2820f023c069c7590fd202d6384868481531c7c39083df011e01a405a864f015210a40ef8e48816b023c3f487592a56121a054c15d1cbd024e71d847b1bd9023e03480430e3e1c74390808f07be11440498e552532105423d8e631bea15742b540938e3e1c841ef845100861c74214842b082e394c728856b08f605a40498df0811f01a4083808e80871c7c38487070e421c8c1458043015609bc8f58269280a0ffc0694043851602d405480431bbe030e0618f43002e201417280f10e3a1c8401981b702d2073c0c885670bee078c2118df51cce063c70a41e38e421c740e781910ace17dc0db816901e237bc7088e4d031f028c68f81d90366567c0c741cf885657420dbc71d0e4235042b581919c96108c7314033806a00cc70c40c38086030c84b80d381a6041e08388b91bc5041e20484171bc1030e6fa8df1082e3762021c26d0052030c6f68043055d030e38387090cbe1c7c38e87591c8a37443768684805309b401187090e0e1d647a187e909522014014865b059a1bb480387e10da6545493640a99c8202d4061828b02662b14074875b0eb21fa45718485014e02a400b83f50e3a1c8497c8567020d04ce3ad8759258604cc3f48ae3090904ce71e840f1c89030e3ad871f0e421d646f980c31bde0f7c246848b1be20ec420883e500923762061c41b1be902d605a808905161d6c38f87210eb206440db80c3038612341ef81cf03be04cc6f041df8846106c6f341cf8e3e1c843ad875901120a2c05a8191036e030c0e1848d07be1c7471d841f083639744a5856b0312073a0e1c75b0e3e1c843ac8e51083610a472381c31bc5030e38f87090e0e1c7439081df0186391c211841f1bc6394c13685670cbe37448da82a8836f064404481b71caa077e16380230eb61d6424687e911122014a959594836f0644044875b0e3e1c7439087591cbe395424683df1c9e)))) (q (q (ReplayFast.packedGroup 6 0x22f408386e10dce1a8c355866304aa0fa493787ff0aae0b7c06f8060820f006400f84cb1179040e27482c500d903ee4a1800e81f3069c0a1954680f31d5c34c875d2c3647d409a807907460e9c32b811d26a20b2c26c40c39a220d4c06140e58d36034a061c01918ad030635080c0817f0d2413a80bf0185038e00b83f52005008e011892881bb008c8e240d380463a7a064c02322ed03160118e828187008c45940c18046463205bc023290502b601191b2811b008c15340898046526a043c023043d017e01186ee807f008c3af400d85822bec08b8ad2800f1d2405d800d007e001c88d818703123e940889668800f02dc135800104de01a40068169017601ec2f0911b030e325c043874b1132207402e83c30866001c7f3905321ae12540ea80e3056a0d84187403fa23602dc11480bb00be031444988011122200c01f800d01120d84046935f04a204441d1818b06ca05340e6408d804602eca4d8aee81131d2405d856680bf00b4307803f0176010c02f81830786030c007808916ee3fa48e4943509be52642cb81588113008c056925a80bf18bc9a881950c2218348e1403f8d2200b2006c0bb016e00640168749007e1cfc11e800c807f02ec03d80b70452010c00c802d007e19dc0448100807f02ec05b8229003200b401f823d277601ec02f87270e5a2d5a02fc3530e92070402f4089996a08f45c381c106be288a01fc0b7005a08f401f802d0d22183c05b8043017601ec046403f805a006405b80bb047a4eec016869d016e08d41218019008604043a895e50c1e00fc127872701b2046c3c9800f0b5a0e4a01fc02d0032010c05b80bb007e08f4080875111362184052839500f603042d485a115d2082c04440c1805a093c00c80bb00f62f9439680b7005a08d41218749008604043a8889b10c222643c780a50ade03643c9820b099616b457485f10dc200ac351800f1b6a04743ea928b2baa05dc77e403f816e00b411e802d0e9202ec06480d3018215bc76a86af223600fc21482e52221030601180c10059034e3a480bb0c4d032605d8019065a032456a85a303f9032605d8749008600640f6856f223619dc5e040bb817602dc00c817b005902ee01680bb019202dc11e8b00817700b43a480bb0d5e1a449ec83dd07aa57942b694ce8177034c01695e5019202dc00c808707aa0f7406e8847299e04a40728961230245a416780bb291d0396348860f05a6500c11281a7005617dc3118b7681bb249c01640d39d3600b2064c1390059031e5ea88bd0c6e50cc50440c580f64a1c3cc874c818715442f982a2816f3c6401640a98b36003a044c07b0679021e357802c808700b474d802d01e614ca016c019005a08cc04480430046053c4a587c70c121cb4032808717fe19d49b2402d8112053c4a5936d005a0224032804317b20d6405b8c1304fa2fa2016c0890cea00b40549287112621a4448880311321e3c41587270466010c4a5814f0b460f243c091bb0c521814380802306b2203408085df098e1a5487184650c120e5c129832e805b008c04480650466010c0a78675129600b43e3800f06b60d64062860924624ed4a5084f102a60f243c081f312463452054c23319a9010e044814f0466010c016801929b2022433a894b0086053c054823300ca00b406180c7137637a2063c0891296010c0a780a9255608cc016838b0186459c2d681931eba3f643f490e10a5a3d4a061c023295e0d7c3e38b9e8153022411982510aa2053c021802d015219d403289c10402348a054c7270e5a321a021c0890cea08cc007804300f609442a889591082226c979910f190d010e044894b0466010c09e813101520ff406196110466031430494671429030e4a5813100ca04f41fe946107923f6c062860902a62852054c0230112252c3e3814e808702240a7894b0152006402140a98b461584b1a825f03623f3c84b81c9021a1802021c02304660224007814f12961f1c33a941519da1d2c448830100862854062860923ba4efa021c023029e50544a586750f8e5a0c67680650e96224c4349461079241c40218d0e811308cc04e4079804601e4a4d4055aa9207bcac2404180461f1a01fc62b2a66104c2158ece801f003c02a8280801f003c905803f011202a40b4800f0eae031c2b485a7290a030c0208c991b2a054c06484c71ff636ca064c0c7018611447fd81268083067c06385d50186114426280c9008216dc7fd84df2225010600780c7018611446cb80410102137c92480af0cda4452064c0c3098a067c00783c9019249247fd80af24e63662064c0c3001e067c06385d5011216dc0dd80c92492326a064c03f011202a40b4800f0eae031c2b485a7290a4fea054c0c70186003c3ab8537019202a473a83a3012235d41b284c50a620a32054ca8b0186031c54c8451001e1d5c29b9249153a06ec54d875301521cec0cf40c980ce032461883e71775032600783a301860f1c27f80c708a21d5c29b8089288220fc41d881d10b6034c36b84c702be137c06491c924923aec6d894911fc23d6429690fc81a73fec14740c9818e030c22884df21e613142638db2818f3fec007803f01120a343b085a3074604ec32b92588187030c01f800f0b523bfc033811e8187019c11140b589da074c23140a9801e020454c8a8b153e29d426489c309ca2a7435181028113) (ReplayFast.packedGroup 6 0x21c8ff8caf00322f847fd93d4810f021c36b802f0cda19cc26f83d723fe329a043c6d7005e022c193866d0ce64b4c26f83d70032314c3ab850f0a2e158c8cf8aab02ca0d840d580ad1ba61cec15886fd010e02fa056c0af1b821d842db883312bd028600c9206812f00646044085808201861b08060805f586c058866d003200ba016c35f005901de0588669000d008e011809a80db15c4906400f8b1e003a032c593001d016e2ca800e8093111c00740478b3a003a021c599001d00ee1d88120805f034c05b402b80b601da011c02301a60402011c02b01b6001c011800f0076019404c804101b216cc26491d50d2a08bc0588673008e52e40b086a3005e217c2de82e10bd614dc9bc403b8046003c36b80db000e00ac06080d90b660394437802e8047008c032859b0159008e06d80070056021422880eb00860264050859d0082036407386a32b963eec34a82850b7a1134225809701a201b40d2948103925994aa38023007604a4024802e812f112c020859d296a234c04b40eb80ca036c003802b01621a9402340e781b6011c00340db8056034c04c810120be02c402080d901b601b2072c0d901ca16dc03640e582020364073819d01c9039e08080d909961d8400391d50162039c007806d03f215043eb834b0085039e30a84f50ab5039687480b0808f19cc263802b24d221fc41583c9050608a407280e7008e0bc41248f2281cf0da402140e58ce6131c95386fb10f9024e00c8092810f021c11b40dd8b8a0064069cffb0141031e00c80a081870dac2984007800e030a05dc007042d02de0038c608163001c29f40a1800e215204ec0070d19026e00384448133001c3544095800e0912049c00727410236003930a810b001c4aa407b800e36aa036c007187501960038c1e80c3001c5a84047800e3032021c00717f100ee0038be2805f001c616402d800e2f42015c00718c900a60038ae6803b40b489f85732265004681f800e801713d4007400780163a6c00384e880170184003c00b0342011c00e800711ae07ec44c878f07ce03cc5518019018d001e00e8007003200a42b0801080532b3c46b401d8176001e0038e9b000e0f9c014835906a6002c661400780561d2400e94e1000e00b4193802927323fec0178b86803b0d7c01440078aa200b439680290e9e007419388931076001c1af83610d5e0f0c101800f0d22034c0218677159500be33b8006805b0074284837b09d100ae00e84690056056c00c86770f1900ae00e84690d2200ac0168029250e224c1b0835f107603741278abf286e003a015c07b00322f5200ec02900160072014c029005600640058ae080573a6c2998029803201ec01580291d362f52015c0291d36006401593ba805b00649dd402b805611a4014402b80520064017810101b200b4007803b0b5a02c4493802a8077006408080d90e4e1e4a016c54f089100a603d80190366002c2ed8029007603640168395065630d2016c00b0052006401680d880c3002c04e403b8032002c0208b64805f00bc020800b005e056c17e402f9ff6006403d80d9001603cc2ed8029005b301c2a791f71122226c8c1886103ce4cfa005c061005a0f9c030894b0d2a07ec44c878f112620ac434800b003200ec01783c925ea596430286b50bbe0874b55403b807601840368227005e024c03080650076011c34a808504b601b42d3808d0dae187c17880990c9a22347c581710bd2562407c920c812701942e5801900ca1d1a048cccf001d02360178061129613cc030894b012602440328d2b1ae6010404683650ff1024e04880650032011c65c8bfc81230064032839501cd02366b087f51ad100be017802d8c3e00b201dc06502e900be017808d00ca024c005807b0076335c66d809104521c9c87a409183f6224c030894b038a024201dc0610d2a15fc04a803b007d024e01781fb112620ec434800b00c2024c104857f022247ec4a580410211024e046802f003207ec449806500c20d4c1ab8ad70202024602092f1021100be0178065199a0d4c138402f83f622643c7800b011a00646728061012645b402080912b3a593c15c86a309920e5401781b3112620ac14586950b7a10d43fb88a308b500be00c8aa1011a006403d8ce5005e5332049c0192041023604681fb112620ec049800f12b20942049c06101ca252a046c9ed00c10196046806104760194113800b03f6224c049822925f604443218065001607ec44980932bb20f2c1e192fb02220d4c1b0902f11de1512046c08d01262bdc03089ed00c20bc47eb82850d422dcc032809b008e021432680d103320194049831721822c1401787fc812700640499013011b0234030409380ca07ec449886900160184350861f05e20aac05b80a116e608a431483c31f72024a05bc01900c2019400580470e921fe41b2801f016e03ac007920911f903262d480c880c301847fd84e880c3040c03080192b25037e2c6800e80c30184274806d003e041c06f835309960252083c4e9008e040c036802f06a62e3206fc4e900da07ec44c878f00161b8435181030dce0ae403089cb09d201b400f810303f6226440e800b064e0e543a282630c2a0004331825507d249bc3ff82df01be10c42ab854717790186274806d0032011c08181fb11321e3c0058327072a2db40178b670e8a098c000801f0c2a)) (q (ReplayFast.packedGroup 6 0x1e400383cb078e0f0c00d83e70132132c04e801700f6026c1d383a305b60d94372898d0d4a02ba03dc013272a01ea04ec0bf00f62f2c05f801300f602ec192400787ce001c00c8013068901e600383e70032004c1a2804f00360f9c7fd8099017e004c3ab85370ea61c9404e8079169a2ccc2e38b5280f3004c00c84cb037e013c04c801300f61d5c29b8079159102761b0807a81374814b0a40838796092a00dc0130036414403d4039a6b639fa00bc72f0e6202ba009cffb074e032400b804d0072137c00b83a7019201340098039809e006400389af0719004e02783a70192005c026826f0746001c92491ff288e0194009803924b6027201cc04f241643348014017874e0bc402780c907460e9c1658757002e4b0c07695a9038e404404180d123fe482c9324017809e001c924801723fe0b24010cd7b0041005e02780b3013e05a47fd80c90036137c92483a7002e06cc003839507be400c22e84590072026c7a3904721ee3ac4aed409b883a026a01cced71d5e3a8c7768e7303b200e204dced322260304826401380260e8c0968374802f013c07480a723b2005c924801b09be026a03bc64100ed03060ec8162816f0d7c50d407b809e030400c80b3135e03649248ffb057a01ec0578c390cda482c61e88db2c5901ee0278019016626bc06c80c11ff60af492480070eae14dc063807b183a304403c8c1a80f7013c00c80b3135e03640639249000e1d5c29b807b1856316c39a83f3201216dc9058c6280f7013c05989af0032036426280c700f6482c0279249003202cc4d780d9000e02dc617407b809e006405989af01b2031c92480070eae14dc2db89c30bd601ec61440c787861abc0608019000e0adcb3a40c1809e4f0c46b40bfa416013a05dc04f0ea61c3caf5401b8036013a05bc04f0eae14dc00c8c3d18c6317c26580788167013c01fc007007e1d5a00dc9af003500fe01f8568816316ec2d98b30800f0f9c003406780ca524404e4007800e019c55c40ad815a04fc55640ad8ce651b202fc02504ae0b22021c9970852106c2078ee4800f013c8ff920b0276013c00385a70ea61c4429087570086017c92480cd0802400a02fc04f0b4e482c8ff961b015a4fcc02f816f28ae497a056c04f241647fcb0d92d30275001e02785a7000e496204ec0931d9d001e027961b0eae47fc92485632b861e5493382052922001c049c0650126440a003ced91d9e001c032409b87fe400a04cd249009d025ea48880521be10748724095815e32842db8cb0812710a487e408d881201ae2118ece80a7105c035805281130d6453540878eae013a042c00b010d01fe2a6854280f747bc8e54079a396206c1f9866d0859013e02783e7018d01de05785bb0c2501965a1841713a901867658061083a104406690df0bb24382030d0451d96256c0bb91a31f2d010eae195a8805b00b4883403f8032006c021801b0032026200fd3ef11c9006e7fd920b003e168c8fa83a7074600fc00d8657121d01562058053a09206347ee401fac36492400c801f00530514011cfa500463e64a488f9b082e103c73f919f1f3d008e20d84091f3e20147cd400d86da003200fc01f004600a4924920b135e00644f289f10e5e3fec1d383a312da282c16d83650ece19b44414029803e00641f3809a801b0034059401f803e044425f85a3005217fc020808908fe4b0c0e489e3074607a41d3807f05d6494a027c019013900a6088808900520064021c041013900a604f8019008212fc3ab95c300f217dc19680a723b2038a011c111009e008caa4802880470444b0d804f0086014c00c802306be0f9c05d40539cee3be402a8214809f586c2cf84bf20c20cb40e4934d00fd010e2e785cd074e4c240cb40298032010c39c961b00520d8c05d40438032586c1af8739017500be7f0816b209900b688985732049001e003802f0e7a3cbca8c800703ba00ba003c077008600b41ee8053009e001c00c8673020212fc030402d803200b4017905f212e0f54021808b00ca03c4077807b2a8e4f0404d407b846a185a032c077005a0f5c79584e3095a1f52016c0070ce601dc00c8101005a01dc0218019010a0402021c08d00ee139c07784df08f60f6423383d10b4a0a6400380950ce600bc25d808b05ca01ec9ab854101260194043804317e61d0430c9547020a01fa049c07b0b4a024c9b087d68127006403081008087010c045808700ca055c07f87410c32551a046c02f095a129c03b82050b7901de03b8019011a026a043c04301bd01de03b8ffb2576024a03bc08b005e01dc130825d010e0ec4a95408781e60f8caa394cf09ae11ec58181a30ad901de17285a7005e1974374803e805f021c017807705323a6c03b80f30032026a046c9ed0119021e056808101ba021c193802f0976006473a919f24ce025c05880b72d4e012a05bc0dd016e301c62c80d9283e30d41b593eb07e6054c19888aa816f4cfc06e8d13277a054c18380dd064e32b474640b1815e374c6e08c531556353c2db830702a61cca04bc669015e037404b80a11aad025e4e285410b6e02c40fb85ef10b2460c7d5809706c22c5a058c5b701ba0c9c2798c73250222bc43085ef03c20c1cb468754815b00bc26f85a5040a4962043c087005e02c48ff8299015a32a2058d1ff016239d48cf92668163020457680ad8cd2) (q (ReplayFast.packedGroup 6 0x3dc7ee400d81e20272004c0bf20a6447406880ce800b03f40068087018202fc002814b0802499404b8eca800b021c06080090032001400880bf0bc2007c01480350096066c76780312092063408c8012806b00640438009000a3a52014c01f002200140438009018200647ee8e950335007e04380c1001200640028011001a007c00280870012030405f85e11fba0cb403490e11e92485c01b80fb209205ac0de81d514060f1c1e2401f93e20fcc57e40118032021c00480c1000a00a2006c019010e002400280c1028a02fc01189e5001a044a002c005003e03f404380c10202004401a8023036602fc2f080d30075001605f800480773b2c7ec8057208900d604380c10032588c04096108023021c080801f00ce17dc07e9491036600242f08019134e0b9c53b803b01fe00440298312803f03f404381010b4606cc00480c10032041403190030e1e010401a801f134e519402882c8806b57ac8e98632803f021c06080552006002401a84d7003d015687c90ef082e3b3201ac0870182400c2fb80430bc2040c0568ed9006a0152082c8050f924be2081c087018202fc6a18fdb21de43dc2968125015e2a3c9398a928203021c060832d0b46002400c81fc81fb021c00480c1035d019e0438009018206bc033407380e6132c05d40fba1de1e5476740f981b2132c62d40f78fd21f2406f40f38b5e16ec01f4021846a0082077c01901c9001e003816c81db001c1904081800e0cd2027c081009d03ae00387ac81d3001c28640e7a746013a072c00716b1038e0038d3e81c359ec02740db800e32b206ac00718e5034e00389ea81a3001c58840cf800e283a064c0071161031e0038dfe8183159402740bd8e7a013a05dc0071a9102e60038b1c8167001c13f40a7800e354204fc0071a8d027600383028137001c5364095800e299a049c00714e1022e0038c088113001c6054085800e301a03dc007181d01e60038a6a80eb001c6a74073800e3552038c007190101be0038a4280db001c63f4065800e320a031c753009d01760038b9880b3001c63e4045800e321a01ec0071aa500ce0038d56805b001c6a6402b8ac6013a004c55f009d0016003838a8007013c8ff804f2492013c003806d008a00b40c38fe1209a075488a920b0056434c01e8009006600042b280630802441c87e849b0c8200140398002805700ac137802d9da64454049842321e60264a484009800e124406680cf21a6042c01e803300020ad402e806d008a00b402c82d905a21e5c0048fe1030e06147698f9f00de413202cc1d7209900f6070904c800700cc00082b500da011401682f9057e000c4b3830b030e3b4a019c04f000e00ac1358ed300b200cc31c826304d2434c0aa920b222a024c2118e7121e6445c08a925d0d4e0eec88981e521c900ce02791ff04d619e4049402b809e01b4022924923fe01940c381891fc23e7c82681d501ee00ac03d826d21a500ae027800700da011403281871fc206247cf80f720fe00f482681d5006647fc92480dd0aca00b4000820d00c6441c03890fd075a0c3401590e500e714b415d911280e3013c003800100da01140328187006644548ff924901ba15948c587c90802445c88983bb0c7e259c04a406580f209da019c089049a09dc00380bf00ca441c83f8089041a01740368045005a061c0c48fe11f3e41340ea803d01ee01c403990fd075a0c3416e802b21ca1efc29682cb1116444c193803280e7013c924800700e24454045804500e6100403a80cd06061a5406a40718112093413940658fd20224126809b00c7013c022806d0fd243f42b1911500ca02143208409030e06240388f4d015e43cc7f08f9f209a39641f783eb08a2018a04dc04f0e7a081a044c04f00024924027807904da434c0368045209a061c7f081d503123e7c07b91ff00f50216027804500da158c75487e921e6102487e407b809e038483f803d222a011403685630f8219e486190fd041e0acc204822d21e6441c6bd8ea904223d341a390e480f3013c76991ff0126492433c406d809e1fc40369111292243cc20f911480eb033c200406d80ea4442022c045222201b403ad0fd08264452036c06d00ea052c769407580da01148888421292243ca036c04f0fe20116036801900ea06bc02292f90b461f2487e811d00c9011603681af00f243cc03680451f3e00b400c819b292243f203cc06d008a3e7c00c8079141644540d7866d13e101e6027807500da01147cf802d00320204924801f03363cdc3e490fc80eb15a4036c007013201b487e8019005a029403a83f3011101d60038019005a1eca022c04f008a01d4924806c80eb013c00c937124920ffc022406d809e1fa42af802d0f924e8c1e09112808b43f400c911500ca102402290f30a2e0c14b11814501fe16a403a402d805a4132017d1ff009d00b600c802f1da605a40be81770a6a44447cf814701fa400c95087e9269a130401680cd01f64dc41fd402f809e006403d802f1f3e011403c816900da157c85f814501fe168c03a406d809e05a403c807b005e3e7c2b4851721e6223c05e80b9241644542ee840921fa0fec3f48027010a01b4016407b809e05a48ff8bae80f3013c8268169222205cc0bc8fe11f3e4bf41fe403f803236b200dc3f30cd2440a009c251000f013c01f8ffb07ce001c0098b06800f) (ReplayFast.packedGroup 6 0x1780010132037400280190022001c0058003003633da001c00b000e000400280870006061c0c28099002200e401580dd0032317c6c881f50796002402a400b800e000400280870006061c0c28099002200e4015804f01ba00646d38dd313620fcc00491031d9e108c02a40078002021c00180c1000a061c04c8011009e053429b800b000e003c0068c93194e327c1f9801700d6440a007c00b000e00040318725010e000c0608099009e14dc0598029005a027a006c0870006030400c812306d6002c00380050002013c0a680192b625aa2005c087000600ac0094009800a021c001818513c6071c0008187005602640278019123e0f7c16486431f05001e1e58001000a021c00189e3030a061c060802b01320044027801900120364006800704f209dc17a8837015647ac0bf83590455001e0068001010e00140018185030e030401580990022013c00c800b13c6013c17a82ff05da001c1338669002a247c59e80a302fd00360008005010e000c4f18185030e030401580990022013c06e81c7001e003417682670192247c07591211dba105c894400f800a021c001818513c6071c00080630e22061c060802b0132004402780dd003209e413b802305da013402f80ab019216a47fa91eb01d6003c8939121215601dc89440098796000400280870006278c0158185030e026402780dd029a14dc00c8017015e19a400481c7003e09e413b802305da02ac06491eb0039007e0028087000606144f181c7000200ac04c804f01ba003417682670192247c00ec0e9225100360008005010e000c0c38099009e0064525827b04b20b5c4c88f82801300040028087000600ac0c281870132004402780190012001c005ca4b04f6032c16b81671322095a003c9e3009e037417a82ff05da099c0648015123e028c00391288013006413c82f51571000e0008099009e00140438019001205941f6805f01960bd452540018006021c00080c1003e008410984df003a1a7413c800b0019007600280870002030401092d302ce00ac96f931509be02fc90a8833042602640088003030a278c00f801904f209dc02f80f1018e190c921817f000e016c0d5801c8043001404c8011003e2dda001c099010e001400080c1003e19e40018167004a099c1098b768007021c060802b003e032c96982670006008448f80428047161c13c4001800a0fb4013802502ca074406680cb248a0ff4070801f00c602f413386d5080600040a880d521da3b2c7cb90e1208a128c161803102ee023a00fc0050012021a00bc73109da16dc422400b847a002a008c3ff0802009c0668166801702641fc4009830e2eba002c005001208f40774009800a54f400280190d3e0392002c0190132002c0048011000a02cc05780e324520d641ad866d0796050449b807c800b001400580110012026400b8019003e048c00f80870a6e16dc01181db07e64024ab283cb109632a445793ea8047021c29b80231b9e329c26580c28047021c29b8019079621941ac80f8803f021c29b801f004601cc03a83cb10c9008e2db81db07e6008c053401f8176027c00f80588023002404c800b010e005c0028537002202cc014802d0176027c02c86070796516a016c7610b6e00b41e5807507e6559442588af01b64a02016c5b710ca402425d835f07e604bc02e4029810e14dc00c80d9011602142db83f300470f2c8044011801202640058017000a006400883cb06b20364011814106d601fc0e5835d018a011c56d4023810e14dc00c85b710ca402425d835b07e604bc5b3401180322f7c00480990016021c00b80050a6e00641ac80d918a630d41f985b727d64a14ab240098026002400880870056002c04c8005004600a40598079013602541f9851280530044043802b01ad008e00c80870056004469c40098032021c0158011014a07ac00c8087005600440528099001219a407a40098032021c0158011014a002c04c80052b761d840118019010e00ac052911d001216dc2d380c5016d008e3e49505220603b48754011810e00ac04c8011029600b4af8919f0052008c823840920a5008e043802b002200b4af8800b0ec200148cf809109720cb40118f171eda3f940de94c10161008e043802b002200b4af8809902d6008a014cfdd00524122016c099010e00ac008814b000600cc881841b005900ce043802b081e10147f3905321f205ac28b8022805b021c7ee90ef2092145c014c16b1f35004600c80870056002c3b08099134e58446a180110006400c20e87c90802462c76b8edb24ca1d8c03040118032021c01589a72c22350c04c8805011a29da005c0bf00160d64008800b000a021c29b801918b22f9430386690e6e00a4052802b185e30f41e5938907e6308480485ad01e6012403180a90e22037a014c03f003207fc61e81531f85004605f800b01320282005c0b30132021c29b80190016004405f803300f600f404983070c0e00ac00983cb28b1007e27680870a6e006430383cb0496472c04493af1071004629b807100de0114036802b01ba004c04180648017002c05f8044801705a404c8005010e054c00580dd0ad2039c7ee83f300e6000c33084de801700640a98033005a01ec01e830706c2181c05c8137008e02d4009800b07e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34523 : (runProg 6 (evenMask 217) (s34523,get4 s34523 0) p34523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h92 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34523 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R Z7288 u116 116),(R u1 Z5 1)⟩,⟨Z778,Z4738,Z778,Z778⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5343 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6210,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R (R Z7527 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1047 u53 53),Z4862,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1968,Z5438,Z1968,Z1968⟩,⟨(R u117 Z2758 117),Z6741,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4100,(R (R Z7751 u28 28) u92 92),(R u65 Z421 65)⟩,⟨Z1228,(R Z4972 u93 93),Z1228,Z1228⟩,⟨Z2145,(R Z5565 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2946 57),(R Z6876 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4388 u93 93) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1588,(R Z5227 u93 93),Z1588,Z1588⟩,⟨Z2323,(R Z5760 u107 107),Z2323,Z2323⟩,⟨Z3321,(R Z7070 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7355 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4779,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1833 36),Z5372,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2576,(R (R Z6410 u28 28) u92 92),Z2576,Z2576⟩⟩,⟨⟨Z293,Z3868,(R (R Z7592 u28 28) u92 92),Z293⟩,⟨Z1114,Z4882,Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5489,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),(R Z6780 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z467,Z4235,Z7769,Z467⟩,⟨(R (R Z1337 u92 92) u94 94),Z5011,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2187,Z5598,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6922 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,(R Z4436 u107 107),Z625,Z625⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5258,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),(R Z5800 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R (R Z7133 u28 28) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R Z7428 u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4799 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1900 117),Z5391,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,(R (R Z6550 u28 28) u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),Z3985,(R (R Z7646 u28 28) u92 92),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z4927,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2036 36),(R Z5514 u93 93),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2857,Z6815,Z2857,Z2857⟩⟩,⟨⟨Z487,Z4285,Z7797,Z487⟩,⟨(R Z1389 u92 92),Z5040,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2247 36),(R Z5623 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3055 121),(R (R Z6972 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4602 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1706,(R Z5283 u107 107),Z1706,Z1706⟩,⟨Z2420,Z5838,Z2420,Z2420⟩,⟨Z3425,Z7182,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R Z7468 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z4825 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5415,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2664 u116 116),Z6690,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4042,(R (R Z7734 u28 28) u92 92),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z4946,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2078 u100 100),(R Z5544 u93 93),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6852,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4334 u107 107),Z7827,(R Z541 u107 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5200,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2281,(R Z5722 u107 107),Z2281,Z2281⟩,⟨Z3211,(R Z7025 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4688,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5322,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨Z3489,(R (R Z7252 u28 28) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,(R (R (R Z7297 u28 28) u80 80) u92 92),(R u1 Z15 1)⟩,⟨Z783,Z4746,Z783,Z783⟩,⟨(R u36 Z1821 36),Z5347,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u57 Z2515 57),Z6262,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z3833,Z7540,Z247⟩,⟨(R Z1070 u93 93),Z4867,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1973,Z5462,Z1973,Z1973⟩,⟨(R (R u117 Z2769 117) u125 125),Z6745,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4191,(R (R Z7755 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z4977 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),(R Z5570 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z587,(R Z4399 u93 93),Z587,Z587⟩,⟨(R Z1600 u93 93),(R Z5232 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2336,Z5774,Z2336,Z2336⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R (R (R Z7360 u28 28) u92 92) u116 116),(R u65 Z33 65)⟩,⟨Z864,(R Z4785 u93 93),Z864,Z864⟩,⟨(R u36 Z1837 36),Z5377,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6446,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3882,(R (R Z7596 u28 28) u92 92),Z297⟩,⟨(R Z1124 u94 94),Z4888,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),Z5496,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2833,(R Z6787 u80 80),Z2833,Z2833⟩⟩,⟨⟨Z473,Z4248,(R Z7774 u116 116),Z473⟩,⟨Z1358,Z5018,Z1358,Z1358⟩,⟨Z2198,Z5602,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4451,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R Z5809 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,(R Z7150 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R (R Z7446 u28 28) u80 80) u92 92),(R u65 Z65 65)⟩,⟨Z910,Z4811,Z910,Z910⟩,⟨(R u117 Z1909 117),Z5397,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2634,Z6610,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),(R Z3995 u93 93),(R Z7658 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R Z5519 u93 93),Z2044,Z2044⟩,⟨(R u117 Z2862 117),(R (R Z6829 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z491,Z4291,Z7802,Z491⟩,⟨Z1393,Z5045,Z1393,Z1393⟩,⟨(R u36 Z2251 36),Z5633,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3071,(R (R Z6994 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4618 u107 107),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1724 36),Z5301,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2430,Z5850,Z2430,Z2430⟩,⟨Z3441,(R (R Z7200 u80 80) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3776,(R Z7476 u80 80),Z141⟩,⟨(R u84 Z997 84),Z4832,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1952,(R Z5420 u93 93),Z1952,Z1952⟩,⟨(R u36 Z2669 36),(R Z6710 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z363 71),Z4059,(R (R Z7738 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1210,Z4951,Z1210,Z1210⟩,⟨(R Z2082 u100 100),(R Z5550 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2907,Z6859,Z2907,Z2907⟩⟩,⟨⟨Z546,Z4350,Z7841,Z546⟩,⟨Z1557,Z5205,Z1557,Z1557⟩,⟨(R (R Z2290 u100 100) u107 107),Z5735,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7032 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4703,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5329 u93 93),Z1765,Z1765⟩,⟨Z2472,Z6014,Z2472,Z2472⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7301 u80 80),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4768,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1825 36),Z5363,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2541 121),(R Z6318 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z3858,(R (R Z7568 u28 28) u92 92),Z269⟩,⟨Z1079,(R Z4871 u107 107),Z1079,Z1079⟩,⟨Z1977,(R Z5474 u107 107),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6754 u28 28) u92 92),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z440,(R Z4199 u93 93),(R (R Z7759 u28 28) u92 92),Z440⟩,⟨(R u121 Z1276 121),(R Z4982 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5575 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4404 u93 93),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1604,Z5237,Z1604,Z1604⟩,⟨(R Z2345 u125 125),Z5782,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R (R Z7097 u28 28) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,Z7378,(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z4790 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1843 36),(R Z5382 u107 107),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2608 u116 116),Z6478,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3895,Z7614,(R u7 Z312 7)⟩,⟨Z1129,Z4895,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2849 u53 53),Z6798,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z479,Z4263,Z7782,Z479⟩,⟨(R Z1364 u28 28),(R Z5022 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨(R u57 Z3030 57),(R Z6937 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4536,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5268 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2403,Z5818,Z2403,Z2403⟩,⟨Z3386,(R Z7156 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R (R (R Z7450 u28 28) u80 80) u92 92),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4816 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5402,Z1924,Z1924⟩,⟨Z2655,Z6634,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z4019,(R (R Z7691 u28 28) u92 92),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z4937,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5534 u93 93),Z2058,Z2058⟩,⟨(R u117 Z2866 117),(R (R Z6842 u28 28) u92 92),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z499,Z4306,Z7812,Z499⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5054,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u36 Z2256 36),Z5640,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4654,Z705,Z705⟩,⟨Z1743,Z5310,Z1743,Z1743⟩,⟨Z2441,Z5855,Z2441,Z2441⟩,⟨Z3447,Z7223,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3784,(R (R Z7486 u80 80) u116 116),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4837,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1957,(R Z5425 u93 93),Z1957,Z1957⟩,⟨Z2677,Z6718,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z370 71),Z4083,(R (R Z7742 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),(R Z4957 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),(R (R Z5554 u93 93) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6865,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z551,(R Z4371 u93 93),Z551,Z551⟩,⟨Z1569,Z5209,Z1569,Z1569⟩,⟨Z2295,Z5750,Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),Z7055,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4708,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1771 36),(R Z5333 u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6074,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7326,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4774,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),Z5367,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,Z3862,(R (R Z7588 u28 28) u92 92),Z288⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5481,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),(R Z6764 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z459,Z4224,(R (R Z7763 u28 28) u92 92),Z459⟩,⟨(R u30 Z1305 30),Z4988,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2180,(R Z5580 u93 93),Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z6910,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z611,(R Z4415 u93 93),Z611,Z611⟩,⟨(R u30 Z1609 30),Z5242,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2380 126),(R Z5793 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R (R Z7129 u28 28) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7393 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z4794,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1894 u53 53),(R Z5387 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2613,(R (R Z6534 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3974,(R (R Z7633 u28 28) u92 92),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z4921,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5510 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2853 117),Z6810,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z483,(R Z4279 u107 107),(R Z7789 u116 116),Z483⟩,⟨Z1384,Z5034,Z1384,Z1384⟩,⟨Z2243,Z5616,Z2243,Z2243⟩,⟨(R u57 Z3034 57),(R Z6942 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4582,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1700 65),Z5276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z5826,Z2412,Z2412⟩,⟨Z3413,(R Z7170 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R (R Z7459 u80 80) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z4820 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1937,Z5407,Z1937,Z1937⟩,⟨(R Z2660 u116 116),Z6662,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R (R Z7696 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z4942,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z5540 u93 93),Z2071,Z2071⟩,⟨Z2884,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z519,(R Z4314 u93 93),Z7818,Z519⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5195,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u36 Z2260 36),Z5650,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 Z3204 126),Z7009,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4675,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z5316,Z1756,Z1756⟩,⟨(R Z2450 u107 107),Z5954,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,(R (R Z7248 u28 28) u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R (R Z7523 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4853,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1962,Z5433,Z1962,Z1962⟩,⟨(R u117 Z2746 117),Z6732,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4094,(R (R (R Z7746 u28 28) u92 92) u116 116),(R u1 Z392 1)⟩,⟨Z1223,(R Z4968 u93 93),Z1223,Z1223⟩,⟨(R u121 Z2119 121),(R Z5560 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6871,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z559,(R Z4380 u93 93),Z559,Z559⟩,⟨Z1579,(R Z5222 u93 93),Z1579,Z1579⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5755 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨Z772,Z4734,Z772,Z772⟩,⟨Z1803,(R Z5338 u93 93),Z1803,Z1803⟩,⟨Z2491,Z6138,Z2491,Z2491⟩,⟨Z3524,Z7280,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7290 u116 116),(R u1 Z6 1)⟩,⟨Z779,Z4741,Z779,Z779⟩,⟨(R Z1817 u107 107),Z5344,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6218,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R (R (R Z7529 u28 28) u92 92) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z4863,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,Z5440,Z1969,Z1969⟩,⟨(R u117 Z2761 117),Z6742,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4103,(R (R (R Z7752 u28 28) u92 92) u116 116),(R u65 Z422 65)⟩,⟨Z1232,(R Z4973 u93 93),Z1232,Z1232⟩,⟨Z2151,(R Z5566 u93 93),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,(R Z4391 u93 93),Z574,Z574⟩,⟨Z1589,(R Z5228 u93 93),Z1589,Z1589⟩,⟨Z2330,Z5766,Z2330,Z2330⟩,⟨Z3322,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R (R Z7356 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4781,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1834 36),(R Z5373 u107 107),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6418,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3875,(R (R Z7593 u28 28) u92 92),Z294⟩,⟨Z1118,Z4884,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,(R (R (R Z6783 u28 28) u80 80) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z469,Z4236,Z7771,Z469⟩,⟨(R Z1339 u94 94),Z5014,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2188,(R Z5599 u107 107),Z2188,Z2188⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6923,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z626,Z4440,Z626,Z626⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5259 u107 107),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2390 126),(R Z5801 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R (R Z7134 u28 28) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R Z7438 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z4800,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,Z5394,Z1902,Z1902⟩,⟨Z2625,(R (R Z6554 u28 28) u92 92),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z326 71),Z3988,(R (R Z7647 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4928 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z5515 u93 93),Z2038,Z2038⟩,⟨Z2858,Z6817,Z2858,Z2858⟩⟩,⟨⟨Z488,Z4286,Z7798,Z488⟩,⟨(R Z1390 u92 92),Z5041,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2248,(R Z5624 u107 107),Z2248,Z2248⟩,⟨(R u121 Z3057 121),Z6976,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z683,(R Z4603 u107 107),Z683,Z683⟩,⟨Z1712,(R Z5284 u107 107),Z1712,Z1712⟩,⟨Z2423,Z5840,Z2423,Z2423⟩,⟨Z3427,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R Z7471 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4828,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5416,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2665,(R Z6694 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4046,(R (R Z7735 u28 28) u92 92),(R u7 Z343 7)⟩,⟨Z1206,Z4947,Z1206,Z1206⟩,⟨(R Z2079 u100 100),(R Z5546 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6854 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4335 u107 107),(R Z7828 u116 116),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5201,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2284,(R Z5723 u107 107),Z2284,Z2284⟩,⟨Z3231,Z7027,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4699,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),Z5325,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2459,Z6002,Z2459,Z2459⟩,⟨Z3491,(R (R Z7253 u28 28) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R Z7298 u80 80),(R u1 Z17 1)⟩,⟨Z811,Z4748,Z811,Z811⟩,⟨(R u36 Z1822 36),Z5349,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2516 57),Z6266,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z263,Z3837,Z7546,Z263⟩,⟨Z1076,(R Z4868 u107 107),Z1076,Z1076⟩,⟨Z1974,(R Z5464 u107 107),Z1974,Z1974⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6746 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4192,(R (R Z7756 u28 28) u92 92),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z4978 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5571 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4400 u93 93),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1601 u93 93),(R Z5233 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2339,Z5777,Z2339,Z2339⟩,⟨Z3328,(R Z7076 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7366,(R u65 Z34 65)⟩,⟨Z882,Z4786,Z882,Z882⟩,⟨(R u36 Z1838 36),Z5379,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2596,(R (R Z6454 u28 28) u92 92),Z2596,Z2596⟩⟩,⟨⟨Z298,Z3883,Z7597,Z298⟩,⟨(R Z1126 u94 94),Z4889,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),Z5497,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2834,(R Z6790 u80 80),Z2834,Z2834⟩⟩,⟨⟨Z476,Z4255,Z7777,Z476⟩,⟨Z1359,Z5019,Z1359,Z1359⟩,⟨Z2204,Z5605,Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨(R u1 Z1666 1),Z5265,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2396,(R Z5814 u107 107),Z2396,Z2396⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R (R (R Z7447 u28 28) u80 80) u92 92),(R u65 Z66 65)⟩,⟨Z915,Z4812,Z915,Z915⟩,⟨(R u117 Z1911 117),Z5398,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2635,Z6614,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z330 71),(R Z3996 u93 93),Z7678,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4934,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2047 36),(R Z5520 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u117 Z2863 117),(R (R Z6839 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z492,Z4292,(R Z7806 u116 116),Z492⟩,⟨(R u30 Z1450 30),Z5046,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2252,Z5636,Z2252,Z2252⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6995 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4622,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1726 36),Z5302,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2431,Z5851,Z2431,Z2431⟩,⟨Z3443,(R (R Z7217 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3778,(R (R Z7477 u80 80) u116 116),(R u36 Z156 36)⟩,⟨(R u84 Z999 84),Z4833,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1953,(R Z5421 u93 93),Z1953,Z1953⟩,⟨Z2671,Z6713,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),Z4060,(R (R (R Z7739 u28 28) u92 92) u116 116),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R Z4952 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R (R Z5551 u93 93) u107 107),Z2083,Z2083⟩,⟨Z2908,(R Z6861 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z547,Z4352,(R Z7844 u116 116),Z547⟩,⟨Z1560,Z5206,Z1560,Z1560⟩,⟨(R (R Z2292 u100 100) u107 107),Z5736,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3254,Z7037,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),Z4704,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1767 36),(R Z5330 u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6022 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3503,(R Z7263 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7303 u80 80),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4770 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1826 36),(R Z5364 u107 107),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u121 Z2542 121),(R Z6326 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3859,Z7572,Z270⟩,⟨Z1082,(R Z4873 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5475 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6758,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z452,(R Z4200 u93 93),(R (R Z7760 u28 28) u92 92),Z452⟩,⟨(R u121 Z1277 121),Z4984,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z5576 u93 93),Z2173,Z2173⟩,⟨(R u121 Z2957 121),Z6897,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4411 u93 93),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1605 u93 93),(R Z5238 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2346 u125 125),Z5786,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,Z7101,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7381 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z4791,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1844 36),(R Z5383 u107 107),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2610 u116 116),(R Z6486 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3947,(R Z7616 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z4896,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5506,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z480,Z4271,(R Z7785 u116 116),Z480⟩,⟨(R Z1365 u28 28),(R Z5026 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2213,Z5612,Z2213,Z2213⟩,⟨(R u57 Z3031 57),(R Z6938 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z652,(R Z4555 u107 107),Z652,Z652⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,Z5820,Z2404,Z2404⟩,⟨Z3388,Z7162,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R (R (R (R Z7451 u28 28) u80 80) u92 92) u116 116),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R (R Z4817 u93 93) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5403,Z1925,Z1925⟩,⟨Z2656,Z6638,Z2656,Z2656⟩⟩,⟨⟨Z334,Z4022,(R (R Z7692 u28 28) u92 92),Z334⟩,⟨(R u71 Z1171 71),(R Z4938 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z5535 u93 93),Z2059,Z2059⟩,⟨Z2868,(R (R Z6843 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z503,Z4307,(R Z7813 u116 116),Z503⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5055,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u36 Z2257 36),Z5642,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7003,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4655,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5312,Z1744,Z1744⟩,⟨Z2443,Z5856,Z2443,Z2443⟩,⟨Z3449,(R Z7225 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3789,(R (R Z7491 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4849,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1959,(R Z5426 u93 93),Z1959,Z1959⟩,⟨(R u36 Z2678 36),(R (R Z6721 u28 28) u92 92),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4087 u107 107),(R (R Z7743 u28 28) u92 92),(R Z386 u80 80)⟩,⟨(R u84 Z1220 84),Z4959,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),(R (R Z5556 u93 93) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6866,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z553,(R Z4372 u93 93),Z553,Z553⟩,⟨Z1571,Z5211,Z1571,Z1571⟩,⟨Z2310,Z5751,Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z4724,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1773 36),(R Z5334 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2481,Z6082,Z2481,Z2481⟩,⟨Z3519,(R Z7276 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R (R Z7333 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4775 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1830 36),Z5368,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z289,Z3863,(R (R Z7589 u28 28) u92 92),Z289⟩,⟨Z1103,Z4877,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5483,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z6766,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z461,Z4228,(R (R (R Z7764 u28 28) u92 92) u116 116),Z461⟩,⟨(R (R Z1312 u28 28) u58 58),Z4989,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2183,(R Z5584 u93 93),Z2183,Z2183⟩,⟨(R (R u121 Z2964 121) u125 125),Z6911,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z620,(R Z4416 u93 93),Z620,Z620⟩,⟨Z1614,Z5244,Z1614,Z1614⟩,⟨(R u126 Z2382 126),(R Z5794 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R (R Z7130 u28 28) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7405 u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z4796,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1895 u53 53),(R Z5388 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2614,(R (R Z6538 u28 28) u92 92),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z321 71),Z3975,Z7637,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z4923 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5511 u93 93),Z2030,Z2030⟩,⟨(R u117 Z2854 117),Z6812,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z484,(R Z4280 u107 107),Z7791,Z484⟩,⟨Z1385,Z5036,Z1385,Z1385⟩,⟨(R u36 Z2244 36),(R Z5618 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3045 121),(R (R Z6961 u28 28) u92 92),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z657,(R Z4590 u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5277 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2413,Z5835,Z2413,Z2413⟩,⟨Z3415,(R Z7173 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7461 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z4821 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5409,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),(R Z6666 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4031,Z7699,(R u7 Z338 7)⟩,⟨Z1182,(R Z4943 u107 107),Z1182,Z1182⟩,⟨Z2072,(R Z5541 u93 93),Z2072,Z2072⟩,⟨Z2885,(R (R Z6847 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z522,(R Z4316 u93 93),Z7819,Z522⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5197,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2261,Z5652,Z2261,Z2261⟩,⟨(R u126 Z3205 126),Z7010,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4676,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5317,Z1757,Z1757⟩,⟨Z2451,Z5974,Z2451,Z2451⟩,⟨Z3470,(R (R Z7249 u28 28) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R (R Z7524 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4856,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1963,(R Z5434 u107 107),Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z6733 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4096,(R (R Z7748 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R Z4969 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),(R Z5561 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z6873,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z561,(R Z4383 u93 93),Z561,Z561⟩,⟨Z1584,(R Z5224 u93 93),Z1584,Z1584⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5756 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨Z773,Z4735,Z773,Z773⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5339 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2501 u128 128),(R Z6162 u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3545,(R Z7281 u116 116),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z7294 u80 80),(R u1 Z13 1)⟩,⟨Z780,(R Z4742 u107 107),Z780,Z780⟩,⟨(R u36 Z1819 36),Z5345,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2507,(R Z6226 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,Z7535,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),Z4865,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z5441,Z1971,Z1971⟩,⟨(R (R u117 Z2766 117) u125 125),Z6743,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4104,(R (R Z7753 u28 28) u92 92),(R u65 Z424 65)⟩,⟨Z1235,(R Z4974 u93 93),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5567 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6879 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z576,(R Z4392 u93 93),Z576,Z576⟩,⟨Z1597,(R Z5229 u93 93),Z1597,Z1597⟩,⟨Z2332,Z5772,Z2332,Z2332⟩,⟨Z3323,(R Z7073 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7357 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4782,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1835 36),Z5375,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6422,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3880,(R (R Z7594 u28 28) u92 92),Z295⟩,⟨Z1121,Z4886,Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5493,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,(R Z6785 u80 80),Z2830,Z2830⟩⟩,⟨⟨Z470,Z4243,Z7772,Z470⟩,⟨(R (R Z1340 u92 92) u94 94),Z5015,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2194,Z5600,Z2194,Z2194⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨Z629,Z4448,Z629,Z629⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5261,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z5805 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R (R Z7444 u28 28) u80 80) u92 92),(R u65 Z63 65)⟩,⟨Z907,Z4803,Z907,Z907⟩,⟨(R u117 Z1903 117),Z5395,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2626,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z327 71),Z3990,(R (R Z7648 u28 28) u92 92),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z5516 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2859,(R (R Z6819 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z489,Z4287,Z7799,Z489⟩,⟨(R Z1391 u92 92),Z5042,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,Z5626,Z2249,Z2249⟩,⟨(R u121 Z3059 121),(R Z6980 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z696,(R Z4614 u107 107),Z696,Z696⟩,⟨(R u36 Z1715 36),Z5296,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2427,Z5841,Z2427,Z2427⟩,⟨Z3428,(R Z7193 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R Z7474 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4829 u107 107),Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),Z5417,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2667,Z6698,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z344 7),Z4048,(R (R Z7736 u28 28) u92 92),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z4949,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2080,(R Z5548 u93 93),Z2080,Z2080⟩,⟨(R (R Z2902 u54 54) u64 64),Z6856,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),Z4342,Z7829,(R Z544 u107 107)⟩,⟨Z1553,Z5202,Z1553,Z1553⟩,⟨Z2287,Z5730,Z2287,Z2287⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7029 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4700,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z5326,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2461,Z6006,Z2461,Z2461⟩,⟨Z3498,(R (R Z7254 u28 28) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,(R Z7299 u80 80),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4749,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1823 36),Z5350,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2535 121),(R Z6286 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3840,Z7557,Z267⟩,⟨Z1077,(R Z4869 u107 107),Z1077,Z1077⟩,⟨Z1975,Z5471,Z1975,Z1975⟩,⟨(R (R u117 Z2771 117) u125 125),Z6747,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4196,(R (R (R Z7757 u28 28) u92 92) u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z4980,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5572 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4402 u93 93),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1602 u93 93),(R Z5234 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2342 u125 125),Z5778,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,(R Z7078 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R Z7368 u116 116),Z35⟩,⟨(R Z885 u20 20),Z4788,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1839 36),Z5380,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2605,Z6462,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z302 7),Z3884,Z7605,(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),Z4891,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2013 71),Z5498,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2842,(R (R Z6791 u80 80) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z477,(R Z4259 u93 93),Z7778,Z477⟩,⟨Z1360,Z5020,Z1360,Z1360⟩,⟨Z2207,(R Z5608 u107 107),Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R Z6934 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4468,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z5815 u107 107),Z2401,Z2401⟩,⟨Z3384,Z7154,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R (R Z7448 u28 28) u80 80) u92 92),(R u65 Z67 65)⟩,⟨Z917,(R Z4813 u93 93),Z917,Z917⟩,⟨(R u117 Z1914 117),Z5400,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z6618,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z331 71),(R Z4014 u107 107),(R (R Z7689 u28 28) u92 92),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2049 36),(R Z5532 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u117 Z2864 117),(R (R Z6840 u28 28) u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z493,Z4295,Z7808,Z493⟩,⟨(R u30 Z1455 30),Z5048,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u36 Z2253 36),Z5637,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6996 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5304,Z1729,Z1729⟩,⟨Z2435,Z5852,Z2435,Z2435⟩,⟨Z3445,Z7220,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3780,(R Z7478 u80 80),(R u36 Z159 36)⟩,⟨(R u84 Z1002 84),Z4835,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,(R (R Z5422 u93 93) u107 107),Z1954,Z1954⟩,⟨(R u36 Z2672 36),Z6715,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4067 u93 93),(R (R Z7740 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),Z4953,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2086 57),(R (R Z5552 u93 93) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z6863,Z2914,Z2914⟩⟩,⟨⟨Z548,Z4364,(R Z7846 u116 116),Z548⟩,⟨Z1566,Z5207,Z1566,Z1566⟩,⟨(R (R Z2293 u100 100) u107 107),Z5738,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3257,(R (R Z7043 u28 28) u92 92),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z748 71),Z4706,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1768 36),(R (R Z5331 u93 93) u107 107),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6062 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7314,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4771,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1827 36),Z5365,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6342 u80 80) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z271,Z3860,(R (R Z7578 u28 28) u92 92),Z271⟩,⟨(R u30 Z1084 30),(R Z4874 u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1984 7),(R Z5479 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6761,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z453,Z4216,(R (R (R Z7761 u28 28) u92 92) u116 116),Z453⟩,⟨(R Z1282 u93 93),Z4985,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2175,(R Z5578 u93 93),Z2175,Z2175⟩,⟨(R u121 Z2961 121),Z6901,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R Z4412 u93 93),Z599,Z599⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R Z2347 u125 125),(R Z5789 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,Z7112,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7383,(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z4792,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R Z5384 u107 107),Z1871,Z1871⟩,⟨Z2611,Z6518,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),Z3955,(R Z7628 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z4897,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5507,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2851 u53 53),(R (R Z6808 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z481,Z4275,Z7786,Z481⟩,⟨Z1378,(R Z5027 u107 107),Z1378,Z1378⟩,⟨Z2214,Z5614,Z2214,Z2214⟩,⟨(R u57 Z3032 57),(R Z6939 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,Z4562,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2406,Z5821,Z2406,Z2406⟩,⟨Z3390,(R Z7165 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R Z7455 u80 80),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4818 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,Z5405,Z1928,Z1928⟩,⟨Z2658,(R Z6646 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4026,(R (R Z7693 u28 28) u92 92),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z4939,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2064,(R Z5537 u93 93),Z2064,Z2064⟩,⟨Z2876,(R (R Z6844 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z514,Z4308,(R Z7815 u116 116),Z514⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5193,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2258,Z5644,Z2258,Z2258⟩,⟨(R (R Z3120 u92 92) u128 128),Z7005,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5313 u93 93),Z1746,Z1746⟩,⟨(R Z2448 u107 107),Z5860,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3452,Z7232,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3818,Z7495,(R Z189 u100 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4851,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1960,(R Z5429 u93 93),Z1960,Z1960⟩,⟨(R u36 Z2680 36),Z6725,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z387,Z4090,(R (R Z7744 u28 28) u92 92),Z387⟩,⟨(R u84 Z1221 84),Z4965,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),(R (R Z5557 u93 93) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),(R Z6867 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z555,(R Z4378 u93 93),Z555,Z555⟩,⟨Z1574,(R Z5213 u107 107),Z1574,Z1574⟩,⟨Z2313,(R Z5753 u107 107),Z2313,Z2313⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7058 u28 28) u92 92),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z770,Z4727,Z770,Z770⟩,⟨Z1776,(R Z5335 u93 93),Z1776,Z1776⟩,⟨Z2482,(R Z6094 u116 116),Z2482,Z2482⟩,⟨Z3521,Z7278,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,Z7337,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4777,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1831 36),Z5370,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6386,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z290,Z3864,(R (R Z7590 u28 28) u92 92),Z290⟩,⟨Z1105,Z4878,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5486,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),(R (R Z6769 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z462,Z4231,(R (R (R Z7766 u28 28) u92 92) u116 116),Z462⟩,⟨Z1322,Z4990,Z1322,Z1322⟩,⟨Z2185,(R Z5585 u93 93),Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6919,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4419 u93 93),Z621,Z621⟩,⟨(R u30 Z1620 30),Z5245,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2384 126),(R Z5795 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,(R (R Z7131 u28 28) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R (R Z7413 u28 28) u80 80) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z4797,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1897 u53 53),(R Z5389 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2619,(R (R Z6542 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3976,(R (R Z7644 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z4924,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R (R Z5512 u93 93) u107 107),Z2032,Z2032⟩,⟨(R u117 Z2855 117),Z6813,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z485,Z4283,(R Z7792 u116 116),Z485⟩,⟨Z1386,Z5037,Z1386,Z1386⟩,⟨Z2245,(R Z5619 u107 107),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6964,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,(R Z4594 u107 107),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5278 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2415,Z5836,Z2415,Z2415⟩,⟨Z3422,(R (R Z7178 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R Z7464 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z4823 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1946 u46 46),Z5410,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2662 u116 116),Z6674,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4032,(R Z7703 u116 116),(R u7 Z339 7)⟩,⟨Z1197,Z4944,Z1197,Z1197⟩,⟨Z2076,(R (R Z5542 u93 93) u107 107),Z2076,Z2076⟩,⟨Z2888,Z6848,Z2888,Z2888⟩⟩,⟨⟨Z525,Z4320,Z7823,Z525⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5198,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u36 Z2262 36),Z5712,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u126 Z3207 126),Z7016,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4683,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5318 u107 107),Z1758,Z1758⟩,⟨(R Z2452 u107 107),Z5982,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,(R (R Z7250 u28 28) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R (R Z7525 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R Z4859 u107 107),Z1025,Z1025⟩,⟨Z1965,Z5436,Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z6735,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4098,(R (R Z7749 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),(R (R Z4970 u93 93) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z6874,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z564,(R Z4384 u93 93),Z564,Z564⟩,⟨Z1585,(R Z5225 u93 93),Z1585,Z1585⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5758 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨Z774,Z4736,Z774,Z774⟩,⟨(R Z1814 u100 100),Z5341,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6194 u28 28) u92 92),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3546,Z7282,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R Z7295 u80 80),(R u1 Z14 1)⟩,⟨Z782,Z4745,Z782,Z782⟩,⟨(R u36 Z1820 36),Z5346,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2509 57),(R (R Z6254 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3831,(R Z7537 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),Z4866,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z5442,Z1972,Z1972⟩,⟨(R (R u117 Z2767 117) u125 125),Z6744,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R (R Z7754 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z4976 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5569 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),(R Z6881 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z581,(R Z4396 u93 93),Z581,Z581⟩,⟨Z1598,(R Z5230 u93 93),Z1598,Z1598⟩,⟨Z2334,Z5773,Z2334,Z2334⟩,⟨Z3325,(R Z7074 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7358 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z859,Z4784,Z859,Z859⟩,⟨(R u36 Z1836 36),Z5376,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6442 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3881,(R (R (R Z7595 u28 28) u92 92) u116 116),Z296⟩,⟨(R Z1123 u94 94),Z4887,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z5494,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,(R Z6786 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z472,Z4244,Z7773,Z472⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨Z2196,Z5601,Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z6925,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z632,Z4450,Z632,Z632⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5262,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z5806 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,(R Z7143 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R (R (R Z7445 u28 28) u80 80) u92 92),(R u65 Z64 65)⟩,⟨Z908,(R Z4804 u107 107),Z908,Z908⟩,⟨(R u117 Z1905 117),Z5396,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2632,Z6602,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z3994 u93 93),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),(R Z5518 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2860,Z6823,Z2860,Z2860⟩⟩,⟨⟨Z490,Z4288,(R Z7801 u116 116),Z490⟩,⟨(R Z1392 u92 92),Z5044,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2250 36),Z5632,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3069 u107 107),(R (R Z6993 u28 28) u92 92),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4616 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1723 36),Z5298,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2429,Z5846,Z2429,Z2429⟩,⟨Z3439,(R Z7196 u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R Z7475 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z4831,Z969,Z969⟩,⟨Z1951,(R Z5418 u93 93),Z1951,Z1951⟩,⟨Z2668,(R Z6702 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),Z4056,(R (R Z7737 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z4950,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2081 u100 100),(R Z5549 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6858,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4348,(R Z7830 u116 116),(R Z545 u107 107)⟩,⟨Z1554,Z5203,Z1554,Z1554⟩,⟨(R (R Z2289 u100 100) u107 107),Z5731,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7031,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),(R Z5327 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3500,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3611,(R Z7300 u80 80),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4750,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1824 36),Z5351,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z268,Z3854,(R Z7562 u116 116),Z268⟩,⟨(R u30 Z1078 30),(R Z4870 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1976,Z5472,Z1976,Z1976⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6751,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z436,(R Z4198 u93 93),(R (R Z7758 u28 28) u92 92),Z436⟩,⟨(R u121 Z1271 121),Z4981,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R Z5574 u93 93),Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4403 u93 93),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R Z1603 u93 93),Z5236,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2344 u125 125),Z5781,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,(R (R Z7080 u80 80) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7370,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4789,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1842 36),Z5381,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2607 u116 116),Z6466,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3885,(R Z7610 u116 116),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),Z4892,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z5500,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2848 u53 53),(R (R Z6796 u28 28) u92 92),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z478,(R Z4260 u93 93),(R Z7780 u116 116),Z478⟩,⟨(R Z1363 u28 28),(R Z5021 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z5610,Z2210,Z2210⟩,⟨(R u57 Z3029 57),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4535,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1689 65),Z5267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,(R Z5816 u107 107),Z2402,Z2402⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R (R Z7449 u28 28) u80 80) u92 92),(R u65 Z68 65)⟩,⟨Z928,(R Z4815 u93 93),Z928,Z928⟩,⟨Z1919,Z5401,Z1919,Z1919⟩,⟨Z2651,(R Z6622 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),(R Z4015 u107 107),(R (R Z7690 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z4936,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R (R Z5533 u93 93) u107 107),Z2054,Z2054⟩,⟨(R u117 Z2865 117),(R (R Z6841 u28 28) u92 92),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z496,Z4303,(R Z7810 u116 116),Z496⟩,⟨Z1461,Z5050,Z1461,Z1461⟩,⟨Z2254,Z5638,Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6997 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4650,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1732,Z5305,Z1732,Z1732⟩,⟨Z2437,Z5854,Z2437,Z2437⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,(R (R Z7484 u80 80) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),Z4836,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1955,(R Z5424 u93 93),Z1955,Z1955⟩,⟨(R u36 Z2674 36),(R Z6716 u80 80),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4068 u93 93),(R (R Z7741 u28 28) u92 92),(R u71 Z367 71)⟩,⟨Z1217,Z4956,Z1217,Z1217⟩,⟨(R u57 Z2089 57),(R (R Z5553 u93 93) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2920,Z6864,Z2920,Z2920⟩⟩,⟨⟨Z550,Z4368,(R Z7849 u116 116),Z550⟩,⟨Z1568,(R Z5208 u93 93),Z1568,Z1568⟩,⟨(R Z2294 u100 100),Z5741,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7051 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4707,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1770 36),(R Z5332 u93 93),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2479 u64 64),Z6070,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3506,Z7272,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7322 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4773,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1828 36),Z5366,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2547 121),(R (R Z6362 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3861,Z7582,Z287⟩,⟨(R u30 Z1087 30),(R Z4875 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1986 7),(R Z5480 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),(R Z6762 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z456,(R Z4220 u107 107),(R (R Z7762 u28 28) u92 92),Z456⟩,⟨Z1288,Z4986,Z1288,Z1288⟩,⟨Z2177,(R Z5579 u93 93),Z2177,Z2177⟩,⟨(R u121 Z2962 121),(R (R Z6907 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R Z4414 u93 93),Z609,Z609⟩,⟨(R u30 Z1608 30),Z5241,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2377 126),(R Z5790 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R (R Z7128 u28 28) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7392,(R u1 Z40 1)⟩,⟨Z899,Z4793,Z899,Z899⟩,⟨Z1893,(R Z5385 u107 107),Z1893,Z1893⟩,⟨(R Z2612 u116 116),(R Z6526 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3973,(R Z7630 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z4901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5508,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2852 117),Z6809,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z482,(R Z4277 u107 107),Z7787,Z482⟩,⟨Z1379,Z5029,Z1379,Z1379⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨(R u57 Z3033 57),(R Z6940 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,Z4571,Z654,Z654⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,Z5823,Z2407,Z2407⟩,⟨Z3412,(R Z7168 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7457 u80 80),Z88⟩,⟨Z943,(R Z4819 u93 93),Z943,Z943⟩,⟨Z1931,Z5406,Z1931,Z1931⟩,⟨Z2659,Z6650,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z4028,(R (R (R Z7695 u28 28) u92 92) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z4941,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,(R Z5539 u93 93),Z2070,Z2070⟩,⟨Z2878,(R (R Z6845 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z515,Z4311,(R Z7817 u116 116),Z515⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5194 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u36 Z2259 36),Z5646,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z7007 u116 116),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4674,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,Z5314,Z1755,Z1755⟩,⟨(R Z2449 u107 107),Z5866,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,Z7242,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R (R Z7502 u28 28) u92 92),Z194⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4852,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1961,Z5432,Z1961,Z1961⟩,⟨(R u36 Z2683 36),Z6731,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u1 Z389 1),Z4091,(R (R Z7745 u28 28) u92 92),(R u1 Z389 1)⟩,⟨Z1222,(R Z4966 u93 93),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R (R Z5558 u93 93) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6869,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z557,(R Z4379 u93 93),Z557,Z557⟩,⟨Z1577,Z5221,Z1577,Z1577⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5754 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z7059,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z771,Z4732,Z771,Z771⟩,⟨Z1791,(R Z5337 u93 93),Z1791,Z1791⟩,⟨Z2485,(R (R Z6130 u28 28) u92 92),Z2485,Z2485⟩,⟨Z3522,Z7279,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,Z7347,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4778,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1832 36),Z5371,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2560,(R Z6394 u116 116),Z2560,Z2560⟩⟩,⟨⟨Z291,Z3866,(R (R Z7591 u28 28) u92 92),Z291⟩,⟨Z1108,Z4880,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z6773,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z464,Z4232,(R (R (R Z7768 u28 28) u92 92) u116 116),Z464⟩,⟨(R (R Z1336 u92 92) u94 94),Z5010,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2186,(R Z5586 u93 93),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z623,(R Z4420 u93 93),Z623,Z623⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5246,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u126 Z2386 126),(R Z5799 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R (R Z7132 u28 28) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R Z7417 u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z4798,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,Z5390,Z1899,Z1899⟩,⟨Z2620,(R (R Z6546 u28 28) u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3984,(R (R Z7645 u28 28) u92 92),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z4926,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2033,(R Z5513 u93 93),Z2033,Z2033⟩,⟨Z2856,Z6814,Z2856,Z2856⟩⟩,⟨⟨Z486,Z4284,(R Z7794 u116 116),Z486⟩,⟨(R Z1388 u92 92),Z5039,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2246,(R Z5622 u107 107),Z2246,Z2246⟩,⟨(R u121 Z3048 121),Z6965,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4600 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1704 65),(R Z5282 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3424,Z7179,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R Z7465 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z4824 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1947 u54 54),Z5411,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2663 u116 116),(R Z6682 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4040,(R (R Z7733 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z4945,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2077 u100 100),(R Z5543 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2897,Z6850,Z2897,Z2897⟩⟩,⟨⟨Z540,Z4330,(R Z7825 u116 116),Z540⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5199 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2280,Z5715,Z2280,Z2280⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7020 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4684,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),Z5321,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2453 u107 107),(R (R Z5990 u28 28) u92 92),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R (R Z7251 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R (R Z7526 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z4861,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1966,Z5437,Z1966,Z1966⟩,⟨(R u117 Z2757 117),(R (R Z6738 u28 28) u92 92),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4099,(R (R Z7750 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z4971 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R Z5564 u93 93),Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z6875,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4387 u93 93) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1586,(R (R Z5226 u93 93) u107 107),Z1586,Z1586⟩,⟨(R Z2321 u61 61),(R Z5759 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z7064,Z3320,Z3320⟩⟩,⟨⟨Z777,(R Z4737 u93 93),Z777,Z777⟩,⟨(R (R Z1815 u100 100) u107 107),Z5342,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6206,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3547,Z7287,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34523 ok34523)
