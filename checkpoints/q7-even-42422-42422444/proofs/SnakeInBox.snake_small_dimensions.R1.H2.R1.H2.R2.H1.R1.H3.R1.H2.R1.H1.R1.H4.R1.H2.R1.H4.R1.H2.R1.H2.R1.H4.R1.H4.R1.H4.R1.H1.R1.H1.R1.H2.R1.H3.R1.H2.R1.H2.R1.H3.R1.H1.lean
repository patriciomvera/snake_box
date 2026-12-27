import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131950724382764) (lf 57349) (lf 57349)) (node (lf 128654538793098) (lf 131956831289446) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916693) (lf 1117021358502264896) (lf 14295916693) (lf 14295916693)) (node (lf 1007709) (lf 7010429357724455305228) (lf 1007709) (lf 1007709))) (node (node (lf 106507) (lf 123154362794070) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1080980466318344236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 8855419052257054507084) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 936830091722489876) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 1008889885857742872) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 9371864823832450269238) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 9150666053121420951658) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490135) (lf 936849887898239002) (lf 3490135) (lf 3490135))) (node (node (lf 2214846487) (lf 704576) (lf 2214846487) (lf 2214846487)) (node (lf 114362968260748) (lf 1035947767908483130) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722499121) (lf 747672307484590088) (lf 62129722499121) (lf 62129722499121)) (node (lf 83571943604235) (lf 936849889374634032) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1335429) (lf 119856096297018) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 1080963973643681836) (lf 3154468903) (lf 3154468903)) (node (lf 136354475966616) (lf 1035944469373550664) (lf 136354475966616) (lf 136354475966616)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 1144040758518464614) (lf 385041) (lf 385041)) (node (lf 9076653869361651925142) (lf 1117015860944044076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 1080980466318360660) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 891794094777991188) (lf 3522871) (lf 3522871))) (node (node (lf 84022336846697872777953286) (lf 9150638986443679940632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98530627489893313900199942) (lf 9371954895824997842998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549880548) (lf 108859503460384) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391845) (lf 111063023042592) (lf 3391845) (lf 3391845))) (node (node (lf 4362346521) (lf 15704342600) (lf 4362346521) (lf 4362346521)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7010510420318724866056) (lf 974931) (lf 974931)) (node (lf 1053925885017407512) (lf 936857586492899398) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 2483134469) (lf 126452897726528) (lf 2483134469) (lf 2483134469)) (node (lf 11216124826914795126800) (lf 116553870213164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489179290) (lf 1080983764853276744) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 7010528436916257636364) (lf 3326221) (lf 3326221))) (node (node (lf 1695879) (lf 126454038577176) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 981884780365168694) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1026943867054456918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 16643981356) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729796874309) (lf 119852807749690) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 5682227753418909384712) (lf 7315742765) (lf 7315742765)) (node (lf 3506545) (lf 828755800930730020) (lf 3506545) (lf 3506545))) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 101553901350691461298454544) (lf 136347495497792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958549) (lf 855785093397463048) (lf 958549) (lf 958549)) (node (lf 1138760) (lf 999913472794427460) (lf 1138760) (lf 1138760)))) (node (node (node (lf 1122439) (lf 954875280248963148) (lf 1122439) (lf 1122439)) (node (lf 12416606373) (lf 128649974579244) (lf 12416606373) (lf 12416606373)) (node (lf 69825364451415) (lf 1080992560946430024) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 828744804740546580) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 83567179153432) (lf 9731940489) (lf 9731940489)) (node (lf 139650796011694) (lf 1116992771199598646) (lf 139650796011694) (lf 139650796011694)) (node (lf 16577798375) (lf 9371999951612480929882) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 7674737329858134196246) (lf 3457357) (lf 3457357))) (node (node (lf 981871590588432522) (lf 524346) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314800843) (lf 1008918473160097850) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114685671) (lf 828743704423596040) (lf 17114685671) (lf 17114685671)) (node (lf 3187075) (lf 936849888703545382) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912193109417990) (lf 126458467762266) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107619411) (lf 136347495612480) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 1044909887320522760) (lf 17114783927) (lf 17114783927)) (lf 15704612970)))) (node (node (node (node (lf 548869) (lf 100064618414134) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907527) (lf 112155958018120) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884832141406) (lf 7674512144379207122956) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1155211) (lf 1008926172627337306) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 125351037157420) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348640) (lf 9150593979034708475980) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 1080947480969412632) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 909801899774525448) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 1044919782925172762) (lf 3473755) (lf 3473755))) (node (node (lf 4228112411) (lf 15435874368) (lf 4228112411) (lf 4228112411)) (node (lf 1695823) (lf 1144034160575987770) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 74771354353672) (lf 1657386792527724592) (lf 1657386792527724592)) (node (lf 10201686040) (lf 999895880608284720) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1597575) (lf 128652189450298) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 4832313388) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 1144030862041055304) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 855760899175350284) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 1144046256076603504) (lf 647215) (lf 647215)) (node (lf 12416639129) (lf 1144039658134208556) (lf 12416639129) (lf 12416639129)) (node (lf 15504007331) (lf 9150566961834990714964) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 7674737328758622568468) (lf 3473723) (lf 3473723))) (node (node (lf 100615582834835) (lf 475180) (lf 100615582834835) (lf 100615582834835)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 855777395541000234) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408231) (lf 104458168549408) (lf 3408231) (lf 3408231))) (node (node (lf 87046201075363972919787536) (lf 116561923440716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1827023) (lf 1117024657037197370) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 7674593206973476683784) (lf 811091) (lf 811091)) (node (lf 1138732) (lf 1044949475108126800) (lf 1138732) (lf 1138732)))) (node (node (node (lf 9463472261) (lf 139647305891904) (lf 9463472261) (lf 9463472261)) (node (lf 131953275027600) (lf 126450682822700) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869901) (lf 1035951066443415624) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 828759097855049740) (lf 3260687) (lf 3260687))) (node (node (lf 7600842271574581133446) (lf 139648178307096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356211759) (lf 1080963973643714614) (lf 35738356211759) (lf 35738356211759)) (node (lf 127558718603428) (lf 1080990361923141718) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211591) (lf 101165136642070) (lf 3211591) (lf 3211591))) (node (node (lf 10268893321) (lf 12214403126) (lf 10268893321) (lf 10268893321)) (node (lf 12101532530700077023300) (lf 136347495432250) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693645) (lf 6272523563778688778248) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 7010555471708161441828) (lf 3424627) (lf 3424627))) (node (node (lf 8338730055520019054755) (lf 136353669906516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353741) (lf 1008918473160097856) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 999900281473581064) (lf 8121147479) (lf 8121147479)) (node (lf 1106006) (lf 8560226107782356140102) (lf 1106006) (lf 1106006)))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 12013838485) (lf 112155958018092) (lf 12013838485) (lf 12013838485)) (node (lf 123710025195727) (lf 1144050653250650184) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 693635708623208468) (lf 3375389) (lf 3375389))) (node (node (lf 14026940553) (lf 1080947480969297944) (lf 14026940553) (lf 14026940553)) (node (lf 1144019320927797406) (lf 100061330079798) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 128108608413863) (lf 9150612004428334268512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 765696601867157530) (lf 3244369) (lf 3244369))) (node (node (lf 2214813717) (lf 704570) (lf 2214813717) (lf 2214813717)) (node (lf 8634058124478226456714) (lf 1117004865827602490) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17114685615) (lf 8191020976244990836744) (lf 17114685615) (lf 17114685615)) (node (lf 3416479) (lf 999890383050145830) (lf 3416479) (lf 3416479))) (node (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 1117012562409111616) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 8560181037701221892104) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 17046757502)))) (node (node (node (node (lf 548875) (lf 981884783653765174) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 100059450884140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856248672278) (lf 1035940071326974024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783967) (lf 675616914483101708) (lf 17114783967) (lf 17114783967))) (node (node (lf 1155085) (lf 1026943869671735392) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 139646433148972) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101313232) (lf 9150611993433217990732) (lf 15101313232) (lf 15101313232)) (node (lf 3211569) (lf 101165002424340) (lf 3211569) (lf 3211569))) (node (node (lf 10268876933) (lf 9150503878454858579992) (lf 10268876933) (lf 10268876933)) (node (lf 55531042021381) (lf 1035927976699150390) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 76973665943564) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 91264028819488) (lf 3342687) (lf 3342687))) (node (node (lf 6375858207) (lf 17046683712) (lf 6375858207) (lf 6375858207)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 16175145137) (lf 999873890375434248) (lf 16175145137) (lf 16175145137)) (node (lf 83567715745803) (lf 891817192172601406) (lf 83567715745803) (lf 83567715745803)))) (node (node (node (lf 1335443) (lf 4832362503) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 123151745237036) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 126450683002952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 936825693675978764) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 10201071640) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 1144042956669141036) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 9150611997831264501844) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 828747003898052630) (lf 3309887) (lf 3309887))) (node (node (lf 711652314142883974) (lf 14227767340) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 126457663250566) (lf 9371981917422762115126) (lf 126457663250566) (lf 126457663250566)) (node (lf 15772442827) (lf 104465953628222) (lf 15772442827) (lf 15772442827)) (node (lf 3391851) (lf 114354578554912) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 125358016593996) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 116553870278720) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 765686708007419912) (lf 2023635) (lf 2023635)) (node (lf 1105978) (lf 1044939574134472766) (lf 1105978) (lf 1105978)))) (node (node (node (lf 11074117765) (lf 119856096297032) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 139646432968748) (lf 1466419) (lf 1466419)) (node (lf 794717) (lf 1035953265466703944) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 8560081960708442816524) (lf 3211543) (lf 3211543))) (node (node (lf 3288473613) (lf 1008889885857513496) (lf 3288473613) (lf 3288473613)) (node (lf 34638576148511) (lf 918834384642506806) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 1144050653250650198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 1044936278686892054) (lf 3342663) (lf 3342663))) (node (node (lf 12416393353) (lf 119858981978166) (lf 12416393353) (lf 12416393353)) (node (lf 58829979623499) (lf 123151745351738) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734827) (lf 7674476113383164837896) (lf 17114734827) (lf 17114734827)) (node (lf 3252619) (lf 855774093717782564) (lf 3252619) (lf 3252619))) (node (node (lf 15369281699) (lf 15301640278) (lf 15369281699) (lf 15369281699)) (node (lf 1080987069898670284) (lf 1144026463994478656) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523800631) (lf 7453340364479616499720) (lf 8523800631) (lf 8523800631)) (lf 14630871130))) (node (node (node (lf 9740205138888510980100) (lf 1117004867103031372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351829) (lf 1053954470104891436) (lf 1351829) (lf 1351829)) (node (lf 140202833862815) (lf 8634031101774372962380) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 693635711039127572) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 981868287690801176) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047604256) (lf 1035927976699035702) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927)) (node (lf 3391829) (lf 891797393312579610) (lf 3391829) (lf 3391829))) (node (node (lf 2214764557) (lf 15435874362) (lf 2214764557) (lf 2214764557)) (node (lf 44535388921869) (lf 1080980466318344250) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262452797614) (lf 675614715459846152) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 3539325) (lf 7453277332776530870314) (lf 3539325) (lf 3539325))) (node (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981901281160872082) (lf 1144037459110920256) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130793) (lf 5534689831825006821388) (lf 16712130793) (lf 16712130793)) (lf 9328656428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975456096310) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 981884780365135916) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 116554004594760) (lf 16711852185) (lf 16711852185)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 79174300680324) (lf 1053967666459263076) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802505322647) (lf 1117012562409111596) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 9150639015030982262860) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 855765297624760340) (lf 3326257) (lf 3326257))) (node (node (lf 1237015) (lf 9150566928849641881624) (lf 1237015) (lf 1237015)) (node (lf 47833655337027) (lf 8855419040162426601526) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117024664621465828) (lf 101165137043478) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490145) (lf 936845484885409824) (lf 3490145) (lf 3490145))) (node (node (lf 12819095703) (lf 14630469704) (lf 12819095703) (lf 12819095703)) (node (lf 14027448519) (lf 1080989262411497530) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 828752500516749320) (lf 974965) (lf 974965)) (node (lf 981868290979348504) (lf 108863999754308) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 872488965) (lf 9060401216) (lf 872488965) (lf 872488965)) (node (lf 1564847) (lf 136347495383084) (lf 1564847) (lf 1564847)) (node (lf 122610245001371) (lf 1008926169741606984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 10201251864) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909034) (lf 100060390441014) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930430971973) (lf 9150666041026793046100) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 82467935748118) (lf 3440961) (lf 3440961))) (node (node (lf 1253401) (lf 15301640236) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 4832362554) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207784521898) (lf 127551604064324) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408241) (lf 999907975236206624) (lf 3408241) (lf 3408241))) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192721) (lf 125351037042752) (lf 62128917192721) (lf 62128917192721)) (node (lf 1728691) (lf 7453277314084833198088) (lf 1728691) (lf 1728691)) (node (lf 1138752) (lf 8560289153779092930622) (lf 1138752) (lf 1138752)))) (node (node (node (lf 73735) (lf 128652189450312) (lf 73735) (lf 73735)) (node (lf 1466515) (lf 119852807815212) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 1144039658134208584) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 936849886958714892) (lf 3326231) (lf 3326231))) (node (node (lf 5435957257) (lf 819738699360550936) (lf 5435957257) (lf 5435957257)) (node (lf 96114251522628260181950494) (lf 1008906378532094006) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400238713586335782) (lf 8855464095949909688410) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195211) (lf 891795194289618966) (lf 3195211) (lf 3195211))) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (node (lf 113813212455107) (lf 136347495497786) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175128783) (lf 5682263782215928414216) (lf 16175128783) (lf 16175128783)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 56628540137507) (lf 16643981398) (lf 56628540137507) (lf 56628540137507)) (node (lf 1080987069898653840) (lf 1026937269984591936) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114800375) (lf 891787497708224520) (lf 17114800375) (lf 17114800375)) (lf 15301959780))) (node (node (node (lf 79174032212100) (lf 1026937272333533268) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 981901273039798316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621479582) (lf 1026932871938097228) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195173) (lf 101165002129428) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 918817891968155672) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 7822338321638029361206) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 9150666049822886068324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539285) (lf 6494019610548032061466) (lf 3539285) (lf 3539285))) (node (node (lf 1279072873855795212) (lf 17046683706) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 100344827939107644646129676) (lf 136347495612474) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144042963649282222) (lf 693629111553441800) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 3441023) (lf 7453340383171314171946) (lf 3441023) (lf 3441023))) (node (node (lf 90068884478223274941366282) (lf 131956697071716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 1144039658134208576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040507) (lf 6124985642184786214924) (lf 1040507) (lf 1040507)) (lf 123154631229484))))) (node (node (node (node (node (lf 90117) (lf 136348770959404) (lf 90117) (lf 90117)) (node (lf 128654337392778) (lf 136354877866086) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295908500) (lf 1117024657037197376) (lf 14295908500) (lf 14295908500)) (node (lf 893021) (lf 666609715228344332) (lf 893021) (lf 893021))) (node (node (lf 221195) (lf 131950455947350) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 1117009263874179116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 9150566957436944203852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 1044916484389994516) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 1026904284635660312) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 9372063010803357253738) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 1044936278955327514) (lf 3359067) (lf 3359067))) (node (node (lf 4228128799) (lf 14630469696) (lf 4228128799) (lf 4228128799)) (node (lf 114362968260748) (lf 1053962166686400570) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129454063665) (lf 792708304429383688) (lf 62129454063665) (lf 62129454063665)) (node (lf 1105931) (lf 1044936280431722544) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1597573) (lf 123154631229498) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 1116992771199516716) (lf 4228243499) (lf 4228243499)) (node (lf 16644735128) (lf 1053958868151468104) (lf 16644735128) (lf 16644735128)) (node (lf 3350935) (lf 7674539165976971395084) (lf 3350935) (lf 3350935))) (node (node (lf 647185) (lf 1080992562758418538) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 1053967664244621356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 1117009263874195540) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 936830091722784788) (lf 3359035) (lf 3359035))) (node (node (lf 84023517438318590189256710) (lf 9150666008041444212760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 108859906113568) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 114361557975072) (lf 3424613) (lf 3424613))) (node (node (lf 6509830169) (lf 16107044936) (lf 6509830169) (lf 6509830169)) (node (lf 1695947) (lf 1144040757645852730) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 747672309497905160) (lf 974899) (lf 974899)) (node (lf 1080947482513244184) (lf 999907981276201030) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 4630618117) (lf 126453166161984) (lf 4630618117) (lf 4630618117)) (node (lf 11216124835161333678096) (lf 5771886636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410617757850) (lf 1117012562409111624) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7305676342096147333132) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 128653061865496) (lf 1433759) (lf 1433759)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304034852) (lf 1117015860944044118) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 6494019608349008805910) (lf 3195205) (lf 3195205))) (node (node (lf 1261025489527668744) (lf 17046683692) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 44535120437257) (lf 123151745286202) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 630578716770140168) (lf 7584194661) (lf 7584194661)) (node (lf 3539313) (lf 7010528450110397169700) (lf 3539313) (lf 3539313))) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573325) (lf 139646433034304) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 101164197117960) (lf 2023543) (lf 2023543)) (node (lf 13691347020) (lf 1044949469739221060) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1237127) (lf 954875280517398604) (lf 1237127) (lf 1237127)) (node (lf 12416606357) (lf 131948912115756) (lf 12416606357) (lf 12416606357)) (node (lf 105784551419033653416149022) (lf 1117021358502264904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 675621312529612820) (lf 3244315) (lf 3244315))) (node (node (lf 11879456909) (lf 83567716024344) (lf 11879456909) (lf 11879456909)) (node (lf 139650796011678) (lf 1144014369366474806) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257863) (lf 9150666044325327929434) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 8191246163922941165590) (lf 3490125) (lf 3490125))) (node (node (lf 119857371897994) (lf 589882) (lf 119857371897994) (lf 119857371897994)) (node (lf 129207314768067) (lf 1026932871938015290) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772475599) (lf 666607516205088776) (lf 15772475599) (lf 15772475599)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 131956025983066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839151171) (lf 139646433148992) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 7453376393276635529224) (lf 16577781943) (lf 16577781943)) (lf 16107266160)))) (node (node (node (node (lf 548871) (lf 918834388870463542) (lf 548871) (lf 548871)) (node (lf 59926672416811) (lf 136355548954736) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232641372183) (lf 981896874993221704) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884832141374) (lf 8191020978444014092300) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269899) (lf 1026940571136852058) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 128649974693932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 9371954907919625748556) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 792714902841458708) (lf 3375405) (lf 3375405))) (node (node (lf 5704458261) (lf 1116976278525247512) (lf 5704458261) (lf 5704458261)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 1044909888595886088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490139) (lf 8560199061995336056858) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 15704342592) (lf 6375596059) (lf 6375596059)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 891787497707929608) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 83572212203544) (lf 1044931877553078320) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 1204363) (lf 131950724382778) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 112155286781996) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 119852807929928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 76970377609228) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 10200907800) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 1117019159478976556) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 8634085149367948017748) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 8191246162823429537812) (lf 3506491) (lf 3506491))) (node (node (lf 100615985504407) (lf 524332) (lf 100615985504407) (lf 100615985504407)) (node (lf 113263053914246) (lf 9371972910223507357750) (lf 113263053914246) (lf 113263053914246)) (node (lf 13355992207901063921738) (lf 855780694075883568) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3457383) (lf 999903577189629984) (lf 3457383) (lf 3457383))) (node (node (lf 1335331) (lf 13690912844) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1144046255204073530) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987)) (node (lf 12214919222) (lf 891817184522174526) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 10000343173) (lf 112159246352456) (lf 10000343173) (lf 10000343173)) (node (lf 131953275027600) (lf 128649974513708) (lf 131953275027600) (lf 131953275027600)) (node (lf 761947) (lf 1080987063388209224) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 7010555458514021908492) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 83567179038744) (lf 1187857) (lf 1187857)) (node (lf 35738356211743) (lf 1116992771199549494) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369781412) (lf 1080992560946430038) (lf 15369781412) (lf 15369781412)) (node (lf 3227975) (lf 891813891356016662) (lf 3227975) (lf 3227975))) (node (node (lf 12416393367) (lf 112162400469046) (lf 12416393367) (lf 12416393367)) (node (lf 12101532530700077006856) (lf 112155286896698) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315693613) (lf 6493884492663606050824) (lf 7315693613) (lf 7315693613)) (node (lf 3473779) (lf 8560081973902582349860) (lf 3473779) (lf 3473779))) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (node (lf 123709085556881) (lf 1053954470104891456) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 1044936277747367944) (lf 8121147447) (lf 8121147447)) (node (lf 704523) (lf 8560289158177139441734) (lf 704523) (lf 704523)))) (node (node (node (lf 40133852274697) (lf 1026932874555457612) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515685) (lf 981896874993221676) (lf 1515685) (lf 1515685)) (node (lf 140202833862875) (lf 8043735291414593568844) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 6272586620770541846548) (lf 3391773) (lf 3391773))) (node (node (lf 14027202705) (lf 1116976278525132824) (lf 14027202705) (lf 14027202705)) (node (lf 35738356162593) (lf 981884780365283382) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 9371972933313251541088) (lf 15504007367) (lf 15504007367)) (node (lf 3293521) (lf 101165404782618) (lf 3293521) (lf 3293521))) (node (node (lf 2214813709) (lf 14630469690) (lf 2214813709) (lf 2214813709)) (node (lf 8634058124478159274122) (lf 1144026463994478650) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114652879) (lf 8559955857719852957704) (lf 17114652879) (lf 17114652879)) (node (lf 3441021) (lf 7674737338654227218470) (lf 3441021) (lf 3441021))) (node (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1144034160575987776) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 8560199052099731406856) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 17046790270)))) (node (node (node (node (lf 286739) (lf 1008906381149601846) (lf 286739) (lf 286739)) (node (lf 11068532859376786292748) (lf 100059853537324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104419007622332438) (lf 1053954470104891464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783935) (lf 7453160222693544607756) (lf 17114783935) (lf 17114783935))) (node (node (lf 42334217707533) (lf 1035951068926492768) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642841239) (lf 1026940568519524396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 9371972922318135263308) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 891813891221798932) (lf 3244337) (lf 3244337))) (node (node (lf 14295441557) (lf 9150539907251877609496) (lf 14295441557) (lf 14295441557)) (node (lf 97926090784102505085681668) (lf 1116992771199778870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 76974068596748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 936839987327189024) (lf 3375457) (lf 3375457))) (node (node (lf 10671579287) (lf 13690830920) (lf 10671579287) (lf 10671579287)) (node (lf 6375989323) (lf 1144037459110920250) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 1044909887320227848) (lf 16174948529) (lf 16174948529)) (node (lf 918817896196046872) (lf 936853188446388286) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 1597587) (lf 9060286528) (lf 1597587) (lf 1597587)) (node (lf 1433771) (lf 125351036928044) (lf 1433771) (lf 1433771)) (node (lf 104576584816600607743361050) (lf 131948912230472) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 828752500785184780) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 10201137176) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 1117024657037197356) (lf 34638576115755) (lf 34638576115755)) (node (lf 59930430972003) (lf 8634112170965712289876) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 747680004065984534) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 704556) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1035941177349128326) (lf 9150666024534118629430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442795) (lf 127555697860712) (lf 15772442795) (lf 15772442795)) (node (lf 3441003) (lf 122052099473440) (lf 3441003) (lf 3441003))) (node (node (lf 3422871587) (lf 128656551526476) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192781) (lf 5771952192) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 828759097586614280) (lf 2023603) (lf 2023603)) (node (lf 1138746) (lf 7674737351848366751806) (lf 1138746) (lf 1138746)))) (node (node (node (lf 11074183301) (lf 123154362794056) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 112155286896684) (lf 3959873587) (lf 3959873587)) (node (lf 6241820749) (lf 1053967664244621384) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927))) (node (node (lf 5435957261) (lf 1026904284635430936) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705591) (lf 954863182198341686) (lf 69823216705591) (lf 69823216705591)) (node (lf 56631493189671) (lf 8412724223781565628506) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408201) (lf 7305766419586253045782) (lf 3408201) (lf 3408201))) (node (node (lf 828746454143238280) (lf 123157516910646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99739700883462732043010058) (lf 125351037042746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175161551) (lf 8190984947447971807240) (lf 16175161551) (lf 16175161551)) (node (lf 3375481) (lf 8191210142822503530532) (lf 3375481) (lf 3375481))) (node (node (lf 15369281669) (lf 15435874390) (lf 15369281669) (lf 15369281669)) (node (lf 1008921229322190992) (lf 116554004594752) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679)) (lf 15033491552))) (node (node (node (lf 9740205143286557491204) (lf 1144026464867303500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101167016476820) (lf 1080976068271767596) (lf 101167016476820) (lf 101167016476820)) (node (lf 140202699612319) (lf 8855392030659290234956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 1026904284635594776) (lf 1812127763) (lf 1812127763)) (node (lf 175926222913568) (lf 1080963973643829302) (lf 175926222913568) (lf 175926222913568)) (node (lf 15503777959) (lf 9150621013826612281444) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 909811792090497050) (lf 3424597) (lf 3424597))) (node (node (lf 6241394709) (lf 15704342586) (lf 6241394709) (lf 6241394709)) (node (lf 42336231399437) (lf 1117009263874179130) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992568866095278) (lf 7305586267904576503816) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 3359103) (lf 8560081977201117233194) (lf 3359103) (lf 3359103))) (node (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1053967664244621376) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 5682263784414951669772) (lf 16712130745) (lf 16712130745)) (lf 9328721964)))) (node (node (node (node (lf 1106053) (lf 9328656442) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 1008906378532012076) (lf 3288719403) (lf 3288719403)) (node (lf 16711950489) (lf 981901273039798344) (lf 16711950489) (lf 16711950489)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 918813498284261508) (lf 1080989264223535204) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968320663) (lf 1026943867054456876) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181459523) (lf 9371999943915899535436) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 7305766418486741418004) (lf 3359031) (lf 3359031))) (node (node (lf 30238650343447) (lf 8412724187497681911832) (lf 30238650343447) (lf 30238650343447)) (node (lf 47834058006599) (lf 9371927874227233570870) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582820) (lf 96765278027808) (lf 131957033582820) (lf 131957033582820)) (node (lf 3514795) (lf 104465953177632) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 15033172040) (lf 14966579351) (lf 14966579351)) (node (lf 14966989007) (lf 1117018059967332410) (lf 14966989007) (lf 14966989007)) (node (lf 958563) (lf 7674584199774221926408) (lf 958563) (lf 958563)) (node (lf 1026904286984699928) (lf 114361557975108) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1409359877) (lf 119856096297024) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 139646432919596) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 1026940568519524424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 747674508521160716) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 119856968712216) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909018) (lf 918834384642457654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731139018789) (lf 1026940568519524438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 891795194289324054) (lf 3473729) (lf 3473729))) (node (node (lf 18143619768341) (lf 15435874348) (lf 18143619768341) (lf 18143619768341)) (node (lf 57729796874311) (lf 112155286831162) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194667) (lf 1044943973456347206) (lf 7584194667) (lf 7584194667)) (node (lf 3441009) (lf 1044943972181000224) (lf 3441009) (lf 3441009))) (node (node (lf 12013838499) (lf 14227783764) (lf 12013838499) (lf 12013838499)) (node (lf 101553310987325458780586000) (lf 126450682888256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 7674638242969750470664) (lf 135255098540210) (lf 135255098540210)) (node (lf 589831) (lf 936857579513495620) (lf 589831) (lf 589831)))) (node (node (node (lf 188423) (lf 131950724382792) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 123151745351724) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1053968763756265544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 1044936278015803404) (lf 3424537) (lf 3424537))) (node (node (lf 3288604689) (lf 819738699897421848) (lf 3288604689) (lf 3288604689)) (node (lf 140200551833775) (lf 1026920777310011446) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214755541699262988326) (lf 9150612001129799385178) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 936831191234412566) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897410068490) (lf 131953610063926) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 120410282221763) (lf 139646433034298) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175128751) (lf 666607513789169672) (lf 16175128751) (lf 16175128751)) (node (lf 3473785) (lf 101166210383910) (lf 3473785) (lf 3473785))) (node (node (lf 10846928735012479320070) (lf 17046683734) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 1117009263874179136) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 909801896486141960) (lf 16712130791) (lf 16712130791)) (lf 15436144742))) (node (node (node (lf 83572078723204) (lf 1026937272601968724) (lf 83572078723204) (lf 83572078723204)) (node (lf 34638307581975) (lf 1008922871206674476) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918371161129118) (lf 1117004865827684428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 855765297221861396) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 954846689523990552) (lf 14161191059) (lf 14161191059)) (node (lf 5033746499) (lf 8043699250522946633782) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 9372063007504822370404) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 7010528444612839030810) (lf 3359063) (lf 3359063))) (node (node (lf 1279072873855746060) (lf 589888) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 100344827939109294114897932) (lf 139646433148986) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 828747002958528520) (lf 1974385) (lf 1974385)) (node (lf 3473791) (lf 855785096081817648) (lf 3473791) (lf 3473791))) (node (node (lf 90068884532267569981440010) (lf 136354743648356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308438262509879316) (lf 1053968763756265536) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007723) (lf 6272559594774731063308) (lf 1007723) (lf 1007723)) (lf 125353654517804))))) (node (node (node (node (node (lf 155653) (lf 139647305891884) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 139653412798566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232641470535) (lf 1144050653250650176) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711434936395595868) (lf 7305577262904345001996) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 352267) (lf 136348502523990) (lf 352267) (lf 352267)) (node (lf 105015777091763) (lf 119852807929900) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332555735073) (lf 8412724216084984234060) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162411) (lf 828753600833699860) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 1035911484024619032) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 9372063014101892137072) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 8191210137324945391642) (lf 3391835) (lf 3391835))) (node (node (lf 6375612447) (lf 15033172032) (lf 6375612447) (lf 6375612447)) (node (lf 13758972044) (lf 1080983764853276730) (lf 13758972044) (lf 13758972044)) (node (lf 1657386792527921232) (lf 101164196823048) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 9060401163) (lf 855780690787549232) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1204359) (lf 125353654517818) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 1144014369366392876) (lf 4228243495) (lf 4228243495)) (node (lf 16644833432) (lf 1080980466318344264) (lf 16644833432) (lf 16644833432)) (node (lf 3449251) (lf 765688905285763084) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 1117021359777448042) (lf 385055) (lf 385055)) (node (lf 9076653869361651826838) (lf 1080989262411497516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772475619) (lf 8265123246295321624660) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 999880487445495828) (lf 3391803) (lf 3391803))) (node (node (lf 84023517546408279848181766) (lf 9372062965723380514840) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 98531217821732469624815622) (lf 8634103147273783115830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930565173291) (lf 101166210834470) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 122058139484192) (lf 3457381) (lf 3457381))) (node (node (lf 6510092321) (lf 16643981384) (lf 6510092321) (lf 6510092321)) (node (lf 14966972615) (lf 1117021358502264890) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 7305658325498614562824) (lf 1007715) (lf 1007715)) (node (lf 1116976279532273688) (lf 1044943977549987910) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630683653) (lf 128652189450304) (lf 4630683653) (lf 4630683653)) (node (lf 11879694480) (lf 123151745286188) (lf 11879694480) (lf 11879694480)) (node (lf 6510321755) (lf 1144034160575987784) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 7453250294686092181516) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 131951596797976) (lf 1695903) (lf 1695903)) (node (lf 35738356244527) (lf 1026920777309962294) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425509) (lf 1117018059967332438) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 8560054944608236683286) (lf 3227973) (lf 3227973))) (node (node (lf 10268893333) (lf 12214288438) (lf 10268893333) (lf 10268893333)) (node (lf 57729259970569) (lf 125351036977210) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 6051162634893771505672) (lf 7584194637) (lf 7584194637)) (node (lf 3359091) (lf 8560054952304818077732) (lf 3359091) (lf 3359091))) (node (node (lf 12013887651) (lf 128657088397396) (lf 12013887651) (lf 12013887651)) (node (lf 132505178595533) (lf 954875276826345536) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079)) (node (lf 14228185172) (lf 1044957166320730180) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1368199) (lf 981896878281670732) (lf 1368199) (lf 1368199)) (node (lf 1466533) (lf 136347495497772) (lf 1466533) (lf 1466533)) (node (lf 105785658228184424664121374) (lf 1117024657037197384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 7305586274501646270484) (lf 3277083) (lf 3277083))) (node (node (lf 14026940557) (lf 918817891968040984) (lf 14026940557) (lf 14026940557)) (node (lf 139650795946142) (lf 918834384642572342) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257831) (lf 9372026973210245202010) (lf 15638257831) (lf 15638257831)) (node (lf 3178833) (lf 8560181045397803286550) (lf 3178833) (lf 3178833))) (node (node (lf 119857170497674) (lf 13690830906) (lf 119857170497674) (lf 119857170497674)) (node (lf 8043708269824413548682) (lf 1053954470104891450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772475567) (lf 7305577260705321746440) (lf 15772475567) (lf 15772475567)) (node (lf 3375485) (lf 1044936279760633894) (lf 3375485) (lf 3375485))) (node (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 1008926169741606976) (lf 5839151123) (lf 5839151123)) (node (lf 1144050661371723958) (lf 7674737322161552801800) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 16644104312)))) (node (node (node (node (lf 155659) (lf 954863185621057590) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 139654083887216) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426780905495) (lf 1008918473160097864) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902398014) (lf 8559955859918876213260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400971) (lf 1053962168901124186) (lf 1400971) (lf 1400971)) (node (lf 135802505339063) (lf 131948912230444) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401323032608) (lf 8634103159368411021388) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 7305703368091958116372) (lf 3457325) (lf 3457325))) (node (node (lf 10268876947) (lf 1143997876692123672) (lf 10268876947) (lf 10268876947)) (node (lf 55531042054213) (lf 1008906378532274230) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196226605860044872) (lf 666609718516678668) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277151) (lf 999889283538255904) (lf 3277151) (lf 3277151))) (node (node (lf 4228112407) (lf 16107044928) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 1053965465221333050) (lf 5436465223) (lf 5436465223)) (node (lf 13577312604388730732592) (lf 909801896485847048) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 83572212318232) (lf 8560181059691454447664) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1335435) (lf 136348770959418) (lf 1335435) (lf 1335435)) (node (lf 1450159) (lf 116553870164012) (lf 1450159) (lf 1450159)) (node (lf 50033349713947) (lf 123151745466440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 891789696731185164) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 100065759117336) (lf 1187979) (lf 1187979)) (node (lf 136901614297241) (lf 1080992560946429996) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442787) (lf 9150593983432754987092) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 8560181044298291658772) (lf 3522875) (lf 3522875))) (node (node (lf 100615985488019) (lf 589868) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035941177349128326) (lf 8855473083357955145782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992207901063921706) (lf 936845487368699952) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3178857) (lf 1044939574134423584) (lf 3178857) (lf 3178857))) (node (node (lf 2617548835) (lf 119860458373196) (lf 2617548835) (lf 2617548835)) (node (lf 53331750412361) (lf 1144050653250650170) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 8560036922513145774088) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 12214255627) (lf 936853181466968126) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 11074084997) (lf 112159514787912) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027600) (lf 131948912050220) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321749) (lf 1117015860944044104) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 792710504794947596) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 83567715909656) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956087) (lf 1144014369366425654) (lf 69823350956087) (lf 69823350956087)) (node (lf 15571132580) (lf 1117024657037197398) (lf 15571132580) (lf 15571132580)) (node (lf 3260743) (lf 936849887629803542) (lf 3260743) (lf 3260743))) (node (node (lf 10268876937) (lf 116560447045686) (lf 10268876937) (lf 10268876937)) (node (lf 1663051) (lf 116553870278714) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 828739306377019400) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 855785095276511268) (lf 3506547) (lf 3506547))) (node (node (lf 1315075282931302404) (lf 14630469718) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 132505178579089) (lf 1080976068271767616) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 855758700554993672) (lf 8523800679) (lf 8523800679)) (lf 1138774))) (node (node (node (lf 9739988966106397196292) (lf 1053954472319729740) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515669) (lf 1008918473160097836) (lf 1515669) (lf 1515669)) (node (lf 123710025195679) (lf 8265096220299510841420) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 828747003763834900) (lf 3440925) (lf 3440925))) (node (node (lf 936845489248239752) (lf 1143997876692008984) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 175926223028272) (lf 1008906378532159542) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 9150621011627589025888) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 855768595756744730) (lf 3342673) (lf 3342673))) (node (node (lf 6241394715) (lf 15033172026) (lf 6241394715) (lf 6241394715)) (node (lf 1679437) (lf 981901273039798330) (lf 1679437) (lf 1679437)) (node (lf 17114652847) (lf 675614713043927048) (lf 17114652847) (lf 17114652847)) (node (lf 3473789) (lf 828759099868315690) (lf 3473789) (lf 3473789))) (node (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569923) (lf 1026943867054456896) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 8560226073697495678984) (lf 206716307161204) (lf 206716307161204)) (lf 3892674567)))) (node (node (node (node (lf 548883) (lf 1008906381418037302) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 100060390408236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711950549) (lf 1080976068271767624) (lf 16711950549) (lf 16711950549)) (node (lf 17114587327) (lf 693631310576697356) (lf 17114587327) (lf 17114587327))) (node (node (lf 5167751181) (lf 1053965467436007520) (lf 5167751181) (lf 5167751181)) (node (lf 105015642742935) (lf 1053962166686400556) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 9371981929517390020684) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 936849887495585812) (lf 3260721) (lf 3260721))) (node (node (lf 14295408773) (lf 1116976278525362200) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1144014369366655030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 792710508083281932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408225) (lf 101166881308704) (lf 3408225) (lf 3408225))) (node (node (lf 12819095707) (lf 14227767368) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 1035953265466703930) (lf 6375989319) (lf 6375989319)) (node (lf 132506789224625) (lf 6272631650169745866760) (lf 132506789224625) (lf 132506789224625)) (node (lf 83571944112152) (lf 999903583229689918) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1597603) (lf 112159514787904) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 128649974464556) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 136347495612488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7010501415318493364236) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 112160387203096) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 1144050653250650156) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139264581) (lf 9150621005030519259220) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375425) (lf 101165136347158) (lf 3375425) (lf 3375425))) (node (node (lf 819742003801809030) (lf 14630469676) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 122053643190340) (lf 15772246187) (lf 15772246187)) (node (lf 3457387) (lf 127550328700960) (lf 3457387) (lf 3457387))) (node (node (lf 6644097059) (lf 131955086458956) (lf 6644097059) (lf 6644097059)) (node (lf 62128917192777) (lf 119852807815232) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 7010555456314998652936) (lf 1859795) (lf 1859795)) (node (lf 524295) (lf 8560181067388035842110) (lf 524295) (lf 524295)))) (node (node (node (lf 738671712145571973) (lf 123154631229512) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1499315) (lf 116553870278700) (lf 1499315) (lf 1499315)) (node (lf 761941) (lf 1080989262411497544) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 101164465553420) (lf 3277079) (lf 3277079))) (node (node (lf 2214731785) (lf 1116976278525018136) (lf 2214731785) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 100061330014262) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65427854647335) (lf 9150593986731289870426) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 7674701301061115166742) (lf 3490121) (lf 3490121))) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 126450682888250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175161519) (lf 8559919828922833928200) (lf 16175161519) (lf 16175161519)) (node (lf 3408249) (lf 828755801064947750) (lf 3408249) (lf 3408249))) (node (node (lf 125355399856260) (lf 15704342614) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080978823360118928) (lf 981901273039798336) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 8191210127429340741640) (lf 7986798647) (lf 7986798647)) (lf 15033524320))) (node (node (node (lf 9740205143287027277830) (lf 116557292945492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499191) (lf 1117004865827602476) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479630) (lf 9150539935839179931724) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244321) (lf 7674539170375017906196) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 1116976278525181976) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1116992771199664182) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 8855491123045232099428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 936833390257373210) (lf 3473749) (lf 3473749))) (node (node (lf 6241394701) (lf 16107044922) (lf 6241394701) (lf 6241394701)) (node (lf 44535388872717) (lf 1144030862041055290) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262452601006) (lf 8191029983444245594120) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 3383707) (lf 936849888971980842) (lf 3383707) (lf 3383707))) (node (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 1080989262411497536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 666609712812425228) (lf 16712016057) (lf 16712016057)) (lf 9060401196)))) (node (node (node (node (lf 1138821) (lf 9328721978) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 1026920777309929516) (lf 3288719399) (lf 3288719399)) (node (lf 16644833492) (lf 1008922871206674504) (lf 16644833492) (lf 16644833492)) (node (lf 3227907) (lf 693631312992616460) (lf 3227907) (lf 3227907))) (node (node (lf 112159850864778) (lf 1144039659006836836) (lf 112159850864778) (lf 112159850864778)) (node (lf 7010591510958326464662) (lf 1053965465221333036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 9150666036628746534988) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 8191210134026410508308) (lf 3408183) (lf 3408183))) (node (node (lf 47832447000599) (lf 9150593950447406153752) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 12348989472) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 12348588064) (lf 3539297) (lf 3539297))) (node (node (lf 14966841503) (lf 15301640264) (lf 14966841503) (lf 14966841503)) (node (lf 1712335) (lf 1144039658134208570) (lf 1712335) (lf 1712335)) (node (lf 1007735) (lf 6494001586253917896712) (lf 1007735) (lf 1007735)) (node (lf 1035911486239457304) (lf 122058139484228) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 2483101701) (lf 123154631229504) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 4832362540) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244874) (lf 1035947767908483144) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 6494019602851450667020) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957843482) (lf 954863182198292534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076773038304280644) (lf 1080983764853276758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 999881586956828694) (lf 3506497) (lf 3506497))) (node (node (lf 13745439023113) (lf 15704342572) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 116553870213178) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 5460866824533992112136) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 1044957166320730144) (lf 3457393) (lf 3457393))) (node (node (lf 15235063971) (lf 119860995244116) (lf 15235063971) (lf 15235063971)) (node (lf 101553901283135817486237712) (lf 128649974579264) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991349) (lf 8191147077034557440008) (lf 991349) (lf 991349)) (node (lf 1105992) (lf 999907975236206660) (lf 1105992) (lf 1105992)))) (node (node (node (lf 319495) (lf 136348770959432) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 125351037042732) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1080990361923141704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 855760899578249228) (lf 3490073) (lf 3490073))) (node (node (lf 5436088337) (lf 9150404799263056248856) (lf 5436088337) (lf 5436088337)) (node (lf 140200551833759) (lf 1035927976698970166) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257891) (lf 9150621008329054142554) (lf 15638257891) (lf 15638257891)) (node (lf 3342667) (lf 999881586957123606) (lf 3342667) (lf 3342667))) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (node (lf 129206375243971) (lf 954875276826345530) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114734799) (lf 6124985639985762959368) (lf 17114734799) (lf 17114734799)) (node (lf 3506553) (lf 891813892429758502) (lf 3506553) (lf 3506553))) (node (node (lf 10847144907794593103878) (lf 123159932829786) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 1144030862041055296) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 936823494653018120) (lf 16712130743) (lf 16712130743)) (lf 15435874315))) (node (node (node (lf 83572548509830) (lf 1080980468130512980) (lf 83572548509830) (lf 83572548509830)) (node (lf 65425170161703) (lf 1026937269984591916) (lf 65425170161703) (lf 65425170161703)) (node (lf 1144037465621381278) (lf 1144026463994560588) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211559) (lf 81368424120340) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 83568655663128) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 8486421108292781178934) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 9150639029324633423974) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 8560081968405024210970) (lf 3408215) (lf 3408215))) (node (node (lf 1302559) (lf 13690830912) (lf 1302559) (lf 1302559)) (node (lf 114912724082829) (lf 1008926169741606970) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722695761) (lf 693629113969360904) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506559) (lf 101166881472560) (lf 3506559) (lf 3506559))) (node (node (lf 95668988559498) (lf 139653278580836) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726246480931749908) (lf 1117019159478976576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 6493920523659648335884) (lf 1007707) (lf 1007707)) (lf 126453166161964))))) (node (node (node (node (node (lf 286725) (lf 100064618348598) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 131957099724906) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 954875276826345544) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089087) (lf 7453151215494289850380) (lf 2089087) (lf 2089087))) (node (node (lf 614411) (lf 139647037456470) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 123151745466412) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348688) (lf 8634085144969901506636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 747678906567671828) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 1053925882802536472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1017928978064261315) (lf 8486457137089800208438) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 62129454227529) (lf 909801899371872264) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 8560145018799807512602) (lf 3440987) (lf 3440987))) (node (node (lf 2080595991) (lf 15301640256) (lf 2080595991) (lf 2080595991)) (node (lf 13960323212) (lf 1117012562409111610) (lf 13960323212) (lf 13960323212)) (node (lf 1657386792527921200) (lf 855758700152094728) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 10201653272) (lf 936845484885573680) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1335431) (lf 126453166161978) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 4295442476) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 1117009263874179144) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 101164465258508) (lf 3482023) (lf 3482023))) (node (node (lf 647199) (lf 1144042957541720170) (lf 647199) (lf 647199)) (node (lf 9076653868811560468630) (lf 1117018059967332396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 8855419056655101018196) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 1044916484390289428) (lf 3440955) (lf 3440955))) (node (node (lf 84023517546408279781031942) (lf 12214255660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821735768226848774) (lf 8855464076158700388406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 792727000757698602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 127555697704992) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293657) (lf 17046683720) (lf 53330676293657) (lf 53330676293657)) (node (lf 1695943) (lf 1144042956669141050) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 7453232278088559411208) (lf 1007699) (lf 1007699)) (node (lf 1143997877296545816) (lf 999913478834339920) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 4630814725) (lf 131950724382784) (lf 4630814725) (lf 4630814725)) (node (lf 16107577518) (lf 125351036977196) (lf 16107577518) (lf 16107577518)) (node (lf 6241869909) (lf 1026943867054456904) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8560054939110678544396) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 136349643374616) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 1035927976698921014) (lf 69823350956091) (lf 69823350956091)) (node (lf 15571132642) (lf 1144039658134208598) (lf 15571132642) (lf 15571132642)) (node (lf 3162439) (lf 855785094336987158) (lf 3162439) (lf 3162439))) (node (node (lf 101715094462601) (lf 12214337590) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729796874249) (lf 126450682822714) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 6124949611188743929864) (lf 7584194605) (lf 7584194605)) (node (lf 3391859) (lf 828759099465662500) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 131955623329876) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353743) (lf 981896874993221696) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 936849886690279432) (lf 8121147495) (lf 8121147495)) (node (lf 14228217940) (lf 8191291226307494019142) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1630343) (lf 1008918476045942860) (lf 1630343) (lf 1630343)) (node (lf 1466517) (lf 954875276826345516) (lf 1466517) (lf 1466517)) (node (lf 105785658228184424395685918) (lf 1144046255204073544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 8559964871516177481748) (lf 3293467) (lf 3293467))) (node (node (lf 11879456905) (lf 1026904284635545624) (lf 11879456905) (lf 11879456905)) (node (lf 1144019320927797406) (lf 954863182198407222) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805324288199) (lf 8855464099248444571744) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 8560289131788860375062) (lf 3211601) (lf 3211601))) (node (node (lf 981871590588432522) (lf 14227767354) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8634004080183119200394) (lf 1080976068271767610) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114685647) (lf 7674512142180183867400) (lf 17114685647) (lf 17114685647)) (node (lf 3391869) (lf 936839987327434790) (lf 3391869) (lf 3391869))) (node (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 1026940568519524416) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929)) (lf 16644137080)))) (node (node (node (node (lf 286731) (lf 100064618528822) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 1026932871938015304) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884831944766) (lf 675616912067182604) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 136347495612460) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321425) (lf 8855464088253328293964) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 855785094202769428) (lf 3178801) (lf 3178801))) (node (node (lf 14295408787) (lf 8412634115505134338072) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 1026920777310191670) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 666609718919331852) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 101166210138144) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 16643981376) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 1080987063388209210) (lf 6376005711) (lf 6376005711)) (node (lf 16175145169) (lf 936823494652723208) (lf 16175145169) (lf 16175145169)) (node (lf 83571943997464) (lf 104465953226814) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1597579) (lf 139647305891898) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 119852807700524) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 125351037157448) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 909804095509102604) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 10201022488) (lf 1187975) (lf 1187975)) (node (lf 16711622809) (lf 1117021358502264876) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 8634103163766457532500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277119) (lf 7674755343157132083220) (lf 3277119) (lf 3277119))) (node (node (lf 6715326495144419672198) (lf 13690830892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 126457193447558) (lf 9150620988537844842550) (lf 126457193447558) (lf 126457193447558)) (node (lf 109412288167125515646877738) (lf 1044931878828441648) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 108856349327392) (lf 3359083) (lf 3359083))) (node (node (lf 2885984291) (lf 123158993305676) (lf 2885984291) (lf 2885984291)) (node (lf 53331750395977) (lf 112155286896704) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651)) (node (lf 12214951990) (lf 999903577189679166) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 10000375941) (lf 9060401224) (lf 10000375941) (lf 10000375941)) (node (lf 16107577488) (lf 136347495432236) (lf 16107577488) (lf 16107577488)) (node (lf 6510321741) (lf 1144037459110920264) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 7674638245168773726220) (lf 3162391) (lf 3162391))) (node (node (lf 2214731789) (lf 918817891967926296) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956079) (lf 100060390490166) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 1144046255204073558) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 999900282413105174) (lf 3293511) (lf 3293511))) (node (node (lf 12416393365) (lf 12214517814) (lf 12416393365) (lf 12416393365)) (node (lf 58829174317131) (lf 119852807815226) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175161575) (lf 630578719186059272) (lf 16175161575) (lf 16175161575)) (node (lf 3539315) (lf 936849888569327652) (lf 3539315) (lf 3539315))) (node (node (lf 10773348923200854310916) (lf 15033172054) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353681) (lf 1117004865827602496) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800663) (lf 7305766411889671651336) (lf 8523800663) (lf 8523800663)) (lf 14630838362))) (node (node (node (lf 79791760533807327459983364) (lf 1080976070084001868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491669) (lf 1026932871938015276) (lf 12416491669) (lf 12416491669)) (node (lf 140202833862863) (lf 8412670172889455689804) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 7010456383720266088468) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 83567716073496) (lf 1204243) (lf 1204243)) (node (lf 175926223028256) (lf 1026920777310076982) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 9150666047623862812768) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 84666959003674) (lf 3375445) (lf 3375445))) (node (node (lf 1812111373) (lf 15301640250) (lf 1812111373) (lf 1812111373)) (node (lf 44535388921925) (lf 1008922871206674490) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262452797646) (lf 828744803935240200) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 3506557) (lf 7010555475006696325162) (lf 3506557) (lf 3506557))) (node (node (lf 1035927981531652230) (lf 131956428636256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 1117015860944044096) (lf 14698569875) (lf 14698569875)) (node (lf 206716307144808) (lf 8560289124092278980616) (lf 206716307144808) (lf 206716307144808)) (lf 9328607276)))) (node (node (node (node (lf 548899) (lf 1035927978913873974) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 918834384642424876) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101239449) (lf 1117004865827602504) (lf 15101239449) (lf 15101239449)) (node (lf 140204243140798) (lf 6272586616372495335436) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 81000834017446539126980612) (lf 1080987065200279648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 1080983764853276716) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 8855491109851092566092) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 1044936278552674324) (lf 3309873) (lf 3309873))) (node (node (lf 954846693886673028) (lf 8265123213309972791320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630279) (lf 8412697182392592056374) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 792710508485935116) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440993) (lf 96761587040288) (lf 3440993) (lf 3440993))) (node (node (lf 14966579355) (lf 704584) (lf 14966579355) (lf 14966579355)) (node (lf 14027448523) (lf 1053967664244621370) (lf 14027448523) (lf 14027448523)) (node (lf 132506722107568) (lf 6493992579054663139336) (lf 132506722107568) (lf 132506722107568)) (node (lf 981868290710913048) (lf 1044939579503476798) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433767) (lf 131948912001068) (lf 1433767) (lf 1433767)) (node (lf 122610245066907) (lf 139646433149000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8560027917512914272268) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 116558433779736) (lf 1302667) (lf 1302667)) (node (lf 32439015923739) (lf 100059853570102) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930162520133) (lf 9150639019429028773972) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408193) (lf 855766396733489174) (lf 3408193) (lf 3408193))) (node (node (lf 819742003734659206) (lf 15033172012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729259987013) (lf 9372062982216054931510) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 122054045843524) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 936857579513495584) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 136353133035596) (lf 11208532131) (lf 11208532131)) (node (lf 53331750363153) (lf 123151745351744) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 792708305771692040) (lf 1859763) (lf 1859763)) (node (lf 1105984) (lf 8560226103384309628990) (lf 1105984) (lf 1105984)))) (node (node (node (lf 1105927) (lf 125353386082376) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 5771952172) (lf 1466531) (lf 1466531)) (node (lf 761933) (lf 1117018059967332424) (lf 761933) (lf 761933)) (node (lf 3293463) (lf 891813890684928012) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 819738698957897752) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 981884780365217846) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400238713586335814) (lf 9371954915616207143002) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3162443) (lf 8191210135125922136086) (lf 3162443) (lf 3162443))) (node (node (lf 6107389979) (lf 126456051843126) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 131948912115770) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114734823) (lf 5534689829625983565832) (lf 17114734823) (lf 17114734823)) (node (lf 3424633) (lf 828759099599880230) (lf 3424633) (lf 3424633))) (node (node (lf 1368103) (lf 16107044950) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 1008922871206674496) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 8560145008904202862600) (lf 7986667575) (lf 7986667575)) (lf 15301927012))) (node (node (node (lf 684626317392527492) (lf 1008922874092453972) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307680295) (lf 1144026463994478636) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008928926708908190) (lf 9371900864724097204300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 765693303332274196) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 1143997876692058136) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 1144014369366540342) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 9150639028225121796196) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133))) (node (node (lf 1279072873855795220) (lf 16643981370) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 100344827939109294114947140) (lf 131948912230458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262184165550) (lf 8559964864919107715080) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 3408255) (lf 855777392252665898) (lf 3408255) (lf 3408255))) (node (node (lf 90067113590792198824411146) (lf 128658162139236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995510293) (lf 1117018059967332416) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708339384) (lf 6051198665889813790732) (lf 136905708339384) (lf 136905708339384)) (lf 119856096297004)))) (node (node (node (node (lf 1204357) (lf 112159514787898) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 1053942375476805676) (lf 4228259887) (lf 4228259887)) (node (lf 15034122392) (lf 1026937269984591944) (lf 15034122392) (lf 15034122392)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 112159649513604) (lf 1144040758250029158) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 1080987063388209196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 9372062994310682837068) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 8560145015501272629268) (lf 3424567) (lf 3424567))) (node (node (lf 47832447049751) (lf 9150611964845915668504) (lf 47832447049751) (lf 47832447049751)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549880550) (lf 12349038624) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375461) (lf 108863999754272) (lf 3375461) (lf 3375461))) (node (node (lf 999903581552459926) (lf 15435874376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893198023) (lf 1080990361923141690) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 828753600028393480) (lf 974947) (lf 974947)) (node (lf 1053925884748972056) (lf 127555697705028) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 4630585349) (lf 125353654517824) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 112155286831148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244826) (lf 1053962166686400584) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 828755799320117260) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (node (lf 11585104749883086422042) (lf 100061329965110) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 1117012562409111638) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 1044917583901622294) (lf 3522881) (lf 3522881))) (node (node (lf 18143619768329) (lf 16107044908) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259986953) (lf 5771886650) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 5534653800828964536328) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023))) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 101553901350691461298487312) (lf 131948912115776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958565) (lf 8560081958509419560968) (lf 958565) (lf 958565)) (node (lf 589835) (lf 1044943972181000260) (lf 589835) (lf 589835)))) (node (node (node (lf 581639) (lf 139647037456456) (lf 581639) (lf 581639)) (node (lf 1515699) (lf 126450682888236) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 1117019159478976584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 1044912086343778316) (lf 3162395) (lf 3162395))) (node (node (lf 5436219409) (lf 9371765728147973521432) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 1080963973643763766) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108608643239) (lf 9150639022727563657306) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391821) (lf 1044917583901917206) (lf 3391821) (lf 3391821))) (node (node (lf 86871821664394) (lf 139650191573046) (lf 86871821664394) (lf 86871821664394)) (node (lf 129207314784459) (lf 981896874993221690) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114734767) (lf 6493920521460625080328) (lf 17114734767) (lf 17114734767)) (node (lf 3539321) (lf 909828290939273254) (lf 3539321) (lf 3539321))) (node (node (lf 10847144912192639614982) (lf 125358956118106) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 123151745466432) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 999873890375729160) (lf 17114783975) (lf 17114783975)) (lf 15436177510))) (node (node (node (lf 1138699) (lf 119855827861590) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 1053958868151468076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144036915530023070) (lf 8412697194487219961932) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227943) (lf 891794094777696276) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 981868287690866712) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424599) (lf 891813891624452122) (lf 3424599) (lf 3424599))) (node (node (lf 2214846491) (lf 14227767360) (lf 2214846491) (lf 2214846491)) (node (lf 13960323274) (lf 1026940568519524410) (lf 13960323274) (lf 13960323274)) (node (lf 62129722695729) (lf 7305604282303086018568) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539327) (lf 891813893100847152) (lf 3539327) (lf 3539327))) (node (node (lf 1053937981793255562) (lf 128658296356966) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509764628) (lf 1144040757645852736) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007675) (lf 828743704692031500) (lf 1007675) (lf 1007675)) (lf 128652189450284))))))
set_option maxRecDepth 524288 in
private def p31457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x262387c21f01b60bac11f4687a10e1a1a199c06706651ac632b86838e1e1ac2333c6670d051b7635986dc8cbf1d8432f51038116065c87f51018252041a839c1b703a9192683981fa84030234100442d885a10a47f940ab8c9202aa87fc0eb21fb0e6c06450fb925624a41638942a1f3021484f50f78d8e18ba3a1c7430d821afc179507da0fa02aa831c22120c543d622b8ff2a10703ac84146d98ec61b62841c08d044e03221b4c08f06d1190e02c80ab0c861d843178071000e4192365c0ab2106048a323c0ab0c86191c3b087510c5e1b2c0378009064143ce14a82e886d7023c1b550f180ca08a406450ef86860eea873c1890106439a876c481078143ae1cd847ea1d309ec00950e781e609ec84f50e38716016417d90e2a1cb0164871c33d0645187e06b839509a2187a86fd0df0155438637283bca1bf191c31980708c9b193405550dd80b204fc0914fff89063ffa86dc6330dd1187e19f80590c3d436632180aaa0cb41940ee47478ed21d1c2d650d7858e251286ac059007a01b2869c6330d25434609f80d5043a004a867c2a90541433602c803f068a01ba845c2eb048541be24183c08027016432b870f0d06076c009800720dd195e02c86370cae422a83ed07d03c1432e1638ac08d5f1cdc35750c98b2a0922344c70f0d1108160468204a18f08b42bc50c580c6066c09846c58ea21b12368c6b30da1430e2c8824c8ccf1c3c33346458c8a02aa7ffc0ab07823ffc32150c1a16a0bca83cc1b720f107de15a81f6a17f11141f0845b0861415e0329056a17b02140fb50b18b7a42c285dc2c705d91a963b486a4a1731bb43598640a16f038c12250958112038c84a50b58eae1ae2310c6210dd917ae2f590b38c0a1d543b487668bdb16f41ef84470bd918a631486f6a0af08a482b50b18b8a17aa827c7770e0b1da438246a38d461dd482747578eb21d5a325c64b015542be380871b0ef91bc63b486f0a15b0bb4316c62d0d4518362e7845f0c1942ae27d8feea153094c16982ba8ee71dd43b9904aa14f2a642308a8ea14b0e74064462381c2188a851c06303320a2c0975073815641cc34346858ec21a12850c04d00f519fe3a8867e8c671d44319509b80ba426a84fc05b0156420c093509d8eea1a8a84dc03b00d918f63b1863ca0bf417c1204ff38b5a18147f98744a13341a430650978b7a412c834c6051fe61dca38fc5ad20d21c7a84ac0510131423e042805d0362423c0fc867d21031d8c343507da10219fa33dc05d211d188e04480490131188605586230c99186633d86830c32188431786cf20f9424e32380aa8c3f02ac32186470c32187c31786cb20fb41f403850918ea21b2a847c1b103b9423617d840b0651422e0368005024142260269002a10f1d8c3485085811e0e5c064507fa0fe02aa329c7510ca5420e32990818ea2191a83fc6490caa048234bc6210d2d41f60048322a0b7022482d464f8ec2193a83dc05b007a035409f905d80da02ac82e862ea0f308d4032828903d1199639b8664a0d741ac33d5077830e048283ac7610cf501de03080768cc31d8c330420583720812363c7610d8d41ce3b1864482c7022c0b1507181620912837c12100da41b6327906b8ec218ba834c7750e8940460479010a0cf188434147318ed21cc2832c6830156188432541678116059a831c1b103b5059e07e8166a0c308fc82fc0ab0d1e41763b08642a0b7013c04c5059816202cc1745057836e07a282ac2ab0bed414e0328235036e07aa39ec5870c4f189c39e50518b8a182c7f1cfe10bd11a86045816685c717147f142e185c6030c170462b8c561a820e0c1c1038616ea2f6c3fb0dee17b4314c6290eb9413e35a82eea09b055c0bb504b8b8a40f2819d0330d4518963ab86250d720bb2824c5d3063a103a823c19d05ca031c23e50458e3218a435e82eea08706ec01b462d8c5a1ad2820c5d10c1940fe35a869b8eea1a6a81ec5f90c1940ee2de85eca073047414047498e9216b2336c66d0de71d6437947038e061dd4334465d8c521972355c70b0e361aaa81bc6ef206b1dd438150338eea1d4a818c6250d3e0a02817c6ef0df71dd437d502d8b7600c401984aea057071c11981fea053175c08e8410a04f08c40fe5025845e07fa811c35f06fd0f663ab87590e2d0f461e880b507b140862e083dd07f1407e0dc81fc80f7018403d501d811e0e7c17e836aa03719ec3b0868e8657019c19550198d9a195639b8654a02f02ec0608036898716fc26190158c0a1c8c3ac876a837706ec0de85baa027019c1cf832aa0230e841b5500f8bb211d2806c597045a402e1d480c8a01303ec1f8500787360f5a802c06101ce01e2801c06100f140063638fff8ec21b9223cc5d90bbe145a23ac479018a11d27fec39907ad3fee03080e900f10cb6030839906593fe61cc832a9fef181417687670ed21ada7fac1d303a200da7f9c7750ec9080611982009fe306fc0fe4fef8b7a17ac25f8fed8eaa1c863b487209fd71814346873f0ed93fa62fe844906a210ca7f3c4f31f9d3f9622284309fc717ac3058fe18ea63f7e3ba87729fbb16f42e485ec82c304140b04fdb8b6a16c427a823703d13f662de85cb0bd93f5e1f483eb006d3f5649f8541140d3f4e2a3823d0b193f462ff825305860ae27e7c1bf045e07c27e6c545089e0dda2f4c5bd0bd1) (ReplayFast.packedGroup 6 0x178c2dd4687843608fc34390bc83f3086c0d7820703f1479e0c980fd026d47661cf91d8849f065411882de848f093c0598246a3cb0f5424851e3892a12fa8f0c3dd07f5477e24491dd8e321df28edc233203d476617e8332a3af1d3c313858ca3ab039404d51d38b5e13228e8c6f70ed5473e22e91cd888a12228d0c53d2341472e3788721097a16a41fc51c987ce100a8e3c74f0e5e14ba8e2c5b5098d470e12a8272a38303dc0af51bf8de61a9a8dec35f087919be337876aa3771bc422f8715090d46e637983faa36f171481d51b58946128401b519f88a2467a8d9c3e7087946c60ca815ea32b111c8ca51af8abe03228d6d0b505dd46ae859903aa35311042d88617234f06548b951a5a13a19a28d1c49f09914686043808523311cce3ab8732a33f020c040919d834a05e28cdc7572075466624b852ea32f0e8c2b9519587be10ca367c05d0d9e42448339193a126003c0ee474589b21cac3a242d9856a0b628c8c38706d1463e17d833f231b0c8c8c5d0f700e11dbe02d840b0ede406409342d5843e0bac16a5189807e035c1a28070a30f087c175864b0d060b528c2c03f06720c8c8c1d0f700dd460611590c88093012404d517f804a1a828bec19301fa057a21bc43702c145ee2528574a2f3040c0af5177831a09ec090517581a6010c1ba8096a2e7057c0b18105087945c6073807c850f04cc1438ff8a2df0664098510581d60932256c4ad220945b62138476a2d708b48b444eb89d613bc2dd44af895e16ea8b4c59304990a4607a90c4850f0a1c148830186020bfc2dd4649810a088c15a8648a0d741ac0ee516787be10ba8b2c14b2189458e0619070a2c306b486a906b03b5432607590c8a2bf0e3c36b515d81c6416a8adc063033203228acc03900d9455e00d8098a2ab007c03b5153893e131a8a8c04b2005453e1168244a18708b4861514d818e0f4a805c19d2015452e2bb85752293129429c514785ee0c828a2c22b048944260cc80632211450e019832aa283077400b8322a23f0ea488f500b8472402a89fc3a5066144f624f8538a277129427a5139a1b60eea89bc199226b03d40985133874a0caa88fc615223d44c626285baa25f012c03d512da1a2418a895d09d0ec944a6028907aa24b1b5c326862f0da24492893c1bb03a9449603880090641448e2058126a1c31b5c87051218d5a16b288fc2390aed447611c82dea2371854170511988ae42a288bc28b222b066409a51138c6601c2888c2f70645443e07a812ea1df1afc30250e7874e0322872c67f0dd14376380874aa1b3193c83b50d184ea0b7a854c60521331afc177509783161b5a847c06d20da41da846c04b00ed422e371876aa0fb04fc83b507b81ca0262152c5f50a3d0a7614e85b30549419602e9064a0df017483e50518bf2426230fc21d0c3d186602f8618a083060483d41f7810a07da7f2c0d921dd3f361c7906e8eeb087c8454771844a439a3b7c39321191db62fc909685c717e4171407980ce01e23b4c18121b91d9e0c090d08ec70e3487247618442423a3acc5ff21511d462fc90508e9317e4820407180b201c2036c05900d901ce02c807280df0164037407580b201d2297c5fb0a5d14b62fd852c8a5717ec295442f8bfa10ba260c5bf0981076e02e81da812f020404b41f9810a07e20adc08302b50c9602f83248647017c1914355810e0d52190c05f06410ca602f8328864f017c19341df80ba077a0f1c05d03c5077602e81dc83c301740f0412780b6049a091c05b0245049602d81248243016c0904353810e0d4a39fc3b31f990ffe2e083fe87fb17041fe43fb8b820fea0fdc08503f50d5e04383568c1317e430442b98bfe0ae2219c5fd086510c62fe84308e6f17f47f242bf8bfe0afa15ec5ff05790aee2ff82ba8bdf16f42f743f98b820fe2305c5f90c15183e2fc860e897b16fc25e44bf8b7e12fa39ac7590e911bfe3ac86fe8d3f1d6434f465b8eb2196a391c7590e451c6e3b487668dbf1da436f466b8ed219aa00cc75100311b5e3b090d88d831d8436b46bf8d821afa356c6c10d5919c636086708e331c6c38c470b8e361c2a380c71b0e011bde38d86f68dc71c6c37146d58e361b52337c71b0cdd1cbe39f87348e571cfc39546e18e7e1b82392c73f0e4918763ba861c8e231dd439746b38d661c42376c6b30dd91c3639b870c8cef1cdc33b461b8ec6186a361c7630d8519e63b186788c0b1dc4302476b8ede18123b3c7670c091d963b286048e9f1db4302474d8ed618122d6c74f0b591d2e3a685ac8e8b1d2c2d6461d8e8a16b200cc61d0031186e30d8018a0c70174831507781e6016c83b510d81c2012403b50bf8bfa42fa306c5f90c1940ae046902aa04b02348125027811a409a80fc08d203d3fe60338ff886cb023c1b2409f8112027a7f3c0651fcd07a603281e886cf023c1b341f180ca07c20f6c06503d907ae03281ea83df01940f741fd811a07f20ffc08d03fd3fc60468ff084070234101412f80c604ba09bc063026d01f6030807c8137022404d409d81120272098c06302610586045816082bf022c0af416581160592197c067065d0cc60338330a0270bf48095005809a4012885c0e921113f3e0328fcea21308e4852413580c604d2883c5f5056144162558036a13703d4099c06302651a3639f868ca10f035c84d40998112)) (q (ReplayFast.packedGroup 6 0xcec6c5478f8f0e0abc3c74809868e3cea3c7d0dd018202fc05e878f2552214c173885f101220cc166847d1f294aa62ec85f68f1f0abc3c752a7807e01bc18a86c30c614a968bd8808a547060436b52a180ce4a8419e83431d414a8603380611aca0cd46b14e6180c60184730529f867a0d0c7cc529d8a86497294ac06700c24a547e583471bcd437638e80610bee203486e9295867a0cec6f751858f6e1e1a8bdc5dd05564a527d3c2f723093ce68698240901b030405e880c9dcf45ec27a480d8bb211f238ec0c1017a1c7423e880c9cc322047308d6100c60184771c13b1add39860318881113f01846c24887804a006c08b4881910204fc0a08e60910339e409e8eb4901b203444f85f5110209b443a4881910e019c440489f901a018c44f8ecf1aeb04fc792489f80c23722440c13f1e7a220479c487580c601846ba88751b21221e03380631dce3b8c440c33f0f7921d609d8d689083018c0308d7504f637523dbc7d3034e1eda406c80d0e3a02f4060847d0bea4a4c7d3480d8f0e0abc20c871d10a6498c420880d102d210638e926310a602f4060847d083202fc86e82e71f2a210444085d5063a21d2440c85f059a20ca420c841059a227a43ac887110221d422684870e263f7c30450dd80ce3e8a429c0bf017a019403182e5053920e6166874910270bb4407c6bf0efd201e40981a7100d1ec6429878f034e20ca3d5c881034e20e238ed0dd101e1e1c3e987b7034e122c38e86bf0fa61edc3c381a705561eac17782c30f614a6e05f80af22d1437640785d90bee437428987870f7a1f2494d831d0fb54a6e033806300c23b2c6e2813f1e3d4a663ce878f063a1e5294bc7870f9204743d550dd818202bc1eb90dd0f0d4a56032806304aa0a8a86ec06300c23b346e3813f1e45203e20c82af21b920364048813101e4a5440650dd818202bc94b83d700c2371c0338fa121ba3e6a94bc5d90bee144c28a80670f921ef43e287db0fae0c741868f98a1bb0ce43de50498ba643748245295889a0f7482484870df61c4a949c0c1015e497a948c02103d14a3e31a86cd067a0c84004806e85ab060c16a528d843a4192945c61903b94a2681f82eea2270eec88986e8a50f1b1436d5285a02e0cca879c23521e54a0e05a80b30c2a15e2940c1c103d149f6215815aa437016c0c7864a99970c142dd4cc98442078a65ed1ad0bdd329e37986b899430e8c298830506cd2dde2258455194d2a362e385c90b86332493e8cbd08d6185c160856116ee332c546860324360f9c22a8ca0a437168c2cf843f087a05541a682bb0d5214aa546c5c90b4616742de921b151949fe3a7872f0a5549f62e4859f0b46171c664856124fa2dda384c72f0e1149f6665815724862a3293dc15505751c0e03281eb005a03220bcc4310e0605e293cc5c70bd113062a484c0a4ef0c3493ac49709791306185850909790fd62d483f50981476e8ed913c8dc70d7c1c2437789fa12542a484bd06ee1b8c393508b8e9e1b841bd473f889e422c39f5273893214aa938c2cd05dd4526047808d229149be6cf8f5b06723d7239dc7230e7549b627f87de9fdf124c7f7506ba0d601c2935c5f90bf620bc2a88828a4d3115408591e0a4cf083c71f452f8a7e14ba932c4950b7e3fca931c5db0bed498605d80ad24bf163c1eb525da3ea12223a5c74b24b71bdc1fc525988a646aa91bc54d246d495e22c876c9cdb39e4736816b1bfd4956047808d0a9214fc3fd913d0ffd494e22b844b10c90b8e2de82d305c53d2610682071c9538d671a82091e914946047808907920e0a927c497097d49360fa8e6a9cef023c045846b088139ae0468e6b249a05ac0b78e76a49b39ac044808d1bf605a47125237811e02342a0854b246d492e047808b249540e62eb9038a05f11542eb811d0216104481783fa8a5f125c0fa83510a5d492e1f38442a49313742dd52478e9e49163138584a48715040fa82bf0a5a1aa639786a88e7b1cf43a752418e9e48fe39284bc9cd70224046808b1c2e3ba40b88e6aa47b1cbc296480b8586202a8c7c391231d48ee834860aa4731d3c3138588a46f21b489e886aa46b17fc90d522ba456150c29e88a2a457226429d889aa0630224045862b9cf618aa140c5cb050139ee9158e7b02de38a2776c6a50d39386e81887788c57386c7764281850240ec315875ea257055c89582baa4670f5c1c152318c520fea711c17102d2388a8dcd1b90e9948be8e883f8a45b16f42f487551cdf1c8438d85a5097d386e73781711c3548ae0b4816b1c0148a601580b7026d489e11781bf03d548961a284bb1339488e8368120a44308a490a521f938226a41858994a43b1c6c3bb9208a43715040fa8765213a0ae290cc1c5038e16ea90bc0850436192a90ac1b703d5484e07986caa423021c1c986d6a41f08940c89092a41b034406d8d42a417148c0ff52098b9a182a903c3a706614816113901ea407150c8f1486989fe140c27d8c548ee71dcc3a948579fda17a2425c85710960c344344857861e0c2442b520186e20dbc70150b38b7a42cc7ec51ff847a3fda8fec7330a5947ee2c391f98c4e1d6a8c1d1830641413e8278430a3170e3419e918b064d47de21583529c430d4471051f58e321daa8f9c23503d147c607880f31be547be11582dea3db186c31846cb80b61b2a8f5c4a723d3) (ReplayFast.packedGroup 6 0x1e747528f5c8f3b1e741a2858b036602f40338e1f1cc606147328e932382378c77f816b1cad39960338e6504da3ab2732c0d5017e02f4033806304da3994744813f21923a343b390e921a23a6a731c0671cfe09b478f4e1f8f3a0d0c2c580671f4209b4754488584f61d9a441c20f012d1e76033858b1f3209b4750479b89ee140c284879d0f361e5e24e84c68f0b1d6c2f7458b80c60ce42c590dd0b160ce4031826d1cc604fc73e458b8f2e0cfc19e83390366019c7518e871c3e3bc494980651eb6102c1e487950836220c3c288850bde47e42c54e8783660ce475180651dba053c74392950f0a3a2a76ec1b306723a8c76dc40b0f293b6694a8f869d93118c35986589d47018c764826d1cc51e5e0d98339067a3b643cb826d0672018c764904b1d451e5e0318e6308161e5a751ced9067a0ce40d980c1015e019c03280631c3e3b247ad83d50f0a16547be4797872a0304057806500c6015c7518e631d0e0f540c785950f2e39f47458e03027e02046b94ed9867e0ce40d9806700c63bc47538edf029e102c79a813f0f2918862c78490877f18841df4e8980ca019c744821d1d1a16444304eab83ea3f42752c26d1d111e161ca8057031e102c3c28d7381ae087436b86cb0c5e00140364d698362419269bc2210cf534d605f80bd05bd21e63b990b08d2319e4348479780364752245c0bf00c2009c0fe848b1a8a081c6a4448b8412083c6ca41b3891635a403081b30f2e123c1368dc890c302fc057824c8f2f35a40d9879710c20cd4030826d1b8521866b481b300c247b2425c84b10c20c2c43c47d786761f5a443c53503fd1e5e0d9806100ce3a946e241b3891635a4033806500c606cc1a183450672221c20b84151a6a3f1c7b58ee11e6e035409f81810f4a1e542e485e90ea63f7c37d840f07c21e5c23587a70f9e40f269ac067091e09b47d1488786720d0c0338d35091e221c7d14d3580ce009400d8eab1c3d06ce2458d690366123c0338ea5253e3e6a0f1cf2f067a3cc20d9cf3300ce3ef406a8d7300ca018c02b833d067e3f0476c8417082a1e543c087a51f8a3b7469a8d371f3a3da418e831b0b92101c2f487530366078c112821d1f5e46047c44ed99f3a221e0a788869d57053c08b4d7380ce018c755833d1ae63b62755ceab1db604fc7984eab891e3b7409f8f329d4b09b46b44e739b960cdc6e14d699ad2019c73992a11d5139ce0338d691d56123c24547d39ce639fc0b58e048917122c3e94d6989161f4c6b48339067a3a942478ea283c70604325906703c609d415841b3836a06cc30e4eb78bd218743a94d6980c235a475b8061091e359e9508d669d6f01846b480c1017a18646cc47c5a3921072245c0c1017a018424087c50c32122c6b48d999d6e1072366c6cd21221954849800d0245122e24087c500ce0184245826d1b891f5e19b8ddc891709b43e2848b00c209c46cc465b892e14f425f448b8f8a0eb43eb806109161c5c32d81430f0e053c6c247d78f8a186403092130fae372c0a791848faf072c19b92a5252e1f9428487d72557127426452a580ca01846d1529789a21f6a94ac0bf015e0912909c7c5252601841d691ed84da371a8c6c5210a3e45fe24e84caa2f710e43504ebd892a12f23e7c22521d11f1675e826d0f8a1f3c19c833f1d4d1f3e3e283ad0c32030405e80af00ce3aa47558ead07ae1f3c3ed855708f91f3e28187e48f8b0eb430c84f70fca17bc3ae8719090e113422287c523921f3a8abc1811be14376764904b827e3c7275ec0671d7a3bc6778834506723e92778cf99067e3e7a75ec067075a4a4c70fcfa110bf0ce47cd43ad80ce018442f87ab10be09b403383ad1cfe02f403380251bc638140b5815f1ce5378e0579156875b217c1d6834300ce3ef442f83ab018202f423b8de3017a02bc03380250036026c6f3c15f1b49378e057801b0132019c1c184391b4b3694778816f1c5936960b881691c3d35fe32781209ae704fc79743b78b8a18221d6c85f00c2019c6f38d7f00ca36940318d73075a0edc06080bd00ae3af409c814f1aca362c078818108fa412c83f827b1bc5412e032806700c236941128de38c2a373a6bfc06100ce021c0418de31afe10e440b4ebd8c32109275bc40307ce11da759c1ad25193566163904a90bf0cd419e8619018202f40308dc31bbe107423b885387ce09b4201484f85f60d4a419c1872425205e05e917e901b02fc05e82e6900f09ec83f47b78e3a356c69e816b1ab11c7638e8d4302de35e238ec17102d2350230cc71d0c3217d43de806700c21eac030833d0f630cd46e147aba53e37123c7d1ed00dd18663c787ab0c321ec408e92a48f631eac42746198f6e1eac3c781390e3a1ec406c80c1017a019c03280631d7a3afc75d8eb308fa0e3426886191012201c0ee4809802e001c8c64807844a185475b47b78f561e3c09c806300c21edc3d88d6c8f6f1eac3c787b7023a213a3dbc0bd0f1e030403087b71b22203423e80611b26019c6c580651b02134409c8063100e13d42db8615054e4a5a403d17b102d1ede3c7917b100d1eae05e878f0e3a0304033806500c64a54406847d101220cc3d58853023a201c3db84f50b6e1854153485380ce018c0308d77067635ca404c06700c60d1c19e8ee5027e3cea3dbc0670f921f6c3db831d101220ce03380611b26))) (q (q (ReplayFast.packedGroup 6 0x35c46ae810902e604ec1d683190846100c1f38d5b01820184014848f1b221f942058d8310fe205c6bc842b1b1a0d941be8d43241a0efa1d6c425063301842fa83ad066e36220b9c0191aba05cc146c28d084905ce00c8d711aba01840b987a50bea35443ca848f0816377c19b8dee82e7120400c87811aba06cc08480c100c200a42f3879b0f2a4a6421183190816103420185e907ce1d6c3a986271fbe18243d385570ac21e8c3cf836b0a7616142c383ab066a0ec43f481731b11101e22383df07f10efe03080651b02087404080570902123c43a818f072a102c44f909f0d6609d413d84671b0e181c40643ad80c2364a146cedb0c3106d63048fe1207505ce09d838d067a03c410e8861063a102c206840701ba06041c680f100c2015c325865120fe0efc83386d904f216040b48173251a19ec0da828d1a0e34247f9428d86a60d5421887090a59076631285ee803747d424640198f9235c409c81b31aba03040578061252a0eb433a81d90fea00641e9837d003605c46a7401b818202bc1e9837d00c20cdc0b892931aa9006609c86750fea0064078848f082e1c7400d806106fa0a341ca81711aa50a36030828d02e2352a146c0f100ca01840b88d470f3a354a00dc01b23aa0a3238ec18100ca01846d18db71bbe087406d840b072a1b2a146c0c100520d9c1b2884b0e3a127c69a843b051a0a142dd47f581e20194030801b1b0236246c1821d066e1fd42478d91031e0e5420586cb241a0df48ea47f580c24a4c6c9401981e2018402b87f505ee0cdc00c80a9014e028c1ca8e3b1a8235f44038d93108236426bec0611b7e21046de4d4180c2375c6ea8841891e4a4a403c0c1017a02bc030802505d606a4240817102d2057c1e9837d1a811fd607880c1015e019403080571b4636246db8dcd043a060406d82eb1c7606a424081711b1e0f4a0eccd5d0f920eb433a92951ae204e40d980f100ca018402b87f51afa0e4417d80191b4636246db8dcd043a060406d8806803303c4032806100ae00646c08d831b0e08740c6827b20fe378c906401981e201940308057030200646da8d9d04f6089483f80cf1bc6352a00cc181066e01140788109018202f4032806100ae036c00c8dad1b4217d4175821f10c238ec20581a91b5612046cc401981b6060407880c1017a02bc02b821d212641fc430801903b2102c420848f08fa0f5c2ab87da9afb019403080571b1a369c6ed8db91ba2060419b80db043a0bac6f58e3b0352120494947f58fea35c2430c18101b61b2a3fac2a91a691e760c7840b01b6087436546758102021405f8061004e378c0fe8d48875b1f246ae8061075a02043fa43ad9aba1f243f48061252a1e7410e8d711ab6036c0c08139036603c402b8651075a018402b8ddd05ee011430d81ad04d6366a328c65110c219121d6cd5d0f921fa403092950f3a356c09c81b301e2009419a83ad0cea0bac6e68169236235f233ac21d01b606040308057004e06a433a8e3b0ca602148bb8db1204e37323facde30fe9393e85e8689242d38ee33a86730ca61b5c430c31b02451fa6032806110c2368a3f2c0bf00c2362419b90c91b251f263e48d5d0672019478892950f92357419f8339036635c409c80f11e6a3c5c2fa90870c5e193c3f28d6f22ee21e47998f290c2a1fa23e4c7c91aba0cfc19c81b30272015c71d8dbb017e39366f181711cbe43247264e3b9aba0ce46f181b300ca05c471d47c99aba1f240d94de7884e0d4a6ddc18101aa03c4843821d0c5e18cc32790750ed20c7418d91929b530fcc20e47c9867a1f2494a80af00363c640b880991c9d1f2606b8139007601b4317833d0672019402b87830f923d9c798831b043a4a8a38ec0610e39363e1be8d4e9af70bcc24687190d7935c66b881b3021239826b8c0610366018c08481530f0d35be0c78d678816048a6b2c23d05e5358e6b18343068a3f226b1cfbb068e3efa1d6c4810759357e0b881b29abb06cc05e8067004a378c6f343ad89060eb26abc0bd004a057a2c5c4c7091716d420141b380ce01840d9858b0916355c6ae8d65018202bc1eb806500c601841ca92931abe368c6b88de1031e102c6c48d630b2636da6b1c4d1043a036c36783290022005c9464d5fa526018419b8d5e9abb122c6ab858b00ce01846e292931ce5355e2c5806700c2355c6e28dc3066a371a6abc58b1aad356e03380611b12363c19a8d8a9aa31f5c6f083351bd9218619a8da88feb354419a8d4e8f3b36dc19a8dba8917162c0d9806700c21e743fa8d6500c2357403083371aae364c2458d830b2b1654430448b80c2018c6b6840b1ab609bc6f1848a9aaf09b46b1489f81020874068864c8feb1e742c5889e8f3b1e74240858b0366019c03081850fea37146e183951ce60cd417b8dc71aae359c6f18d4c9acf018402b80250102033c32682251b8205ac8d88d7a9aaf01840338dc500c635bc2058395018202fc36886b30652119c26786071aad1fd62c5806700c21fd46b2c26d1ac91fd62c587f50365358e0308d669aaf163c2bb47f580c601846b187f504da355a6b1c061066e35723fac26b08161164248801b1ac617d43fa91d51c3f0f248c64d6380c2357e1368d6a8feb124405f848b219201841368d5e8917122c3fa4d5d84da358a3cec58b00ca01846cf826d1ab9162e03380650b16) (ReplayFast.packedGroup 6 0x10c28ddd1bb20413f062e78fc08e831c643a052af88b24ab61608d70a0530f8422d9028a54b0c247b552a38b9a30c2950c23d0b0d4a6611e8984a52f17e42fd8d02a52b0e841b3529386124082901c5fb0e3547e690191f91b554a3e22c8616a51b0f7c39b528b8b423daa8f4c49d23d149f6603844f183933862fd8ce0a4ef49dc29f854114d949de643854d153947f68fe85e8960f172c2e38b06a467022404780ad017648ca6cdc4471b35071e28f81c6a4d717142e585c71661496e24c852ca35716f48d55255853a1792917c0b508ed485e81d85cb0b922b52732ce650709484e3b290351fd1326e64d853f0a8229da64dcab10a9a326a556caad0a7e150429d8a72992f325c2a0853b1565483e907853f0a8229d2907caaf0a9a3262906d1fb2161480e27f8584a3eb13d48f6c3a70655204e6de82cd10254776295859f0c1533862fc85fd19c13fc62fe8ff0a38f1c6c35b82f2992f34042a38aae955b471c64b854d1559471e2a2854714e11c1e37f870699eb33d4282850b18a533d667a850918c1466e8cd85470a862a8a8cdccf50a962ab265dc45d1975383e08e8e0e9c5b02540d08e2ca333178c8c9c4a90b75462e230845d19854616228844b19a9444e3ab8edaa1e70b3482850e98a1225ea2f5c5bd0bd533062308cc0a1a3127428784c6a18f17142e38c949f7b12647de4fcd8a7a3f32860c45708a23222642c45119092f2622884571791321622b8c849917114422b8c8aa17b0f9c0298402a1570b347fb4ca58896114465246258c4a17a242bc53d10ae49d284cc54b0e35413681b9274a0970c346a39037a4b61c9a817c3df07ba32fa815c30f061a304a25ac4b51fe540962a4830f1ed50da61cb83689fe30f7c7b54fe3861e472a1b4c3c906d13f362a08a469d4b3e8c7524fc78816382a759ceb31bf13b6676c87269f83117c3044fbd863a140c81d875b0e56135a7ddc4950b8e42aa7d1c22d0b2d3e7686385969f13069c00d4f878bc60a8a7b5c5c1245d201e4038dbe9ed30f242484f678a2617da7a4c3a306cd3cde028809e99970c0c6654f3182aa10fa77fc53d1dfd3c6604a82149e2f08ec788c3ab0b2d3236646854b0a9229c2646caa30a9a323277fc5410a7e29ba636c45508a2115c6364ef188ae31d25e2c45717893b860d290a89dbb0b348544edb89f649e276cc6f707fd3ade24e850f09913ab61cb83669d5347441ff439f85fa0e7c1b34ea5874615e2751d0990efd3a862fd84970a7a3a6e80a84be9d1b17ec24b853d24fd3a2e1cb83d69d13140c4fa491b834a068448d4e878b9e11848284e73a3ba121a140c11d050139961b58397070d398e0d1801a87b312241ec85e89977117c65d4e618342378a726c5050a0e318a71dc5c5233538d60d28e118586360a6f5c1a51bc70b346c14ddfa31a13326eec6ab057d376e2e491aa9bab06541724da78a86369a6e8d0c1207536fe29e91989b7b1744166860a9b770c141b54db98efa18226dbc5fb0932171c75b4db587fa36c637b87269b5b0c1426341c7838e06e42644dab89fe49e20b3c19302cd369e282866f8e361d542f7417b8cde05ea6d1c49509f2150c9204da18a221e5a6cec5cd0c11366e1ef9195206e0fe26ccc4611f291c4e81a87128bdb042c2f64d8fa1de0bc22c0c7190d7e12342c082f28ee71dcc81d4d8d861a40826c3c6f70eba42c26c1d1ad1fb136060d2801a9afb17e438d8755216135e63aa85e891e7068c4794d5f8b7e357a6b8c5d90c2d357e2fd853d092e471a0bcc44b02f1357606c9112850f052c1434649831219226adc0d9251d35567a48e3486ef0c2c1bb4d5380ba483a6a8c0d923151dbe0c7876e85b3088c16c44138b92104a38ec3ab0e39220e02088828faf0cfc3eb4d4f831649f26a3c53d24ed350e1ee902e83ef088c0fb4d4181ba3f323bac0db0ee90efe1c583be83c7065c0f14d3f832e45ea69ac19921e5342627c92029a0f0b343a44cc9889a478203cc0e700f12e562a69254913f17fc9354437832e10da43fc533205521d61178ff0909747241b448418466032240bc3b3090d18a63148fdc901b06dc0f44809845207ba323c647000600448c148078e6640ea0efc80903bd1fd62db84f48fd304fc3e747e58b1a47e42f747c981ae1e6a3d3c5b905451e96836806e8f47039404e479f840e1c3a3cec3a3046614d42b9479b90124a2a3cac1b119911e0628284ff1729104e1ee84128ceb141c33a471d867a358a359c9a509fe267a33dc99d0ceb142c4fd4651861e0c344c94619829244322cac1ad044a076a024c0e1009115c61f3843e8adf065c8e0447b88964132233c4a9006d10362e28fe30c110efe17c836f06a50eb6271832e863306fc812428d808e0d0425d831483c70e8421c847a83670abc2fb41738ade031c2b840c1845207aa02bc07d00f602d4011832a8053152425e4019803235740d980290672018c75c833900c605c46f18e108053018c03080191bc634fc03180610032357c6b640199aba019c01483390032078c6ae802906720cf400c80651ece06cc09e80571b763b6200cc019036600a409e8d5d051a00640d98029027a1e046ae833f067202fc0328057091e03040b98f691b7639320b9c1b3005204f46ae80191db5030603280571e663c4479a818f072a102c2ca8d731e2d00a600c81b301e2)) (q (ReplayFast.packedGroup 6 0x2c406283d4a76f040409b53b5869a10f29d9c25305754ec60cb815ea75f066c09a4687835e081c34353ad922231ec08e8afea75704ec6ff5061810a086c1039060a7533d7413d8f90a74f03a403e53a581d20f5c31183d1072e0e129d1c49d0a2213229d0c1bf045e07a299cc0fd2671455609a8133016245529cfc6cf06464e76008939b802e41929ccc35f08854e5e235843ea72b08dc0f74f3981ae3ce403851cd88b647329c9c38b07794e46228925ca71f042c1ff538d85564e2e2ee85f69b0f0f746c383faa45b16fc916859f0b3a3a6a9c4c5c50bf246aa9c3c5c70c114e162da843f08860c1494a4f179e2e123239dc3b10616161439d8028a707112c38d53818b7a115c6be466984a611448ce82c30cd2427415d466f8b7a115c33744318d5610c2956c71b24ba1adc22c92ad05dd48f62df923ca6ff17fc73147c9843a1f2286fc05921bd0a361b7828ca1fb03a4030819d21f94df61c882fb0641448e0c791228da71bc4369528f85824a3a70dc5f51d7d37262e78e1b0c191cfe2a2873e9aeb3b3c6ba8dc8a6f714d41b34817889e205a85fc157217d4de61ee840ea6ef0ce47e15375827a04ec6c9527988aa17aa7f6d1e31fda49e2918d2310bd109fe12982c304fd4dce033806500c6178c9a785b7054d464624584ca86d30da48c8537184664dbe90c81fea6db13cc98642d983120b6297ac13b26d949d629e92f4a02b14f480a4ca588aa3292441c53d24e903460688882a4cf17e49334ba78bf22e9a216c5fd08594a762df929ca0ff016c83f51878306461a366c05b0d994db60c0932ca3070d0c01f806e9ab71a0431a806d000e07723b4c13f1ab60cf432a8769002a00148c15043809a410a84cc5bf21313aa62e08ea89cdf16fc737536b88921d329b4c1a10cd94d9e11c8d70a527114c949536588e212428d6d1ad0bd14d8e11e82f0a35f15748d7466d88960f7c08583fb0cda11ea9b0c46b09214d7e0d2845109114d7622e8748a6b702240478384a6b3022c0478442a37711348dd535782520a8a9aac4a1098d3fc62238ff0a6a713c42dd48d7858e235a9a8c19d05c949f693e844d08a630329a7c5e309e94d362279198a6970f9c1f586a0a69313444cf5309a3164c2466a5325a64a30129a3c4a309953b8e12a91ea842307d41084881910236147718d60a68b0c746685343840e0bb25d3c5ff0bf62e9a933c5fd0bfe2e227a1c3e908052d962a6854116c92f2e2a6854117953d067b692671e8135566aa8f6f1c82083c7a14a11859a0b1c5085341858e0aea99fc0ad0172091299ec47d08814cde0639336844f089c0fe533b83ea0ae295bc0b1256d4ce60c98130a66f02d412253358372080a999c19301fa04ba998c30307e14cbe24f84caa65b03c4091532b86060d928b7c2a322de0a7a970c0b125c14ca611a81eaa64f08e42bc4833881620ca992cbad05862cda991c5bd0cdd4c8616382eea63f07d410a530b8a9a26e212dc5e304b616ea980d30126154c7698785baa6370b1c55c47118e2214b286bc95f12f20b0c4c847bd8f7a435c4a3531985464c5e08085baa62b02cc05882e49b8b0cec1a38dc4a62714e42aa81fca61f095c12c803684b7096c9875311816602d42bc4db78b7a36da987c25d006d1ef616682d312c1006600c87bca61b08dc0f552b98b8a4ae20dac5c5036935ce02e8d72a6172d241698ae0a613117c65f530788b2103255fc2c7059a2afa476c2c311d94c166e08e8f02823c6a981c45f08ba2732323c05f0c8d2b4e59e82d315a54c0616682c715954bfe5a08461167d03e607c80fb0b754b962e292e48d671acc4d152fd8362192297dc2c724114be62248e86a4b316f492c52f787da0d9a1c1c22d04910d661c1919106b24042260c4970981333e2e285c9199d4bd624b852aa5e7142428289a2a5e3105c15852efa4d617a2976c4591a0d4bae2e485eaa5d316fc6d352df861e4b7a77fc4971dfd4ac69588764a5cf173c2088608a5cb173c2e88b12a5c7203c3054ea3859a3a8c6de52e1816a11fa96fc30d182d484e1879212a5bb34245fe5213861a302a7f4c3df07c2328a1e5c3cb07860322384c7091fd146662de8ddaa15f160c82f44a78bf611249094467894e119a71dd199006d104685784108ee717143b947858f0a12fa3bcc60d1c761de296dc11d1d69493e29e924e8e0f0f843834807869a201a96cc54b0a7a2aba969c54b25a51896282823d0c491e1639287849d43152c2df871b0eca3a8439c87110b0e081c80a4e4f8436393a927c5e91fda493a383c5d7023a116c38352d7869a36fa96ac30f061a3052383c7070861118e055870d08c5413e2e783e108c2413c81e52d38b7e47fa968cd71258a11da967c45920a1477e8ef903c855b0ab42fb4f678bba0aac7b352cd8766006a8cdd19b0a76150429e8aa4a02b125c29647438bf6405493a458d8e861632965c23d1fa64b2635d82eca58f141c496523d8e9e125c91e52c5875235c2383c70708214b0e1d08476a1cf0e8c665836a9fe71c24295472780ce439a36ac03507e10d2e39386d506953bfe2eb8ff2991b3bfc64652c186020cca95fc5bf1d414136187904ca57b08dc9404ca7994e0ffa95dc0b508f94ae681d8fe10c151aee31386baa56f03141e952b5820204ca91cc23d24714ace11e89828e7b08f439e52b1a06a) (ReplayFast.packedGroup 6 0x2240468e2481274d6c43280950125092e15491c2842b44f43c64093904201fc44f88550f5e16f43a7868d0eca42743c58089011a0b144468fd1042a20440e5824a8037024c0e5807f10aa4d6c5ca889f0f5e16f43b2909d0f16022404687a9003620f4449882303ea3f4440a824b85523d0200dd35b00fe21545ca87af09ee006c0d287b88037227c00d4093a6b601fc42a889f172a1ebc2de871b0e2a13dc04987f10ff20694788848c81274d6c03f8855113e2e543d785bd0e9e1a3427b824b0126006e78885bd00350b1689e87928497219c4498823012a4c7a049c1a5106a1e6478c407fa6b61f443c581390f5e16f405c80b7015a121c89e824b0f8e0b7c91488010f861ecc3dc87a903ea023c044807f011a022c11e809310163dba049c1f51ee23be47618e3d1ede0d3c0c380f301260b14161907e900321f4437884710562064451880108a61f8612982c324691f1e05680b9049644f43c58089011a0aa43e3886f1b2a200404a8e3e8f8f1e2c154808d0f721f0c3d4823d0f6607d47b647c3a27a1f82243c7c710d6114c7f985ff0f8641543d785bd20621c6c38a886d108a114c047808b0882110c22c83db090e3dac1d9830f113521b63e190550f5e16f4047808b1cee22a422085c5058e4b3a422c8450f5d218e22792cc908b225c282889090870ecc246483f83ea20a611e90ac904f1ea492688948f171e2c746482587be042c1fd47c78f5e21f4282887a8f8749b43d7478d8f5e15442a7889d0b8a1e34305478b8f1636943e188250f121ecc3d7924b03421f1c6d2924b0bce02e405b80890116042c73482b50c560b9473b8420904b1e2c6d28e6a90373f648198fd08f8739ac3ccc81b0f3244f442281f50fe11e6640d87990f52153c0fa88448f17218c9ad878b0f26227c3d785bd172a1d3c39787a90f86209c44588250f422262413c7d10fc214bc3d947a183ea21da3ccc7af107e13ec42147938a9e4ff23c6c7af0f1a13ec41282c7107d1e3641382c710851e2e89e935b0f32023c045878d125e1ffc3c587ef06a2055c77981a10fe11e3604780890f2621b404a87a10f1a20a41a88e2f0342206a3d0c0890116055c0fa8e150f420684422486d903e07d44364793811a022c43b881f0f26055c77481a1106921de0478089011a022c04a8e451c2e0d440ab88288f330224046879910ca1fdc04a888d1c4a068441d48639112492c42ac45508ae1144431925110ed11162248445109a494442a488988a2112c9299251111122563f0913d0fb1224e3d78895227a153c44884fb112522763d788a109f6227282ad149245521ae3d7886f0a0a21aa5cad237172a24ba818c7af107e14144234ff38f5e2094282882a91531ebc454850511393a363d787e30a161f026d2d24b0056007408b442f86a214fc7f9842e8e2302ec05b808f01164cf2345c5bf1d19084610881f50e221a2a6ccc54723fd0dee04a837a9b2f42747e84d4b9e3604fc763413d827a3a3a3e6c4f7067e358a3d7c7e720aa1ecc3e687af0f7202e405b82c305be352c13790309a9702e405b82df0f721ebc16180ad048a35543d44d49817602dc925841508ed1f3627b92a90bee501405b80bb08fe02e417387b90f5e1fac3d987d10f9a0b0c6cc48a788a217fc0d291c6905f20bc0fa88a6911b20840fa888c8fa736943e94d459a92365c6a282071a95365e104820d1b2d36062288d809aab02240468d548feb16cc3fa54079bee12ec7015405811e022c2d88442a80713dc15592a8a0ab177482a5401a1220c8a82ac4f720a936be3f087a903ea1eca6cac801114607d44154d499a9236541078daea7ff02e405b82e4a7fb1f7c3ec84fd0f814fee2fd853f08ae1c6a8c9c5df2325386e70d8eb496df114422a8b6ea7f300cc1f693f788864ec421e4bd788a22f5a9fac44b08aa2db29f9c44b08a22df266bc45119ad4fc6228844b17c944f6046808f22794fbe2fd853b23551cee283873aa5c70b1c9719320a7db114438d53eb869a49d29f4c459237943de87b937ca7cf0df4072839707a94f9685a8eda8e3f1c7c25e53e3843a07729f0c0d923054f7e163876c8e8714f43a151ad8b9646b2153c5e3054d47f62e885f905a648ea768cf651da209ec7cb4435893213fc8fe4303860610d41b553dd853e0a8c0cc9319026115be221856f0879472e8e58d78a7b7013c04f4691848e3e0a0e6c0d7043606bc01e8207047e1a440e653d980b2035c10d80aaa1a7434c86a53d787ce4e62208c5cf082240f2943c2f906aa4a1c18a506980a24752775c2d304a60ae270cd0691dd638629eac5910f394f4e33e867903994f4607b80fb087d47761e4837ea0d305c470c4bff9f2213447ac4b47844a078256ecbff168e0b4c56e459b82e615cc1d486168a5717ec29d93d10e5e14ac8ee859b20d14f463bd874f0b32182a9e7c399066142b67e882c321593bbe1858028901f203c9384e2b8b82115438d4e1d9c3a05bc0b48e2a9c3b38740b88eeea27715d489d8576a79b3fe40119002a79739c40b58e7c9c33389c0b48e189dd705bc77553c9a79227ec50584f914054f269e489f909fe27d29e4c4fb0a0a2802936d26d0fc54f1e01e806ea78b08e42ba53c3a43207f29e0c1bf277f13940f550d3a1a608fa26fc4df0b754ef601c806ea777151c2a18a5c95d3172c2e48ae8a773)))) (q (q (q (ReplayFast.packedGroup 6 0x446c7009177044637e4734d3a11bf52d1e13a8e451be20a3c1458df9168e3802722c139024239060c08df49c7f06345ee47c781ce1f1a71ec1e9006204ca717c38b05f20d5270bc2b502b535460c081830cf337c40e7c2951c0106be04284f31c0a017c2728e0d019602d405880b3015a06bc69e80e91ad238246fa8dfd071a160c10d820715b2417a0d7c1af039613cc70284e51c1a032c01e833f00e218bc3188d510cf237f41039407039d35460758e091aa20e3470ac4f31c0935466fa80eb1c12032c058864f0d8e00f426780851c2a38146a88763002a385c05282231c0213b42788e251be204fc20581211c1609d488d4e25852a04dc70cc0ff262d385e02c90410dae37c40bf81831be6380414a91e69c2b03ac704803d09d238341a388d9099e18bc83a8e1509e637e270ac1af044207726f2c0eb1c12385406580e71a7a03ac7048df51bca37e40598e191c0a385c0f54e199bea039c69e813f030201640758e09019602d4058833d0ed2102c9e38e0b0c7218cc3768bdd1c02447c30a857b21da11f270bc035016a0cca70ac38b071a381c8ec8e049bcb021409f81810442458482087cf04ea0e3c700911b1c1504be09c813f025e37c2476c40b11d937660c28df49b870e3c7ff4daf833a185429a844308fd36966ff90791bed0cb6433832c9b2b42246fb4d7b899e13442bb85911c1935a603080e70191358e0c1821f0dad2f8e0af8df297bb02141119092974708741108dfd210637ea5cac39d0c2a123c23e4b8386023fe25bdc06d168700fc7014b319bfe2cae1478df0920b243c56d89051bf92c2e07e8add8292431256dc4871bfd28460a49170920b0e2c06e805f010e2b145088e0b030a120c36b86e5120928465088ad9830205fc6f88df310ca4ce2508cac500be021c1c580dd0c8a1b6436b88950716021c8508df7158e3814508848100fa380c05880b522da0efa563d13f099e13a47594ac58432086c10e8dfb278237e2561c89500f529de10e838d00be037c1d483a31c16381c0438df5030a120c36b8a118dca2414487c3351c0524161c69201077523de1038dfa91db04dc6f848dfa0163f1a449c3951126382a46cc0d900e1235e06f85830781233e29a83189153081c12048a3851e37fa450d2912005227e1d08302913b04ac150489b851237fa00bc05d0c9a419436e801706ad22660428d68912f37ec1278df290ab21546ff489582a237fa449c391071a381c704808f21f9224613a82e6911b3824267821d001e190c1c68889a0263812007c003001e41aa43ec0870716190a43dd0131c0d21de4358dfe90e7489c6fd486f833204d4436c14b1bfd21ae6fa817f1be6052c999486780463fea432c1471bfd21560a890a09093138492448118bf62042423c8d3108b1534487483d8a96152453b483b8a92233a41bc1f5247920d670c8e6c905f2b745d182c3166120ae5958bf905862e72411c82315b60b4c5a24823859a0b1c56244a795ba0b3425348219042284c51382d314a120865088a25058628ea40fc7d111da23da3e8c7d111bd20669809324902b2b641698b42902317f42ff8b82901743746e14805900a3abc1b98e08900b0dd41b78e0690030ad40fd47ff827e04923fec3a726da13cc01a83328ff30dbc9c947f786fa0e7a3f7c4511af51f7e00a83208fa3235c46c44458fbe1f42162c2c7059a2b0a03fc07f058a123c2fb84450fd70abc20f47df834606844c247d98b9a4b8a3e8c8bd034a22c23d7c7af134d1f1e11482448f8705449d347c181d24232162c07f0aa2123c16247af859a4c6a3cccb0b16ea0b0c5ee479396f62c541618be2888b01fc2a8839b082a111423a92b7032e4f5a3c5c1a11d4518261f0840e858b16c41cd900f08fa4adc0cb939880ff0b142a7845922a601fc20a841b0f2617e43c586090eee1ebc9c687988f73115452a479988b218243bb85f90f32241447d890311b617041ee84950e8e094c47147af983230bc3d7909914ad1ebe22984471812408c615479988b218243bb89950bf20f74973811d15de1e6484c8a148f33114c2238ae520462baa3c9c551185230dc486938d1a862bda3c6c45108ae30323c5c5cf25450ab62ee82ac894f0b1c56342c58a9e44fc16284a70fae1db47e183391bd91db619e83351bc1129e2cb854f227e0b1424384a71f520cd47cf44a7866e0cec7cd448781ce10a60a8807c858b0b142148d631bd1111620a847c88530b142cb80e700fa05447d242c58b2e0b148b881511f320d047d0434f883611d2162cd63042b37941a08dd880ff15442cb8fa30aa641c423e401b8f661ee43d487af1d1a01fc10a801b096202e405b808f011a022c44a87df0a8207d42ab87eb05ca0b1c7bc8efb085210ac3b642bd8a7e129a10ac7af0a061f0203fc7b900363a343d787d90a12111427d82150bfa16f49fe854f0eca42743d98daf00fe055c15e42158a7a152c3ff854f0ff9024e35f90ba8037006c92587d080ff4ff416385570fd5006e05680b9048a4d6c5ca807f113e1ebc42a801b042a024c047808b0fee1fbc73b880508820b1c92b4215907620dc41a8e771092171492c409380fe006c42a935b172a227c3d785bd017202dc047808b0e361ddc10a80931cee0b942208459069e025416283b7105d0b16044808d1c8238f417582c4869f207c9ef8872858b) (ReplayFast.packedGroup 6 0x37ec175906088530214103905e81af44cc01180d71c1a3fec01180791bfa0bf470380871c120e2c6fa80db15b22b1c0bec8551bed035e89982fd1c06035c7048381100a0d0444a88f881af219c89940278852009c06b8e090686380a013c0d71c12009c1c58e070c8e2222013c0271a7a225433980279bea035c7048d5b004e37e40be8083000600346f98193032a37c4700813f0f4a45da0becdf501ae38246ad8d53004e37e40be8d0d1a1e359c70686570c86382c112821d090638040ca88a11be601d431a86390cee1bb40d4816d1a8215f47fb4d679bea035c7048d5b0c8e38140138df909c6380c6b38225044208747008dfb1bfa067445093d51c16460c40284832271359e06b8e091ab6354c0138df902fa190a6adc0dd1be9354e26786471c0a1ffe06283308c8f009c6fc86471be20664700822501ae38246fa80dd0ffe34f419e838d0f36035c70486471be237d406e81931be6020c0be80271bf201740cc8e01044a066c70587ff1a7a0cf46e1857b018a030c26784d10aee38346b8851e8fff191c6f881491d191c3e19a91468c8f035c704838d004e37e40be8df501ba191c2058e0b033a065c7008df323e2089413d808320fe04e409f86739d1a34f2323c0d71c1237d41c680dd0ed210a669e80b1085237fa092c3950c8e381206bc0d71a7a048e3e18dfe81af009c6fc805d02fa048c70680d71c0206540ce88a11bea37cc70580d5010604947028647230237f4701821d007e4172323c39305aa381a092c0d71c0206546f98083033a382c0cc8df11142048c70680271bf205f40618395081635cc09240d78246383406180d702490b5617e83ac81af0b546fa80d5024638340be80c501620bac06b81a90902497a06bc2d501ae37c46fa80d5032637cc041819b1c16009c6fc822500ba05f433986770dae356c1ca84cf0c8e381216ac0d71be237d406a81931be6020c0cd8e0b004e37e411281231c1a0eac02e817d018a343468781391bfe17d46f28e05072a1b5c34782d51bfa1c3c3ba854702da491a16ac0c32191035e03b80271bf2048c706817d01861f3c06b81248247048c143c0d51be9048e3ff80271bf205f40918e0509a20cfc9cf82251c02228416a906d00e9048e0138df90ffe05f48098e07010e048c4508e011aa637c48f68033050e37fa6a9c22504f641bc2679206914306646fa813f1be1048e8098e070cae382c3ff8123219a380a32fc2211141048e04380271bf201740be80c5016218bc31a86330c9e197c90886771aa6088410e8e011bfa06640ca81230b2637d46f88df307ae47c4215848102b642b40d447ff8146195c70583950ffe381232bc0271bf205f40cd819d1be2195c70047ff872621ea3f4c8871c0d195e3f48df48c8f0e4c31bd1d91c0d0c9606d8df485ab05f40cc8195033a37c48f88d671c15048e0cc81951bea195c6f84027804e048c69e88a30649048e01380c3024604e43ff8dfe82472d0c0138df501aa01640cd8e0b033238040be80b1018601b431b86330d2e048c0f493a1036e37ec6fb879f17ba37f41c782490b263822091c8a3004d01ce180832a804f37c4058802700e638f469e8077827e37d2013c0b10042009c44a8076804f37d46f88d3d01aa04fc03981b7037e37dc6fd803d00da18bc31b864f0d2e009c70082d50f3e191a013c17d032a009c8f88122914337f49028dfa864b02c406188a0824b43246fe4073818607ac2728e0d26da38140f48275099e05f40588073064a34f419f8eaf1c160e544518df108161a1480c81249d5f066c0ce8df105aa37d2192ce0d00ee01349559407117d01ce70680c303d204ac6f880730816382c0ce8df5112a0b52039c0c303d204ac6f88e0d04ea07ac267817d024a196432a86d10c6a225469e833f00e6002419246479c1a191c6fe4e8d816201f271ec13900f93796195842310030bfc20147ff851e38f2342c40b064d191e05890c285ab0b5469e80d51c0205f406280c300b2191c13a90571bee00f49ca81e9274201b426784f109e606ac6fd862f0c660704702822317ba1a148c783951c0e382c18181970a4620046f946479a7a03540be86471bee00f4847806d1be618bc0cb864f1c161ffc20587fd1c09191e69e80d51c023794702833f0c8e01d4705862f032e193c32bd07d1be50b5669e80d51c0205f406280c31bfa087c1758e6d04ea1ac432b86070d061a5c16a82430af621d42bb8dfb09e60ad47028df30c8e065c7054e6d9a7a3804175821f01aa20346fb803d21a6081c6fd81bf1fce3f3c0ff8e05099e14d48c78e069cd74e840428dfa8d63035417586b105ad379606184f32429191e06a817d0162030c19f840b072a191c3b4821f1c1245a46fe48df84ea07a2013c1bf1bf606dc6fb802d004e379427981af11be38126f2c1bf1bf606dc6fb8035005a009c1978e050816382c805819d1bca2e540764e4589e60cba71fc21b1bfa06bc6f24b47833204da08fc21f023d077e10d811f9bfa03ac1ce90f081b309d4034805f071a03645a3862f0c661b1c83a811f1c8a37c40ef8df90512489c7008e3f1bf5077e19f84d103bd39160348b470c5e1b1c08f833f051e4d246fc4b47867a036409c8074823f04e41c68d3d01b2133c19e805f0ec60c9c0088009002a01bc317864f20ea2d1c0a58df108163914705811f0dae)) (q (ReplayFast.packedGroup 6 0x418c13a8027026903f600b82371bf2017407e8df3047238041198dfb056a06c41168dfd064a05640638083002a03bc019867d0cfe4204330909303f6056c1c885230311040600b82371bf208cc6fd81b1045a37f419282391c02031c07e8df3020203fc00a84cf09d6381413e866703b90626213836b1c0d056600b80b301fa37cc012802b03160624705900b1c01005e0158025004e088406480cb002e38040d78df900ba03f46f98083020203fc00a803309a6078429186491c0e135414c86950b7614cc1748dfb04ea06c4831867d0cfe420436c909303f605642164299804e005c14c8e0089ab009c07f8101002e38040f086491c0e133c27584d51c09192629882990b750786269802b004a009c11080c90196005c70081af1bf2040407f80fd002a00cc9938575099e13ac424857b1c0a383426a8e0710aa0d9c1b683cd2236382413a838d06760ef487281e089ab00ac01280270442032406580171c0206bc6fc80fd1be600541c884d50a4f05fc6fa44d5810641bc13a886e89a700ac01280270442032406580171c0206bc6fc805d01fa37cc041810101fe005401980310c2618542dd8e0b03160adc70383930856192c32690670dba10b40ff912d1bf510b629184a510e50ade29888548533184c14c82e8844308841d38e04844310b470481af1bf20a6c1108dfb03620e2402e80fd1be6020c00a80ef1a1a343c1d483a31c16381c0c5842b121e0bec05590930c9a419433290910dba134c26a8d4f26fa0d5c1a982b7080a149c87a442d816a005c700802b22110a6e14d82871a790a6e6ad827782463822110c0171c0208846ff828b10d508861c481af1bf2017407e8df30106005432686dd03ef0e2401883a707520e8c7028e0b1c0e10ac17d8220802f06bc6fc805d01fa37cc041801501de00c40c486850d02199400b8389074e0ea41d1864d1c0a382c70386dd0856353c17d82b505360d5a00bc6810cca1a1407e8df3031206bc6fc8083020203fc00a8031004e07dc26784eb1c0a09f46fd81ff04ee148c29a8e0b1c0e0e54215801684fb062400a80ef006606c415a88991a6e056c1c8867d084e381c840836b0a4607ea13bc1ff0a6614d42dd844310f507de0158025004e032434086650d0a03f46f98189035e37e408080ff01de00cc018869510ce07dc703880503fe40446fd84271c2d07de0198867065e381434280fd1be6020c00a8189035e37e402e80ff020200ac012802701921a5432686dd0c961a2434086af0cca03bc0188d0d05f61ff40ff85791bf6181c30881b1056a0b640fb85bb0c92056c13e82770926150421647fd80ba009c2918357084e21ec2dd85330ff921ee308847e90cf1a1407e8df3010600540c481af1bf2017401980ff020200ac012802701921a5432686dd0d02199407780311c16219c703842b1a9e0ad46fd81ff0a4621ce1ab82fb0f8d219e6f9880510ab10fc1b5480580ba148c29a87fda5fa37ea34ac6951c160e543e3c32f1c091a56013832f1c0a0e3470486950722381a34ac805079a0f3c94a855108f91a0634280fd1be606240d78df900ba020c08080ff002a02ac340838d0716381470384eb23b11a0601980ff020203f46f98189010600540d78df900ba1a14055802b004a009c1c487fd1c161a5434080311c1243fc6fa8dfd05d6090c2bd87c71c0a0e447038805099e34dc4438dfa900b15cc2bb85310c2216ea3fec3951c0a1f1e275832e8d0b009401580270196356c064839d1c110a6e29181ff1bf5088e9cd8328835f228c0d74221a4160d5a00ac2190062088400a81e883bf38240748df51a7a04fc19f8074802b088c7028015044202a4077802b004e09d412e829b099e13942b085630d62383408083ef1be211fc70591230ede196470386d10a6a1a146fd833b03be382214dc22104320a5601881ea844708840198e44835f00c40f44127852a049a00ac221043203bc01881af073a0e9c1d483a31c1238147058e07044607c413a890f002a37c42059123052b40649be40158062088410c822303e2040414d82951c024dc400a4223835e15ac26783a31c0e0ea470583a71c0a088410c80ef0062009c0ff8dfb044638041748d3504ea1dbc6f841af84420864012802b0062009c06481ff1bf6088c70081eb035e36923d2c1eb0d6313b49a946738c2a36bc1f7847e844337e41128e01044237ec01890268caf009c1ce8ba283bf077c1108df88c8f00d4197411f8c0e37d40c08275015a37f40138069027e03b46ff82891c02047c358464381de057c8f84015844637ea006c18d0c66016c6ad8bdd1bf618bc363800d002a1b5c112821f1bf237f43e38d3d0c86489a090c18d00b6356c09f86470c5e18cc363864f024200543fe8e05071a1d8c5ee84cf10e5191e6ad91831c0500260c68009000a00f40908df70cb248843688643899e1d8c70a4079874e009c1168d69003a01e2146c21d01b606b40ee867d20ce1b0c1468e0b071e486c043887a851b0e9c89f90130656138c7038e0305ea0a34706457d9ab601746fa84cf09a238342fa851f1c0615ec0be83351c161efc6e14303845a42920bec17d0b2237f20becdf515b205f4562857b099e37d44828e07071a356c02f80610afa10a46fd80b3074214d498883030c224dba2bec3a1011e0e346ad805f004e032480582331c02) (ReplayFast.packedGroup 6 0x381408f879b0672380a092c1311be1047e00a81251c1600948b28df0820f38342c782a51bfd040605984e503de15dc147811f1be103f61ce8e0d004e04040778dfd043a38346ff8df5064a163c1ce8015004e17d41eb851f091e133c2718e0b1c0a04940c280fd081637c40a58130820337e411b84e50e0503be11690c91c1903061148220815713a432381ea814703ac18140259bea34f40518025253637f2051c0ab004e028c11690fe81570054016801d005e023c00d8e071c1a0e4470284e32509009603280251bf1028e6fa8d3d1bfa005c1c48027019200946fc80ab0146047c2478389004e11f2051ce0105d634f400b813f014602a4736880d1c1a37dc27290d31f9e23da055cdf51a7a00946fc80270c2a005c44d82e8804b1d9c442827503c1005e11b82391bf222147004015806606bc70280ab1be6040c082801507120e541c8838d1c16381c704843906d614c42dd8611091e078a00ac0ab1be6005c6f8801501de009401580270182382c0c4810702b60ea406481011c12440c0748df51bfa34f409f8860820337d4083815b0182382c0808189035e381400b8df1002a03bc00f81810ed205f43654107831606240838df9002e37c400a80ef047208cc7008dfb031a09ec87c418b864a062a0c4c0c11c1606241928101031708b46fe4189802e37c4720818b1c0208e40c48275031607ec7004189831638040d78e05002e37c40838df90182382c00a80ef004a00ac013818902b60ea45ca8615201641fc0fb8e091bea35ec9d5857d01d9062e0d78e05002e37c40838df900b60054077827b0312056c849907f0c6619fc09c81f7063a16540c581ed1bed07de00a810720de37e20f6d0a11a7906260c48085046637ea0c4c1071bf2005c6f8805b002a424c33f823320c637ea083c237020d05f609c807b1a79041e0558df3020a040c01887a48203009401580270196356c064839b1c11030601881011bf2041c11a88df020237e40838235002e37c40c781af1c0a102c0558df3020a040c00a80ef0062448c32c86d10182427c0428087002237ec7038329099e0c640f88537052e16ea060c0310181041e0808df90062041c0be83251bfa08a4060c0c1099e07aa0bece01035e381407780171be2041c8918653020237e40c7840b00b6005484f8bdd1bf608bc0ad4107820237e413a8031046e07a2080c1071bfa005c6f8818f035e3814205801501de009c116868502b6427c13a810082b700c404280870fd237ea083c325002e37c40c781af1c0a102c00a803101fa13447068107010a021c6fd8e070466221a083c0171be200540c78dff035e381420580ef0d96427c09c8275220d03f6367939d065102ae0d78e05002e37c402d80150106061c0558df902fa37f40ad8325099e03f4705840b072a1934368822281fb041c700817d1bfa03f401380ab1bf2005c0d78e051be218540c488931a7a37d444887668313041c700861502fa37f407e80271122020c0558df9002e37c40c3817d1bfa0c940ad84cf002a41ba083c17d1bfa02ac6fc80171be209ec083417d815637e400b8df1030e020c0d78e05002a03bc012802b004e08b4342817d019235a40758d3d1bea382409f838d106641fc705827503d905f600b8df1030e020c0d78e0500b600541c483a307520e743268e071c16382436882fb0816243c190415b9bfa005c6f880ab1bf2056c13d8e0104ea03f40fd415b9bfa03f40558df9035e381400b8df1020e38040ad88931a7a1d9c6fa415b9bfa041c7008325015637e400b8df1030e020c0aa81af1c0a016c00a80ef004a00ac013864b213e419c2058e0b0752402c88f9283172a19cc70480ed1bf6165c0be8794820f03f419280ab1bf2005c6f88187010606bc702805b002a00940158031004e041c322864b0ee2062436c8683081637ec70581f703fe032429185351c0e0bec1ab842725c2181c16b82eb1be9041e0d78e05002e37c4012802b004e0e241c680c91c1203a469e88851be903f619280ab1bf2005c6f88187035e381400a80ef0066009c0638239046638046fd827b056a03f40c4815b072a0e441c684271c16381c704836b0ad243aa080c27b05be3802060c1af1c0a005c6f880ef004a00ac01380cb1ab60324704839b072e382c3b78e06815700c40558101064a03046fe410182aa02ac0838031052a08bc11a82291bf638046fe810103110a56055829485330e6c13ec48f08ed041e0d78e05002e37c4012802b0062009c1c48395071a382c704823721fe07c4064825d01d2041c69e83ef023e4b82055c031015608d4110c89b03d1077e30a92e0815702ac2728e0c8313005c6f8808300b60ad48c38df4815738040d78e05002e37c4012802b004e08dc34280ab07120e340648e0903be03ac0748df50c5e37f469e864f20fa04fc13a8e6c8157005c0d782370d0a13b42678df1030e020c702805b002a03bc019801f004a00ac01880270c96193436b80ab0d061b4431786550312448c70583a90192077c19d832305f6381c110860708fe0fbc12d81e884430b644678dfa83f7009c16f40d781d2035c704838f1c1507b613d81e1a23638020d7c3a72285062e038800703b5062601888de82b337d409f8012820309d40f640fd8cc619fc0d8827b03b5005e01981010f8e37fc0a58017046e37e407e82331bf6))) (q (q (ReplayFast.packedGroup 6 0xc940028df9043a01c403c80ee80e313440774065800e382402d80051bf208740088d3d064a37c403284cf01de01e41ca806280cb37c40038e0900b600146fc80111a7a03bc268833f0fba1f2430f8063804a382a003c31700b600146fc821d002234f4192802702fa0cf41c680651bf6023411980c900c637c4038878300b21b5c84990df224a18bc33f800700ea04740ed4071831a02ac7004065800a016c18b817d00ca380411c8071015637c48ad808b0a4e37ca055c239004e061c6f9808b1aae0322038c0051bf206c4042838d002234f419e805b043a0c9402c8015004e1b5c84991250c5e19fc03a81db027204740924065800a37e40d88085071a004469e833d00b608741928059002a009c03286d7212618bc33f807503b604e413d812480cb004469e833d00b600146fc821d064a0054013818d1be201940ed90750c5e01d409c813080cb06346f8827510ed001611b80051c120194077802700364292002c06500b6004469e80270156383400d8347019202fc1d38e0502b60ea41d181f11c16381c13a814b1662102c093937d000a1b4431c8070817f383470a84cf002234f41a3805b0b060ea41d18e0b1c0e438c84886e91a8237d2055c4e50156381402d802703d6056c381405b80b637f2038c33d11b1016e02d90c31c19016e0088d3d002a009c00d805b099e02fc6fc812124420a6c6fb803d01b2381419f807107460ea43178e071c161b1c9be8dff08162cac47640d9845200440838d3c817f016c00d802709a23814116872680b7016c3ed805b017e03640318df1002234f403b878681b3178c033806509ee1fd403182a31c0a004469e80d92536382205fc05b024602fc01382e70aae0932091c0111a7a01946fc8063050e37c427b8015004e38049b9818d0f9e035e0978df4814707040f54079867e1e6a02dc01b004e08b406480270036028c70480111a7a0e8c70383a71c0a438c3688639068e23640088b431a790046013806100b6383400d80d7002201e46fe822d07061564064407984ee004406b84cf00f2381402d8e0d00360184013838d0676160c0c5823701920e8c0c48e070dd20beca00401181ae048c6fc84f109da016c70680e71bfa03a4704858300f2381419d838d1bea009c0088df1039e235c37586970eea3894700401180b638340738dfd01d2382403c8e0506760e3406b84cf0022235c3749091035e380a008c0d701d238240738dfd019602d426780791c0a016c7068df5004e343c24084831c16004410f8e01028f185423e401183020cec1c6805f028e1b1c36b80110645051e0c0858306760e3434786e50e5a090c12083bd0a1a069c2a6934d0d9a0c9a091c0791c0a016c70680e91c120cec1c680e71bfa032c06b84cf1bea08740eb812281af01e4702805b1c1a37d406b8df909a2051c06580e701d237f47048123043a0e3419d81d7839e455c9cf414780f2381402d8e0d01ae37e4268801b1bea01840138147031637f4051822d03c238240648e07071a0cec1d482fb1c160c8c8008d40831737e403c805b1c1a006c0308027031603241ce817d1c11062e02d8e0d00f238142688df5046608e46fd8e011a6e406c3ba414780f2381402d8e0d01ae37e4268801b1bea0184013857b070637f42c18e09073a032411c8e0105d6262206bcdf5046e4e54913930d242a35446fd80211bee400c04280791c0a017c02d8e0d0196039c0748dfd1c12086c103838d215d01e6903805b1c1a01e46fe818b01d238242c183250036018400a84cf09e637e410e80d70d261a6433f86ed03ba06ac0d68df7009a00dc17e8e031c0e0d043fc40d781ae37ec03c8dfd00b638342798df909de133c0c580e91c12160c00d8df5002a051c6f88dff03ae0a346fb41d780c201340dc803704c20c0206bc0791bfa016c70684f31bf20874267818b01d238242c183251bea34dc33f86931152051c6fb8df1009a060444c807b0272035a0c5c0791bfa0e9c02d8e0d003637d403080270192086411b8233047237e46fd8e010362062c26781dd0cfe1a4c3cf8d94831737d411c8e01030608cc6fd808500f237f402d8e0d046e37e402e8219064a0cb470485830eea1a3c36b838b0c6d051e6fa80150eea38046ff81472145048e10e838d0676134446b86e9212219fc8a0405b80b638141d680231585016e56d8dfd158a048c7048d5b1bea075c6f8818100b60e340f181392756380c19a87bf212642440c581af0afa37e20f1c1e3112a22ca0f1c123121e38220f0c3a3045a35a20ebc015004e219409841cf9bea00542418add1c1506be1c683352221062e1c6807d00f602cc7018021066a0bdc0f584cf064506266fa838d07460ea47038e0b120a243c24188d71c1905f67028a771bf1056e1d18e070752382c48782fb010e06ac02f8d5b071200540138d0d1a1e075c0db81bf1bee37ec10d82071bb210a432590931c9e160c344909103f20c84191852911da1024202840b0e8a37c415981ce8297063c0c88678820f0e9c08380270e050486013810721e1047e08f8d5104ea37f419280271bfe0a3c6f88b7b0c86488a08fc13f1661041e4048df501d638246ff8275051e0a246f881211c01040614482de81fb0eac10e8325099e21f44468e0681df03f40748d3d01de37f4706839d0b1e37fc0808df9043a0c9408384cf09c6) (ReplayFast.packedGroup 6 0x15f629e904c8a6f17ec75045338a8e48e2296c5091d1114a66158c4508be30e2293cec9265901e621c80788a1b16c43d344f18f563e8226ac5af0b6e056a181c49509f60c0a269c5bf114d13462ff8d8e889f113c18791ca88f74c8485a91b6885b06943f74429889e210a207c495004e13e46d880ec88130b0c1c14405876a491a1d6c5c7072f13ec2a585ea86973bbc185834a86070c0c8104389834a0ad207ec54501f90e0e129903886af17048dc4347861a0c0c6c6432d8896055c9584329a3f617a2193c4531fc502962e080a4864b16f46be43198a8e1d3218bc25322550c0e6d884bc85d31154085862923c10b9e0d08fdd216a4c8216cc5cf07ba103c3808db885af125427e84d6856b203c68342b387ce42f489342a582ae339214dcd4b1b810a5e1ad8384808306b4107804127a50a5629e854b14950a3e24c84d8851b45cc2204217812a115c7f58216850f16fc2e08c1e84ef129425481fe84c315349f6424d8a7208cc2bb424385420a8c11a80a284833c3c760813f1b3d08de84d92da845f055c0d082c308f646949d9422da3664d9c8cb422982ae4eca111c44d0b8217fc6c792af24b9088668d90ee842317fc129874683f7005c2da939883f34b54612830b18e507de24a85d30b5907c61f3835f0ade100a00ac49f002e4cbc37181b900a200520edc15f02ca065c21e41d783ae076c4d841ed812208247a041e3804200c408b41dba43e075c184899c83af194490f41cf8bfe1c6a0dfc5df0c2d06c688e8616835f2d440d38b38833b0b0c1698bc2831b0e4c8fb418b8e9a169425e41898a5a1aa415c418784aa3b8c71d417d809e47520bdc04f0135056e180832e82b30fbc1f68ff482972afc56a414785863f4431682f0825f04bc27c8501133904be4cf850713e9049e27e89f8824b00d4091c23303f904862828750823f05343e041078062007c0ea41018bfe46aa07ec3b30b0903be16181a1235903b6187802881b30954154811104e5035e0d091188183068465e40bf8b42167422a91b8815f17244e640ab88ae15143a640a98a8a4a92052c4550149029e11e93630d76161a052c10b237100260048e511c6e081c7234079832e4b0a03bc5b10b720a82033c0c303d501966888d1302f5018e29d925a80b707d4775403d85824ae2013c3dd061e114c1fc4025833a11f200bc35f0a71005604c80b301ca408c0ff401388aa114465640118b6e16bc14f400f8a8e1264108400d8fa2207c16682d311c100260048f73041a3d2a004c20f04123d12003c0dd22bd00160048275002637e40328df1000e001400690571bee38fc734400d801209d40098df900ca37c40088d3d1bea04fc00380a9000a032c6fe821b001e37ec7028fcf099e3e9c701400980ca37c40088d3d1bea04fc0038005019600540048dfd01da087c0078e011c0a03bc19f8075236218bc86c8df28013004c6fc800700ca37c400280091c0200346fd8e3f1bee06dc060400d801238040098df9037e409a004c00501d638240098df900ca37c40088d3d1bea04fc00380a9014a032c004806d0c5e00346bf40138026001c10e82471bf9004e0328df1002234f46fa813f000a032c0098df721aa18e43768007044a380405786571c1208746fe80a9016a009c2bd85911c1a0d1c6a083c11c1612040a34013800e087432f400f800e087c700821b1bf608746fc889b1fcd001e00380110026001407680171c0e003c444401780ca37c4008839300c5004e00b8007014e01946f880050196004469e80eb1c1237d41c78013027e382c6fc911b0f9e380200bc007014e01946f880050196004469e8275002e05646fc4017800a004469e80131c1203ac08f8df48027003c702838f1c1613cc89f400f80ca37c4008838d072a018c7044007801e37e400380050166009c0808dfe801f01946f880111a7a01dc00380651be2001406580111a7a37d40c0801304ea003c0428083112d003e0328df1000a37d40c080cb002234f402c8b4320b9001e00280cb002234f402c80651be238040c680172126194c0078df904f6001a007c00f002234f4012803d1bee06dc00280b303d1009600780651be238040c680111a7a016400280cb002e005401380d720b9005e00780651be2380400b8df904f61eb200bce6b001f380400780831be60054013815e801f09d40328df1031a001406580111a7a01648498653000f01946f880111a7a00540138df520fa2f8a002c0071c0a003c00283a51bb2382a002c0071c0a003c0028df1031a38040c38df30116019c0c7900b1c1500160038e0500ce00146fc8015004e04dc13a80170c5e41d48318dfb011a210200bc0251c12004469e80711c05003e0128e09002e001c702805b000a37e410e80111a7a0c94701803f0686437c0078087099e18da038c03f06862362012c017000e3814033805b000a37e410e80111a7a0c9402c8027073203bc00d80c9046637ec0428025212618cc8c48e02804b001c70280670732009c077801b019208e470081831be9005e0328df1000e3814033805b002234f401380251c160e3c1c98e091c0e421400b8df4804b01946f880111c0601c40128e0880e3004469e80a7000e381402d80051bf20e2c1a18e0701fa4762032c015004e01c2003c015004e001c053806500e321b40984007800e38240088d3d00b6)) (q (ReplayFast.packedGroup 6 0x84c6af83ab163b02441a6838095b319d44d28869133a111c4548ad918c214f49914ad9850e2b644ce4ac5850e2c745a94869850e21a45628c4118862e8e22a8b42958b21a45628b958a862dee2a58a62958b19d45624b5595e6141457a4b31977e14145e04ac5850e21a45628b31088e2d1e4549322968722a46d34ad991522b62562c9a5088e2b12598c56118bd2cae2e585ea963b22a45a78b5716b22b662238da690d321a42b08c5090d330ec62a8c57088e22a443485c7277617aa15ec993132a0af41438b1d15b2266258ec5571876114c628855118a612641a8853f115249fa58ac5d50e692c3627d899e95b315244548ad895bb2b142ab8c20958b22a4889874c857b0af44c9468b821623e215ec999057a1a2c56289a0857b2b144b18287057a307a345c35108921a2a56cc3df061e114c7b542bd98a630ec1ef815705791b5601886d4958b0a1c5628c0b182a301c5298547088e075c56e4ac58ac222a4562828715b226542248ac3061e2b7645491d1080d2b665618561050e297462a8ad917712b6e28d92a895b304bc22488a90e792b5690c8ac78ad207f2562cc3b1836310461e921308a621ca561c5450a92315253bc09f009e100a4fac09f00a24cba300c1a50c01243e1af91a70881241628f84c891ef147c26348ed984e4b7c62b453188d616d4298843c91c317641f38d710ae246cc29886730b75237e0d28900895b006425648d980ea18cc36d48cf8cb208f496446bb9aca1aec32c47418aae2d5207ec74101f922a62ff89628c03180424687411fa5228e822848c8f1f00fc06a878e91433864098489b85ee0c4a44cc59d0b4e48c244bc3dd06ad22562a18e2a89ff0f7c052432989fe0ca2449c5b90805224616193431fa10ca62e3853b065122362fe936a84430884179444f8a92113a314c6291113115481044b5896a3daa443c495247d22169d48ed290fb35b419c8eba90f714ec2c248778896073a439c5bf1b4521be22885ea846708cc646486d934a27ec27e8a028ccb194c6f693771f9113d62db85b30b724af427a42338a7208cc9e142318462199238ecb4b0a122d8a329c71d0ca637a2435d3af222a35c2433c4a3036e1322432c841238505be432816f02d63a02432c00502d238c2430cf351e1205a4753485599ea33dc7268d008cf7396c0b88f268ceb19d4979867b13f119d650586751349213e1038e329087055c5da4841809a06dc80180b3242a13b42728833898e0752415c0f722f520960ab904e904716fc2e08cb08cc31724330409787160dc41dd90b9012d207e7eb8402901f178c406c255219d20262dd880587de0fb401b47fd9666300c1618ba88d0f282c4a0823d131d03ae88280c701d516262a283b30b1110d62e38edb086a3fb4194875b0d0e189c06f8584886b171c21a47f58bf217fc5d647ef863a1f4a3f4cbbf034a312a293c40b0a4d04f609e8dc08fbb0e8c9bd47db8106425a3e8caed163a0c7458647cf816203141eb4733998233aa331c45d08b630da18dcfd9039b3f846de41199b561ccc031410588ae303a05ec4551de10216042917d1e023a540b48f22810b3a54791808502e23962042cf230c46371c0428f4f04e6470c12b80bd016602c407181fd05be3e047ba8f9305d6073205ec08504e609642d991c31e46188c0a98e951d9a04ec04e837f02d23c048bc81951a7e3e4c30b800c810b014404c8f231d2a0214766917d0209021605980b101c63e047918e9501c2371c0a0811902a602144778169034a0bac78089011f26058c9b08dd4810b03847918e951b8e038c7c080cb016a02c4059805104ca407c7ba8085043602f4082c1691e0102f60a0805902be00c40198105017a18bc8438f6103aa07a48f481ea817b060432786d725ea0c6c1958fa080db45e433180bd0ca24c3a01dc03b01aa050403647c9810a086c84940eb81d60f5a3e3c1a125c51eb63d68c910a9a2a9a3d6c54b0a9229d23d5d2d9154e150467b46d38a9615244974349a0421b4c1a447a78a8a1d923d2c4fd092a3bba3cfc5e10f3711ac30b479587ce0fa42b0836a8f0f1cc49f5478387c2116c824477584ba44023b8c51f23451dbe0ab86d08edb16fc2a181ce8e8716fc3a147378d4a1c1415d85ab0e6d1da60cb81628ecf0f7c2ff91b88d470b0c35186d08e9711649af4713a51a1c4c9af470f858e1c3a3a3c0910c951d161da8d8088630b0c218472d858646b2393c23905c91c3e17790b521611c0e87489868a1b112c5a0443188aa055c1ef8431276508d603b82350a19033606691588e03114477046eb88a2073a36ec1a524e11b4616193b28d9f38ac38a85c106120ebc754848d02e2422a366c1a526411abe74193751d7d1a662db82428d2f45e4816815e8d2b06949c8469388aa2f5a344d10d274e0e1a342c4cb265e4e12341c3c90b2d1a0630b8195036119fe7478f1b02763b1a33ccca1087919ce0ca91788ccf208c41546658b6616e49b740ff81fe2d1a331c10302c919862e585c51629197e97285d7166d19662a392a0864f15241934657888e2092147c5cd051d049e28081268ca70cec3b6465186b64fe2326c08527b1192e228919c8c930e44427464786de38ba321c38d0e1d078604781e08c6f03ac8b5462d819a4ef230fc5f91db9018603090428b5b17046ed45958b821d2a2c3c25d2631) (q (ReplayFast.packedGroup 6 0x2943f58028814b07e4014821308d6106c1cb80a5177e242461984550342042c8f086f50df21cbc338817702aa11041a6835f24ea31821fac35f0881029601483f52552084c4b181f9072e176423586170582106c14388a90a860ffc47e8455014a1d9484e84b487ff13dc00c83dd0a861764235861705824d9c73b83ff147a1c4c1278acf177a094c22643ff8bb211ac30b82c108360ffc45491b91b32042c46643f580521764109846b0c2e0b0420d896307ea242461984550216478437782ab0d360e0c57943f58052084c4b18397050e11541fa444d892e07d40c443ff919e1ee21fac5430bb211ac30b82c1083622a41fa88b31152150c3a6869f115225ec1558d99070628521facbb311fa06848544397883622a462a8c2f12064eec1cb41f98052258c1098287133a0fd46128c1503f22b0c22983ff177e312c45487e925590ffe60a85d908d6185c20d82c1186624241ee80270dea1bbc392869b07062bcca0184530afa3af45f143f587ea115422b8c0687eb26544548287133a150c3a686f307ea2ebc0138bb287eb267410983f508d6116414388a90a861d34379871b0e2a0ffc9af8c0c87ff009c40b8c2c87eb2654143821312c600a44ce844d1152150c3b2909d0e9a1bcc391871b0e721c546b882c1096e2ebc4188bb7061e162440b84291ed60ffc39f80db030a16ac1fa839320c20ae225bc21312c600a44ce82871ae20b044548d9914a6150c4548765213a35c4160830f1ed60f6c2d58f31057511366b882c10a8622a420d844d180e2ec460c88fb0f4e1a6c38d873907062b9c15592a909ee196452a444d9ae20b042a188a90eca427425a8f6b061e113460444b587b616ac93d9396889b22a43a686f307ba009c34591b8872f0f74052402992c6084c143899d00520e5c6328543184e22a45e084b5189a113438d87150e96150c4548c27189a113438d86b7096e2bd42f08617058229940d29362896f22a43b2909d04a61b447e8815503e610fc0fd8c3507b63bfc63144b59782150c61388a908d611543b68765096a1adc84e85c30b46185c16082bb017e05a49b18a64849f11ac1af8531237a110400b85b1049e185a25ac01908d62f042a1885d11521d343b2909d096a1d0457a44b59152094c3688fd102aa07cc9cb81fb07b6318c24b873487b317241ee825307b212ce25a84b3097216521ecc5c907ba17ac2f487550de2084425b9020872f0e5c61282130e8e11642358c330b9219d4625844d0fd20f623a3c3970e8e172461947478cea0e5c61282870426258c4ce80290e8e312c22688a916f617aa42dcbbf05861fa46c1474780322efc42d87470e822bca3a3ca8d1fb21d5435286d11fa205540f9939703f60f6c630849704210e5e1cb899d0a0a150c4548747183a3064437c5c910dd1d1e3a385c914ae11346164a578a0a150c5a347478a0a150c4549278872f084c4ce85050052258c143839717622d0c3a385c918311d1e00c8e7708d617a43aa875f0d4a1afc3258ae70e83178430b82390e270b741e593608c971b44161816d05dd0e5e4ce88a908aa4ba2014c99d050e00a46128c07184e115c5a14029933a22a41cb927d0052192c60a8c6503f22b0c32bcf6b0b4246aa325c2871152150c3258c17189a0ecc6c0464b850e49f45a14029975e2f045988029176d0e5e4548397182a31945468ac324b10e5e4ce82871746150c14388a9182e114c3a686f30703009c61a402988a60c3c227859f0b4240dc0144327864e35e2109c21313290af624a82bc8427084c4b1899912f6055c4cd871308b6265a15ec2530baa4484368421392c6084c4cc841b12f64da4459421384260a1c15e8c1b183e309c52a854b08962b7215ec213057a195c1cb8ca5050e22a41c08c3b1886296461c854b27da1d543254381850e22a43a38381178228f45db854b27da1d543a043818702152c52d81570e26116c52b48379152155c52f883718b51d1e5dc8c4702ae1c4c22d8c2e8c973b6c58a438187be22a41c08bc1189a055c6c087650c0a0eac81a867108662c74325438191520e043a687570e83155c76d8bba87030f7c454874d0eae3b6c1c083ab1b02155c6244381915218143388765206a055c219834d0aae0e043a38c48872f195c10982bd050e15444548a6315b21d046218a59015e11541cb8b158aae30f256cc54b0a7a29823a0c8a902ae1d02531cc3b14ba055c454874110d315042a88c528e83111c1ef8765206a10cc1a691dc8caf084c1438b53169e2d642238a290a9622a43a687571db61d021abc1570cae46fc9d94213932a084c143835712c613dc95482ab134622a49dd86a7258e26644bd8949047a111c1618ff68d4f22a461d8bb914ba2bbc22382c31b310d5e10982bd050e21a41ab8c3b18822ed452c85431152115439e435791520f7c2238ad917ae2efc531854b06ae2bcc12987e118c2055c36886a70ac2317424a8b1486af0aac22383df11521d3c1ab87250212470c0e592bf23c62f8e630856118b92f5e2a1844711521d9481a8157232a0d3492383ab06fd2b6622388a918aa2ee452e93bb0e792b16161870090d32d4c5a78b571672150c22388a90e7a28a2346cb530a0a2d5a203c211096e101a109c995057a0a1c4348ac515b230ec6208c43176a30fc22a85430a0a22a43a7868d0c4e296411e81f51fa6) (ReplayFast.packedGroup 6 0x29c20c84152552093c5dc8bbf176623bc5db85bf0a86068c9c8845908b635c45da83e711c215c411686731091093e01380a7049e16fc20a88a9065a1fa46258b950e250cb620a88a913360694228832c88f3068496d432d8a8616fc94e92af2151093e62a93bb004e029c20a8c47034a06bc68e845108321ee2053c8a9014e093c5dc8bbf17822ecc5db8b310a8621ba140c1130495093e05388a9050216fc1278c65189a150c0d28a5b27221c042f0928e849f19d4053824f050206bc23c832d0fd2312c79384510a2e2d1c2b08212865b17bc3aa85e1004e16fc45485431b4e4e0c2288c39185a0f9c2e4832c88f31d04454873915d228a42f485eb0eaa1d7c42986a50d7e192a196c113049609542dd81cb1fdd0a064548c5718aa311c6178581034a11442e491990afe3742127c425014f06bc0138417133a16fc45480a7177e2f045988786814f19d412785e1133a1cbc05389090342148479340a78b7e150c196844b014e242c47f85ef26c21d6c1d59244849f009c4ce85bf11520a045df8bc1242e150c6d3875508ae1cc44318baf08d6093c8d993eb17790a064ce84790d1a2d5412982c3050214144858c3503421d1a23cc99d0e5e11e452a8c6488f3267439785bf0a8620c422580a711b623fc1619361142a0eac96540a7834211e4053472f91c61cfc0d0847988f23c9a0d7c1af05561cba3dcc8a90ed623ec38c82c11ae211649af899a8e5f06bc154872f08491d062df88a916ae2d643a08da68b0322a462b8c551772311c2f781a508a21d743af858126451cbe0d780271152105c3978bb9177e2f0459885bf0f0f150c6d385ef08961d6c5da862726c20eac2c2472f8cea009c2f0899d0e7e2e542df85e1065a112c22b80a7121623e447f85ef08d60f9c014875523661e1c48340a78342029c160861708d6310435d8a58814f0684053872e8f370f9c9cb432d91524c8c38d890b186a1adc0d082ef0582185c22c846b18860f84196473f8b7e22a45ab8b5911c6369c0608ac305821e6a0d7c0270e7e106420a87b912f6295c2df88a9035e215442982c30e02266a52bc54316ae30cc62589090f4e2bca42aca631152236c57681a1255906be45488e316a21d040d792ac8e7f1cfc42a868d1452315c5dc8c471c6a2bba514c5bf0e722d545988a5b058628a242ac73f11521cd42df873914b64c8c3a0885310aa17bc3aa86a5119f0b0c368816d19791cd65a98bb9188e2bbc16181a50e6921562288bb690a71144576474188a22d4239fc027082e1d049e4868d0ac21cfc42a8b551662094c16182810a0a242c53281a103ea051e11e81468e831d04013841710b616fc50a8b951062214c59c8bc1242e112c3aa8bb50e6211ac12791b3177a0d340fa8dbe90a7105c4188a1510a611ac5618add0586233a429c4910756214c5618add04a60b0c965828198ca30cc1408908919f295c4678c6495bb112c5754ac388962d3a418c8a90e9a4c8c34f8b59121630d457a88310705216e5a98c571772240c0778aee8e83009c111885b083210543dc878d0b7e258c4bd874114c70b0c47dc8a90e361adc22282ee8e831d04579485b91f619d4111885b0b7e296c574903b168e1d543af86a50d7e115c5a58baf0c962b9252dc8a91782313441887009453360c28287e890c722a44314a15945228f45328a1501de233252bc8a915d217a43aa875b0c4e218c32c8b5714ab24240778af291f74bc40134863a7062ed242dc8a918ae19bc607483789224ee40d8483196b22f041618af4903f439c1bf4817842614ec629480989ca13749ee42239586088c607480588e2185a3a0c8db11522bb43a08ae48fd70b0c3688eed07051ee65a98bb9188e2bbc61789030f4f0b0c0d38747a5120e0a39fcb530e7e314a3a0c1a710c51cfe62a8bb915de20fc52e47398a862d5c632885b15e51a363468b588e6b315c5dc91ad15dd1cbe5df8cbd18c9029e65e80a714c91c4e9c892af0e01006600c881e8df300644044697803220120acc01902b1119e00c84668d17006498e41878032061a338c0192109096e00c825a8b2b00648da4589803246ba2bec019261d0f2e00c83ca8973006480644b780323fd2064c019019100de00c803687ff00647eb439780323f6a1c0c1a51ac9088e2a485431829084e29e854318c100a623591bc804f26544ce80290426009c1438223070211544cd8ad912f622a40d292ac870317642ae846b0c2e155c0fc82e99ed202920fcc19502be0fbc34b40a588d64e5c97b8440804f029460f82130052009c2a88c230a7a309c1438177183a114456e40a5842600a4013855102ee11544b18287115207e40528bc1189a318c29e8d8107560dfc1a68d5f03ea2992052c45511522b643a68757014907e61098029004e05dc22a82871152315c5dc8c47185e0ba41ee85c91206154452e8c530a8236048dc85eb21660eac08484f715de0e1c2cb9095049505de2358f68804f00a41438027183e301c2a48c2708ae2b72013c02912c60a1c0bb8223004d029676d8836804f029422a88a90e9a1bcc3ab81f91db6155c01342238aa200a20fcc381182d009e6088027186105de22a8c57181e30bc2e48a5d0a9a0402052c5490a7a304a014c995134625ec0148177255213dc0528963050e4eec0fc892d047a069411141f988aa22a439e8a5a82ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b23a0c445091a22f2096c4f7025a1d023d7c2a909ee132406c87ae8f73128c0f580108f5f006c27b8741025216523c6c1d301b11d062db87408f0f006c27b8595098d04b600d8595025a4c3439380108e8316bc3a0476d89ee13322c5c58b098e1d26251812a8e8f46ec4e9474185461d0415043cd83a613321e2c3cd078a03223a0c86726511cfe09882a08e73178416e88048e6f0c242a68f6a8e6b0f2475291dc807b00f42964733806a008c0ea471388ae31ba051c71313f901de03b80a28e5f1ccc669471d8ae20e84305471389f62812296c52d161a14b44ce460b87ce15ba2adc3ff0b75156605892ba876f0f9c2dd42a78256100a0dac10707e100f62f1868d0b7a095401e81b50ab2044c12582b30aae1c24933872f0ab6153c1db8777054e1ac483983e900a23994646871b190a14243c64559807a0b962f38424854f0aa412a85e3053e0a8c0cc82e4836b00f42f3841c807b00f422c81b50d1900f601e84170d1a3da4381868d0aae1c2401e854f236e4ae416382c10eae09542ac9339054e1ac41f583e702c915662de85710e6a1c72095c1150c1500f62f384230d1a156c2ac82a90aae1c2412a85e3003604ac01e82a0825704ac389444388fa065c2214735991a22344b5472f8e1205e42848cbb13d11c4e06483cf092106d62ab81b50e13269c28489fc86b31a0c07183588e0f0b1c4b146cd81ee0592259c45509651a9e5468cce89670f74259468d8bce19d210bc54d042d182e08780368b03112c412425d84ba4d5a297c1e5269d061e34b818688e717e491d444d81ea0a8a219c8a9213224b2196c2d326ba11740ab87370eed04160908c57020a009c6348b590b7e2bd445482130866310c1968c26886711542df91fc880f11542288c1c87b30f7c2034121804e05dc090843308e611348db83d90eaa1d4c3af86a5057a1afc9d98157176a1b3461c444d8866009c0bb91b70eaa1d4c352844d057a4ecc42191b70eaa1a949d98753057a378c0d08157082e23fa226c417089911ce01389a68867009c57b8ab9159e11ec0d081a511b6105c57643d9967237ac5a84121824210cc0138177257216f401388a916b63164614845507b230da226cb391cc2238a219c02702ee2bdc5778ab9159e2b9c2e2877308aa11ec22c8101034a15245768f6915c905e6294845d08c230b2090c027115205e40908c6918ae319457a8b590b7e150c1098c43065b0af43b28af51782114462682b50342105c48542bd85a63f7c84e82bd0e910c5e08e8dc8857b116411693b2856b0ad43518459045b05542b8422388ba0ad2090c6750241084e0ab844b03f1048601381770426172c09081790bd21d5435293b302aa088c116887908b215c415e815718810af62de85430636218a116c6a52766319c5e1876d02da46b2111c85b082e1cd2109c02715de2d540bb875115ed04860138b5316ae2d6c0bb812082f30a1c013817918d2309c62b8c6515ea2d642a1845523f905e633a8179045a0af42e290b10eaa1d4c7ef822304262b9c169860a842742c43aa86a50b8a22a419383170eb23bac0aa81f3065a305471581fb04250cb6858875511522252111c6a51152307c62a8aef0eb23bac715815503e6088c0fd8816862f22a444a8af2857b009c4548c5915ee319c61485cb0a8649e2116c02716a62d345ab8b5b0a8611541924093847a024a0fcc765213a1d620bcc675004e05dc1168179004e05dc14388a903f21d54352871b057a150c18b8b570452310218bcaf315722b743b642bd850e307c62a86a716a508b614388a9184e315c6328af516b2310c22a8543062d07e62f490b10b962bda0cecb95277631520bcc4550896306a0bbc7af159e1ebc0ce8b38814f07d40bb4091834a019604a8064804f009c05380910bb205e411683e703f20acc20c82ab04aa4e348e18513021e04c4121422d8122009c05382bd133a10642a88ad90b7e22a44cd8999132e111422d939082f3009c05380910bb205e44ce82bd083207e40d884590aa208b20bcc99d014e258c2ab8178857b009c20a809082f305e44cc424f85861132116c5bf1152266c22289a108a214f492e41f988e635c40ca857082f3055c2df88a912f625244cb899f07c20af20bbc35107c2055c6ee8432820b152c5324091934a024408280a70b02093c38441058122297462380a710d211444549199185d024601384170122009c47e85c912061c4c46688e3020a112c39c88ff120e11ac8d981f5100d041647e85c90202238a048c139084a024422b844b014e04146218177182d0416048873908ae112c01380a7020a05e46048177185505e62258fdd0eaa1cc40bc91dd069a49d40bb8c3e82f3115c1168b4b14a6304c23581f525ae46ca082c0910896029c082817718750246383872f004e2d641968c3514ca029c048855107ce4e5c235868d0aae2bd42f081f88123009c5ac832d1782068461a8a65014e310c1f0873918c614bc60b83c9070e02447b4845902f11ce62a880a683f307e430b472f8e0e1c4c384c72f014d14be384852e8e5f16fc454871b0eaa3f7476d855718611c4e2c080a68e0f22a462b8c2f0b9246ac053886914b91a363f58253177a125c92145818aa22b622bfc1570e0d0cb60aa81570f36310a127c451133508b62258457181506be2ef84670b75029e01388a9035e) (ReplayFast.packedGroup 6 0x22c23cdc5fb0dd738ac4bf4047825a172c29e82b90bf6011c45886eb27de172c2f4875f0d7e1d54352864b115d1bae2e585e90ebe1afc3aa86a511d2192c5954047825a0afc02381dd8b9617a43af86bf01de06846b2892880bb19bc4b240478b9617a43aa87211106196c02387312342125c3a985fb0b7a1ed44c0896100ba077232bd3fb12f90afe09682b9131a03bc4ba42b9825a0ae415f82e50b9617a43aa85bd27f617ec07789290a8238ac595844b12ce25944b58749064f09c48e442bf825a172c2f483270eaa1a94458892b0a820afc32b897e857f2584129805b03ea0afc4c881550f3621a2193c5cb0bd20c9c3aa44c184e2100a193c5fb0b7a261457c892a85cb22bc38188aa8573172c09682e50bd21d5435283270572234c077896e85732d1444e889504a60ae415f8bf9058205540ab8be7272e11ac209c5b10c2d0c9e172812d0b9617a43aa85bd10da0c9c708896e864f0a545f686eb16890b9609685e70562172c42b82e50242226409685cb064e493c7ec87550d4a17ec29e8b2b09f61d7c35f87310e42048426088e5123628aa193c53d0b9617ec09685e90eaa1cc434d898510f60c9c8ee834d1b7e38ac209489990460f248ee910d202613c419a83391b8d21ee2e585e90eaa17ec29e87312646112c4c191c927d6182a3e0c8f30da11a6e2289322864f25fc193897c8caf042c22a88991c55136e6598c710f4a308a26cc5410a76293221ac5410a7e28fa209cb3d03ea2902194c2951c550c7e3e082d18672372a13cc54d08a60c2432b411987ba172c24c8db7063a136c13c841280bb17a43ad872b0932136402e862710f60ca406f81190a760c7c3a9869b249e10d483082d107052bee5218bdf15f315049f6431f89320c7c26b474989964d6c3a448e796ca28d23a4c7492321234e4698eab11cd246e0d082f3040e4052479c1691c2121b648d88f317d90a9e2dc82a68a5b14b4436465f8b92197a15bc5b5056d1f362d987cc95ef06540b1482387920e1a149c5bd104503fe14980fe831716fc0c545998bf242a2224c05920b908ee228937e817f166405f41f78b7e07da0f6c23b03d90c1606d8d62800f061400342b7860a0ada217c449085d1cee2a4873a95eb3e7c7d283351f512bce7e28fcb067237ba578cfb51bae0ce47d84aef8b72098c201471d8c160d9c06291c10e391f362dc87cd272d156e2ef855a95db199c2a588208ab7119c2ad4aeb88a232aa574c26f08052b9e2258b8895cb112c66b4add889617aa1f2c45508962c0a0eec25304220f940ee468187ce11ac340939695b3112c51749458eb6189c32c467d88a2286a153c257054d12167e984851ac918767158bd28c37114422b8c8689f71b440b68e10893722bc4a2896b205225a21f1cb9f09f62e62141c4511715077634d811d20720a0c0d6822503ba19f430d849b07c61872567c03505fe0e5a561c44b1631219e22b88669573115422b8a8d889631aa531c45508ae31c252bc45514ad297e22b89b094bb00f44ad4a5b861e18a252cc5c90b962c3a389c4550e26141452bc45718e515d61ce85748c3f068430f4a5589f6129a397ccbb0e5d20be1678f38894f129c4174a53812a055c7104a4b84a6490a524c5ff0bf625ca514c5a12355287e22a8712942b26a48d545a18b42172c2e38b0715fa409459149a98b8e26a24ffcb0117a20b0c5b5490988aa115c63b490788aa2f1247cc45508a22c1242ac45708a226ba3bcc2cd0ef120c64188a1d0a7a287a418c5410a962c9214ac2951f9a2fca412c053006d13460d284d08fd711646a1470988aa115c57c458b88aa20c2203c45508a226fa096c12d104a242449684071326115c38489a111f222a42de86050d5a25ec7558962880f04b427b84070e6a157c34183c9048a3da49b08358880f00f40968909120e162c3f585c7080e22a4496885513411fae20388a915e21fac85949a98b92172c588458b89ee162a484c503025a00f44ff8957127625c43818988920f04b4296490397f6150452448fd859a366247dc3eb096d04b627b8797025923e647c8a530a7e298247cc5410a9a304a096c12d007a04862f381208faf115c2258c808f9b11ac3e642a5854a2eaa3e6c6730c2d08563e687d7042923866e28dc7067e3e82466c45708962bea44eca4717e607d45a24895948e2fcc02d8b4490cf112c63f412d825a00f4285898d127e256c503870312e9195e1fc86568e1300f44a4412da1a204b21fcc5a707f1029e12980a68e0707d440d412d8bce19d42ab87090e0600f42f381210a120c6c4aa403d90ce04b401e801b09ee4d540e881d3111b04ac00c486789ee133401e484383a24c3233cc5b508d619e23d7c2dd113904b6096884310491e1e2b3836481f303e408b412d803600f409685e10aae1ebc0e8930d03a61e1c019881710cd21a64b0815713051ebe01e812d0aae1ebc433c5e70845218e5e5892f0a7e292a42dcbcd0a9a293242ac5412355214e9398459276904b6421812d1049210e01e84f70f2d20c622b89a88e9312843a44249816209223dcc5af0b6e16d412180f50262030c0cc87b8904b20942f386b2904b142c2818a00902f0aa412e84b6900f4c2c4a14805a5c21242236c46d0921162e9aa801b0b151fae62d854114bd1fa613584cc825b13dc01e90d1098e128c26681d304d6)) (q (ReplayFast.packedGroup 6 0x14e2479c5ff173923a647485470a8a150c53748e991d22a942a68c8e91d315242a58a7291cb151c2a58cf8827b04f476348e1a46612b2357c6af028204fc733488391c2220c19c83431f6523867d68dcd067a3eaa3dbc7d30f6e0ce470e800511c205ac738488b925a222c2a6899291c339f419c8e7e91a70dfc8ec8214913b22741d783b5136922764f783b1135d226679a8de1027e3b7a3dcc49d0f7122569ba8d7690af231c42b895c9117264c4d29381134d220e6e783351ba5216663d8c9f08c2320a428d0a7156921362e08216903b042c4ca47b18f6222aa3c1c49904a61e0a3d8c939127a1ec4498474793d6270c3a38a0489cf4f3c2738ff88fe72164426881d0fe61e8442846639efe3df419c8db284f73e54767827b1ec514a64d485ea822f00cc011811689cf139c180417982f214a43318c4e8ccb03540d44215842a199243dc8c713b2257442f811d1dc9217e4ec831d14051e16470887a89e313c43c2885f1b8d21ee6e58fa9067a3e9242bc11d13b11fc6651811d16111fb688a87c1a75e185a1a5c3b106951ed637892688f631154085830d1db2351a3cdc1f515051e1694f87b0897b17043a78725061a12f42d48f6a8e5b47748088f688e07464434dcf431cca014404c80b501ca0dac1bf466ba7f62a3232bc45714cd192e22b844b14d5187622b844b16bd186e22b844b178d168639c846b051a0e8c1b380a50a7f00cc0af452588962f5225ac7390ada0f2c9b04435a496112c44543d982ae3362165c44b13b909e68f5846704b507762e48fbc817f02fc2f54047808e256413c81dd008e11544a641dd886a04b402382790c0617ec0ee4279808e04b42fd93230a82249a103c5a10bd504664498272808f011c08c820704f20b2c26c853e859709e425a8119008e105c5314279808e081c13c84d907b204644e285cb025a17a43aa86f10d4a25cc16589d484f3046429282790a9a26ca13cc5cb025a17a43ab85bd0e9a14940238119096a105c2e5812d0bd21d5437888a9138a09e44d94525896a011c08c84170b9604b42f487550de229c453f8a8b2526298225ac2070232011c25a861b09b2115457544b58232172c09683d90bd21d543af86a50d7e12d45958525171a2a74161861d1fa114960d28e1112e513669ad81130f09081e08c85cb008e04b42de83d90bd21d543af86a50d7e081c26c8aa30a4a2e5c1618fd1039e187610582ec8a4b115420b8cae89b3046410383d9008e149426c84170a7f11544e245258b9604b42f487531fbe1d54352854b191a466c51a83c90da236f40ab8ab126c22a5226cc119025a12d4595420787b204644fb85cb025a17a43af86bf0eaa1a9426c82070c9611445c644d9825a152c54e8a35034a1cb2103c5cb025a17a43af86bf0eaa1a941038e6e896b17fc4b943d98232262a0c5c5e90eaa1d5c390818a85931bc41ec42838c46367a108c1571b350466108828302321154498870312cd084616482830b96046409685e90ea63f7c3aa86f10d4a17ec6de8b2b0a8224c41088a3b05962a42108c5410b9617a43aa86a512520b0c368821102ae0f7425a8a8485971f048f042c98506172c08c812d0bd21d5435282c909f62dba164c5cb0bd21d7438c87550cd617ec2f593ef0a82136429281a526be467c7088cbd1ba212341c787ed05960b2406f905e8a4b15045438a3107ba084226cca2d1c6a29ea108c5cb0b7a08421fbc5b70995084640d852504210a0e023841705050a5629f8a2a8507011c0898283052a1d249ad86ea8653074c00c429582320a5408c812d0bf62cac2e585e90ebe1afc3aa86a50b7a1a6c9fd864b16c10a562a0853f24ee38d45154283808e044c08c812d052a0a0c2a08a9b1c6a28ca141c5fb16560a0c2fd85bd0e060b0c3808a9a852b172c2f487550bf616f429e84971656472420193f307b6084208cc5cb052a046421a812d0bd21d5426c879a8233195c19490d10b9604b42f487550bf6046452185410c3904662e5812d0bd21d4c37d875b0e5617ec4bf84550bd604b42a08903023228f2194c3f70cae2f6409685cb0bd21d542fd832887ef14f432b85fb0b9604b42f488570eaa25fc30e87b507ee17aa3dac6f108aa478232bc295086b105c02342958bf6172c09685bd0bd21d543ad87530e561bec14a84350d262bec2f5854109b2290451e811921a2240a21ac0470226195c21a85fb025a17aa21ac541086a1fc43c2c7490dd73d0c47d8402852b04b42e586eb0d2617ec14a46eb8b96011c08985fb025a195c14ac2950bd5195e8e493f086b317ec57c42e588e20afe1ac84b881df4d5425b84cc808f011c4ac80471186011c0778047131503be09680ef12e5081e49e889112e5011e02388ad008e04b417282bf05ca011c2f382b1040e04b42f787550bf616f4493854127f607744a583c910460dfc4a790d1221a404c4a48957063a13c2103c12d106217bc3af86bf0eaa1cc42fd85bd124e07744aa81a127f6125c3c282f31296081c1e492d706fd0b960238946857f17bc3ad862712b6196449341dd8d36254a023c2e5057e011c09681dc808f0afc29d8047025a172c2f487550bf61bac2e585e90eaa1d5c2de85fb12560c6432b844b0e920c9c4c142b983462912023c047057204b445f89870f6a172c2f4875f0d7e06846b289388f6b03bc5cc42e585ca) (ReplayFast.packedGroup 6 0x32d46588b7311ea3fa40fbc2530d5a07da47acb09196e2a0c7558b7289b7293c57084db179d024604888f489b72f8426d80951c1d07ee51181fb154101964e190c10342019248ecc8916d22bfc3d38c7a91ab293c5708bcf17c22d2430d8be9014e3002048d0c111aa2444048891c953f16fc90786050e9e1ab43928a6f1dde1e9424b8cfc953717fc2fd8ba49533293c5708c01179e2f845f48095023a0d447094a918166166e16f859a92472ea44918a9118052a5e30290a90d7e359451c82c314452a4e5278a3911aa288c1178a9895232ccc1178ce2950316ec65093f68f83445c3e04a7982c606540cb8616949b15342a38c9c8cd716f42f585e914c611543358754946f0f542784697a6220262008d3ff00210c1e34b8306907b20f454f4125895a049401b494d9baa4d4421f412b929a04aa3c0c4ad0bde16ec01a90088bdf12b401b8ccb158e14e2227c7810bdd104e2ce85ff089e2e621ecc3d90a8e104a492c5430a96055c54b47818f0214943cf894516ed1e7e22a844b14f11e063ab874d0bfa17fc4818b41128a28ba18cc79f0e7211ac16d919705190b2602385bd0f021c2401483e50c06205430e892520761d543af87570d4a1afc1648a29164e0c6450e4a2990360b0c36882ed0416104e0ab8a928593150c2a58a81152e0b2451043e5808e1c240148a2927ea0f942928fd91c221d543528412945324948d5470991d21c2451448eb91d231b438d4693994a0e041f1461d8d26150c2a58a3687c70f8c492903b23561d5440a88eb0c3a38d452643e387c617bc9918755102a23ac34943818bfa17fc48d838127ca2e0247cc9a90f0213ee2de903b0eaa1c1427d8ca50e362054475861d0d2638d458b90bf161d13ee35280470b7a13ec38d881511d61a4c52681f38da207cc7e846939466151c5cc44fb96de1a4c27d88f88f03179c2ff83e30a2e34ca1c0c5ff0bfa240c5178b4107022df230ecce70a8e2a6a300cc850c3a2f221d9c5fd0bfe240c5178b5f16822df41f183b30c010f8e3c083e294db187430d4713a3824ee49b0461d8c961f5c30e87131199293650e8547164d290e2f3850902091c4e16186248e13241c38987090bde1d5435284fb08aa115c5ae441382da1b42014c46b0052243c209444f96ce2e3c5b883e3089d23ae2a1909911d628dc7088a20924b171c2e58b230b3a171c2e592e9165923ae0d28a90902b20542a3854b17e920565268543148d1e2e907929711ba1e2c40a8b2f03421f623c5c78b1595237647588d511ba2484488825303ea115c694923483e3011c1928925148607c4286481583420bbc35186b70d72055c3528e2b0d3e3bac3cd8383056a32fa162ca6d058a20520fdca3911aa1e9c54741f383e605540fd43ad894e208428683ac953f324c2a68aa8923f324448f8cfb17ee2a7c2fc80d691fb17e438044db947a23d2049c09319f234142df88fc812720643fa809319f62ac455a409391fa16fc26d8b9b154e2fdc049877e91fb206444a87f5243a17e45fe8cff165e23f45554abd861e36d4076405b808e30045708a4f00b62d2255dccb715062dcc5848eab17b52ac69698c048c531e640a58629103127de48489f7120d2a961d4847e95471abc0064a9f97ee2ca41668cfa8a1b112c2868beb15ce0b0c58d450d953e0b34169850c953f432c56b4a859d3237340a08f28833f067c1e54925a7022a12472ccd1124a047459b489591ca2acc2a18aa68d5f1abc44a8d6a953b375c79681411d3d2a2e0bc8a8a946328c45784a9589fa3af23c9d1d9065e00d43c94a7b94f62062518ca311b9a0cfc7d54a31868a0cdc6e74347868e05da443c74f110e28c253dd2ef0eaa1c842de84a70cce2bb453d87a5039e0c945b54a918a96150c54f4a8da7a24a542b7415d82ba10fa545ce9d1e5605a47824a87808e2ad40238d03175a30147558b3692e7124c4b949b3a27e4f3c24843478cce129c4d9879915da290c0a58495068d15962528565203e14e2542ca8505a60b3459d4a8595760b1c5684a7f973607d45534a7d9d160e123f7c17702961fbc2534a7b9792322c22882c494df29bc5b44a738602405c96049c59b0a271478e487d90fa3ae2538cf771ea2083472e4a6f979e2bfc53a8eab193128c63a18cfc8f3732dc3cd8b72945b28c45168fab06823eca518cfb514623eda1aec4ab024b04941ae4a6d97262fc41618b2094d702cc05a85768f2712ac989414b8f26052c1698abf167d299e5228f9e86c729ac2a4854b14cd0c1e1b183068cd3055c3344a559bae3edc19e8fb4948b291452a8cb094d729f42a68c6e942f011c40c8a16948711543cc472388aa112c654452588aa149226dcb9b17ee33ec97d8cf2898716fc3a692bf09861c8c81584da8f331e64515cad3058e0b3455e4a1797362ca467b825314850cb62a5883d0a9228ac50b8a6d065a29aa530c1230a712956184830d19212916185830d18e9290e5cd9235154d2906972923a908b152c4224a3d834606845f744bb897621b251dc66714aa206251ac91d034a23d2518c3351f6128b619d83371f5927de1668708938b0ce478f49c396d22bfc641822f179d237e46f88ee9367129c27e866692e716fc74d48fb806623ea4a7c3d309e125361b1860a926317f42ff8b86923717f42ff8b7e920717f42ff8b8491f70d8c9fb435d86ba))) (q (q (ReplayFast.packedGroup 6 0x1204235841701de15440239361078e0f2405291e70d524f3c476852d0a3a3efc7538fc51dbe0e540c785268d530f2433c826b0b1e13220aeca09128225dc4db89a510be07d404a8e4281df105c077815d0052009c237c04700c61aa41868a9b1416280c22a887282bb4f2428c8247082e04140ae8a450d0e3e2a0aec10502a21c249b08d0b1a724f3c19c8d3a81df11ac73b851f04d603bc26483ef0b5e05721ecc26b0ee10b961ec846f05ca1dbe2a88047131e1eac408869593ca27c44fd89d90b7e1a52172c46f07b215443b783c924a23da428e82e48edf0f643b3c5510cd3011c053c94113ca112c053446f87b2067c2378551008e204433484d90cfa2fa45ed8ae117fa2f845a48bef178230042e087828d2b116c34a467d93ca27c44ec845b086119a623783d90aa2011c8c28941014f279450489d912ba25dc05389b688df0f64334826b0aa23da423784cb1b764772218c9e5139225742188976842327944e4821112ed19a60cf83d907c6154420b89410e462354907893107cb28244e4895d12ee07d42e08ab087c7154402343d992b20f64498889507c64614214898f004e4f245058895076a0f943b392cb154d12164c79185112a24c433483e58b7e069454b43e387b225640cf841703ee263c3918293112a24c430286ad0edd0f664ac83e507034f244d48381090a011c300835d0bd21d543528519048e0cbc1ec83e30bd64fcc4678ac287c7180c1f14485902a4fc42f543d9935217a43af86bf0eb6189c3aa86a507b217ac9f988cf0cfa121411e87d11f19180647486010bd50f964d4819f12b24f2428c8247082e0f945bb89030f3e205450a479f92062ddc2f485eb0eaa1d7c30e86a50d7e1e7c2a589250da228823cfca29164d0f962de85e90eaa0f944478525102a1c6a1f2c5e90eaa1a941ec83e50f3e17ac2fe85ff145d0f9611e8d2f07c90f6630e854307b2151c3688a1c923726a455c85a58bd217ac3aa85fd0b4a17fc48d872116da03b45af48a793e227244a089770d0e17042a388a6801f2824501894112ee1a1c007495984d6377a48ec35f23b5067e48e819f12434724211491d81160224158883490f713dc8a9812c8f0b293453a8545156515fe4f289d912ba15fc4bb44299262330c66a83e1163e33b45c88ce90baa094c93240fd81fa10a234dc5290bfa17fc4b546138a8e1514497419f833e1092194d10b070d067e0cf8f430845067e211819f056209cc19481070266011c082852d0a3a0cbc43d4329808e0ac413981d30d3601ec79b8329266620d2194c881118d067e211848b056209cc0cf832903aa041c026805102ca100c2d8815b0f6e0412194c2b1065209ca0cfc2b104e6008401881b903a204cc0b287870aa214e428c91d90ad2041403d819f0c260b7c05880990f6d184e30b848f11a5067e15886130c22067c3c248f584e616ec0e58972914b141c25e415d82ba06c20a3ccf9154e29fc6748bf717362ca40d28146896b39dc25a85610b41221e54d876b0dee2de46c68026845f2e944ac8921045e337a414cbcf123a24423f8c5470e791e6e3f889128d532dcc5848bdb150632e43cd882880c72fdc45286a900c51f869a28c688f5f17843d747258526004c3f087ab11ea24c4013830d0e4a13f444347258e4a2ff247ac7ab05262a6c0098b7316122f6c3cd8ab08ffb15741b54725926216fc3a786050e4a1ab454a8ad08ecf2afc5fb44f99262004c3a687670ed51346498874f0c0a1c9435687fc89670a4c44a874f0e4a12cc5fb8bfd1a12300a259c293112a1d3c39288f50c0a1ab427c8ae709a233fc6668b3323c6174c12984b289a334245978aab19da0b0c11e84d095cf2ca40f987e091eb2e845cd8d09175113e647a8b7284530a4c44a874f0e9a181431386f30d7e1ab4573822917c22fbc6648bda845308a447a84f9199a332467744f995f233b427c8aea95f306946648a8f16260b0c9b14aeb8cb22a8247acb0903e623d23b3c6f30e1608a45758767197e332466a4aeb994632a485f8cac84532dcc5bc8cc9172107de4988cff199a2ea465c8cf9166608a41ee81f68edf2b443918931004e2bac439830d16e62c243b78ca88ffb08a43fe92dd17ed1ff657c8ad084532ea43fe8b330452338a57ccd0915d52bc601393c90e460a4c498874f0e9a181439286f30d5a2bc45fb8be11b1a2f6a578cad123c62bae5cd8b290ede336a55ec59509950c7e7d28f9f063e2bd20fdc1fb149d214e4298d9c95534d9c2b9456f842a009a1b3c56f06ce4a5406291c1087d221e2df888691db29144764a6f8b4a2aa23d2ca45017a235455e89c3205e0ff437a86ef0e4a427453787a515a11a1634284cb01161652573ccc519623324674471388d61c4c21f85b110052b4e0138a450a2d2b465d08cdd0ede2cba55fcb9b05862ca228bd3c90a2e397c784816b1e69018e67b8cf919e629fc03147e197ee33dc5cd8b290fc22a9a53fca7f19ed22964528b28957b324467b8b9b1652336c55380a71989229667b8b9b1d562a9a447c5fd0bfe2d02334cc9117362ca46748cdb154e025433448718a7220b62b4901e8e3b1c74665860a900711ac41b47a1914a20b440188710f42223a558cd970ec92aa62fe85ff0b4e246c5af8abd16d91e1e3c38538952f42a454b87fc800b38749e58004938724c45848ca91946) (ReplayFast.packedGroup 6 0x42fc4ec4063811e011c048800f0f9a018c13388931ed2263c22c843080c7003c12c87cd02ca023c0c780470f56091c28c93c900c6263c4f285bf1282067c4e181f70e4608f444381571df9067e00787cd031e023c023898f2792146412b820311260424089909b033e08ba047c091031e003c12b85b70aa20d7453093c9011e0d7c1538293039e32943498931112a08a44c741cf801e095c04885b714c20d7c1ae808f054e0d340c7855104be0414164821113f60c344e44091831e003c1b481cf191a0e041d9855d0826011c12c85b927ee212c131811301210ece3b3838186d2073c02390c11536063c9e48147153e009a0e7c369031e003c2dc82590aa20ecc9fb808f039e10b420741cf839e23a49e48519135210b46368380885b095c09591c8839f098c0e743b386d215440c788e927920ecc860848508510da600787cd0cd2003c3e6818f04ae16e42a88ac7048e14649e48369085a263c4a0846f08061aa40fb446f84d24f6c004442d885a063c00785510f9a15fa216c18f001e154447493c90a32091c12b87cd158e16e4201826927b60024325869a86d3063c007855111d24f243e682b1082e0a4c48d8ab9131e24c4114c1f70e7a25020e3d1c90e05063e007826507ee003a032c04709f2235200bca8f012a31ea007c36908de10b400740138a96153463c400f802e11bc0328369001e04240c78013081e08a42ff8976831f005c237836909f6003c08488f909b5005e237806506d2003c2168109031e011c24f84db06be005c0e38a6089b726a463681fb207646ac3aa85ff0b4e1bc41fd896683f7184c49f854d136902460fd909b02124f6c414809109b6068404a8e2680cb01941b4841c89f3011c33e406589f20da4007811300ca09c43a4876e80cb04249ed8551008e2354549920f00ca024227cc36909f6003c084846f0a2e4f24149852711f2225427c4527852632944748a6f0a5213e228bc46f06d2003c0848527022204343088517008e325c3424517a27a0d743c084b70a2d18462378369001e042430887850d0b13e42e089c88c230b94023452788de0da421045178a3e474a237c00f06d2044c21243698a4e13ec007836908d611bc2a880470a2e12441e481050a5a14745334517882e26cc082852d0a3a0c7a237c00f06d2149c28b81050e2600a423745178a4e4f2428c836909f6003c20b860b23b20c7c08243698a2e003c1b481130a4e042408286850792477424885510c22439a342c551008e1e922bfc8e92792246a28bc00f0a4e0da4089857f020a146408885170c4641ec4694517801e0da408984fb0a4e041436682c913f6272418685168aff4f2436693db11d2246c56943698a4e003c2bf851d0d0a1a0c8ee933722ba15441b446858a4e003c28e852d09f604241238685008e263c54989230d5308f47c14685801e15fc1ae832f0a4e1474296810509f60c7a2bfc767001e13ec293857e8c0300243d4457f820a4f2428c9207063d149e00786010222043429382710afe494455e457f801e09c46ef4527801e180408681110a4e15fc3344679939226dc343884d12811806007860104e21d242114601801e149c334846b08464f4408a857f84e21a12293c551001e09c43b844fb84da003a268c8c7230a15fc4f844b38aa212ca261cce9034a2fda1f1c9cd13aa26ac5298968833f215c4a0897703ea3b12077c44b08aa26f2007c0ef04e6130c0cf800f085a0f8a259c0470e490f8e14981cb0a324f241f188f9112a004c2688d3309650f8e9e4851907c6103e4e48a0b136e280c4fd840f13b10f8e63688e913520e0669985ea801f003c8e4876e801f041c0e583e307020f9c9fb835f001d0e061c0898f112a24c434a43e3a392072c47483e313f643042df84d087c74f241d9c9a9076618020cfc4c307c610b41f180ef04e6074c0e8819f09b215448e480470f420062261c0ef04e6067c27d87330986149c1e493610aa21ff48ee4527833e03bc13984fb09861ccc083852708d615447a491a927ed149e0cf80ef04e613ec3b384c38396130c2938029001d149e0e584170592225457844c38396149c20b8679008e018c05e8a9b11d24f2426146798cf211ac083887106c2200c2d8939702be02c48f2452791d24f240e5841712362bc227dc0ef04e6067c1f1841709f60f249b08551008e2a6c504898f140627644ae894112ee272424c85d304a63aac2e0902f224113ee79b87671cee11ac0ac8551087a011c99a91d902b90f8e077827303960b94007c047001e282a1e3c67b1d2d0b9624f88f681df067c17280ef078e0f8c2a880470f562a6c8e4829309f6011c0098a9b07ca263a27dca231472293c5628aa089a727ec4ec8977136e27241ee85ff20490f8e1e3819f05ca03bc1f184d9085b1544209c047149228244c78941002615041f243e381de0f8c4f8898f12ba25044bb89b7034a17fc161854d0d461c0417781550b821af44e487190e9615c21e3c19f05ca03bc1e381cf839e225420941cf839e4f244d48519048e472427d85ff1a5e25d44b0823d1251073e47481cf082727c44fd898f12ee1a1c26941cfa79226a42f487550b7a23a48e48c6d11d6073c209896512de259c4b8840f12d10f1e0cf82e501de0f6402383c709b2063a1e3c04713e2263c34389a5113a10b20c7c98f114e282a077c4270272)) (q (ReplayFast.packedGroup 6 0x6f43cb873307e2018400e912680c3003c12a8029011e0aa42f0825d037a061c0b087970e660fc42b0919b1022072c0d780511cca03bc1c0812d00c223d40a34061805205842b0800f011e061c0e582a904aa178412e81bd0f2e1ccc1f881af00a239940308381025a03bc14f82db203e1ebc0b1856b004e01cc329819e837b003c7a1802902c2178424591f482c3061c014800f04aa06f40e3802d003a05848f481d4838f00a40078255011e0aa42f0829f037a158427b818705b6407c3d7841d0c2a058c24883ab07962ae40cfcaad1022067c2de8376837b003c04782a904aa061c01485e1037a00b400e80ad017645240ea84d900e61fcc8018a36837b003c04781871e86178440b8520830f00a4007808f049603640868247051206f40f288750632071c0c34319805245fc29041bd801e023c154824b04aa06f2144c00f011e0aa42f082550f5e00a4125831903ca044c1f2810d01b21e048bf919b10ea470414443e582c210a21bbc44f0cd50c660078255011e0aa4014824b037b05147c34029837a00a40dbc1b7261900a6007808f037a104c15482550f5e092c8e0811307ca489c20e824727921464235831900524d8422093db0756009c1a6800906ed113e92386a686ef24e42c5893b06ee24ba209c24b0226178498686d503810f960de8843001e023c0de824b01b2043448281c38386165405c81ea84fb051415141bd801e178412a808f05520a8c0a2800f04aa023c15487af0bc209740af82a3049606f41f28413083a1ccc18c8029065e052479b827c8827023c007824b07ca1ccc0de82a904aa17843d7825d02be0fc4893804d00a20cbc13e440f8b2a1be21f2c00f0bc2023c154825d0a3e0f5612581d303a212c44198595104e1eca164d13d0bdd06f68e4800f011e0aa412a824b0f5e178412e815f059206f4026805102b609f20dec00f011e0aa412a85e1053e0b6c16481bd0a323d0c151832f0ae60e741a5c1490add06f6047800f04960b240ea81bd0bc20aa412a8f43053e0b6c80f87af04ba057c3c3832f004e14641518149085a234a164c00f011e0aa412a824b1e86178412e881703a2074c26c80ad017644f453983d50a3e1fcc8018214838f006c0e341b58b7e3e22047c423036a155c047800f0bc206d42af82c903d610040e042c9801e09542f0808f021e09b48b741b5836a108a144c293033e04b42274243a27a12dc99741b5884a003c12a85e1011e10042dd8247022a043c0da84a5232647a42ad820103aa19d429081c7811218020dac08f021e003c39c81310802178412a826d04850586015802f07e1024639981b4811f1094048808f084205840e384230e6615ac007856d0e7216d42f0825507ce158439690a100e6009c29091f5042a41cc00e83ca838f023c79b800f0e720584083815f0bc202442b58255214201cc13e4161812215840e3800f012215842d085570ad6023c2f082552142108c03986eb015a1fcc1358a3681231094144809102c2003a144c08f1e6e02440078739020e057c399832f214209f63db802681231084047800f0bc216d439c88a103a209ac0484235a27a0b22048c5b504aa4f7411a81ea811f10941f28421001e023c8e18413084615ac39c85b50ac2103c2f083e907ce4d2c3ca91f51022009c19582890aae185c123919b0cea09f410a837f00d24434004864b264602445578ab314ea125c1a54413811e155c8c6408f884a1084007840f011e058639c85e126b6009c28e868911a6123c1e582db0c2d023e00785e108421ce48e18255011e157449092c102c2103c013851d08264e9c2438596882708543d187b6811f108c0078421081e23a412393c90a3217842da873911420f9412a83e907ce009c0ad87871022104c88680090c964c8c0474413848e4f2428c82150d5e1e8c209446f886211dc05d8588886302c491744298d624c320e3c1c70845108620184228827002445543e58402003c1f2841307ce108439c846b0a6a0a32209c00f07ca104c5638021084a003c21485610bc229e44d9807b004e0854216d07b0f6d10a62b0851c882720b4207c5b509950f962f08ad487bf0f442b743b3936e02544a04381941217ec33c4369821a044401b435193ca276422d89f0809301248348214837706ec25742c98ad2159c06442a7936227a49a689d0845f0a4c498895d12ee26dc4e489e513f608bc5014263893625b2117c49507be1754129822e84af2d243808b90845f0c3c38f422999d22ca466d815700c62fda108c4570896320a048ccf71736336c648815706a21484785400f801e155c04841cf8a8e150c49c40918122003c2b081ce83ef16d40ac84ca839f011c64b8a9b128227244c7845507c902460488557001d063e4bb89e510ae055c7584091839e02440c7800f0bbe07dc1f39371048e325c54d8941141627c45048977131e1a1c4d283b503ea349c6c041f7839e02440c78c9709a22a6c053898f09b21a520e7c00f0bbe0244100818f0d0229e40cfc247128228244bb868713ca07d40ab8ef8831f0244023414793d221bc4e840918ac2003a047ca0913f6282c4db84970e76009a031c1a50d45003e00785b90122023c031819f001e063c048808f00c6051c25982671125051e2dc8147033f19449ac82a70825051e02381470b7e2a6c3d5918513ca10a43b5870b12ee) (q (ReplayFast.packedGroup 6 0x3ee00e88190f5a4b943fa80ed082e03ec2df8b2917362fdc11484c3056903ee302905104ae1ab422c9309045a0aea076c81905c204cc15888571d8d028e1fb8028811f0184032c01d141d004e85887550de2180c1b1808f1b0e16a40098a6907fa0c3c54440618052063c02d85b90b6616dc030801d00ca162c2fc801d0cc216f40dd923a813f162c1924065939627f44dc8a5b13b50186023801d05c22bb4119806523b20182049c9390a9a26c2030c1050a3a14b45168a310f863e5a02dc18f00b600740238417020a01840328661012617e442a82a70a120c92049c83d191604044bc40618cc214b4030809310aa0c92049caed0a5a1d42030c83d0146322c0c385ea80b7108c014826705620462014c01d005200c400f809f00b6024c05e87f500c20434170881904e603b407d82930f5a1d3430286f30d5a0454149881905c223b408281c71cba04ac2a78a71142e2aec6c68a8e8257089c0ea820f1281045600e881905c2051a07dc01d0052007c04f809300b602f43fa82e1103203b40188eb70996127c101801d0bca027c0ad815c81db091c34387851a563fdc7258a4f012a2f3a030c06101ea00740e4801d05620b8407a88191d8e239400f809f025603ec0198031265e3adc1018f49151a23743c58a988127016c00e8047031e024c02d8029031e03b40868273003a0b840b040ed80b6108a047c5e91b0e1d540098721151203b45344061856209ca02dc029021e0fac2014029803a00a4030808f022a06f402d814e83ab23b47c2414f90320b84476814f1f1d016e00e881905c21fd405e8eb7265e091c34387851a5618143568a871fee016a0dec01d026606f40e4c7ad05260b841588819123e3e3c76393ad061e1e6a0dec01d1d6e04aa08ac08f00c200a42c58047003a04249978047022a17e42a788e90cc246aa08ac909107a19842de903b0eaa1bc438d85ff0b4e0fec5ba408f80c24f6c014801d022604cc04781d5022a283c4bb87ad0fea0b8415888191ca63b1c69893ad012a115c51182bd0ec904ae17082b1048e06f208ac02900c2023c08a84670c160f9c023812b11f61ac43ee81c883ab044c00e8eb705c20ac4123818f037b1a1c40c8f7a831f4cbc023408f80520184089813302ca023c0c741af8896279a0c7c113003a0ac40c780470cc20ac42a782e124ce23a433a85210bd614347cb406180520074030917f035e06f20e3c8ed1ea106f614980bd0fea1eb43b2909d0e361adc40c82e111da3d445208b37175a30144488ab4835f011c049c0930a9e162c33081ae8377199c0a587990c5216b418785f90bfe2daa0d7c6750bd60c940c3c5ff12f1029e2828a0c80c300a48e480608127011c032c54f11d1018600e82e124ce0184108881923221eb4032854f014d019612386871a563fdc5f48c0517c24be45e7406184e60ac400e8661008e464403088670a9e29b2030c66124ce105c8d58aed107a0cb439787728053018400e85e5005201940c38093003a2064170826d11da3e3a049c01d05c2024c136819f83ae3e3a0c3c01d0bca00a4030932f268e103c01181f706cd019608a83b7095a1c72030c27300ca007417082b100c220640a34061803a00a4139806100ca0b8415881618126051e00e85e502b6041428e81511461024e3338aed0f3228ec04981f1061e27fa049c66715da129c0a5879913ee0c0a032c029003a17940329347081e008c7a481f727ed019600e82730bca27d424f85bb07b24d1c989815b08760b843f7862a80c300742f283e7150100a60478029003a179403080650846044433484ad0125019600e9267279223a40778207045d01860148115003a179433484ad080216ea014c273005201840149191265e0192030c01d05c20ac42f28151020a14b428e815b14f628c2014c061011e00a4334801d05c205942f2814709560cbc082852d0a3a0d1c5188f070c4639ea0a3c5bb266214e2047d32f0cd1018600e85e500c2023c100802910fe024e2dd83f10daa332c989408f803a4f2447480291572024c33085a480c34cbc9a3820280534bc4139401d803a155c007801d00c200a404785e1028e0acc20e414788d615447b485a0811f003c047801d00c2092c12a82a90f5e47040a381130839051e2ae809188d615441744061811e00740148091028e003c2f082550552157c90a82a30e661ebc0b1814908de1544873832f0a5a1474013834b15e60d44030816126b60f120b0c8111e6e323442a92eb07c5051e00785e104aa1ccc083841707e215440dd4091801e095404782a90bc2092c209827c8053023c00e855f005248540488147001e178412a82a9054605143e241478122003c12a801d005207440e985e1011e0aa42af921504ba29cc00785e1003a095404782a90aba074c12e81d105920a8c0a28149083a0aa40e881d309b20064056894f0fe502460148271011e003c00e855f005248542f082550552097414f83d50c2a1882030c93b127a24cc0ee892c805300742af8029268e07aa014c00f011e0aa412a824b0bc209f200ec00f011e00a400e8061096a1072030c113239100760308187003a00a4007808f0bc2095435884ed09e615848738147012200a40308796828f2104263907300a20e1420b83de80c300742728028803b00741388186803b003c04782a90bc209740c3802902c2) (ReplayFast.packedGroup 6 0xce476542bb873a15da15bcf5d072a3d8a15ac03d0ea10a268cd8288854f146c2fb42a58bc60a5628885f68513261c4f489c113f217043a2427d927208f44fc4267874a12420b6ca03141212640b64213918a22ac11e88b082df26944db89c913b225041ee8736821f106420a810f04aa1bac139406784aa1774113806704aa084a0b0c5af02c102a622980a8800b00143e9833502de3bd40b78e231ce9096e4cb845b1331095e22a8896837706ec42d424da2c64cdc23f416d93b2283c4db89e502da2822125c3ab0a6508ce89f91d9065e0bfc21e41d98a9a0762117c5c10fe1082e24f822f0bba082c997422f8bba00c4986858681730f141c340a79faa151c29d893c8127178c053402d88a227c2015c02d04aa02e401585dd012645bc9df92a88317275c0c58a06845b4da44ba422992fe0c344bd422784aa07cc109c273020e082e8b79053242a0a840618130840f231445785ff0e89043e12a85dd083e019e033810f080207048b741f383c6019e0339329089a45ba033c2a1053e019c89a41e194fa0f420e1c5430a9624fa03bc5dd00ee0a720a7c30d029d06be2ee85b50b724f720c7c30b0e85062e1ee904a830f150c452414f863a174c81086f50e560b5a090d0130709029e7c380f522dd028e31183288127095401580b727fe1cfa014c0c3018a15e2007c0290bce12c4023800f030e024c28280a714ba263405189e30896053c2a581c2814712c4053850514ba071c4ba40938bce003c04981210316028a090c5e7001e024c0c385bf24ce04840c785cb0bd21d5435281e10a8606bc38d41e197560a94368418f8126179c007895e8243179c00789908147179c00781870bd21d6c31387550d4a00a40238093014607cc4c840a3966a2b8c32c8a248127024c2e285e7001e061c25880a305c61874192850d15b221e497f844b0c4a2e12051c09321621d542e281870146063c0f08ac30c4a249a049c0470bce003c01484b101260f9c3a88a2b0c520c3409041f383e625e20f0c5e7001e061c1638206831f16fc56b8adf156e150c43b40a38146061e0c384b11485061e023854f0426179c007926b0bd21d540f081870bce003c57292672132250a0c3c21303c2063c2f3800f24d617a40e68186831f179c007926b0bd21d7438c820b031e28920c3c5e7001e061c49541e18962179c28e8213001e00a402383c90d06477409082e10f26499c8b181e1075a2952109c04700520d7c81186e320f6008400f93130b6a4fda0c3c54b1322061c4c2420b8bce003c2a5895f030e254a0e3c1f30d5a071a103d26715922b3456085430b8a2b720deca5105c6289a0c7ca1b1426286422e935e8317172c4af418788a20c92076c4510595028e85887550bf2426419285431441027e1f38093a60e46f202dc3e727d100a62f384b1001e016c01486d31372252c42a814f12f9016e2a4820b0052004c0e5854910aa48b2014c1870426061c2f3801d1372004c0e5802911d248b402385e7003a171402d80930c36192c3eb88cd059a1892049c7330bce063c1f3841723922ba419581210a420c7a02dc907040e295c4fb86248053061c00981cb008e179c00e809300523eec2a78c948053004c1928271013e112c8e489ac8027004c00880ed1361004e00880ed14be00a401e801101da179c00e8013064a331c2e4818b0bd500a62f380ed002200a450f843500b500a600885e701da00740c5801101da004c52c91aa802700a42f3801d0a9a03b40088a47107a1714076803d00222a2405182e7037a0a041258109002500a62f3801d05c20044076866700521fec99f8d54838f1dfc6de418b8bf223ca0b6c461038d03b62f3801d031626e4076816d0502062c01e897d12ca1c3c0d088b481db062c0b680ed0bce007401e809f18ee24245b585ff0b5a31f2076c0ed0317115c0b68549007a062c18588a90cdd05b60c3816d042714244c9416d830e084c4a585cb12fa17a43af86bf0eaa1a942f3800f13720c94938816d0eb22592109c0110125061e2a481870417142422b85e7001e25244d385f92165061e22b85490bce0c94007895f030e2caa0a7c5f9059a053a0c5c5bd0316167c2ce9240840f115432b420387460ada0fbc41b003907c61db881e83d717fc10941e58bc620220eec0590f1d076622986ce80db022c03641d58a7e3ab20e4c5e70039071e1f0842e814f029c4fe41c39272141449f41bd908e211441d40d3a4960f9c12d406188a60c24030409781a6025a0ddc5470a8a28fa0c7c46906c246ca030c5bd00c21d542f4859d251501863788060825316bc2db829f02c204a40e141618b6a1a620aec3a908f9053e2de85c52475051e1928187264504ae22b8378822b06945d7410586be09341ce837e80c30fe438d4011a2fe004202ed311013900460c785e7003a132c02e84a309420aa412580d9021a0da40e1801080bb179c2118749020a01842f3801d0ea20454192805d08ae25f202ec5f9058e017208ad0fb0a9a2594163897c820b1d2403085e7003a25e44dc88070bfe19ba080c5e7003a26444a1895f12f2272c22a85cb0bfe0b0c2f581d90416206a07dd13d008d03b62a5892e81472d8c2a68a3281271b4c049408f91ce2d9414a406189ee468c096402980c2028c01480bd09a500a6051808f00c200a412c8251003a03ec860841701d9))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc2ff88ab01be231428985151182053c45f40df89ee08ba035c41504ea01ac16082c300c635c44b487eb12cd01ae13a85f500d625a40d0811d1e36445475a406b882a09d42fa80df10d601ac23c89ba80d7037c23c81a102160d5c73c89cd225e11ac9b0806b26ce432206fc27505c2068478d406b890209d40d088811b0a3c5475a815d03c60164035811d023625a43e589bb0cda0b0c4e6829b05c247cc235824100ee35d410e8f1f072a118a03bc4e3240d00960f4819100ee15444d3897b004a269407e84f721621d7c35f80de832300944d280fd09ee009c4d390b10ebe1afc4bd80dfa642258a03bc9a1004a08ac113802501fa13dc4d2899f0b8e17a43a98fdf0eb61cac3aa80770af612643dd87bf1a3a0a3c9c3920909ae06442c78591044a0e547918f1501be4fec870422b934203f427b8025134a133c28789a30a7608ac4d390b1241a1d6c2068751043e189c27184e50322161478f8f0f071e037c9cf422b804a0072113c01d134d03f601289a51e4e00f4096894901fa15844d3831b12f503f601280fd134900960ae899b08a2009495489a7132e117c2e791df0e0e25ea0aec025083610549c588b3132a08ac0ae4025845a009420d84150be222cc4ca810b1cf208ac113851303d100964cd8025132d08b628a81e992f607a44d1422b929222cc11b899683d3091c496823d1e2905760858e7881fb13dc09691530a5901de28f86b31e4d009624084f7004a0e741d383a307523c8c78f8f211e4a102c22f825b08b63ad44d391b30aba107c4d18139029203f41dc8d8511b21922012c481045607a44d185150a26009c0ae89a7004a030c0cd807712f63a8c4a4422b89ee3c9422f825b134e009c6b893670a2a14444d1857301fa243c4c941e989ee0c0a0ebc38b06de3f920bbc64f0d8e102c1ca87df1add04d601f806f27c203547894127a3de08ac12440638f7a435a006c26b056209b4093800d026a4e8c0314135856217d420a81270bb601f402b807b090e1f0c05980b1016a00848e481e908ee06c42cb913a80c7003415885f504da049c20a91c90806018c56783eb02ca47b41cb8215004210b2006c26d056217d409385db099a0034886807d00ae01ec24387c3016602c405a84f50042007c0f4815f05d21a242cb82771942452c0028026801b097c006412f93c6263411689c68173118416c400d84da0ac409385f5099a02e420f85db025e04ec00681350f824ad406180c525023b9a006c41f0bb604ec10a848f07561334097800d0ac206c40df883726ce0b040ca8177033b231445f8507061d05de10a817708820df43db4177a33608548738811070a41ec01081e905d2124c16b80ef058904ee0398b8304cd04be20f8557025e085400693330f6e0f243d1412f86022e0c09d400d85c228c4131800c817302e4459819d004e0a1c4ca8455025d02e6459826d004e05dc170841f01720f240eb40b984da009c0bb82e1056217d42cb8fa3267e458c85b80b903af075c54243299266260411e89d685d316ec56791f4858b098c0d081bf05820b1216bc94712c2262c495886914950b1612b887d21520b6a131c2e11462199c3cc87bd061a264444c81a1036b3cbc19f8d88827747b410a412784d6049a031c02702ee06d40bc82e108ea018c9998ed71d3a04ec79541b5804e05dc170832c82b724dc499892712561e9c49441278652056c093912f221a01f402b80b101d247240b18004824f09b41a593cf07560ac42f985f506920ca40ad812705ae4724577840307d604cc1628551088a03b443e81b5115e22b445882c305d106d640882db068e228c24687170dfe098c1618831036a25521a5c2b10bea056c903821486930ca420a82b08653049c1a482b10bea0ca21a4c41f04da056c158812705ae17d42f9920706920f2410a434986960eac24787a3069206c430b8351832a1eda1a4c2e1146227dc25387990296199c18e830d09fa0d221a5c215227e1242196c4751515056e16b802704da0b840bb82b10bea056c143899d132a22cc4a4897b134e24b42a584550c3d0ca624387c30b2d056e0138415239211d40bc8faf1e563ee425d8f52825f25244bd861f134d049e16b826d024e1f0c886807d00ae01ec05980b1003e0b7c0af8005004e0ca2093c2d7065a04bc13682b10be60d2c170851b024e097c0ad8a3106a21e643339333061a21821a8c2e1154628c21a5c41f0a36481c43582150756123c6b882c1024e1abc187412f91662074097432f88aa22da114c229130d095e2df85c1138104be454819d132a095c4cb4127824e04bc500432d84d60ac420a85f305ae09b48e4834b065e1f0c886807d00ae01ec058801f02be0014196432f8562105416b85f304da47241a5851b04be0b1619782e124ce056c518821515da003433382c50a1a0eac2df8e62865f0b8423a817902ee0cbc7a98faf09763ee21a5c51b004e481c1a5821500fa02cc05882df25a10d2e3e7829903610d1e4a9811d139d0cbe7998f0d1b22489479e432d85c20ca60bb862a863302cc8a6430f915622c496588c480c723fc031815711c50b2e2ec82cb0b350c0e4bd86bb12590ba622288bd114622c216dc947023a260216bc2b10bea1fa2031c8db120223bc03188e2859703142388aa88593395c6a683391ca90af67498d6106723a4209fd0dd027e) (ReplayFast.packedGroup 6 0x13e02c8185071e1f2431981b4800700040598002808704e412a8286807300e474282d71e1d00e60b88f0e800f3d6c19f82e9012e010c6cf81350c6a19dc0008f0f0102032c0388e3901c63d5c0038431090206a417581df1eb1001e0388e391e1e00e477b81691d0a013c0008f5b012e010c003833f05d2367c09a862f0d823d840568427077e3d7c17e857c80733d6c19f82e9012e010c6cf81350c5e1b040008f610162040c3508d3f007101c67ad833f05d2025c0218d9f026a18bc3608f0f00023d84058816b00e23bdc7af81030d42109c1df4097812e3c3a068c14d225d025e07082d88103060c0c08f5901fe3b02038c17100e101ce0b48ef6808700042db85b3016204e445082408073109c1df8f5e800707140fe40018002000c7ae80731c7200e47ad805f05d23d841c6837501023d6402181de81033c3c0738f5701020c1431d830e8087010c1748f6106ea0bdc19f842701a23bdc21c8f5f077e1b6c362809706020c52068c16b1e1d025e78782e91ec20e3419f80cb0ab24b84240842707761b9c36c809680e30c0c742403980e6000c7ae80011e1e38e46cf82e91ec20cfc0658d2500e2002c31f86e900723d6a04bc0b102e219241a040398c5a18c4361862f0d8e00e41c6837522ea190c0b883bd113605d42a3889680e7000400180e100163d6c003cf0f01c2367c1748f611eba0e3402f833f019602d4059803f000e3e9c03784cf0c5e18e431986c10dda01cc2bd911f0ae63d64291818317ba191c7aa85351ebd01ce1748f611e1e038c7ab838d00be0cfc06587f907823d7c24080791dee020c0bf83050f923d641188f5480173c3c1488d9e800f038c7ab82e91ec20cfc7b285830b2e268a001c001016a44fc277807280030ba47b08f630002120c78740019ec600047ae80031c723c3c040805f05d23d841c7833f0196002c00386e5012d002e1748f61071e0cfc1538d9f01ce3d5c10d8f5503721ba437390910db218f40058f5f05f60dc49be818d06a6102c77b842702ce3b02005c2e91ec202cc29a800b01a2081479f41b9867e0ba47b080cb07760f0446b836d06e215ec7b281b91ebd01c6034833f016218cc147400380023d747b180031ebe03846cf82e91ec23d8c19f8f5b071e00fc1b78d5c80073c3c0c280e31eae017c1748f61071e0cfc06580030c5e18e431986c70dda1f2403883bb1eaa0bd41b687dc83731f743ce84e1199501c619f82e91ec2038c7ab838f01960eec1b68ca1078215ec787818501c2367c05a80b106421d8c20584cf1d821e745358f550c0e19343868465084e4cac1b285bb0066178409b400381c2367c17480711ec100061748f611ec60e3c00080031ebe06e471c80e101c6367c7ab82090dd218cc03841b99ec600040018f5f05d23d841c7833f037218fc32086330dda08247ab80e71e1e367c316820f02823a120dccf630002000c7af82fd015a0d246cf80e71eae3c3c10d8f550fba14d41b6901d01a205c479f8e8527a206e441243499e1e0a9e14482e91ec20e3c19f80cb041e18e43768096841f01a419f80b1069218b2001c2e91ec20e3c19f80b100061ba437386330db2083c7ab80e301ce0a9c71c434982720b5689a8240841f0ba47b0821f1eb23d6c1df842708562bdc77b407180e23d6a001c33f05d23d8406583bb06de3d6a000c2e91ec23d8c1c780011c7203840718d9f1eae000c1048f5f03ae3d6a001cd9f00b23c3c1748f61071e0cfc06586e500061f6c09c824126723bda001c0590dd21b943198007000601ba104c33f05d23d8446b82d51ec9025e1dd800b86ea3d6a000cf0f01020ba47b08f63071e0cfc05983490d82001c02c80010016367c0738f5720263d7c1b8809706aa083c10485231e7e08147aa4349867e0ba47b080cb0dca0eec1b88347a0263d7a1a0ce8506063d7a19fc2e91ec20cfc7b283411eb50cfe03b82e91ec23d7419a8f5a866f3bdc5858ec0865b052476042318a6a08c444f884925050c3e06881711e7e3a140a690a0860705ac4158ef6860312c401342e99e1e039416cce3902e23a1416bc0b102d6470477b42c5828a44d2148c139048205041488e84854f367c787828f8c5a04e41208141226a3a1206dc0811b3e016436b868f00723d5c79f80db08910a260b88e84850f3c3c6cf82410282443c742427d8bba09de15582a684cf176c21142358aee08d42b94263a3ae072c3b6425f8bf242aa12dc4e5036d09466548c830612310a127c45f1ce63f02124c16b1cb508fe0968750846f176c14a422da006036403e422b84d60042113c2ab02b906261698188844b176c7b38513036706cc00685f6843b09f44c341e982b21a2a0dac0d500e906b64c78977058e283a0c5c5150039036e06d820f034208fa020c1ad00824f8a08cc01d0aae04640c592a90ac20abc45688c3116222bc462883f1155062e00e85f5003a04642ab93a304e609440f4802709ee15848cd8a49043a10642038289036a062c4e3421d915a230c45888af1156093c45f41e9803a07dc456806b116106d62df8543080a061c4df4119803a04649d1802702720034139886b083e09643e68165110244349d380570009046609c800d0231064600692a882bb0abc006411b8556470a07ec1b5066e0d146c540a987ba02a206fd013279e0dfa035c41500d622cc45c88af116e)) (q (ReplayFast.packedGroup 6 0xcc403940758c42454a039c26b09e101be163823e80db3c0c1248f2680d328e455a82c7149d017e1e4850f070e014434b405984b212dc1fb402b805600fc1369190808b299460b890b1c5a2f02021c043063a242c0d08bc0808724540d08be0807f470c3dc84ca805700fc155802b054a043a01fc27103a2074c3f3801880770b1c15a400b8932002a01cc46b0472185a005c54103ea094c0c440079d2e05c472d400397fe3e5a000cf0f1eb600040408e3900863d84241800b1ebe000c01f8282800300e4742807300723a140b88e39000e00e474281711c7200ec7608619000200e47428f5b008a002c7af80430726061422c80870006367c02c90930c66059c037843d24de0fb47fc403b800200e4742800b1ebe010c1c98185010e000c07886cb08163d747fc803305fe076a003c0d505050006000803b00be367c04180070085017e0348f5b00be0d149378f650732138c198405f80d2086401c8f5b0086000402f8f5d07323fe4198802f05fe032406581530806099c03b84030bee108a02fc00300723a1402280a100de18bc10c800b1ebe0e4c0008fa702ee133c760805f1eae032c1ce8593057608d4013403b814200e47428f5b008a002c7af80030076367c0368f5d24de025a036c3990662265c1a284e31ec900ee01d8ec100be28447ab405f8002087c10d8f591eaa0234884403b80723a1497a803b00ea367a01dc6550c6a00ea021c05f1ec6010c01c8e8500da49ba02fcf6300be033c06a82831c71017e04d839b00163d7c0218f5d07220bec7ad80db00f218c401c8e85008a017c0438003000201bc6cf80e30c8a086406e80890192065c03940dd8002026c1cd800b01b60e141e9409b80163d7c0218f5d07220bec7ad80db00f21b9c318809b0646017c04380031ec204d406e836f0ff2367c070864501c705fc0c0833681c315ec26780391d0a01140058f5f04320ea42b985770a46009c258928681b73d6c0058f5f00723a140018481091e3d8401f806d1b3d026e0058f5f00863d7417d83910d92424437480790902123c7b080dd06de0eea03cc6c30db200e4742804500163d7c000809b1ec20e6c1e9836d00f20d4a04dc6c30db20dbc1df8079862a109c258802708e9010e000803900f2010c1d2832b05fe008c89f8001007201e47b08f5b0016026c0668237004e400c1a18d9e819b110c23a409b819a0e941958023000200e420e91c908ee026c0cb8834819b000401c807900160dfa03cc3a5091e0f5c195913f10021074027c51324c5002e0058e3901023c3a005c0e11e1e00e47428073019a036c1be8f611eb60cd41c68f0f01ba0db401c8e851ec6120c1dd81690dd2013c77b90911b3e002c321400780f2001a070d0131eb9036e000809c819b10e43b440cb80723a140c980731e1d025e87b806e81074f347ae403b807200ec742408180720a2203fc39f0fee0482005c40b001601e6205832c80873d6c2408f6100063c3c03a80431b3d01d601c8e8500db05c43118e3880870d1c01fd3e121b6075a01ccf5b000200e48a88d9f00da38e400180431ec2123c7878f63007e3d7c1c982f906e605ac77b80750db618cc066407581ee3d7c1a9842702c900fe809803e808700fc00091511b3e010c1c58346807f00048a88d9f1eba00fc7b0838d00863d6a01fcf5b00723c3c2478f63030a00048a88d9f01aa0adc7ae805f0902000c19c803f00de18bc31a863302ee19dc760866501ea051484d8131226e1e4439c8f5921260b3c486404380721204001804280db000482d404f81ba000c374863300e9010e9f086390dda3f94000836d009d00e6787800122a2367c0658f5b00da00e41a2808124de01fc7b280431ec101b67ad800106da05ec71c837501b63d8201cc00311be051476080cb132e00048a88d9f01aa3d6c0368039022a3032036c0030bb2009c2588295254e481c17b8f5c80733d6c01c82f7012d00e601c841f0222000c00091511b3e3d6c01f80d500de18c4361862f0d82101c084831307ba0fec37786fb00f23d748098f5f01063bdc03680e102f20e4c6f340e19eba3d8c89f843709d5020e360864f20ee06342eb937880f300e420f8003000245446cf8f5b007e0354037862f0d82032c0bb8f63069e109c32487111ebe01e41ad8ef706d2020c07981ab03b9036e000836d06e64adc18c86711ebd032e01c841c80ff3d6c000808124de3ff47b040718a2a01fc95483a9046e3e7201cc0391ec2032c1b68070819700e47b08f5b01020fcc00180db029a032a06dc0391ec23d6c04083f30006000484680cb9b3e00fc9f086310d86226c18980979eba0be41a3408180020d0c8a88d9e80e33d6c000804f86ea05ec71c4039800200e41ce83d280730db41f981131eb6047c6cf80011e1e00e41a2926f1eca0e641eb84250087144c9e7403981aa00fc001806f0c621b0c44d83131eba0bd47fc400380063c3a005d3391d81000e0018d9f0272001e000807c800704e4034814104823a1407a8003000e04cc09880930ffd001e034800b1ec605047428241056e001c0cc8f590186061406a8069000209c482d82451c723d5c10f80da800f0504742813900d20b52001c06902823a14120813904aa426a000c0b1000200e471c80e1008600e471c80e11b3e038c7ab80071ec63c3c1748f61067e032c02780031ea9) (ReplayFast.packedGroup 6 0x42fc4ba406b802a27bc2f3801d141a275c22f806b00e61d4c7ef898d1ab225d2035c5e7003a28344eb895b002a27bc3bc898c802b021c4c6895b00d60054462808913c60074506893f00da20e423089d680d701bc50681f7010e256c4c685d9001a01ac2fb406f810e256c4c68081118a01bc4ba409782924552045c457011502462239166811f12a4297408d83364eda01ac035060d022e2a6837a80df02244f181570896021c4ad81f7141a01bc4eb4089882e271c4ba80890836282a044c5c1131a00dc50685f9010e256c2f3800f008e27e40e38011136a072c49f806d042d021e0438037141a0224462841b1416263401d8974811326340438037141a00540d0897513ae4c8420a86b70f6a271a043c087141a00740fb88c5082a04ba043c9e3089626344ba8157058e413c4eb4015941600745068087002a271a043c01d141a282c0438a0b002207440e987e304e20062043c9f9001e00f44c681a10e1e25d200ac5c50bf2042c22a85ed236e278c3aa875d0ebe1bc432e86bf271e00544fc800f061a4264188803d131a068406082f3105e050a00ac45510f602fc053801503f502060d0808081074c8481f84088103275c16692710d721a7c1c1897480ff0fdc1394079804e1454954402580f201fc113802480ff25ec03c81a50342266c20d88b280f326944bd8079133600744d3807f21621d540408029133a10cc22a8995082e258c4cb82e711650206858875b0c4e24b44bd8659134501fe4d2803d001e21ec4ce40798902269400e89a7133625ec0d2847b12c501ce01e90b080e325142f4406f85a6413a036c23d12b61a1c0368687001e21ec10e406d80be0074506405f8b9607342f4405d86be1592028c23d13210116357828b153900e6850912f023500de00e8e77007215ac2b6804508d615849b083cb006e0292022c03908d606fc2ab8739024e11b420d93a7007211ac0df8561082a106c39c8195088211b403f855727ce01146d0802707560664160856d04e206440f1826d09ee07fc3d88d45033a04fc4e240459b420d4401340399cee11ac9b0839d003a35c401c83cf0b120654048403988d600746b885d926c20e745548039008a014402e81b1050a16ec1f7815e80bb007423593611ae20e74554804515b6106c2ec81b122a617d412a820a80a311ac9b0801d1ae20e745548045083617649cb85b903620aac105827c808b06541fa93b880734d841ce85af0a6200e42b940439e763cd419c8d92806f07548b9402980da145400e802900da145402f8037017a014494b816e8053014402f8029006e01b428a850f046601bc20b804300ba0112021c03700da14542878a03082e010c040406f806e01b428a850f140601e4037831d0fc2105c5f089150f8e2de2037c03700da14545078051006e01b428a8a0900da143c01b8515140601e424c84f709ae1cac3bd87290e6200a4037805f00a2483c429406f8b6a132c02f82711e6e00a401b806d0a2a01bc1f680710b7216c409d807301160562039c441091e0012037c85d02b101b60368029238a10f4235802900da471421e848f00524714036843d08d201448688f9c80db36b4038403780be4344037806d0bf601440968029008e168401b80730cde431a039c5fb0b1617aa01bc02900be014402385a1006d01c602f8051252a3ab4248406f80220c9c014406d805201b41f384c1002101b6014805f00a201b42d0804680db017c0288a63025a2e9c991803780a2017c64d886300de023a014c073005200ae04384c68053017c014801100a204b479b826b04e20f1a014c01d006e00a402f805100e212443d1802b05620b8440c8e5300da3e52038c211003a3384907807101062464654825102163aa2041d20f0106242c48983091fe1020e4e4920f09fd01c64888c8309fe31d201bc037009316bc2634037806e471403840378106012401b81670fd2054a024c271099900de02f83cd099a127426a8051094612848e2841b0106022401b8775008e269402487b68113127426a8089008e127400e82a927fe04a2044c0890f6e2172041c073099a01cc802804d0b2e0f3c80140738b1e00a4248406d90a2025442c402980da14540148557049a123c2cb402980da145403980510052020c954402980520232036c01d00a2017c03680970a1e05b204bd2e100be02740398051011a065c0148eb704d609c441a408da5c243ac25c406d8bce0074028805f00220234096824d0b2e43ac834819704d601b2046c0510a1e07240148aa480e702ec05b847f003a02dc05685150532453c2cb4071899209942dd405f80be062c1e4805f26c24d947b4925100a20afa02fcf690792017c28a808300e1017e02f8f691d6e44fc22c83c900a2208c98880990e6a188c1bf905b004613dc1d0919106d611b4211801101b21c9c40c888300e5017e41183c900a2425402f8596810f16bc2fb8083a71a0572040cc6917821f645ac40798b9a174c6684051893e01442654073934a10344d3405180e60f242a88f692046208c02892e1013101ce03981d3265d01ce03990031ff61544402849f0a9e454c03985510a2a01ec03c8011036e155489e815904d609942dd894d0292495203cc07322a601ec20b85510a2a02f43fa816e80e7454c28a84f700e60074445407588ae15343a6407380ea123c997854f0aa6))) (q (q (ReplayFast.packedGroup 6 0x13405680b3016202d40d8847700ee00d40138107000b057c002403990ca00e2018c01d010a0abc95485d900da01fc12a80310a36009c04082a322fa05148e184e309e244a441a4081803a0214157803100da4aa4272851a806301fc00e8085055e176411b808100624c3412e4081810a01fc3c6801d055e01b42ec8237240e0954954808103a24c3414f8615004a13c41e8839d24c204945544081803a0214157807f046e046c0a28161099501fe00e8085055e4aa42ec80a100fe020412c810d02a609cc04691308103007404080c7018a0b7c9624081810a007415785d900fe08dc90380a100da0094040932f09e21f3c5489006810313c41e887cf200e03949198477052e12da03fc01d010a0abc03f8089014e17ec036919b0832095c01392a90a36138c00e8085055e026495484f70832101c03684f101d6198c2028080814f262c0d289ec8143021400e82af255201dc2ec806d03621f3c050407f80fe009201ac01d055e4aa403b806d0bb208dc26281e9006a166a04dc01d055e4aa40368273023216dc265851a80ff007404282af255201b404d851b240e3c744e28f1f029a0cd4791910b00fd026e00e8085055e4aa4288801d010a0abc036809b003a02141578d1d1e3a347c04c92a909ee10642038543061a10144df409b848e087478a409980da0052044c06d003a0abc95485610a35021604280990019021e357803a810b021c00e92a901121444013806d002a0ed401d8099010a13dc04d81a71c3602a408e80a713a102a600e809901124aa42888955014f01b400a8543010e00ec00e8099255202242888085004e0ed404d81a709ee163411e815a8137005416d898712c234642a1823a8113022404c8085013616dc052803b110209a426540a5a142132a04dc01d255201b420f9207013609cc3a4912f07a202862788024813701b400e85d903a2074c26285bb07d20fac1ff9017048635245544099803a176415582550136024411b91c301320a7c15182dd2269026e00e825505564aa42ec806d03ca09da043c0871309026600e85d9261a070420081e2812300741558237255209542ec81d1098a4c349ee4089803a4aa4036851a810f02240438952811302244f5801d055609540f292a881131f5400e84cf010e254c1558059021e107a043c96d00760b0c22282ef0d721a7c20489ce81034a6449b407980f2232c0d288d080f3068415c406d803a089c00e85d900f24aa4027851500da0eac0408623010e00e404490a1009a42240a680b1240e06c489384370009022600e8081009e01b403c8089029a481c13982590122188c1d5800481234ec43398d70811301b41d5801d0102013c3118079225e01ec03e8273004602c405a91790666001201cc2550546052401c4087a61a4e5442080212386053403d408590d60072040c06d0756007403c84f1003a013c903406d803a4aa42c7806c80e7220401d406780ce0212036c01d009e01e4042920700cf03442784049869a1184048403b80da01cc112803b065e012445f88c7003a003c464803d00ce0c92039c8c1004a00ec19788b7009222fc0a788b880db012445f801500da1114458854300760cbc2df8213048e0882036c049117e005401d832f116e01b446485f9030e0092037c507004901b600a803b065e012445f8543116e009402488bf0b7e00dc45d85fd0ed61bdc6c688b88077012445f806d0bce007446488b1001e00ec457406d918e22c40128049117e16fc03680150a86105410388bc80db089c01282251172230418e8415240e111478f404980da231c0248029002a009428588b90b9222ac03888b080db01b46d088c080db0124012806d119200dc45d85fd005200542808415116e111c455822f116101b6024841500da22d445b8da11172009402486070052230418e8173093e041405c88ba80db012401480150bf222e403688b701520092036c415009301b401288bd1172012403782271162111411b88c1240e0c746908d230e8901be2a388aa80db01b446391b70eaa17e403788bd118e16f400881d103a622ac3c4826106b222d4461835d111901be037840700da22d445588c70a9a4e22037c8c7003a23248db875d0e321d5420388bd0b7a22ac222874106b2473c1d588c3204622ea036c01d119101ae18e802480cf152c45540598556019a024c0150a2a4e3400a85150091010e07e8042809301240d9402b8a2a00aa00ac98d00da256c02c88c5002a27bc4ba87a713ad01664ba80590222043408989c7134600544f785c100da256c129898d058617fc2288271127e076491a89b5140e01bc47084cb13f101660358a0b055e016420c89c680b324fc036895b04a6263416185ff002a27bc22889a30fc617040ec9235136a281c1ae806f13f20164139891d23b6278c1a68157232a1aac9d9406f931a00544f789a3127e07644da85c1034a114418681c327223dac7f8845907b646f44f1406d931a275c00a89ef034a11440358a0b0bba0aac12a87e300da278c03782ef0d6e1ad435e86f11fbe1c64306935f141a11649548d7105ba25d42ff80732386096c49f82a3051a42648be8203199627e42c384b680e700544f78109238233242b889c680df01ac50585dd05560954160829f054225d41638a0d255235c412d819b058a470a036c01513de06948e687150e0a) (ReplayFast.packedGroup 6 0x26004805d007e00742a780130ebe1afc0418100801300bc007808100ba007433085e90eaa1c1402485e90ebe1afc3cc82ed25720022024c5e7007e0044123804880bb02040078011007e00742f380770bd21d543828061005e091c4bf8049893e007401282e500ba014c26384e30146198c8ed800900920ca2017c00f0bce00ba030c01d00ee0094007897f0bd21d5436f8061005201e403a897c80c300940dd806112f901d685887570bf216f403a892a8107003c01488552712020c2a689270dba24da041c94b0dba26ba040c22b001d01e65e8897f14a22fc418483af0115011e0079153007d003e007804680ef17142e58ae2808f011c4aa40698076018c14d405f8b7e152c2cc40598a02009202bc30b00490036002800c80ab0ec4012405380a6279402b89bd00b20abc02b8025003a279c2fc805501de061c00a804f010a12f42a5893480ab01544ef405980ae00140128055003a279c4ef8983137a03bc4a8803b03420c340858ca724e1015e1138419082a00744f3847501123c9498189dc80ab0154002801d13ce00544a889830102204a02ac05300562792029c005001e014c0238b1680a701542bd805280ab0054012850b003a279c2e2898300e224d2029c005003a279c00a8029130627746f58950808f09d4007898704ea003c023801d13f9011e13a804700be179c346854f0a5901467c880251f1e0cd419c8f9322163702022c14d0c4620d2021c1a1010500fe00280468047153c011403d82a2001a01bcf4100ae213c72440338bfa4e0a005c02914060074507895d059a01344a0803313ca0b844bb800b1412071c1d989f51c5100ce026801d141e088c4f84023803a00cc4c880330046001400e8025006e2622019c023000a00cc00e80250636255c01bc50300c61d42019c005003a008c01489f312be06940318d82804700ac00e8023141e00ac0148005005a25744f8804d059a36f43bf877d0d7e1c6478b82f0804700ac4c7401b803a018a009c00525dd0026506805112850016012803704da00dc135803705560aa40048053006e0aac1548043002600f4019803b000a0074265851d035a0112004c03f006e0aac004858f23190026002803f006e0aac15480430f460154009803b0046007404781230c6e002400d801908450026022800900d1010e01e803f000a00dc15580230792387c6ef867500b2010c1d582ab0552007401d8015039e01140d687e505d647e44c44059806e0aac01e803f0792377c33a82a9048e387c1e1848f000a008c04780590246129453093e70135016600e83ab174e466c9e285751462079c9a78087002a06b487d85b522fa1f9411e9323087e100c29240538b6a108201fc03705560aa4002803d0046095410a918d005214742f1854f007e13740f88422807f085427b8013136e27ec5048457031d001601b82a90046188c03b809900f644bc058801f000900f601b82ab0552109201bc023007a13c401b803f057a44a41648171138900fe1388036807b007403b80372142210498a8149053900de8e180d12386008c278803d007e014c01b80590792148433a831e80b3014c01184f1238605f400983b3059100de01b89c480a700fc01e8053009e0162029c2550bba17dc01f803d2386146c2728092807f00fc01ed1c3028a014c01e8ddf099643440b04053804613c406c907b2386051400e85dd055a106c40693150b1e078201ec02309e200f42c78520807b008c27880d920f60b248e18145003a014c01e852d0cea203c2a78201262a451402b894080a73e7c1688fa4806f00dc03c805310d9026e00e80090076250449590fb018100ce01e809b140500be014841c804747b40118255005e00cc17f8279240d026e280852d0052005204cc0e900ed02462fc81f8811b007417040898112068c0d08be4811323c40d28916810b13f44f04081a56624d202bcf4103da08347a34007800e015c04080e915ea0092003c0071e4d0206801804b1d2e188c33d407f92ae28144e989eb023a0c5c22f85ab0821001e311814d000d01de844822c80e714ec901406d9fa21d8413f4053801e152c029803d039601b400e814680db00f42038451003a0a044f98445130a1c3c4b640538962014c007803d0a9648b4228801d002601b43aa87210cb6101c01e80ed13e6027c4f6406d803a42c44f940538a96003c01e922d0896101c7dd873300a617a42e182b3015d014e228854b0eaa1c8425f8493080e03b44f590bd01a501364c781a513e100e64c78a0f11fa27c201bca3d146900d67bf8f9105d63c7a018d2e50cbe3342013c58f0575007600e802703ee00c4155800c8063009c0fb8037003a176495484150062095401a811b022e07cc049900909bd00d601381f7003a4aa4018825500da1764048827704b606bc4244031806200d4029802703ee00742ec8415255201b407c84c509ba146a01ac035004e01b400e92a90a36105412b802503ee00ec00a85d9006244bc3f684f7006e03bc2718561101613c440887b1049608a201ac025099600740138237240e07dc018912f00da127c27882cb091e4d9a018c01d004e07dc2ec87ed255201b4018811904e6146c2db80a500e500c600e80270bb207dc3f690a100e5009e00e85d9010a0abc018814d0072026c00e8085055e1764018814d0072188c95490892216)) (q (ReplayFast.packedGroup 6 0x22003c623000e44bc03d807d003e02c40af8834800f002420c8623000a007417080072112400c010804b04e616dc1c384cb008a45e4061916303fa067c01b8820800f002405880070be205340058273008a034c0af80cf2262041a005d1790089001e004814d000e16cc2fb40078012106c002801d04e6210484490050b2e17dc05a8559012e176c198800b00e2001a005c005003a0b84768827b00b2274c2538885004a102c76a4009803a02240058043022600240068029003a003c0158010801f00740608009001a00a400e8005006240f43bf877d0d7e1c640268009001a00a401682ef0912027a006c01d0016002400280ad048e003426c82b101820322006c03f00a202fc00680650176091c056801d005a001404d805d059a097c6958d1520b20272006c00d0176091c056802d001201540078263042d003e0758d14801b091c056801d001217e407380e88013003400c801d015e030400a8019003a00242df80cb0a9201da006c00b0026007400280c105c2005c011800d1f22404c007805b00a6022200bc01d0032002c00282e10182004c00b83e922663e4420b800c802f00140058a77082e00ec00693af1ca63b1c0178016803300740028035003200ac00480390a9600ca01cc083010a021c1c48060806700740188035003200ac2fe802d002600242df871b00ea1bf43044019801216fc00e803501c6007400580c1006a004c0198019208e14b406f851d1f6900d600e80090b7e008c0068039011200fc01a854b00f100e605686750a421a42011c4170015004e03380650026005600a85f9015600b400485bf00161d3c37080231302023c2e78e87012a414422c8057001e0d340954023805a02ac004805f034200ec00485bf003a002c20b8038802b17e405580090b7e002c04280930e02035c04384170075004e016800900ce011c02480130046005403785368027012405c80090b7e019400585f9002626046cc80a48027173c743801320a1012605c801d001216fc024404780ce00b400e80090b7e011c05b806b0093012404185cf08e501ae0338047016e002400e85bf0072022403c8034808f153c062806b008d019e00e80c080a7160402340198ac6006406880cd00670344007402f823a0262005c091002a00bc016800b0066170400e8081000a02a4070808a806700742e080530a4600b400580af1c56181434e87770d5a001405780a91b32022402d8033241217440364053803a014c040802f0b82002c01680a123fa02f2029c02f00461704044802d00e61ddc6de8053000a019a029c02d001617ec30286ad00e61ddc163852b08e6183c1a685a308b24d040aa815700a503862e8847281230074044803f01c200a41498091006a002c03cc01d015e00a4004802d21321d943bb909d000a00b4054805b00664bb403c40e19b5200ba05ec0050115024600e80890bf200bc0288453017901e61298091267607ac0aa80e10045002e00580090a9600fa005c079000a002c0118541007d01e603c80148017153c00540798af6007403c80ad0a8e0214002881300c103ae3d18d2c81d317ec68b89f50045028e06e8f9080eb01d4051409980c2025404c40798106151c03c407580ea43cc4c040e780ee025404140e3804614f40608038814f106401d407192ae016602c80148057029c038845b00e9002e015800a801f006400740e181a2014a012c33b0049037619c802481b70cf401240d98686009206ac3450049034e213816280a7110402940d186be014a067c3ef00a500b6067802d082e010e00e80050076022402d8047006a010c01940cf88aa00ba01ec58f01a2007401e83ab274e106420d8407019d00f601583ab003a4e9c20c803d0836009427e840701a627f412789e881a713f44e840d18f86013a067c9d3140a093c4f5400b801600d2065c01d00e21c0404040c985c23dea004c00913f501960048064801700240054031801200c2026c009009900e60048038802f002400b40c58012280a060c009035902fe00483b2817b00240b7402d801200b205dc0090f0902e60048894816f00243d540af80121fd2056c0090d0d02ae00487ac8153002440c40a78012462a052c0091999028e0048b12814300245a4409f80122fba04dc009180502660048afe8127002453a408f80122f3a045c00915c102260048a0e810f002455040858012293a041c009156902060048c0480f3002468240778012327a03ac00919a101c60048cf080cf002456540618012288a02ec0091665016e004897680a300244db404980122a3a023c00913b100fe0048940806b00244c7403380122572017c0091391008e0048a0880330f9c029401380b6014a008d1c900a5003e21e805280130014009800f002200fc07d8009008e008c2a787930b1e074c0e88019004a09bc089912f09e1008e0098009007e0054011802f142600740de402f803a01dc2f487550eae16f42a389910bf202ac019897d013e014a011c013002a0074011866100e1008e009801d124e250c1718928802700fc007802509ee142c011801480130024007803f0bce454c28f800f0012091c02e80810022074c00e802509c6004c7fd866305c2271417580508027003c00881d309c60024123805d0102007401284f12006416401a80510cc217a43aa86f100ce0cd43cc88890295) (q (ReplayFast.packedGroup 3 0x3940068e531ef601047a64011811a00340038dc1002600447c84013811a00340038dc10006002c06e80db001200743a3807f014d000e007800d099e07bc003808d1b82000c008d3cf0021000e00680071b82133c00e8f910006036c0138f92801f023406380b3001a002c0038dc1001e0f5c008cf9301b23e3a007c009001a001c6e0822506623e4406e8f8e80170034004841b000a0074170803b00160014138867f22aa4c12006c0050035002e002801d00c6002c0038005003a0b84006827304b204cc09e803a801b002c0038005003a0b8484d80688017106c00440078012002c003803d274e106c9d2400b844e) (ReplayFast.packedGroup 2 0x12089c0028009001a001c0468dc10022176c00085f71f1e13a40514001802202340068003001e00047c780090022013c046800d000e3704005801d01ba036406a8f911f263e5c27387cf04b209a409b815300d100060048001009e00340038dc100163e3c06e80d91f223e4c1cc910507ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31457 : (runProg 6 (evenMask 217) (s31457,get4 s31457 0) p31457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h80 h84 h90 h94 h98 h100 h107 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s31457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4244 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5184 u20 20) u84 84),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u108 Z2166 108),(R Z5648 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3182 62),Z6892,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5274 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z5729,Z2454,Z2454⟩,⟨Z3503,(R Z7077 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R Z4842 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),Z5463,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,Z5869,Z2672,Z2672⟩,⟨Z3722,(R Z7357 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5561 u93 93),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2894,(R Z6780 u80 80),Z2894,Z2894⟩,⟨Z3895,(R Z7692 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4392 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R Z5219 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z5667 u100 100),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),Z4708,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1390,(R Z5296 u86 86),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R Z5758 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7145 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z514,Z4899,Z514,Z514⟩,⟨Z1787,Z5493,Z1787,Z1787⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6321 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3776,(R (R Z7447 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6809,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4036,(R Z7749 u28 28),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4450 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u20 20),(R (R Z5237 u86 86) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5684 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4763 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,(R Z5423 u93 93),Z1553,Z1553⟩,⟨Z2585,(R Z5796 u107 107),Z2585,Z2585⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z557,(R (R (R Z5071 u20 20) u84 84) u86 86),Z557,Z557⟩,⟨Z1830,(R (R Z5513 u93 93) u96 96),Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z6715,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3831,(R Z7502 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5151 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2055,(R (R Z5596 u96 96) u100 100),Z2055,Z2055⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7809 u98 98),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4514,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1316 90),(R (R Z5254 u86 86) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2413,(R Z5702 u100 100),Z2413,Z2413⟩,⟨Z3443,(R Z7043 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4813 u93 93) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5441 u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u119 Z2644 119),Z5834,(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3675,Z7273,Z3675,Z3675⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1911,(R Z5535 u93 93),Z1911,Z1911⟩,⟨(R u119 Z2862 119),(R Z6738 u28 28),(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z3866,(R Z7592 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5167 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2095 57),(R (R Z5623 u96 96) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z6861 u98 98),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5188 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2206,(R (R Z5654 u100 100) u107 107),Z2206,Z2206⟩,⟨(R (R Z3232 u55 55) u64 64),Z6896,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4624,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R (R Z5279 u86 86) u107 107),Z1372,Z1372⟩,⟨(R (R Z2477 u44 44) u64 64),Z5736,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩,⟨⟨Z440,(R Z4846 u100 100),Z440,Z440⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨Z2680,Z6007,Z2680,Z2680⟩,⟨Z3738,(R Z7375 u98 98),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1977,(R Z5565 u93 93),Z1977,Z1977⟩,⟨(R (R Z2902 u55 55) u64 64),(R (R Z6785 u80 80) u98 98),(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z7709 u98 98),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4408 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,(R Z5671 u100 100),Z2304,Z2304⟩,⟨Z3337,(R Z6937 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),Z4728,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1423 90),(R Z5302 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u121 Z2548 121),Z5766,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7153,Z3594,Z3594⟩⟩,⟨⟨Z522,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z522,Z522⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨Z2738,Z6457,Z2738,Z2738⟩,⟨Z3786,(R (R Z7453 u80 80) u98 98),Z3786,Z3786⟩⟩,⟨⟨Z783,(R (R Z5138 u20 20) u84 84),Z783,Z783⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5584 u93 93),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2945 57),Z6813,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4124 u20 20) u84 84) u86 86),(R Z7761 u28 28),(R (R (R Z4124 u20 20) u84 84) u86 86),(R (R (R Z4124 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4468 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5242 u86 86) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2356 62),(R Z5688 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R Z6982 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4767 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1558,(R Z5428 u93 93),Z1558,Z1558⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5808 u107 107),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3644,(R (R Z7249 u28 28) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1839 u44 44),(R (R Z5519 u93 93) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2789 62),Z6719,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3837,Z7513,Z3837,Z3837⟩⟩,⟨⟨Z859,(R (R Z5155 u20 20) u84 84),Z859,Z859⟩,⟨Z2070,(R Z5601 u96 96),Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z6845 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4154 u20 20) u84 84) u107 107),Z7825,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨(R u90 Z1322 90),(R (R Z5259 u86 86) u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2429,(R Z5707 u100 100),Z2429,Z2429⟩,⟨Z3451,(R Z7053 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z367 71),(R Z4823 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1605 u93 93),(R (R Z5445 u100 100) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2649,Z5841,Z2649,Z2649⟩,⟨Z3691,(R Z7295 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1921,(R Z5540 u93 93),Z1921,Z1921⟩,⟨(R u119 Z2866 119),Z6745,(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z3875,(R Z7609 u98 98),Z3875,Z3875⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5172 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5630 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6867,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4340,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R (R Z5208 u86 86) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2212 u44 44),(R Z5658 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u119 Z3254 119),(R Z6909 u98 98),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z247,Z4652,Z247,Z247⟩,⟨Z1377,(R (R Z5284 u86 86) u107 107),Z1377,Z1377⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z5741,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3546,(R (R Z7129 u28 28) u98 98),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z480 90),Z4857,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1732,(R Z5476 u107 107),Z1732,Z1732⟩,⟨Z2694,(R Z6041 u80 80),Z2694,Z2694⟩,⟨Z3757,(R (R Z7415 u80 80) u98 98),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2911 119),(R Z6790 u80 80),(R u119 Z2911 119),(R u119 Z2911 119)⟩,⟨(R Z4003 u100 100),(R Z7734 u28 28),(R Z4003 u100 100),(R Z4003 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4421 u96 96) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),(R (R Z5228 u86 86) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R (R Z5675 u100 100) u107 107),Z2318,Z2318⟩,⟨Z3352,(R Z6941 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5309 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2560,Z5777,Z2560,Z2560⟩,⟨Z3611,(R Z7178 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5063 u20 20) u84 84) u86 86),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5502,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u119 Z2757 119),(R Z6533 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3803,(R (R Z7463 u80 80) u98 98),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5142 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,(R (R Z5588 u96 96) u100 100),Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z6821 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7774 u98 98),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4484 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R (R Z5246 u86 86) u96 96),Z1235,Z1235⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5693 u100 100),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z337 7),(R Z4777 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1565,(R Z5432 u96 96),Z1565,Z1565⟩,⟨Z2623,(R Z5816 u107 107),Z2623,Z2623⟩,⟨Z3651,(R Z7255 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z5094 u20 20) u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1879,(R (R Z5525 u93 93) u100 100),Z1879,Z1879⟩,⟨(R u119 Z2853 119),Z6726,(R u119 Z2853 119),(R u119 Z2853 119)⟩,⟨Z3854,(R Z7531 u98 98),Z3854,Z3854⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2077 u100 100),(R Z5607 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3031 57),Z6850,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4548,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5264 u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2437,Z5713,Z2437,Z2437⟩,⟨Z3458,(R Z7060 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),(R Z4830 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5449 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u119 Z2657 119),Z5852,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3708,(R Z7300 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1928,(R Z5548 u93 93),Z1928,Z1928⟩,⟨(R u119 Z2873 119),(R Z6756 u98 98),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3879,Z7637,Z3879,Z3879⟩⟩,⟨⟨Z969,(R (R Z5176 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2131 u107 107),(R Z5637 u96 96),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u108 Z3105 108),Z6884,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R Z4204 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z5214 u86 86),Z1129,Z1129⟩,⟨(R u108 Z2284 108),(R (R Z5663 u100 100) u107 107),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4680,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1386,(R Z5290 u86 86),Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z5748,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,(R Z7137 u98 98),Z3551,Z3551⟩⟩,⟨⟨Z493,Z4881,Z493,Z493⟩,⟨Z1767,Z5485,Z1767,Z1767⟩,⟨(R Z2714 u84 84),(R Z6193 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3762,(R Z7439 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2010 71),(R Z5574 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),(R Z6796 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4020,(R (R Z7741 u28 28) u98 98),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4434 u96 96) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5233 u86 86) u93 93),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2336,(R Z5680 u100 100),Z2336,Z2336⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1469 u30 30),(R (R Z5419 u93 93) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2572,Z5786,Z2572,Z2572⟩,⟨Z3616,(R (R Z7194 u80 80) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z546,(R (R (R Z5067 u20 20) u84 84) u86 86),Z546,Z546⟩,⟨Z1822,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1822,Z1822⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6623 u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3827,(R Z7471 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5147 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2050,(R (R Z5592 u96 96) u100 100),Z2050,Z2050⟩,⟨(R u121 Z2963 121),Z6833,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4140 u20 20) u84 84) u96 96),Z7794,(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5250 u86 86) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2401,(R Z5697 u100 100),Z2401,Z2401⟩,⟨Z3430,(R Z6996 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z341 7),(R Z4800 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1579,(R Z5436 u96 96),Z1579,Z1579⟩,⟨(R Z2635 u55 55),Z5825,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3663,(R Z7265 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z615,(R (R Z5098 u20 20) u84 84),Z615,Z615⟩,⟨Z1898,(R (R Z5530 u93 93) u100 100),Z1898,Z1898⟩,⟨(R u119 Z2857 119),Z6732,(R u119 Z2857 119),(R u119 Z2857 119)⟩,⟨Z3861,(R Z7588 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z932,(R (R (R Z5163 u20 20) u84 84) u107 107),Z932,Z932⟩,⟨(R Z2082 u100 100),(R Z5611 u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3045 121),(R Z6856 u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4566,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1355,(R Z5269 u86 86),Z1355,Z1355⟩,⟨(R Z2450 u107 107),(R Z5719 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3489,(R (R Z7072 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z421 65),(R Z4838 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),Z5454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z5860,Z2667,Z2667⟩,⟨Z3715,Z7332,Z3715,Z3715⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z5114 u20 20) u84 84) u93 93),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1949,(R (R Z5557 u93 93) u107 107),Z1949,Z1949⟩,⟨(R u119 Z2877 119),(R Z6764 u80 80),(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨Z3883,Z7654,Z3883,Z3883⟩⟩,⟨⟨Z1046,(R (R Z5180 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z2157 u44 44),(R Z5642 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6888,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4228 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4248 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5185 u20 20) u84 84),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5650 u96 96),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u62 Z3191 62),(R Z6893 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5275 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,Z5730,Z2463,Z2463⟩,⟨Z3505,(R Z7080 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R Z4843 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z5871,Z2674,Z2674⟩,⟨Z3733,(R Z7360 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5562 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2897,(R Z6782 u80 80),Z2897,Z2897⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7695 u28 28),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4396 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z5220 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z5668 u100 100),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3328,Z6927,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z306 7),Z4712,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,(R Z5299 u86 86),Z1391,Z1391⟩,⟨(R u121 Z2542 121),(R Z5759 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7147 u98 98),Z3589,Z3589⟩⟩,⟨⟨Z515,Z4901,Z515,Z515⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨Z2719,(R Z6323 u80 80),Z2719,Z2719⟩,⟨Z3778,(R (R Z7448 u28 28) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5580 u93 93),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 Z2941 57),(R Z6810 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4038,(R Z7751 u28 28),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4452 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1207 u20 20),(R (R (R Z5238 u86 86) u96 96) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5685 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z6975,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4764 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨Z2586,(R Z5800 u107 107),Z2586,Z2586⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5072 u20 20) u84 84) u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1831,(R (R Z5514 u93 93) u96 96),Z1831,Z1831⟩,⟨(R u62 Z2783 62),(R Z6716 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3832,Z7503,Z3832,Z3832⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5152 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2058,(R (R Z5597 u96 96) u100 100),Z2058,Z2058⟩,⟨Z3018,(R (R Z6840 u28 28) u98 98),Z3018,Z3018⟩,⟨(R (R Z4148 u20 20) u84 84),(R Z7810 u98 98),(R (R Z4148 u20 20) u84 84),(R (R Z4148 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4516,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 Z1317 90),(R (R Z5255 u86 86) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2423,(R Z5703 u100 100),Z2423,Z2423⟩,⟨Z3445,(R Z7045 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4814 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5442 u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u119 Z2645 119),Z5835,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3677,Z7275,Z3677,Z3677⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1914,(R Z5536 u93 93),Z1914,Z1914⟩,⟨(R u119 Z2863 119),(R Z6740 u98 98),(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨Z3868,(R Z7594 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z943,(R (R Z5169 u20 20) u84 84),Z943,Z943⟩,⟨(R u57 Z2097 57),(R (R Z5624 u96 96) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z6863,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1080,(R (R Z5190 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2207,(R Z5655 u100 100),Z2207,Z2207⟩,⟨(R (R Z3233 u55 55) u64 64),Z6898,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4628,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R (R Z5281 u86 86) u107 107),Z1373,Z1373⟩,⟨(R (R Z2479 u44 44) u64 64),Z5737,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3527,(R Z7120 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R u14 Z453 14),(R Z4847 u100 100),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1724,Z5472,Z1724,Z1724⟩,⟨Z2683,Z6023,Z2683,Z2683⟩,⟨Z3739,Z7386,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2903 u55 55) u64 64),(R Z6786 u80 80),(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩,⟨(R Z3984 u86 86),(R Z7710 u98 98),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4412 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R (R Z5224 u86 86) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R (R Z5672 u100 100) u107 107),Z2310,Z2310⟩,⟨Z3339,(R (R Z6938 u80 80) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1424 90),(R Z5305 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2550 121),Z5770,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,Z7155,Z3595,Z3595⟩⟩,⟨⟨Z525,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z525,Z525⟩,⟨(R (R Z1813 u100 100) u107 107),Z5498,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2740 u55 55),Z6497,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3789,(R Z7458 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z811,(R (R (R Z5139 u20 20) u84 84) u107 107),Z811,Z811⟩,⟨Z2030,(R Z5585 u93 93),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7769 u98 98),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4470 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5243 u86 86) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5690 u100 100),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3388,Z6983,Z3388,Z3388⟩⟩,⟨⟨Z334,(R (R Z4771 u86 86) u96 96),Z334,Z334⟩,⟨Z1559,(R Z5429 u93 93),Z1559,Z1559⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z5811 u107 107),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3645,(R Z7250 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z5091 u20 20) u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1844 u44 44),(R (R Z5521 u93 93) u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2790 62),Z6720,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3839,Z7520,Z3839,Z3839⟩⟩,⟨⟨Z864,(R (R Z5156 u20 20) u84 84),Z864,Z864⟩,⟨Z2071,(R Z5604 u96 96),Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z6846 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),Z7830,(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z159,Z4532,Z159,Z159⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5260 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2430,Z5709,Z2430,Z2430⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z370 71),(R Z4824 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1614,(R Z5446 u100 100),Z1614,Z1614⟩,⟨(R u119 Z2651 119),Z5842,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3694,(R (R Z7297 u28 28) u80 80),Z3694,Z3694⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1923,(R Z5541 u93 93),Z1923,Z1923⟩,⟨(R u119 Z2868 119),Z6746,(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z3876,Z7613,Z3876,Z3876⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5173 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5631 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6872,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4342,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),(R (R Z5209 u86 86) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2213 u44 44),(R Z5659 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u119 Z3255 119),Z6911,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z263,Z4656,Z263,Z263⟩,⟨Z1379,(R Z5286 u86 86),Z1379,Z1379⟩,⟨Z2507,Z5742,Z2507,Z2507⟩,⟨Z3547,(R Z7130 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z482 90),Z4866,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1734,(R Z5479 u107 107),Z1734,Z1734⟩,⟨Z2697,(R Z6043 u80 80),Z2697,Z2697⟩,⟨Z3758,(R Z7418 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1992 7),(R Z5571 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2914 119),(R Z6791 u80 80),(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨Z4008,(R Z7736 u28 28),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4422 u96 96) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5229 u86 86) u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2320,(R (R Z5677 u100 100) u107 107),Z2320,Z2320⟩,⟨Z3353,(R Z6949 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,(R Z5310 u86 86),Z1458,Z1458⟩,⟨Z2561,Z5779,Z2561,Z2561⟩,⟨Z3613,(R Z7189 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z543 u107 107),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1817 u107 107),Z5506,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2758 119),(R Z6563 u28 28),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3805,(R (R Z7465 u80 80) u98 98),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5144 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2044,(R (R (R Z5589 u96 96) u100 100) u107 107),Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z6829 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),Z7777,(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4486 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R (R Z5247 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2365 62),(R Z5694 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z338 7),(R Z4778 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1566,(R Z5433 u96 96),Z1566,Z1566⟩,⟨Z2629,Z5817,Z2629,Z2629⟩,⟨Z3653,Z7258,Z3653,Z3653⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5095 u20 20) u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1893,(R (R Z5526 u93 93) u100 100),Z1893,Z1893⟩,⟨(R u119 Z2854 119),Z6728,(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨Z3858,Z7536,Z3858,Z3858⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2078 u100 100),(R (R Z5608 u96 96) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4552,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5265 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2443,Z5714,Z2443,Z2443⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),(R Z4832 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5451 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2658 119),Z5855,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3710,(R Z7301 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1931,(R Z5549 u93 93),Z1931,Z1931⟩,⟨(R u119 Z2874 119),Z6757,(R u119 Z2874 119),(R u119 Z2874 119)⟩,⟨Z3880,Z7641,Z3880,Z3880⟩⟩,⟨⟨Z1023,(R (R Z5177 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2136,(R Z5639 u96 96),Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z6885,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4208 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4372 u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),(R Z5215 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2287 108),(R Z5664 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R Z295 u78 78),Z4684,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1387,(R Z5292 u86 86),Z1387,Z1387⟩,⟨(R u57 Z2524 57),Z5749,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z7138,Z3572,Z3572⟩⟩,⟨⟨Z499,Z4883,Z499,Z499⟩,⟨Z1770,Z5487,Z1770,Z1770⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6307 u80 80),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3763,(R (R Z7444 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2012 71),(R Z5575 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2935 57),Z6801,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4026,(R (R Z7743 u28 28) u98 98),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4440 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R (R Z5234 u86 86) u93 93),Z1182,Z1182⟩,⟨Z2339,(R Z5681 u100 100),Z2339,Z2339⟩,⟨Z3372,(R Z6963 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4760 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1470 u30 30),(R Z5420 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2576,(R Z5790 u107 107),Z2576,Z2576⟩,⟨Z3617,(R Z7195 u80 80),Z3617,Z3617⟩⟩,⟨⟨Z547,(R (R (R Z5068 u20 20) u84 84) u86 86),Z547,Z547⟩,⟨Z1824,(R (R Z5510 u93 93) u96 96),Z1824,Z1824⟩,⟨(R u62 Z2774 62),Z6647,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3828,(R Z7472 u80 80),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2052,(R (R Z5593 u96 96) u100 100),Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6834,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R (R Z4141 u20 20) u84 84) u100 100),(R Z7798 u98 98),(R (R (R Z4141 u20 20) u84 84) u100 100),(R (R (R Z4141 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5251 u86 86) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R Z5698 u100 100),Z2402,Z2402⟩,⟨Z3434,(R Z6999 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z342 7),(R Z4801 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1597,(R Z5437 u96 96),Z1597,Z1597⟩,⟨Z2637,Z5826,Z2637,Z2637⟩,⟨Z3665,(R Z7267 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z625,(R (R Z5099 u20 20) u84 84),Z625,Z625⟩,⟨Z1902,(R (R Z5531 u93 93) u100 100),Z1902,Z1902⟩,⟨(R u119 Z2858 119),(R Z6733 u80 80),(R u119 Z2858 119),(R u119 Z2858 119)⟩,⟨Z3862,(R (R Z7589 u28 28) u98 98),Z3862,Z3862⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,(R Z5615 u96 96),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6857 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4568,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1358,(R Z5270 u86 86),Z1358,Z1358⟩,⟨Z2451,(R Z5723 u107 107),Z2451,Z2451⟩,⟨Z3498,(R Z7073 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z4839 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1672 1),Z5456,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z5862,Z2668,Z2668⟩,⟨Z3716,Z7334,Z3716,Z3716⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1950,(R (R Z5558 u93 93) u107 107),Z1950,Z1950⟩,⟨Z2878,(R Z6769 u28 28),Z2878,Z2878⟩,⟨Z3884,(R Z7688 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z1049,(R (R Z5181 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z2159 u44 44),(R Z5643 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6889,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4232 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4252 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u93 93),(R (R Z5186 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2200,(R Z5652 u96 96),Z2200,Z2200⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6894,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,(R (R Z5277 u86 86) u107 107),Z1368,Z1368⟩,⟨Z2469,Z5732,Z2469,Z2469⟩,⟨Z3517,(R Z7097 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R Z4844 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,Z5872,Z2677,Z2677⟩,⟨Z3735,Z7367,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5563 u93 93),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2899 u55 55) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨(R Z3939 u107 107),(R Z7697 u98 98),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4400 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R Z5221 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5669 u100 100),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3333,(R Z6934 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),Z4716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1392,(R Z5300 u86 86),Z1392,Z1392⟩,⟨(R u121 Z2544 121),Z5761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,(R Z7149 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z518,Z4903,Z518,Z518⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨Z2726,(R Z6411 u28 28),Z2726,Z2726⟩,⟨Z3780,(R (R Z7450 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u71 Z2021 71),(R Z5582 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z6811,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4042,(R Z7752 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4456 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5240 u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2351 62),(R Z5686 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z6976,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4765 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1555,(R Z5425 u93 93),Z1555,Z1555⟩,⟨Z2590,(R Z5805 u107 107),Z2590,Z2590⟩,⟨Z3635,Z7236,Z3635,Z3635⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1834,(R (R Z5515 u93 93) u96 96),Z1834,Z1834⟩,⟨(R u62 Z2786 62),Z6717,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3833,Z7510,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5153 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2059,(R Z5598 u96 96),Z2059,Z2059⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7815 u98 98),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5256 u86 86) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2425,(R Z5705 u100 100),Z2425,Z2425⟩,⟨Z3446,Z7046,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z364 71),(R Z4815 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5443 u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u119 Z2646 119),Z5836,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3689,Z7276,Z3689,Z3689⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1919,(R Z5538 u93 93),Z1919,Z1919⟩,⟨(R u119 Z2864 119),Z6741,(R u119 Z2864 119),(R u119 Z2864 119)⟩,⟨Z3873,(R Z7595 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z958,(R (R Z5170 u20 20) u84 84),Z958,Z958⟩,⟨(R u57 Z2099 57),(R Z5625 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u107 107),Z6864,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4330,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5191 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2209,(R Z5656 u100 100),Z2209,Z2209⟩,⟨(R Z3234 u64 64),Z6899,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4636,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1374,(R (R Z5282 u86 86) u107 107),Z1374,Z1374⟩,⟨(R (R Z2480 u44 44) u64 64),Z5739,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3531,Z7121,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z469 90),(R Z4848 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1726,(R Z5474 u107 107),Z1726,Z1726⟩,⟨(R Z2691 u20 20),Z6029,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3754,(R Z7408 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R Z5568 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2904 u64 64),(R Z6787 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z3996 u93 93),Z7716,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5225 u86 86) u93 93),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2313,(R (R Z5673 u100 100) u107 107),Z2313,Z2313⟩,⟨Z3341,(R Z6939 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4753 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1430,(R Z5307 u86 86),Z1430,Z1430⟩,⟨(R u121 Z2551 121),Z5772,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z7156,Z3596,Z3596⟩⟩,⟨⟨Z531,(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),Z531,Z531⟩,⟨(R Z1814 u100 100),Z5500,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2741 u55 55),Z6513,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3793,(R Z7459 u80 80),Z3793,Z3793⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5140 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2035,(R Z5586 u93 93),Z2035,Z2035⟩,⟨(R u57 Z2948 57),Z6816,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7771 u98 98),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4472 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5244 u86 86) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 Z2360 62),(R Z5691 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R Z6984 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4772 u86 86) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1560,(R Z5430 u93 93),Z1560,Z1560⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z5814 u107 107),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3647,(R Z7252 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z5092 u20 20) u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1871,(R (R Z5522 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6721 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,(R Z7522 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2072,(R Z5605 u96 96),Z2072,Z2072⟩,⟨(R u57 Z3029 57),(R Z6848 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4540,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5261 u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2431,Z5710,Z2431,Z2431⟩,⟨Z3454,(R Z7058 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z386 u80 80),(R Z4825 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5447 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2652 119),Z5845,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3696,(R Z7298 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1924,(R Z5543 u93 93),Z1924,Z1924⟩,⟨(R u119 Z2869 119),(R Z6749 u80 80),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3877,(R Z7633 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5174 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2126 121),(R Z5632 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6876,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4197 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4344,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R (R Z5210 u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2280 108),(R Z5660 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u119 Z3257 119),(R Z6917 u80 80),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u14 Z267 14),Z4660,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1384,(R Z5288 u86 86),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z5746,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z7132 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u90 Z486 90),(R Z4874 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1735,(R Z5480 u107 107),Z1735,Z1735⟩,⟨Z2703,Z6057,Z2703,Z2703⟩,⟨Z3759,(R (R Z7434 u28 28) u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),(R Z5572 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2923,Z6794,Z2923,Z2923⟩,⟨(R Z4014 u107 107),(R Z7738 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4428 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),(R (R Z5231 u86 86) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R (R Z5678 u100 100) u107 107),Z2332,Z2332⟩,⟨Z3355,Z6950,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4757 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R Z5312 u86 86),Z1461,Z1461⟩,⟨Z2563,Z5781,Z2563,Z2563⟩,⟨Z3614,(R (R Z7192 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5065 u20 20) u84 84) u86 86),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨(R u119 Z2761 119),(R Z6617 u98 98),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3806,(R (R Z7466 u80 80) u98 98),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5145 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2047,(R (R Z5590 u96 96) u100 100),Z2047,Z2047⟩,⟨(R u121 Z2961 121),Z6830,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4137 u20 20) u84 84) u96 96),Z7780,(R (R (R Z4137 u20 20) u84 84) u96 96),(R (R (R Z4137 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4488 u100 100),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5248 u86 86) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5695 u100 100),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3427,(R (R Z6993 u28 28) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z339 7),(R Z4782 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1574,(R (R Z5434 u96 96) u107 107),Z1574,Z1574⟩,⟨Z2633,Z5821,Z2633,Z2633⟩,⟨Z3658,Z7260,Z3658,Z3658⟩⟩,⟨⟨Z599,(R (R Z5096 u20 20) u84 84),Z599,Z599⟩,⟨Z1894,(R (R Z5527 u93 93) u100 100),Z1894,Z1894⟩,⟨(R u119 Z2855 119),Z6729,(R u119 Z2855 119),(R u119 Z2855 119)⟩,⟨Z3859,(R Z7568 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2079 u100 100),(R Z5609 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3033 57),Z6853,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4554 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1341,(R Z5266 u86 86),Z1341,Z1341⟩,⟨(R Z2448 u107 107),Z5715,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3471,Z7063,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R Z4836 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R Z5452 u100 100),Z1659,Z1659⟩,⟨Z2663,Z5857,Z2663,Z2663⟩,⟨Z3712,(R Z7302 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1937,(R Z5550 u93 93),Z1937,Z1937⟩,⟨(R u119 Z2875 119),Z6761,(R u119 Z2875 119),(R u119 Z2875 119)⟩,⟨Z3881,(R Z7647 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z1032,(R (R Z5178 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2145,(R Z5640 u96 96),Z2145,Z2145⟩,⟨(R u108 Z3117 108),(R Z6886 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4218 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4376 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z5216 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5665 u100 100),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3321,(R Z6924 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4692,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1388,(R Z5294 u86 86),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z5750,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7142,Z3574,Z3574⟩⟩,⟨⟨Z503,Z4887,Z503,Z503⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z6309 u28 28) u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3764,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5576 u93 93),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2938 57),Z6807,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4030,(R (R Z7745 u28 28) u98 98),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4444 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1197,Z1197⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5682 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,Z6971,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4761 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1471 u30 30),(R Z5421 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2581,(R Z5793 u107 107),Z2581,Z2581⟩,⟨Z3618,(R Z7199 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z548,(R (R (R Z5069 u20 20) u84 84) u86 86),Z548,Z548⟩,⟨Z1825,(R (R Z5511 u93 93) u96 96),Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6713,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,(R Z7486 u80 80),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5149 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2053,(R (R Z5594 u96 96) u100 100),Z2053,Z2053⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6836,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7800 u98 98),(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4508 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5252 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R Z5699 u100 100),Z2404,Z2404⟩,⟨Z3437,(R Z7001 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z343 7),Z4811,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1598,(R Z5438 u96 96),Z1598,Z1598⟩,⟨(R u119 Z2640 119),Z5830,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3670,(R Z7269 u98 98),Z3670,Z3670⟩⟩,⟨⟨Z638,(R (R Z5100 u20 20) u84 84),Z638,Z638⟩,⟨Z1903,(R Z5532 u93 93),Z1903,Z1903⟩,⟨(R u119 Z2859 119),Z6735,(R u119 Z2859 119),(R u119 Z2859 119)⟩,⟨Z3863,(R Z7590 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5165 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),(R Z5616 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z6858 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4580,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1359,(R Z5271 u86 86),Z1359,Z1359⟩,⟨(R Z2452 u107 107),(R Z5724 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3500,(R (R Z7074 u80 80) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4840 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5459,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z5864,Z2669,Z2669⟩,⟨Z3718,Z7351,Z3718,Z3718⟩⟩,⟨⟨Z705,(R (R (R Z5116 u20 20) u84 84) u96 96),Z705,Z705⟩,⟨Z1954,(R Z5559 u93 93),Z1954,Z1954⟩,⟨Z2890,(R Z6771 u98 98),Z2890,Z2890⟩,⟨Z3885,(R (R Z7689 u28 28) u98 98),Z3885,Z3885⟩⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5182 u20 20) u84 84),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2161,(R Z5645 u96 96),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6890,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4236 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R Z5187 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2204,(R Z5653 u100 100),Z2204,Z2204⟩,⟨Z3211,Z6895,Z3211,Z3211⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R (R Z5278 u86 86) u107 107),Z1370,Z1370⟩,⟨(R (R Z2475 u44 44) u64 64),Z5734,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3519,(R Z7099 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z436,(R Z4845 u100 100),Z436,Z436⟩,⟨(R Z1706 u98 98),Z5468,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2678,Z6005,Z2678,Z2678⟩,⟨Z3737,Z7368,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5564 u93 93),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6784 u80 80),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7707 u98 98),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4404 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R Z5670 u100 100),Z2295,Z2295⟩,⟨Z3335,(R (R Z6936 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z315 7),Z4720,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1393,(R Z5301 u86 86),Z1393,Z1393⟩,⟨(R u121 Z2547 121),Z5765,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7150 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z519,(R (R (R Z5058 u20 20) u84 84) u86 86),Z519,Z519⟩,⟨Z1790,Z5496,Z1790,Z1790⟩,⟨Z2729,Z6449,Z2729,Z2729⟩,⟨Z3782,(R (R Z7451 u28 28) u80 80),Z3782,Z3782⟩⟩,⟨⟨Z777,(R (R (R Z5137 u20 20) u84 84) u100 100),Z777,Z777⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5583 u93 93),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z2943 57),Z6812,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4046,(R Z7760 u28 28),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4460 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5241 u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2354 62),(R Z5687 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6980,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4766 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,(R Z5426 u93 93),Z1557,Z1557⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z5806 u107 107),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3642,(R Z7248 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z580,(R (R (R Z5089 u20 20) u84 84) u96 96),Z580,Z580⟩,⟨Z1837,(R (R Z5516 u93 93) u96 96),Z1837,Z1837⟩,⟨(R u62 Z2787 62),Z6718,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3835,(R Z7512 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5154 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2064,(R Z5600 u96 96),Z2064,Z2064⟩,⟨(R u57 Z3020 57),(R Z6843 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4152 u20 20) u84 84),Z7824,(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4528,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5258 u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2426,(R Z5706 u100 100),Z2426,Z2426⟩,⟨Z3447,Z7051,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z366 71),(R Z4820 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1604 u96 96),(R Z5444 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2647,Z5840,Z2647,Z2647⟩,⟨Z3690,Z7290,Z3690,Z3690⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1920,(R Z5539 u93 93),Z1920,Z1920⟩,⟨(R u119 Z2865 119),Z6743,(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨Z3874,(R Z7607 u98 98),Z3874,Z3874⟩⟩,⟨⟨Z961,(R (R Z5171 u20 20) u84 84),Z961,Z961⟩,⟨(R u121 Z2115 121),(R Z5626 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4334 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5192 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z5657 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z6902 u80 80),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,(R (R Z5283 u86 86) u107 107),Z1375,Z1375⟩,⟨(R u108 Z2485 108),Z5740,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z7128 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u90 Z476 90),Z4853,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1729,(R Z5475 u107 107),Z1729,Z1729⟩,⟨Z2693,Z6031,Z2693,Z2693⟩,⟨Z3756,(R (R Z7413 u28 28) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z5569 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2910 119),(R Z6788 u80 80),(R u119 Z2910 119),(R u119 Z2910 119)⟩,⟨(R Z4002 u100 100),(R (R Z7733 u28 28) u98 98),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4420 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),(R (R Z5227 u86 86) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R (R Z5674 u100 100) u107 107),Z2316,Z2316⟩,⟨Z3351,(R Z6940 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1436 90),(R Z5308 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2556,Z5775,Z2556,Z2556⟩,⟨Z3610,Z7158,Z3610,Z3610⟩⟩,⟨⟨Z540,(R (R (R Z5062 u20 20) u84 84) u86 86),Z540,Z540⟩,⟨(R (R Z1815 u100 100) u107 107),Z5501,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2744,Z6527,Z2744,Z2744⟩,⟨Z3801,(R (R Z7461 u80 80) u98 98),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5141 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2041,(R (R Z5587 u96 96) u100 100),Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4132 u20 20) u84 84),(R Z7773 u98 98),(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4478 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5245 u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2362 62),(R Z5692 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,Z6987,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z336 7),(R Z4773 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1562,(R (R Z5431 u96 96) u100 100),Z1562,Z1562⟩,⟨Z2613,(R Z5815 u107 107),Z2613,Z2613⟩,⟨Z3649,(R Z7254 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1874,(R (R Z5524 u93 93) u100 100),Z1874,Z1874⟩,⟨(R u119 Z2852 119),(R Z6723 u98 98),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z3841,(R Z7526 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2076,(R Z5606 u96 96),Z2076,Z2076⟩,⟨(R u57 Z3030 57),Z6849,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4158 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,Z4544,Z163,Z163⟩,⟨(R u90 Z1328 90),(R Z5262 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2435,Z5711,Z2435,Z2435⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨Z387,(R (R Z4826 u96 96) u100 100),Z387,Z387⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5448 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2656 119),Z5850,(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3707,(R (R Z7299 u80 80) u98 98),Z3707,Z3707⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1925,(R Z5544 u93 93),Z1925,Z1925⟩,⟨(R u119 Z2872 119),(R Z6754 u28 28),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3878,Z7634,Z3878,Z3878⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5175 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2128 121),(R Z5636 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6881,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4350,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),(R Z5211 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2281 108),(R Z5661 u100 100),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6920,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z270,Z4664,Z270,Z270⟩,⟨Z1385,(R Z5289 u86 86),Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z5747,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z7135 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z488 u78 78),Z4876,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R Z2713 u100 100),Z6059,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3760,(R (R Z7436 u80 80) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2007 71),(R Z5573 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6795,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4018,(R Z7739 u28 28),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4432 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5232 u86 86) u93 93),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2334,(R (R Z5679 u100 100) u107 107),Z2334,Z2334⟩,⟨Z3357,Z6957,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4758 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1464,(R (R Z5418 u93 93) u96 96),Z1464,Z1464⟩,⟨Z2566,Z5784,Z2566,Z2566⟩,⟨Z3615,(R Z7193 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5066 u20 20) u84 84) u86 86),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1821,Z5508,Z1821,Z1821⟩,⟨Z2764,(R Z6619 u98 98),Z2764,Z2764⟩,⟨Z3823,(R Z7469 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5146 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2048,(R (R Z5591 u96 96) u100 100),Z2048,Z2048⟩,⟨(R u121 Z2962 121),(R Z6831 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4138 u20 20) u84 84) u96 96),Z7789,(R (R (R Z4138 u20 20) u84 84) u96 96),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R Z4490 u100 100),Z88,Z88⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5696 u100 100),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3428,(R Z6994 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),(R Z4799 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,(R Z5435 u96 96),Z1578,Z1578⟩,⟨(R Z2634 u55 55),Z5822,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3661,Z7262,Z3661,Z3661⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5097 u20 20) u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1897,(R (R Z5529 u93 93) u100 100),Z1897,Z1897⟩,⟨(R u119 Z2856 119),Z6731,(R u119 Z2856 119),(R u119 Z2856 119)⟩,⟨Z3860,(R Z7578 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z917,(R (R (R Z5162 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨(R Z2081 u100 100),(R Z5610 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3034 57),Z6854,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4564,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1352,(R Z5267 u86 86),Z1352,Z1352⟩,⟨(R Z2449 u107 107),Z5716,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,(R Z7070 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R Z4837 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z5453 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z5858,Z2666,Z2666⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1945,(R (R Z5556 u93 93) u107 107),Z1945,Z1945⟩,⟨(R u119 Z2876 119),Z6762,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3882,(R Z7652 u98 98),Z3882,Z3882⟩⟩,⟨⟨Z1044,(R (R Z5179 u20 20) u84 84),Z1044,Z1044⟩,⟨Z2154,(R Z5641 u96 96),Z2154,Z2154⟩,⟨(R (R Z3119 u122 122) u128 128),Z6887,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4380 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z5218 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z5666 u100 100),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3322,Z6925,Z3322,Z3322⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4706,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1389,(R Z5295 u86 86),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z5752,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7143,Z3575,Z3575⟩⟩,⟨⟨Z512,Z4892,Z512,Z512⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6311 u28 28) u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3775,(R (R Z7446 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2016 71),(R Z5578 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6808 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4034,(R (R Z7746 u28 28) u98 98),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4448 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R (R Z5236 u86 86) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5683 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,(R Z6972 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4762 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1472 u30 30),(R (R Z5422 u93 93) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2582,(R Z5794 u107 107),Z2582,Z2582⟩,⟨Z3619,(R Z7200 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z551,(R (R (R Z5070 u20 20) u84 84) u86 86),Z551,Z551⟩,⟨Z1828,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z6714,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R Z7491 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5150 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2054,(R (R Z5595 u96 96) u100 100),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6837,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R (R Z4143 u20 20) u84 84) u100 100),(R Z7801 u98 98),(R (R (R Z4143 u20 20) u84 84) u100 100),(R (R (R Z4143 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4510 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5253 u86 86) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2407,(R Z5700 u100 100),Z2407,Z2407⟩,⟨Z3441,(R Z7014 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z344 7),Z4812,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5440 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2643,Z5833,Z2643,Z2643⟩,⟨Z3672,(R Z7270 u98 98),Z3672,Z3672⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5101 u20 20) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1905,(R Z5534 u93 93),Z1905,Z1905⟩,⟨(R u119 Z2860 119),Z6737,(R u119 Z2860 119),(R u119 Z2860 119)⟩,⟨Z3864,(R Z7591 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5166 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z5618 u96 96) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z6860 u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4590 u107 107),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z5273 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2453 u107 107),Z5726,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3501,(R Z7075 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4841 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z5866,Z2671,Z2671⟩,⟨Z3719,(R Z7355 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5560 u93 93),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2891,Z6772,Z2891,Z2891⟩,⟨Z3886,(R Z7690 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5183 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2162 u44 44),(R Z5646 u96 96),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4240 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31457 ok31457)
