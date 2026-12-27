import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s19985 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144042956669141050) (lf 548869) (lf 548869)) (node (lf 1396146124410372118) (lf 12349243412) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1925227) (lf 139647305891898)) (node (node (lf 1302667) (lf 9150639015030982262860) (lf 1302667) (lf 1302667)) (node (lf 8486466157489704943750) (lf 936849888569327652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1761463) (lf 9371909843336049639448)) (node (node (lf 88520954912905) (lf 9372063010803357253738) (lf 88520954912905) (lf 88520954912905)) (node (lf 101553901350691461298454544) (lf 1900728) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3359031) (lf 1117009263874179100)) (node (node (lf 11476967587) (lf 1044949471886704648) (lf 11476967587) (lf 11476967587)) (lf 105784551419033653416149022) (lf 3408241) (lf 8634058111277509328950))) (node (node (node (lf 1409392645) (lf 1035945568885194824) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957909018) (lf 11812388886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 110620845065368920025317422) (lf 83566776254488)) (node (node (lf 10805715085) (lf 9150593983432754987092) (lf 10805715085) (lf 10805715085)) (node (lf 120410282221763) (lf 127555698212902) (lf 120410282221763) (lf 120410282221763)) (lf 1720444884832075838) (lf 100060390408220)) (node (node (lf 18143888236565) (lf 12349472891) (lf 18143888236565) (lf 18143888236565)) (node (lf 51132995625029) (lf 1044957172494745668) (lf 51132995625029) (lf 51132995625029)) (lf 3522881) (lf 1080989262411497500)) (node (node (lf 1035927981061849222) (lf 6051252709085342334988) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1843297) (lf 3539321) (lf 9150666024534118629430))) (node (node (node (lf 1122439) (lf 1053967664244621384) (lf 1122439) (lf 1122439)) (node (lf 2621502) (lf 855780696558911514) (lf 2621502) (lf 2621502)) (lf 1974385) (lf 8412535036313332006936)) (node (node (lf 84672462880915) (lf 9150593984532266614870) (lf 84672462880915) (lf 84672462880915)) (node (lf 12249052438445024641036) (lf 15570763952) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3244301) (lf 119852807700508)) (node (node (lf 4228112411) (lf 76974940848136) (lf 4228112411) (lf 4228112411)) (lf 14967038151) (lf 3424597) (lf 981884780365168694)) (node (node (lf 164929563033612) (lf 855785093665898508) (lf 164929563033612) (lf 164929563033612)) (lf 7181475939) (lf 83571943637016) (lf 1144026463994478650))) (node (node (node (lf 1269899) (lf 8634031101774372962380) (lf 1269899) (lf 1269899)) (node (lf 125908377182341) (lf 999900283084193824) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 963853888912949272)) (node (node (lf 100615582834835) (lf 9372026973210245202010) (lf 100615582834835) (lf 100615582834835)) (node (lf 14027448519) (lf 909831590682116158) (lf 14027448519) (lf 14027448519)) (lf 3326235) (lf 136347495497756)) (node (node (lf 2214846489) (lf 91268592222216) (lf 2214846489) (lf 2214846489)) (lf 6241869909) (lf 3375461) (lf 1144014369366540342)) (node (node (lf 16107577518) (lf 7305604288900155785236) (lf 16107577518) (lf 16107577518)) (lf 1612349146651181094) (lf 116557561364508) (lf 1080983764853276730)))) (node (node (node (node (lf 1335429) (lf 981896874993221704) (lf 1335429) (lf 1335429)) (node (lf 12416639143) (lf 114359142055956) (lf 12416639143) (lf 12416639143)) (lf 131407411765419) (lf 126452897726536)) (node (node (lf 1433735) (lf 8265105231896812109908) (lf 1433735) (lf 1433735)) (node (lf 44535120437257) (lf 114360215797796) (lf 44535120437257) (lf 44535120437257)) (lf 16712016057) (lf 9150566928849641881624)) (node (node (lf 720660063086346376) (lf 720652914447876108) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132506252353741) (lf 107764890763326) (lf 132506252353741) (lf 132506252353741)) (lf 3359035) (lf 1117010363385823260)) (node (node (lf 303109) (lf 6051198665889813790732) (lf 303109) (lf 303109)) (lf 123710025195679) (lf 3539313) (lf 8486511180285328752694))) (node (node (node (lf 11074084997) (lf 1008926169741606984) (lf 11074084997) (lf 11074084997)) (node (lf 4228341815) (lf 127555698081814) (lf 4228341815) (lf 4228341815)) (lf 132507192090831) (lf 981868287690506264)) (node (node (lf 11879456905) (lf 8634112170965712289876) (lf 11879456905) (lf 11879456905)) (node (lf 129207314800843) (lf 15570616358) (lf 129207314800843) (lf 129207314800843)) (lf 140203706269886) (lf 981884780365135900)) (node (node (lf 18143888187405) (lf 15570698357) (lf 18143888187405) (lf 18143888187405)) (node (lf 102762974726246480931749908) (lf 15570878534) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3457353) (lf 1117019159478976540)) (node (node (lf 19864535048) (lf 7305631306099873546252) (lf 19864535048) (lf 19864535048)) (lf 53332555735073) (lf 3391869) (lf 119852807815226))) (node (node (node (lf 4899151881) (lf 1080990361923141704) (lf 4899151881) (lf 4899151881)) (node (lf 13356277955) (lf 8191210137324945391642) (lf 13356277955) (lf 13356277955)) (lf 24696987728) (lf 83567716024344)) (node (node (lf 10268876947) (lf 9150666042126304673878) (lf 10268876947) (lf 10268876947)) (node (lf 114912724033677) (lf 999903582692819006) (lf 114912724033677) (lf 114912724033677)) (lf 3244303) (lf 128649974464540)) (node (node (lf 6375858207) (lf 81372987424776) (lf 6375858207) (lf 6375858207)) (lf 52233044189211) (lf 3359063) (lf 1053942375476838454)) (node (node (lf 11879702699) (lf 108861046964236) (lf 11879702699) (lf 11879702699)) (lf 1603345245797105732) (lf 83571943997464) (lf 1035944469373550650))) (node (node (node (lf 5167620109) (lf 9150548943038434689100) (lf 5167620109) (lf 5167620109)) (node (lf 1026937276495052932) (lf 107762877497376) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 991349) (lf 1035911484024619032)) (node (node (lf 7896026205551422750854) (lf 9371981940512506298464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14966972619) (lf 127556101013566) (lf 14966972619) (lf 14966972619)) (lf 3490077) (lf 1008918473160097820)) (node (node (lf 6509830173) (lf 855785093397463048) (lf 6509830173) (lf 6509830173)) (lf 6510321741) (lf 3506533) (lf 9371864823832450269238)) (node (node (lf 3959873587) (lf 828750302298767380) (lf 3959873587) (lf 3959873587)) (lf 16040911015) (lf 100064886734902) (lf 1035951066443415610)))) (node (node (node (node (lf 1597575) (lf 981901273039798344) (lf 1597575) (lf 1597575)) (node (lf 855785096552431766) (lf 8191048005539336503318) (lf 855785096552431766) (lf 855785096552431766)) (lf 15772237994) (lf 1117004867103031372)) (node (node (lf 1695919) (lf 8412697198885266473044) (lf 1695919) (lf 1695919)) (node (lf 1477224663142137864) (lf 101166882275366) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1007707) (lf 8634085116382599184408)) (node (node (lf 828750302635262088) (lf 96766419492876) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1008921229322190992) (lf 122058542137406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3506491) (lf 1080983764853276700)) (node (node (lf 125355399856260) (lf 7305577262904345001996) (lf 125355399856260) (lf 125355399856260)) (lf 140202699612375) (lf 3539315) (lf 9150611981338590085174))) (node (node (node (lf 13221601413) (lf 1080983764853276744) (lf 13221601413) (lf 13221601413)) (node (lf 8523341871) (lf 114359276273686) (lf 8523341871) (lf 8523341871)) (lf 131407411994831) (lf 1080947480969052184)) (node (node (lf 14027202705) (lf 8855491114249139077204) (lf 14027202705) (lf 14027202705)) (node (lf 8634058124478226456714) (lf 909828291207708714) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3482023) (lf 1053942375476805660)) (node (node (lf 10478164982626875817996) (lf 108864000188486) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14295793812) (lf 15570960464) (lf 14295793812) (lf 14295793812)) (lf 3391821) (lf 1144042956669141020)) (node (node (lf 129204361715875) (lf 828755799320117260) (lf 129204361715875) (lf 129204361715875)) (lf 1585320401323032608) (lf 3506557) (lf 131948912115770))) (node (node (node (lf 79174032212100) (lf 1117021358502264904) (lf 79174032212100) (lf 79174032212100)) (node (lf 46734412161093) (lf 1044925284241145888) (lf 46734412161093) (lf 46734412161093)) (lf 132506789224625) (lf 981868287690752024)) (node (node (lf 117108257235077) (lf 8855464095949909688410) (lf 117108257235077) (lf 117108257235077)) (node (lf 112713499443340) (lf 13154779204) (lf 112713499443340) (lf 112713499443340)) (lf 3227927) (lf 112155286896668)) (node (node (lf 14966595743) (lf 82472499068936) (lf 14966595743) (lf 14966595743)) (lf 104576584816600607743361050) (lf 3473755) (lf 963870381587365942)) (node (node (lf 11745452199) (lf 15570403340) (lf 11745452199) (lf 11745452199)) (lf 128108474179749) (lf 1116976279532273688) (lf 1144030862041055290))) (node (node (node (lf 112159850864778) (lf 9371927886321861476428) (lf 112159850864778) (lf 112159850864778)) (node (lf 56630687899719) (lf 122056528871456) (lf 56630687899719) (lf 56630687899719)) (lf 2040039) (lf 1143997876692123672)) (node (node (lf 18143619768329) (lf 9150621013826612281444) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040845519) (lf 127556503666756) (lf 16040845519) (lf 16040845519)) (lf 3408169) (lf 1117004865827602460)) (node (node (lf 123705863954585) (lf 12349145096) (lf 123705863954585) (lf 123705863954585)) (lf 6241755165) (lf 3424615) (lf 9150539923744552026166)) (node (node (lf 12416491669) (lf 1044923084412551188) (lf 12416491669) (lf 12416491669)) (lf 136905372803303) (lf 1008906381149601846) (lf 1144037459110920250)))) (node (node (node (node (lf 1597603) (lf 1053958868151468104) (lf 1597603) (lf 1597603)) (node (lf 136351858475160) (lf 1044923084546768918) (lf 136351858475160) (lf 136351858475160)) (lf 69826572574823) (lf 1117021359777448042)) (node (node (lf 2214731789) (lf 9371927890719907987540) (lf 2214731789) (lf 2214731789)) (node (lf 99740291179273090748661770) (lf 127555161341990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 208915397509212) (lf 9150638986443679940632)) (node (node (lf 85232590831888008332066826) (lf 96768030105636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5839167571) (lf 1044943978355015748) (lf 5839167571) (lf 5839167571)) (lf 3408193) (lf 1035951066443415580)) (node (node (lf 30239724199971) (lf 828747003226963980) (lf 30239724199971) (lf 30239724199971)) (lf 8265145767599913156766) (lf 3424633) (lf 9371981917422762115126))) (node (node (node (lf 1105927) (lf 1035951066443415624) (lf 1105927) (lf 1105927)) (node (lf 139650796011678) (lf 828750302701420570) (lf 139650796011678) (lf 139650796011678)) (lf 9372026984762366017710) (lf 819738699897421848)) (node (node (lf 1812127763) (lf 9372026969911710318676) (lf 1812127763) (lf 1812127763)) (node (lf 44535388921869) (lf 107764488994884) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 4832313372)) (node (node (lf 2214846487) (lf 127556100464702) (lf 2214846487) (lf 2214846487)) (lf 52232641372183) (lf 3178833) (lf 100060390441014)) (node (node (lf 128654337392778) (lf 891809492638416908) (lf 128654337392778) (lf 128654337392778)) (lf 123709957996704) (lf 3408255) (lf 981896874993221690))) (node (node (node (lf 221195) (lf 1144050653250650184) (lf 221195) (lf 221195)) (node (lf 97926681079912863791333380) (lf 93469226123296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506722107568) (lf 1053925882802421784)) (node (node (lf 1237015) (lf 9150621008329054142554) (lf 1237015) (lf 1237015)) (node (lf 7449731147) (lf 14899609694) (lf 7449731147) (lf 7449731147)) (lf 3522841) (lf 123151745351708)) (node (node (lf 12819095703) (lf 87970057289736) (lf 12819095703) (lf 12819095703)) (lf 122060489179290) (lf 3342687) (lf 1035927976699035702)) (node (node (lf 16040452263) (lf 6051225691885624573972) (lf 16040452263) (lf 16040452263)) (lf 127558718357668) (lf 100064886702108) (lf 1144031961552699450))) (node (node (node (lf 1187975) (lf 9371972922318135263308) (lf 1187975) (lf 1187975)) (node (lf 963883583311200390) (lf 891809494249029668) (lf 963883583311200390) (lf 963883583311200390)) (lf 2089175) (lf 9150539907251877609496)) (node (node (lf 84122774184073) (lf 9150639029324633423974) (lf 84122774184073) (lf 84122774184073)) (node (lf 62128917192781) (lf 127556906319946) (lf 62128917192781) (lf 62128917192781)) (lf 3375405) (lf 1026937269984591900)) (node (node (lf 123156108132496) (lf 1044942874816839688) (lf 123156108132496) (lf 123156108132496)) (lf 69825498701915) (lf 3457387) (lf 9150548930943806783542)) (node (node (lf 30239992635415) (lf 792727002838024212) (lf 30239992635415) (lf 30239992635415)) (lf 131957033582820) (lf 1144014370239397942) (lf 1117019159478976570))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117024657037197370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1396149973036613654) (lf 127555698065428) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 13355992209000575549514) (lf 112155286896647)) (node (node (lf 1433739) (lf 9150666036628746534988) (lf 1433739) (lf 1433739)) (node (lf 44535120453701) (lf 12349374500) (lf 44535120453701) (lf 44535120453701)) (lf 2039929) (lf 8265123213309972791320)) (node (node (lf 101715094446217) (lf 9372063014101892137072) (lf 101715094446217) (lf 101715094446217)) (node (lf 123709085573325) (lf 15973417070) (lf 123709085573325) (lf 123709085573325)) (lf 3408183) (lf 1144030862041055260)) (node (node (lf 11476983971) (lf 122054918258696) (lf 11476983971) (lf 11476983971)) (lf 123710025195735) (lf 3441009) (lf 8855419040162426601526))) (node (node (node (lf 4630618117) (lf 1080981565829988424) (lf 4630618117) (lf 4630618117)) (node (lf 11585104751532957843482) (lf 127555161210902) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 110621361578709332567638062) (lf 83567715778584)) (node (node (lf 11879456909) (lf 9371954912317672259668) (lf 11879456909) (lf 11879456909)) (node (lf 129206375243971) (lf 1044939578295173158) (lf 129206375243971) (lf 129206375243971)) (lf 1720444884831944766) (lf 918834384642424860)) (node (node (lf 18143888236557) (lf 104465416757310) (lf 18143888236557) (lf 18143888236557)) (node (lf 12544308438262509879364) (lf 114362497499206) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3547567) (lf 1117018059967332380)) (node (node (lf 1035927981531652230) (lf 6125039685380314759180) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332690051153) (lf 3187075) (lf 9372062982216054931510))) (node (node (node (lf 1237127) (lf 1117018059967332424) (lf 1237127) (lf 1237127)) (node (lf 21475344416) (lf 855785094605422618) (lf 21475344416) (lf 21475344416)) (lf 202317723713616) (lf 8633895965198249279512)) (node (node (lf 1220629) (lf 9150611998930776129622) (lf 1220629) (lf 1220629)) (node (lf 12249052440094493409292) (lf 130854233178222) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3260685) (lf 123151745237020)) (node (node (lf 6375596059) (lf 5682263782215928414216) (lf 6375596059) (lf 6375596059)) (lf 14967038103) (lf 3473749) (lf 1008906378532044854)) (node (node (lf 20132954124) (lf 12349177868) (lf 20132954124) (lf 20132954124)) (lf 7181492323) (lf 819738704125280280) (lf 963886874261880890))) (node (node (node (lf 1400971) (lf 9150539935839179931724) (lf 1400971) (lf 1400971)) (node (lf 1026937276964839618) (lf 127555698163744) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811059) (lf 981868287690866712)) (node (node (lf 6715326495144419672198) (lf 9372063002007264231514) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14966989007) (lf 936853188446388286) (lf 14966989007) (lf 14966989007)) (lf 3375389) (lf 139646433034268)) (node (node (lf 2214830105) (lf 101166882029576) (lf 2214830105) (lf 2214830105)) (lf 6241869901) (lf 3391845) (lf 7822338321638029361206)) (node (node (lf 131953275027600) (lf 84672327663636) (lf 131953275027600) (lf 131953275027600)) (lf 1612345298024710182) (lf 119856096296988) (lf 1117012562409111610)))) (node (node (node (node (lf 1597573) (lf 1035940071326974024) (lf 1597573) (lf 1597573)) (node (lf 12416639127) (lf 15570468884) (lf 12416639127) (lf 12416639127)) (lf 15973834954) (lf 131950455947336)) (node (node (lf 1695879) (lf 8634040113371674230868) (lf 1695879) (lf 1695879)) (node (lf 1477224663142154308) (lf 122056797306916) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16712007864) (lf 9371927857734559154200)) (node (node (lf 828750302635278484) (lf 738667312957390860) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 123709085556881) (lf 108864402407486) (lf 123709085556881) (lf 123709085556881)) (lf 3391803) (lf 1144031961552699420)) (node (node (lf 827429) (lf 6124985642184786214924) (lf 827429) (lf 827429)) (lf 123710025162959) (lf 3359091) (lf 8634085132875273601078))) (node (node (node (lf 13221568645) (lf 1026940568519524424) (lf 13221568645) (lf 13221568645)) (node (lf 4228341807) (lf 104463671476246) (lf 4228341807) (lf 4228341807)) (lf 132507192090799) (lf 1026904284635299864)) (node (node (lf 14026940553) (lf 8855473099850629562452) (lf 14026940553) (lf 14026940553)) (node (lf 129207314768067) (lf 855780697632653354) (lf 129207314768067) (lf 129207314768067)) (lf 3227907) (lf 1008906378532012060)) (node (node (lf 51129505521685) (lf 15570698363) (lf 51129505521685) (lf 51129505521685)) (node (lf 12544308438262509764628) (lf 1071984267951456326) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3490121) (lf 1144040757645852700)) (node (node (lf 19864518664) (lf 87970325725196) (lf 19864518664) (lf 19864518664)) (lf 1585320401457348688) (lf 3416479) (lf 123151745351738))) (node (node (node (lf 79791760533807327459983364) (lf 1117019159478976584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 13624713411) (lf 1044942876024799258) (lf 13624713411) (lf 13624713411)) (lf 132507192074449) (lf 918817891968040984)) (node (node (lf 117108257235091) (lf 9372062999808240975958) (lf 117108257235091) (lf 117108257235091)) (node (lf 114362968260804) (lf 127556100948030) (lf 114362968260804) (lf 114362968260804)) (lf 3326223) (lf 131948912001052)) (node (node (lf 10805829787) (lf 1044916486537379848) (lf 10805829787) (lf 10805829787)) (lf 52232909840411) (lf 3408215) (lf 1116992771199549494)) (node (node (lf 11879702695) (lf 1044946173620207628) (lf 11879702695) (lf 11879702695)) (lf 1603345245797105700) (lf 963853892201398296) (lf 1053958868151468090))) (node (node (node (lf 81000833945388945089052676) (lf 8486484170782192386124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026937276964839556) (lf 1044942876427452448) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 958565) (lf 1053925882802536472)) (node (node (lf 1253401) (lf 9150639026026098540640) (lf 1253401) (lf 1253401)) (node (lf 16040714443) (lf 891820490707484740) (lf 16040714443) (lf 16040714443)) (lf 3522845) (lf 1035940071326973980)) (node (node (lf 2214797329) (lf 882806691161735176) (lf 2214797329) (lf 2214797329)) (lf 6510321693) (lf 3539301) (lf 8043735279319965663286)) (node (node (lf 3691405331) (lf 7010483405318030360596) (lf 3691405331) (lf 3691405331)) (lf 1071984270166769830) (lf 100064618414134) (lf 1053965465221333050)))) (node (node (node (node (lf 1204363) (lf 1008922871206674504) (lf 1204363) (lf 1204363)) (node (lf 12416639129) (lf 828750302432985110) (lf 12416639129) (lf 12416639129)) (lf 1957999) (lf 1144026464867303500)) (node (node (lf 7600842271574581133446) (lf 8486484175180238897236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1663051) (lf 891809494383247398) (lf 1663051) (lf 1663051)) (lf 1007675) (lf 9150593950447406153752)) (node (node (lf 1269787) (lf 720658411603361814) (lf 1269787) (lf 1269787)) (node (lf 1080978823360118928) (lf 15570812990) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3522875) (lf 1117012562409111580)) (node (node (lf 1368103) (lf 81373255860236) (lf 1368103) (lf 1368103)) (lf 140202699612367) (lf 3252619) (lf 9371972910223507357750))) (node (node (node (lf 11074183301) (lf 1117012562409111624) (lf 11074183301) (lf 11074183301)) (node (lf 69823216705591) (lf 15570485270) (lf 69823216705591) (lf 69823216705591)) (lf 131407411994799) (lf 1116976278524887064)) (node (node (lf 1543675923) (lf 9150639019429028773972) (lf 1543675923) (lf 1543675923)) (node (lf 8634058123378647646346) (lf 12349423658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3514795) (lf 1080963973643681820)) (node (node (lf 10478164980977407000588) (lf 1507445) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14295793812) (lf 15571075166) (lf 14295793812) (lf 14295793812)) (lf 3457357) (lf 1117024657037197340)) (node (node (lf 95668988559498) (lf 7305676342096147333132) (lf 95668988559498) (lf 95668988559498)) (lf 123710025113761) (lf 3539325) (lf 136347495497786))) (node (node (node (lf 83572078723204) (lf 1144042956669141064) (lf 83572078723204) (lf 83572078723204)) (node (lf 55530505183301) (lf 828753601639006240) (lf 55530505183301) (lf 55530505183301)) (lf 132507124957392) (lf 1008889885857628184)) (node (node (lf 14295441557) (lf 9150612001129799385178) (lf 14295441557) (lf 14295441557)) (node (lf 114362968211596) (lf 127556637818950) (lf 114362968211596) (lf 114362968211596)) (lf 3293463) (lf 116553870278684)) (node (node (lf 10671579287) (lf 1044917586049024008) (lf 10671579287) (lf 10671579287)) (lf 122610245001371) (lf 3490139) (lf 981884780365283382)) (node (node (lf 12819226795) (lf 828744804740546580) (lf 12819226795) (lf 12819226795)) (lf 15571132612) (lf 1143997876691730443) (lf 1008923970718318650))) (node (node (node (lf 112159649513604) (lf 9150593979034708475980) (lf 112159649513604) (lf 112159649513604)) (node (lf 56630687883331) (lf 15570567200) (lf 56630687883331) (lf 56630687883331)) (lf 2040023) (lf 9150503878454858579992)) (node (node (lf 18143619751945) (lf 9150639028225121796196) (lf 18143619751945) (lf 18143619751945)) (node (lf 1712209) (lf 936857586492899398) (lf 1712209) (lf 1712209)) (lf 3424553) (lf 1144026463994478620)) (node (node (lf 123705863905425) (lf 127555697967112) (lf 123705863905425) (lf 123705863905425)) (lf 105180088500219139439820828) (lf 3457383) (lf 9371900852629469298742)) (node (node (lf 1351829) (lf 792723704303091732) (lf 1351829) (lf 1351829)) (lf 136905372803301) (lf 1008906378532012043) (lf 1053967664244621370)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080980466318344264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638576115755) (lf 90170020102166) (lf 34638576115755) (lf 34638576115755)) (lf 69826438324327) (lf 1144050653250650123)) (node (node (lf 5435957261) (lf 8412724220483030745172) (lf 5435957261) (lf 5435957261)) (node (lf 113813212455107) (lf 855785095410728998) (lf 113813212455107) (lf 113813212455107)) (lf 2089087) (lf 9150666008041444212760)) (node (node (lf 86871821664394) (lf 101166076616740) (lf 86871821664394) (lf 86871821664394)) (node (lf 6107603027) (lf 114362363281476) (lf 6107603027) (lf 6107603027)) (lf 3440961) (lf 1053965465221333020)) (node (node (lf 100617059360931) (lf 7010456379322219577356) (lf 100617059360931) (lf 100617059360931)) (lf 9371954918371161194654) (lf 3449251) (lf 8855491097756464660534))) (node (node (node (lf 73735) (lf 1117015860944044104) (lf 73735) (lf 73735)) (node (lf 139650795946142) (lf 7010483408616565243930) (lf 139650795946142) (lf 139650795946142)) (lf 8855513644349823500462) (lf 7527091320773662916632)) (node (node (lf 10134659219) (lf 9372062998708729348180) (lf 10134659219) (lf 10134659219)) (node (lf 51132458688525) (lf 108864000622662) (lf 51132458688525) (lf 51132458688525)) (lf 3227913) (lf 112155286781980)) (node (node (lf 4228128799) (lf 5460866824533992112136) (lf 4228128799) (lf 4228128799)) (lf 1540282755446358086) (lf 3342673) (lf 918834384642457654)) (node (node (lf 2885984269) (lf 11812306956) (lf 2885984269) (lf 2885984269)) (lf 123709957996704) (lf 3441023) (lf 1008918473160097850))) (node (node (node (lf 352267) (lf 8043735291414593568844) (lf 352267) (lf 352267)) (node (lf 125907840311491) (lf 11812470816) (lf 125907840311491) (lf 125907840311491)) (lf 958515) (lf 1080947480969297944)) (node (node (lf 47832447000599) (lf 9371981937213971415130) (lf 47832447000599) (lf 47832447000599)) (node (lf 6375989319) (lf 1900720) (lf 6375989319) (lf 6375989319)) (lf 3162395) (lf 125351037042716)) (node (node (lf 14966579351) (lf 1044923083607244808) (lf 14966579351) (lf 14966579351)) (lf 14698496154) (lf 3408225) (lf 1053942375476953142)) (node (node (lf 16040583343) (lf 6125012668180596998164) (lf 16040583343) (lf 16040583343)) (lf 1892455) (lf 3892543499) (lf 1008926169741606970))) (node (node (node (lf 1302673) (lf 8634112166567665778764) (lf 1302673) (lf 1302673)) (node (lf 1035941177349128326) (lf 11812503588) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2089143) (lf 8043744270026546003992)) (node (node (lf 101715094462613) (lf 9150666050922397696102) (lf 101715094462613) (lf 101715094462613)) (node (lf 62128917192777) (lf 13960151120) (lf 62128917192777) (lf 62128917192777)) (lf 3391789) (lf 1035944469373550620)) (node (node (lf 1008894837821472912) (lf 108860778528776) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 69825498701911) (lf 3285391) (lf 9371909859828724056118)) (node (node (lf 34638307581975) (lf 11812372500) (lf 34638307581975) (lf 34638307581975)) (lf 136355080093924) (lf 9060286522) (lf 1144040757645852730))))) (node (node (node (node (node (lf 1106053) (lf 1144050653250650170) (lf 1106053) (lf 1106053)) (node (lf 105015777091751) (lf 1044942875622146068) (lf 105015777091751) (lf 105015777091751)) (lf 13355992209000575549482) (lf 112155286896651)) (node (node (lf 1695883) (lf 9372062994310682837068) (lf 1695883) (lf 1695883)) (node (lf 40136939708425) (lf 127555698196516) (lf 40136939708425) (lf 40136939708425)) (lf 25233924212) (lf 8412697165899917639704)) (node (node (lf 101715631349897) (lf 630578722877046792) (lf 101715631349897) (lf 101715631349897)) (node (lf 132505178595533) (lf 127558248497246) (lf 132505178595533) (lf 132505178595533)) (lf 3424567) (lf 1008923970718318620)) (node (node (lf 93469629776035) (lf 15570370568) (lf 93469629776035) (lf 93469629776035)) (lf 123710025195727) (lf 3457393) (lf 9150566945342316298294))) (node (node (node (lf 9463472261) (lf 1117010363385823304) (lf 9463472261) (lf 9463472261)) (node (lf 11585104749883086422042) (lf 855785094336987158) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 132507192090855) (lf 918817891967795224)) (node (node (lf 14026940557) (lf 8855464092651374805076) (lf 14026940557) (lf 14026940557)) (node (lf 129207314784459) (lf 1044943976341749798) (lf 129207314784459) (lf 129207314784459)) (lf 17114718431) (lf 954863182198259740)) (node (node (lf 51129505521691) (lf 114361021407312) (lf 51129505521691) (lf 51129505521691)) (node (lf 12544308438262509879316) (lf 1044949476047454278) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195205) (lf 1144039658134208540)) (node (node (lf 2617548809) (lf 828750301761896460) (lf 2617548809) (lf 2617548809)) (lf 53332690051105) (lf 3219847) (lf 116553870278714))) (node (node (node (lf 1368199) (lf 1144039658134208584) (lf 1368199) (lf 1368199)) (node (lf 2621472) (lf 936849887898239002) (lf 2621472) (lf 2621472)) (lf 24696987758) (lf 9150404799263056248856)) (node (node (lf 46731190542357) (lf 9150621006130030886998) (lf 46731190542357) (lf 46731190542357)) (node (lf 114912724082885) (lf 909831590145245246) (lf 114912724082885) (lf 114912724082885)) (lf 3162383) (lf 125351036928028)) (node (node (lf 4228112407) (lf 5903624711100845686792) (lf 4228112407) (lf 4228112407)) (lf 122060220711062) (lf 3490133) (lf 1026920777309962294)) (node (node (lf 4228243499) (lf 127555697999884) (lf 4228243499) (lf 4228243499)) (lf 6913024067) (lf 819738698689216523) (lf 981901273039798330))) (node (node (node (lf 1663115) (lf 9371900864724097204300) (lf 1663115) (lf 1663115)) (node (lf 954875284410613892) (lf 104464342564896) (lf 954875284410613892) (lf 954875284410613892)) (lf 679987) (lf 1008889885857742872)) (node (node (lf 7896026202252887867526) (lf 9150612004428334268512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040730831) (lf 12752191550) (lf 16040730831) (lf 16040730831)) (lf 3391773) (lf 954875276826345500)) (node (node (lf 53328528777241) (lf 11812274184) (lf 53328528777241) (lf 53328528777241)) (lf 6241869853) (lf 3424613) (lf 8043699250522946633782)) (node (node (lf 131953275027600) (lf 6051252713483388846100) (lf 131953275027600) (lf 131953275027600)) (lf 131407277777095) (lf 136348770959388) (lf 1144034160575987770)))) (node (node (node (node (lf 1204359) (lf 1117004865827602504) (lf 1204359) (lf 1204359)) (node (lf 12819292311) (lf 5903651740395191353366) (lf 12819292311) (lf 12819292311)) (lf 15973834922) (lf 136348502523976)) (node (node (lf 1433759) (lf 9150548947436481200212) (lf 1433759) (lf 1433759)) (node (lf 1477220814650114056) (lf 15570599972) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1040507) (lf 8412724187497681911832)) (node (node (lf 828746454143238280) (lf 747674512212148236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132506252353681) (lf 1044943977952362558) (lf 132506252353681) (lf 132506252353681)) (lf 3440955) (lf 1008926169741606940)) (node (node (lf 15369281699) (lf 828743704692031500) (lf 15369281699) (lf 15369281699)) (lf 140202833862871) (lf 3391859) (lf 9150593966940080570422))) (node (node (node (lf 10000375941) (lf 1035947767908483144) (lf 10000375941) (lf 10000375941)) (node (lf 8523341883) (lf 8191210135125922136086) (lf 8523341883) (lf 8523341883)) (lf 140203907735759) (lf 1035911484024258584)) (node (node (lf 11879587985) (lf 9150621005030519259220) (lf 11879587985) (lf 11879587985)) (node (lf 8043708269824413548682) (lf 11812552746) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935) (lf 1026920777309929500)) (node (node (lf 51129505521677) (lf 104465953628222) (lf 51129505521677) (lf 51129505521677)) (node (lf 1745092) (lf 15570911306) (lf 1745092) (lf 1745092)) (lf 3293515) (lf 1080992560946429980)) (node (node (lf 1400875) (lf 792724803277864972) (lf 1400875) (lf 1400875)) (lf 1585320401457348640) (lf 3441021) (lf 125351037042746))) (node (node (node (lf 684626317392527492) (lf 1144040757645852744) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 13624729795) (lf 122056126218266) (lf 13624729795) (lf 13624729795)) (lf 132507192074417) (lf 954846689523875864)) (node (node (lf 14295408787) (lf 8412724223781565628506) (lf 14295408787) (lf 14295408787)) (node (lf 936861435992506508) (lf 1071961176730878014) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195157) (lf 136347495383068)) (node (node (lf 10805829783) (lf 828744803935240200) (lf 10805829783) (lf 10805829783)) (lf 104576584825608357357961290) (lf 3359067) (lf 918834384642572342)) (node (node (lf 12819243183) (lf 114358605185036) (lf 12819243183) (lf 12819243183)) (lf 13134604253569890156580) (lf 1008889888475185176) (lf 1080980466318344250))) (node (node (node (lf 79174300680324) (lf 8855419052257054507084) (lf 79174300680324) (lf 79174300680324)) (node (lf 47833655337027) (lf 108862389141536) (lf 47833655337027) (lf 47833655337027)) (lf 958549) (lf 1080947480969412632)) (node (node (lf 18143619768341) (lf 9150666047623862812768) (lf 18143619768341) (lf 18143619768341)) (node (lf 14966972615) (lf 936856486981271620) (lf 14966972615) (lf 14966972615)) (lf 3178785) (lf 1053954470104891420)) (node (node (lf 6509830169) (lf 891813890416492552) (lf 6509830169) (lf 6509830169)) (lf 6241820749) (lf 3359079) (lf 8265096208204882935862)) (node (node (lf 1515685) (lf 7305631310497920057364) (lf 1515685) (lf 1515685)) (lf 132506789404901) (lf 954863185889493046) (lf 1080987063388209210)))) (node (node (node (node (lf 1335443) (lf 1026937269984591944) (lf 1335443) (lf 1335443)) (node (lf 16711622839) (lf 7010483406417541988374) (lf 16711622839) (lf 16711622839)) (lf 62129856929895) (lf 1117010364392734806)) (node (node (lf 1187857) (lf 8855419056655101018196) (lf 1187857) (lf 1187857)) (node (lf 58829979623499) (lf 909823892892762150) (lf 58829979623499) (lf 58829979623499)) (lf 1007709) (lf 9371954879332323426328)) (node (node (lf 50031738724379) (lf 891797396467007514) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080987069898670224) (lf 130854635290686) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3350935) (lf 1144034160575987740)) (node (node (lf 3691372583) (lf 6051225687487578062860) (lf 3691372583) (lf 3691372583)) (lf 140202699612319) (lf 3375481) (lf 8634112154473037873206))) (node (node (node (lf 13221666949) (lf 1144034160575987784) (lf 13221666949) (lf 13221666949)) (node (lf 105015575691422) (lf 6051252716781923729434) (lf 105015575691422) (lf 105015575691422)) (lf 140203773485263) (lf 1143997876691763224)) (node (node (lf 1812111379) (lf 9371999948313946046548) (lf 1812111379) (lf 1812111379)) (node (lf 8634058124478159274122) (lf 127555698245674) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3547567) (lf 1116992771199516700)) (node (node (lf 10478164982626875768844) (lf 15570763899) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 14295793812) (lf 3490125) (lf 1144046255204073500)) (node (node (lf 1053937981793255562) (lf 101166882062348) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 15101313232) (lf 3359103) (lf 139646433034298))) (node (node (node (lf 83572548509830) (lf 1117024657037197384) (lf 83572548509830) (lf 83572548509830)) (node (lf 55531042054213) (lf 91270202834976) (lf 55531042054213) (lf 55531042054213)) (lf 132507124957360) (lf 1026904284635545624)) (node (node (lf 14295408773) (lf 9371972930014716657754) (lf 14295408773) (lf 14295408773)) (node (lf 6376005711) (lf 13960085584) (lf 6376005711) (lf 6376005711)) (lf 3326231) (lf 117653516124188)) (node (node (lf 12819095707) (lf 5903651732698609958920) (lf 12819095707) (lf 12819095707)) (lf 14899962058) (lf 3178845) (lf 1008906378532159542)) (node (node (lf 16040452267) (lf 82473304375316) (lf 16040452267) (lf 16040452267)) (lf 15571132580) (lf 100059182235655) (lf 1053959967663112250))) (node (node (node (lf 81605370723245044590002182) (lf 9371954907919625748556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 56630687948871) (lf 101166882258980) (lf 56630687948871) (lf 56630687948871)) (lf 2039991) (lf 9371864807339775852568)) (node (node (lf 1261025489527668744) (lf 9150666049822886068324) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 53331750395977) (lf 13289062470) (lf 53331750395977) (lf 53331750395977)) (lf 3457321) (lf 981901273039798300)) (node (node (lf 88521290481808) (lf 104462731952136) (lf 88521290481808) (lf 88521290481808)) (lf 1826911) (lf 3391851) (lf 8265105215404137693238)) (node (node (lf 12349374612) (lf 1044925283435839508) (lf 12349374612) (lf 12349374612)) (lf 1117024664621465828) (lf 1008906381418037302) (lf 1117018059967332410)))) (node (node (node (node (lf 872488965) (lf 1117009263874179144) (lf 872488965) (lf 872488965)) (node (lf 34638576050203) (lf 828753600967917590) (lf 34638576050203) (lf 34638576050203)) (lf 61030076833871) (lf 1144050654123114616)) (node (node (lf 5436088337) (lf 8486511196778003169364) (lf 5436088337) (lf 5436088337)) (node (lf 120410416455883) (lf 936849888703545382) (lf 120410416455883) (lf 120410416455883)) (lf 69826438225983) (lf 9372062965723380514840)) (node (node (lf 119857371897994) (lf 101166210834470) (lf 119857371897994) (lf 119857371897994)) (node (lf 6107619411) (lf 1044949475913236548) (lf 6107619411) (lf 6107619411)) (lf 3473729) (lf 1117015860944044060)) (node (node (lf 819750800901554310) (lf 7305604284502109274124) (lf 819750800901554310) (lf 819750800901554310)) (lf 9371954918370892693662) (lf 3473785) (lf 9150639002936354357302))) (node (node (node (lf 188423) (lf 1144037459110920264) (lf 188423) (lf 188423)) (node (lf 1144019320927797406) (lf 7305631313796454940698) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9372026984762097385646) (lf 7822239225953552613400)) (node (node (lf 10403094675) (lf 9150566962934502342742) (lf 10403094675) (lf 10403094675)) (node (lf 51132458639373) (lf 111063023878218) (lf 51132458639373) (lf 51132458639373)) (lf 3178765) (lf 116553870163996)) (node (node (lf 6375612447) (lf 5682227753418909384712) (lf 6375612447) (lf 6375612447)) (lf 1540278906820018198) (lf 3375445) (lf 954863182198292534)) (node (node (lf 20133003300) (lf 127555161128972) (lf 20133003300) (lf 20133003300)) (lf 15101198496) (lf 3473791) (lf 1026932871938015290))) (node (node (node (lf 614411) (lf 8265096220299510841420) (lf 614411) (lf 614411)) (node (lf 125908377182403) (lf 855785095008075808) (lf 125908377182403) (lf 125908377182403)) (lf 1007715) (lf 1116976278525132824)) (node (node (lf 84022336846697872777953286) (lf 9150639022727563657306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449862223) (lf 15973351534) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 126450682888220)) (node (node (lf 14966841503) (lf 90169080578056) (lf 14966841503) (lf 14966841503)) (lf 122060489179290) (lf 3490145) (lf 1080963973643829302)) (node (node (lf 8781505959783715651750) (lf 828747003763834900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 61029808136231) (lf 9328607260) (lf 1026940568519524410))) (node (node (node (lf 1433745) (lf 9150621000632472748108) (lf 1433745) (lf 1433745)) (node (lf 1035945575395639430) (lf 127555161325604) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1892567) (lf 8265105198911463276568)) (node (node (lf 101715631349911) (lf 9372063008604333998182) (lf 101715631349911) (lf 101715631349911)) (node (lf 53331750363153) (lf 127557308973136) (lf 53331750363153) (lf 53331750363153)) (lf 3457325) (lf 1053958868151468060)) (node (node (lf 123156108083344) (lf 1044943974328483848) (lf 123156108083344) (lf 123156108083344)) (lf 69825498701855) (lf 3309935) (lf 8265123229802647207990)) (node (node (lf 1396149973036711974) (lf 127555161194516) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 136355549880550) (lf 136347495383051) (lf 1080992560946430010))))) (node (node (node (node (node (lf 1204357) (lf 954875276826345544) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 108861583835156) (lf 101717107859607) (lf 101717107859607)) (lf 13355992207350703931434) (lf 123154362794056)) (node (node (lf 1302663) (lf 8043744303011894837332) (lf 1302663) (lf 1302663)) (node (lf 44535120453641) (lf 104464611000356) (lf 44535120453641) (lf 44535120453641)) (lf 25233924212) (lf 8855419023669752184856)) (node (node (lf 6789122479188201341064) (lf 720652914045222924) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132506252353743) (lf 130857454469230) (lf 132506252353743) (lf 132506252353743)) (lf 3522871) (lf 1080981565829988380)) (node (node (lf 1351717) (lf 130851011411976) (lf 1351717) (lf 1351717)) (lf 140202833862875) (lf 3482023) (lf 9371927874227233570870))) (node (node (node (lf 10000343173) (lf 1144031961552699464) (lf 10000343173) (lf 10000343173)) (node (lf 1564735) (lf 12349259798) (lf 1564735) (lf 1564735)) (lf 140203907735787) (lf 954846689523630104)) (node (node (lf 10805715081) (lf 9150611997831264501844) (lf 10805715081) (lf 10805715081)) (node (lf 129206509461699) (lf 114360350015526) (lf 129206509461699) (lf 129206509461699)) (lf 17114587327) (lf 963870381587218460)) (node (node (lf 15944730714125) (lf 114361021456464) (lf 15944730714125) (lf 15944730714125)) (node (lf 12544308434414017740820) (lf 122059079008326) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3408201) (lf 1080990361923141660)) (node (node (lf 19864535076) (lf 7010483400919983849484) (lf 19864535076) (lf 19864535076)) (lf 53332689952801) (lf 3375485) (lf 117653516124218))) (node (node (node (lf 1630343) (lf 1053968763756265544) (lf 1630343) (lf 1630343)) (node (lf 5033746499) (lf 127555698114586) (lf 5033746499) (lf 5033746499)) (lf 202317723713616) (lf 9371765728147973521432)) (node (node (lf 10182981044251920580612) (lf 9150639020528540401750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 112713566560397) (lf 12752126014) (lf 112713566560397) (lf 112713566560397)) (lf 3211535) (lf 126450682773532)) (node (node (lf 6375596055) (lf 828743704423596040) (lf 6375596055) (lf 6375596055)) (lf 1794139) (lf 3539285) (lf 1035927976698921014)) (node (node (lf 7449600047) (lf 1044942875085275148) (lf 7449600047) (lf 7449600047)) (lf 1876069) (lf 83572212318232) (lf 1008922871206674490))) (node (node (node (lf 1155085) (lf 8634040108973627719756) (lf 1155085) (lf 1155085)) (node (lf 1026932878448541828) (lf 1044939577892519968) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13651140117477859147826) (lf 1026904284635660312)) (node (node (lf 7896026205551489900678) (lf 9150621011627589025888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13893198023) (lf 999903583229689918) (lf 13893198023) (lf 13893198023)) (lf 3473693) (lf 981896874993221660)) (node (node (lf 2214830097) (lf 127555161096200) (lf 2214830097) (lf 2214830097)) (lf 6510321749) (lf 3457381) (lf 9150503894947532996662)) (node (node (lf 16107577488) (lf 6125039689778361270292) (lf 16107577488) (lf 16107577488)) (lf 131407277777063) (lf 139647305891868) (lf 1026943867054456890)))) (node (node (node (node (lf 1335431) (lf 1144026463994478664) (lf 1335431) (lf 1335431)) (node (lf 12282290327) (lf 7010456384819777716246) (lf 12282290327) (lf 12282290327)) (lf 130857655943338) (lf 139647037456456)) (node (node (lf 1695903) (lf 8265123246295321624660) (lf 1695903) (lf 1695903)) (node (lf 1477224663142154248) (lf 130852890460196) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1007723) (lf 8486511163792654336024)) (node (node (lf 828750302635278472) (lf 96766419443724) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080987069898670284) (lf 114361960628286) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3473723) (lf 1026940568519524380)) (node (node (lf 15369281669) (lf 7010429357724455305228) (lf 15369281669) (lf 15369281669)) (lf 123710025162911) (lf 3424627) (lf 9371954895824997842998))) (node (node (node (lf 11074117765) (lf 1053962166686400584) (lf 11074117765) (lf 11074117765)) (node (lf 8523341879) (lf 1044942875756363798) (lf 8523341879) (lf 8523341879)) (lf 140203773485287) (lf 1053925882802176024)) (node (node (lf 14027071633) (lf 9371981933915436531796) (lf 14027071633) (lf 14027071633)) (node (lf 8634004080183119200394) (lf 127555161374762) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3449251) (lf 1035927976698888220)) (node (node (lf 10478164982626875818004) (lf 104465953677374) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1745044) (lf 122059750096976) (lf 1745044) (lf 1745044)) (lf 3342667) (lf 1117021358502264860)) (node (node (lf 7181131819) (lf 7453232280287582666764) (lf 7181131819) (lf 7181131819)) (lf 1585320401457250336) (lf 3473789) (lf 126450682888250))) (node (node (node (lf 684626317392527492) (lf 1080992560946430024) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1613893) (lf 90170691190816) (lf 1613893) (lf 1613893)) (lf 132507191877809) (lf 963853888912834584)) (node (node (lf 10268876933) (lf 9150593986731289870426) (lf 10268876933) (lf 10268876933)) (node (lf 114362968260748) (lf 936856486444400708) (lf 114362968260748) (lf 114362968260748)) (lf 3211543) (lf 139646432919580)) (node (node (lf 12819112095) (lf 7305586267904576503816) (lf 12819112095) (lf 12819112095)) (lf 104576584825608357357961242) (lf 3391835) (lf 954863182198407222)) (node (node (lf 16040468655) (lf 122055186694156) (lf 16040468655) (lf 16040468655)) (lf 1603345245796859940) (lf 1035911486239457304) (lf 1117009263874179130))) (node (node (node (lf 918813498284261508) (lf 9150566957436944203852) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 56630151028807) (lf 114359947362336) (lf 56630151028807) (lf 56630151028807)) (lf 2089209) (lf 1116976278525247512)) (node (node (lf 13745439023113) (lf 9372063005305799114848) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040714439) (lf 13154844740) (lf 16040714439) (lf 16040714439)) (lf 3211553) (lf 1080976068271767580)) (node (node (lf 87046200935750735069642768) (lf 936849886690279432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6241820701) (lf 3408231) (lf 8855392018564662329398)) (node (node (lf 1515669) (lf 87970862596116) (lf 1515669) (lf 1515669)) (lf 136904835916005) (lf 981884783653765174) (lf 1117015860944044090)))) (node (node (node (node (lf 1597587) (lf 1035944469373550664) (lf 1597587) (lf 1597587)) (node (lf 16711622809) (lf 87970996813846) (lf 16711622809) (lf 16711622809)) (lf 69826572574827) (lf 1117012563684425818)) (node (node (lf 1140957193) (lf 9150566961834990714964) (lf 1140957193) (lf 1140957193)) (node (lf 99739700883462732043010058) (lf 11812519974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958557) (lf 9150611964845915668504)) (node (node (lf 85231410240267290920763402) (lf 96767761621024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080987069898653840) (lf 108864805060676) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3375425) (lf 1026943867054456860)) (node (node (lf 6912663591) (lf 6125012663782550487052) (lf 6912663591) (lf 6912663591)) (lf 9371954918371161194702) (lf 3408249) (lf 9150620988537844842550))) (node (node (node (lf 13221798021) (lf 1026943867054456904) (lf 13221798021) (lf 13221798021)) (node (lf 139650796011694) (lf 6125039693076896153626) (lf 139650796011694) (lf 139650796011694)) (lf 9372026984762366017742) (lf 819738698957897752)) (node (node (lf 5570207763) (lf 9150666041026793046100) (lf 5570207763) (lf 5570207763)) (node (lf 1679437) (lf 104465954111550) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 1144014369366392860)) (node (node (lf 2214846491) (lf 130854232744046) (lf 2214846491) (lf 2214846491)) (lf 1761367) (lf 3539277) (lf 1144050653250650140)) (node (node (lf 128654538793098) (lf 855780695619387404) (lf 128654538793098) (lf 128654538793098)) (lf 15101313184) (lf 3383707) (lf 954875276826345530))) (node (node (node (lf 106507) (lf 1144046255204073544) (lf 106507) (lf 106507)) (node (lf 55531042086981) (lf 1044926383752790048) (lf 55531042086981) (lf 55531042086981)) (lf 132507124760752) (lf 1035911484024504344)) (node (node (lf 954846693886673028) (lf 8634112174264247173210) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5302214727) (lf 127557308907600) (lf 5302214727) (lf 5302214727)) (lf 3424537) (lf 119852807815196)) (node (node (lf 14966579355) (lf 828750301493461000) (lf 14966579355) (lf 14966579355)) (lf 14899962010) (lf 3318163) (lf 1026920777310076982)) (node (node (lf 12819226791) (lf 1044917586854330388) (lf 12819226791) (lf 12819226791)) (lf 15369535652) (lf 100059182235659) (lf 1117010363385823290))) (node (node (node (lf 1187979) (lf 9150611993433217990732) (lf 1187979) (lf 1187979)) (node (lf 118211393151171) (lf 855780697230000164) (lf 118211393151171) (lf 118211393151171)) (lf 2089191) (lf 8043735262827291246616)) (node (node (lf 88520954929301) (lf 9372063007504822370404) (lf 88520954929301) (lf 88520954929301)) (node (lf 62127843418185) (lf 127556637884486) (lf 62127843418185) (lf 62127843418185)) (lf 3522857) (lf 1008922871206674460)) (node (node (lf 123156108132504) (lf 107761266884616) (lf 123156108132504) (lf 123156108132504)) (lf 53332690034775) (lf 3441003) (lf 8634040096878999814198)) (node (node (lf 1499191) (lf 1044926382947483668) (lf 1499191) (lf 1499191)) (lf 1117024664621465828) (lf 1116992772475125814) (lf 1144039658134208570)))) (node (node (node (node (lf 4630585349) (lf 1144030862041055304) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751532957909034) (lf 91269531746326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69826438291503) (lf 819738698689249304)) (node (node (lf 9731940489) (lf 8634085149367948017748) (lf 9731940489) (lf 9731940489)) (node (lf 129206509478091) (lf 12349390886) (lf 129206509478091) (lf 129206509478091)) (lf 1720444884832075870) (lf 100059450884124)) (node (node (lf 119857170497674) (lf 12349472885) (lf 119857170497674) (lf 119857170497674)) (node (lf 1744981) (lf 15570862148) (lf 1744981) (lf 1744981)) (lf 3506497) (lf 1144037459110920220)) (node (node (lf 1035923583015338118) (lf 84671790792716) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9371950412022486253726) (lf 3506553) (lf 9371999931821271629878))) (node (node (node (lf 581639) (lf 1035953265466703944) (lf 581639) (lf 581639)) (node (lf 1144019320927797406) (lf 87971265249306) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9372022478413690945710) (lf 8043600154838469885976)) (node (node (lf 10403111059) (lf 9371927891819419615318) (lf 10403111059) (lf 10403111059)) (node (lf 12249052440094493458500) (lf 1507504) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3195149) (lf 117653516009500)) (node (node (lf 2080595991) (lf 5903588682303826657288) (lf 2080595991) (lf 2080595991)) (lf 1540282755446259734) (lf 3391829) (lf 963870381587251254)) (node (node (lf 20133003276) (lf 1071953477733564428) (lf 20133003276) (lf 20133003276)) (lf 6913040483) (lf 3539327) (lf 1117004865827602490))) (node (node (node (lf 1155211) (lf 8486457149184428113996) (lf 1155211) (lf 1155211)) (node (lf 125908377247941) (lf 12349341728) (lf 125908377247941) (lf 125908377247941)) (lf 1007699) (lf 1143997876692008984)) (node (node (lf 84023517438318590189256710) (lf 9150666044325327929434) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14027448523) (lf 891817192172601406) (lf 14027448523) (lf 14027448523)) (lf 3277083) (lf 128649974579228)) (node (node (lf 1318945) (lf 828753600028393480) (lf 1318945) (lf 1318945)) (lf 6510321755) (lf 3514795) (lf 1116992771199664182)) (node (node (lf 11879694480) (lf 7010456383720266088468) (lf 11879694480) (lf 11879694480)) (lf 1612349146651181126) (lf 9060286492) (lf 1053962166686400570))) (node (node (node (lf 1695889) (lf 9371981929517390020684) (lf 1695889) (lf 1695889)) (node (lf 1035945575865442438) (lf 855785095276511268) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1892535) (lf 9150548914451132366872)) (node (node (lf 101715094462601) (lf 9150666053121420951658) (lf 101715094462601) (lf 101715094462601)) (node (lf 101553901350691461298487312) (lf 14899675230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3522861) (lf 1080980466318344220)) (node (node (lf 11208532131) (lf 114358336749576) (lf 11208532131) (lf 11208532131)) (lf 69825364451415) (lf 3375473) (lf 8412697182392592056374)) (node (node (lf 1396149973036711958) (lf 855785094202769428) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 136355549880548) (lf 136348770959418) (lf 1117021358502264890))))))
set_option maxRecDepth 524288 in
private def p19985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f96046817497c70e341da41c5815a05d404681de822f016c0e2811697c30b8413d4bab811a2eaa5efc0b103c515ee051857a897712ec0354bdd972209025e8c09106212ee60e6815d17a12ec62148092975b07340ef44ef817603a20b7c16f00d612fc2774b9f86da1262029c02700a52d060138b728b6f006413344ed898a13b22d9c51308cd108e2ab84228b6300a45d645af876605e22d6cb6d053116ae1e8826885930294164806e8b4f12642d2c5210485168e0a781748b37009c5d64593814a01b22c7c0a102e9161e2468bb08afb124c5dc4407891a2e7a025c03b0095101624784068807123c20243cd891e100a1a6c49106990a6623583cc8233016408c405d80ba0a6206fc03d01bd037601e80dc852f017414b406b80ae01aa193c46d064d0cae236832a865311b4194432588da0c9224fc48d093d087e249821e86a312441a8434f89220d3a2bcc4911681089624982248447124c111422189260882191c46d0645128624684a0879f11ac1e743c988d60f221e5c46b079515c62cd858e8acb166c2b845058b361412279c59b09e5135e2cd84d68abf166c2b245318b56169a291c5ab0a6113ee2d584fa89cb16ac27240038b26000a262c5a30989148629185208a27148c28944ff8a4613fa27bc52309ed13ae29184ea89b3148c26c455d8abe15722a9c55f0aa515162af85448a6b157c29a452b8abe14aa274c55f09d115ce2c385788adb161c2b945338b0e14ca294c5870a51159e2c38566895716dc25545598b6e15b228ac5150ab1155e2ab857c8a4b169429244998b6612622d4c5b10931169e2d484988b23169c24c458b8b5e12622aac5ad0931119e2c884668957162c23343738aaa0dca001c4ab00052f6e04f802517592f062488bc0894712342514b7f80c62dfa5bac06316e92d560238b54855b0194156407380be01ca0cec04503390abe03282ae8567019415941a1808a06820cfc045033d068e02281a28367018c0d941b580c606d20dbc063036d2d2e0318b4a8373018c0dc427b808e09ea071c04301c5039e02180e681d3010c074405580820152037c05f00dd01c602f807081cb010c072411b80c2046a08fc061023d09f6023827c84ff011c13f4279808e09e25b4c24d16d101460148050975302ac5d244fd8086053407e80e281ef053402180f71751040e2c384fc80db017c03640538082040c0294bd9805e2f5e02f80a100d90a06023828097ab109c254452f8a2a14ba26dc5a309b52f4e0bf819097a302c41718092979f08bc34f4bcd8b12148c29082448993018c0e4809285630194158407580ea132406f42b580ca0ad25e5c0450396024a5e4c2e3073d2f1e03f81e486030e9c18044c5898a01d22c6c5ab0b1a119a29cc22d0e81078e22881e289bb073c21f44c7898e01d208bc21d00ea137408b430180ea0c0429c84c4978b073c2294bc38a76091225dc4bb09812f061af831d06ee0d3a5dfc1a7177b13d42ce4b8d971a13ca5cec22d0481142e2d5850a8a77166428d44ad895a14ea243c4870932165c2d585a889eb161c27a404d80f6021c02644b3896615122a7c5ab0a9d142628485b7173916662cd85988a7f16ac29f44b7848212dc2844bbb8612115a251c37b094508fe0aa823e977307a41198220976f02842bd45b58b6e16d45c744cb813e132a5dac02916e512ee2c984ba976716dc284404f804e013a25fc5a5097d2d362338499169a162a5d8c4a309322d342da44cb80be009403644ad80ea12b42654baf85d20e7a5d2c02916c10136013804c89a3164c26844c989a2164c264457b80be2e9226fc57b09bd2eb6020804c89bb13742d284c689db13b40b7411d80c204725d5c07b03bd2ea605d80e2899b16942664b6780ca2d9a5d3c5b90aeb16ac2ba4ba5805a01b25d1c07b00fa08fa5d0c5bd0b0b1114258c4b10b092e7e2508b3f967e1212283c02b16b508e617683b4846f08e40468236896b12d428344b38966167a5cec51704852e6e08a812e970b2e1428444af8b3212bc28d8240973309c419d4b978aba12cc5cac51f048512de25b85169727090c0ff8b918a2e14062db8500971f12342514b8d895e146a5c5c0d3065d2e2606d81fe8b1f163c23345418b361502288c5530abe14425c3c53d0a9b16dc2a64b858b6e16525c1c0ad03bd2e06257850503fd15262db854896ff074c0d94b7d854a0b2a18bc48d093e110c2da85b70afd0c3e187807f062d2dee11781fc96f311b418c832296ef001c00b826496eb06040d94b738082014a5b8c04704f611f413c404f8082029c080804e96df11ac1e78b6d893215942cd85ac96d711f41a2804705ce09ea5b4c04705ce09e25b3c2e905692d962298459039e0bc4049417d80f2021c0bc417782fa01ec0bb4b63811a05e2028c041015201425b0c04100a114e62d1853896bf073c21e4b5780ca092c5ab4b5d85c20e6e023824904f50e5e1cd808f072d2d6e02080ab00a12d6602082e104f52d5e16282df05592d56170827896a7126412085a90b5614625a8c18f031a006a5a7c34d093215345a6c5b70b4d2d2e0c181b2969311a424383cb168f165c2b1c5ab0ac52d160de8b43893213f42c385ae96830d7c1a74b3f8b2a2cf62db85b49677124c0f48229043d2ce61af849106ee0c741a64b37832e069a242c46909092cd617b82fb10e5) (ReplayFast.packedGroup 6 0x22403c81de95270f5c1ff4a55877e0f2251eca3d034a2a9c2288a96947b2a242288a7a943f2bc41428af694372bcc4f4c28515d916ae00880050b55275653a8c6293530f44630499d87a206420cac057003a01ac26084bd09a213140ca80dc92c3258451e81271351258609481211339255607889d482fb05f40844945854a102a4a1c041008e25ea49fc041130924f61168b8e927707bc19746078c0e251449d81231285181e303893f024e2552303c129024224f2292c5c312d912e6024827112f9096600f804b04b2149425c45c3850e0a24575417b93d2021c4b0807902f6170c3038a708b87170c4f480470082260c1438b2692c327a410b8afe92bb011c0228a928b8731bc10b85c28be306944b245c398de17c42e6808700f205ec02282150b86319c52a45c388e2170a2f8c08700f205ec6378043008208544b0895d12a225fc4ac85f103f625d44b28bfd13092576043807902f625840218a1b01e203cc0d289d503e2257250dc9610086285c07789ef03e206944aec0430082286c4ae80f1149d258602280430082258450f80f114a9173e5998bdf15b1170e2e785c298df2bfc4f4c08b010e11cc237839c929b03b44a649d393d203c407989d293d327a40778a1298db08bc5c78c6b848231a629085be8be305b42f846078c0e05b42e449d781e203cc4eb45cf832e173a633c1690b813196024895698c701145484a75834a29d2630c005001e06425c9c13f02822e4a2abcb91048514b60158b7285df0bbc13d442184960ab202ec05d0842155c29646ff98c20d841b286fe98c322541b7871098bf01a430f4c5d8b2e158c1e44c5b87820f2262cc2530791314e1d9835717e20cba5d3c3cd174e127a614c4111852102a626c2a505a130861ea83d3006e3082135c3c104d60f32622c35f06f20d325c0c18b03852976117824293ff00c403949eb8abe160a4efc46913bb0dac24349a780ca018c208499b83160f3a4c7c2f70885263627383ac93130a5459c45f9882612822fbc42508a917764f489dd0246263225ac9e5024626221c8c1bb136d0d76032805f06120b3a07dc3c1079503de14a834c802717e407b85dd0026020407180e9010608d425a835d01f6085c2f2435d88e617940f4806500c20d742898221022a0d6c30b435d80c216fc1ae8617022a290a1aec06500c20e441ae861d06ea2e3a25ac013010203a423985f681f703f407d84b48bf303dc2ee8013010203a423982290bed143e2b9850e8b0b16142c545f58b1617be2b383c887230194030839106b9178e2498c4489fb297452144b580be01842f784b481ef315c07b84fd0bc517be4c789eb024e269a2f1c5dd0bc617bc0f480d90106020402f8235045227fc0ff898f044217b6285850289fb020400980e901ee1774041805f00c208d42f685d9022a11e42fc822d13be266c0948a3b09fa290a2f6c1e901b208a409745e1970216ea25acc53147504be0ff8485096a168207bc081010608d4040801301c6034c040801301d2315c62c80f701c603ec06184690bba124c2f085d90bda0d9408a831b0b5213a42a9812f069e05a41ba83b70be91786234849301b207a462685e106c208a45c0855498b303dc009808101c603ec07485ef189a178a62bc06500c20d6a4ffc1e904522e4a2f4c4b3064917762ee85e913fd301e603855498ab30741914c4f88d212142cb86018ac614c422e83ca8bd3004c04080e301f603f42f480e90106017c0308235189e11e4300822f131e314e4ef81291335263e0908123131d313e02f8c4f13de314609389aa989f018451f49ff8bd2004c04080e9010608d462685e90102004c0748083046a017c03080f708f218041178a431382049c4ff4c4d80be313c6268a5d9382048c52e4c4f80c2290c626c229045e11e43004c4b83a2060c0cf4c49891a106c623c5310b721282622c1af0b222ecc10f4c43829e024a620c0ad187f05440494c3d85de09fa61dc1c916e916d62da8594968f2d1c2424c278086309a61cc3c1053130de2348486986b1114619c4b10b39309e023834489cf15742d4415380fa08d203ac03d00e902fe0a980bf01d10b0e176827e83cf0b9c613415582aa074c11a413386e201a416184e7026501be051806e83c3079c03e81e09863065c54d4c2f877e0f2a616c319064930ae2ac8560985307545ba4c27849a09ea135c3c90abe15da131c263001609aa612c58b09621122611c0a500dd30861258264983f07b41ea4c1d8a8a16a260dc2a517e9306629f8563079211841914c17845a088a60ac2a506aa102c2098375093d304e2c585730809304612f8334981f02f408d4c0d86120ef2286c5410a19302e1528354981313a42d44c078a820c92602c5970909300e0af83b6945b0d845164c01890a14ec121453786120ed20e0c53709fe07022a8c24f0595138e5d984e28a6714cc2a8413182d204c2171c2e3061a024a524c3c1080928b618d8350847f074c11f44e78a66139a508c05f0142024a0a4c2b1056a092c1694143829204fc0a141498292283c0a38a48829305140a08149142116be05785ae8287050c0a08a2c97ff0a145684bfd839a2f7a012c02500dd2fee0a980bf02352fe60548bf780562d825fac38306a92fce08880e297e302f45f7c14b02352fb61aa811c97d702a402a4be9889e0c525f3c0ad02e9)) (q (ReplayFast.packedGroup 6 0x11a65ec37f093d32ee2488c98997314c428c8244996f104c2224cb584960aca1a6c31d069932ce3c2822f11c532c61bf8379118132be65788cf06ca1c72657c35f06d61c4a1d5c2f5075532b61278332806b0cb4197824b006a099a5cac3ed07a513a62748b94995732ac37883690e3932ae1b8836b10e521d6655887506e21c7a655c36906d61bca019c03700660cca654c22f16a527ae20d89eb1901329e44c836310c91bde653835f06ca1bda653c88f06d61bd25a3cb4718b5329618d8319117932861b78ca096732ce42424c7b98f60ac2651c25718a932861b083670e19325616f8c94993f0d841b68870993b157c28d4c9b8836127a64cc31b18a9306612b8c18992f062c5a44c9586120ac2649c3670d5532461df8b48991f0f0c20d8a1a978b2f1422c44dd98d62d2a26bc4dd08b103d628d84d701e931562368c548a8f0c241dc44d98a8e136407a4c8d8612114a645c163048932262358486990f31ec1574c85805e01ca641c3f308a531ee048807f18f532061e1841b07990b0603482c098ff114c22a81cb18fb02c40ef45158abe145263dc1df18c514d603485a90a6a0b0263cc26507ad217600185ea8dd31ba442e86e506d21bda42ec36b06e22172374c36d06ce0dbc3744c778e020dc44314c7582d2169a639c22f0b4d31c616f83b498df0fb41ea4c6782d2022a631c2df05d6115a62ec2df055d307660e832a98a3093417382ae988b2c3c5858283161130e620d84a08b4b16942df4c338ed608bc44c4c27891e0f04609cb6d079530260ed84569673165c2a78b3897ff05a40b1868c97fb0dfc2c34bf381b604ba317c1690c5d15de2bb855f18b52f0e5f883b6973708a4600460f8006183a5c3c0030c19144654983d8844b14441124b4b845e1282599c48f078616346024b2d8a8a15a256cc2eb03aa2b62593c24b07a52bb60c083d495b306d400c82b4826b05a409a4aa9981204d22fac3bf0be92a762ba858108852a2620c849e950322c420c88a894f3105c20d88489157105c20d88aa910f0de41bd888694ef0c6c6224a2d863628b45c38322947f106c2034a3391d60de446e453b8a761212277c4ef021d28c620a88ae943f0f0c2d94a1b84e20f7a2b8c5710aee10124fdc22d0fe9213e12a8b788983130442749eb8ae616f425049d5883212824e8c14b0125003e0b4800e9353123424345df8006177a16cc46b05b1267e0ea845485b3123c1e08c1280bb0b6402e499d82b62fca08bc141022d0e461c88a76815b02b40bc44cd85e613324aecbfd1651250e0518198927f08bc5c7484786ce30b22d7c1510b5d1b9e0e98b748cef07445a54627855e092c19944b38966121230ac4fb037d17460c58c2e8b9f072c0d145cd82fe06822e5c4490b8330cc24244ef81ce13bc08845ab814a01c2273c36109cd145612b8c38867b0c6419e44e786de0db437340398072314451f44d18cee0d9431344cf890211fc13e44cd850e2572262c4c1109a105442944c18832105c42344bd930a2ccc594409f93d61112012c09f004910e60c08190886f055c60743af86ca2e6a18ac0a700a9091e11d847b04690796151840a83c710dc0488438833300c4036419580aa2dcc03f800b04f105f61df8c5d0909000e0218943000605f41438a3114660794510417d808601044a8417b83da0f5a063c0df099e133406340dd86c20c6c1914047967e127a008c4af0909003e27383b08007000c4a18047050e003c04483bd17062b52007c04712860a1400889fb008e003c0448a7901ba29cc5ef8a5a81bb03bc28a80410186010c08485c1007304a4090899e801f000c4a1804713f603bc1d98c27001e172c19c803880232c9c5ff400f80060ecc613815f1286011c00780390022022e5e184848073250c14380890b9d004619c80dc800727ec02380ef1286003c001801106ea0ce461380dd0b950046001804713f603bc0618043008205ec0be85d08007011c4fd80ef0186021c03c80430082000c2e681790211000e045807903320c4415b8943008e27ec07782870166030c0228039090a167c2ae81e317fa2aa40088a79165a274416b8247012e000c1d783b1028e0dac0ca41e3811601e40cc8315008e250c2288bff1286011c045807903320c544fd828701860cbc02285ab147906664a18047050e0a1458d8045154e24fc4fd80c3065e16ac54440dd842e1852023c04115b22592010c2450762157428f40038042015c059813915da026426084bd09a2000c262819901b9003e020897112860a1c0238045000a003c0f18a1b153a2bf40d2899d1501078e4a18285011201e402389a9143e078c55c49a998c607944d489d498c72b645604943808e250c57a401180220014162832f04c929e600282c892bb2c641448b249287250c0f68ad9008e25740d28a7895db04a404c806a8a2b021c006811a89ab097c1e941e588a20792256c30915250e061c0851509a90bfe25682fe95d706bc59d4a0988320f7a4fdca0915d607bc4fd4aeb957e28265768a0901122f7c5054a09808e2bac503828714112bb663181ef15d9318e04481ef17be2c02576c04715da2bd4630c28715f524fe599893e97fb0a1458f4b33850e2cc2597c1a515512c9e0448bdf163d173e2e78b2e8b6b16d42424aed808225c20f2c08900f20792544c1a515112bae020894895b3) (q (ReplayFast.packedGroup 6 0x10be217840c9b7708a46dcc49316a536de17b8c2481f706bc07d8cf5037936d61978db386b610dc1aa45b7801216da016c02d00e536c617b844895a30a245684daf84be0cb26bcc2f11af1253e4b38a99034a29f201ec03b007a00fc4a74da581860cba611c02f1845087e11981e9043d03de18e80f69473105c20149999b4a28e44cc4dad817a0d5a6d5c419062d36a618482ca9b4f10942054da5825226624cbc1290242265a52ec197172527b6170827e896f2cec11484b693cf31a452e49e1876a02bc1db49db88da0dbc298499193c226424c5c9db1315278e4c989e3024627ba4f0c9ed024627824edc9db0246279a4ccc9a5024226626d1c01701d128e60938a389b4325c40788a26944325940788a209b3f08240d14a0f85d21082025c13b141d007600e804a998b0b7c6624d9d85260d526cdc11b04cf001c1334d9983d208826cbc157023531ae0ad80e684cf005c13342e781560152140c71902da18b20cec3ef07a9060e0c181d10339013605d804d01c50936173824d0501275663589d4978f2f1c38f81630d292f1e0b681690c69073e0e78bc716bd36561258cdc9b270e1c1ab4d91817603926c7c1d9034536360ac80e698e30e146388354931b0dac4c64201891a30da06fc1fd0402051406f44d989b20caa6c5c2e9055910a66318429081536262b685bc9b0f0d9429849a988d20dc44d44d8588d20dc42434a9d953a0f326c1c3dd15ed17862f08b8e9afb029c1de41b7881606da6bdc42708a935ae213840c8a4f14fc2934d69953e07ec5724ca198d2350a64ac29308152f0608a8bc0963b0a1458e4c1d81de03b44ad45e98bd212125c9c1e9045207f20a4cc9502911bde65086f695b3102456c4795891a35a23c0c48d1ad51dde09b8b928eb711ac298460188da30722e0c46b0c0114ce1b18554851f35f4179853308f211bc23b875b0eee1e743ca8271090a16742948049051d14ce2e086430a66085c3ce45339af60dd423c8777070e1e0418e84790eee11dc3ad8795173214cc2424d7b9af60eda6c0c45107f917066be85c11aff2c043cdc451157d1706237879d0b8235f417984490f35336e1b68cda9afb0ef46bdc46f0f3a057c0454d79839e31026bbc387077135d60b4836b0759135e26b84529ae728044b880ef144d25764ae89849ae308a41204cbb86c232ea597c375076d2a3e116863695172a1c5458a8e910f32c444388ce95372a6c0d28968951b2a3459789849adf34b422b49d38856358422b4957835e06f24a6c38306ad251e4e98957129a251a146c049051935b613888ca844706b408982229ad7124c24788009ad3124424987e49acf09741984d4f884a10321c8c39115552ab60328d4e93772ab44dd81bb14f52a2e24e8a8a9acb0d9c1d8407780ee020c0ef43eb87d611f45b44d63839206da6a9c0911aa535860e481cf0819357e63784251abb30ec2064d5b9842102a6acc1c90365355e0d7821e8bef0fb42fb4d559a6e2eb26a9c07f03bd35460c081b89a2722f468988c69a9f092c00d49558566092c1eb49518012006463c494992a227bc4aa89489a9b065c44e4d4b8166037a4a8cd4b12a203cc50b4d4b81da03bc4ac4d0b80f6342a6a4c4130819334e669835a9a8f076c21f4d45900a08a43d14d43845a090a6a0c289035534c62058411030234c269fc2ab08151ce611687389a7b08a4400411788da34d205ac0b5022d26764ce81069a7734c42054d39845a1f3a69bc07d00f608ea69ac22d189134ce48081af100934c6208842b03650b2601882c89a5f056c0874d2d80fa01fc21f4b3388d22cca695c1d9033d34a60b68d2786d20bd41d8488786f622f233ec8870cf9349654f8a83034a25c2691c7ff08361fe239fc22d045e1cfa690cb3b0f9d2a463f18b3b0f09223e116821e911308a432f467d91120dfc447467b8cf61a0c1bf867c8d031a2c1bb868094eb2a4453a89629a3f08bc116874a9a3b053c11d4b7b832e2dea653c19711cd24964928c24993f327c653429b859e052414d8b669a37105c11784069a3302fc0844d17849209f268ac3c10799344e14a88689a2308bc1204d0984ae342250dc4151435339e67385909a1f33d40e14d0d98d212822d2c22f0b4a2d2a685c07f073d342612a880c9a0f09544cd4d0584a6266a681c31b063a2232680c30b0606024a67fc1e107fe2b6a67ec03704ce33ee00c8190992f0f0464b4b3f967e128a67bc4fb0a3115de2bb8cf68a2b11ac24785148a6715242ca42bf8a660afa26ec22f082e137267cc46b16a50a460248291133519ee1bc837b0cf533de1e0840296db123c5b68c5a99eb13fc2b54bcd979a1122676c44919da0902679c3c3082a15a60cb83e08a570ba41cc45158a2a1552148c5690a560a42613c46b184d33c617b82be99df01fc1ce4ced89621472675c16d19710ac617482b099d3105c61a455185261542673c54d069d339612780dc99c7105c5a5457f8ab215fa670c5310b72127a66fc48d091e240266ec2e9055d336e1288b78945b0a545164cd9801200641324cd787860f8266ac36706c2233a669c2e90739334618c8c548b93000c2e44a2d86c228b2667c35f112d2bb61fe8aec999b141c1674ccb878610542014cc994ca2c3c1d38b10998f07240da4cc584960aba661c417093d330663584a0986b30d42424cbf86f6) (ReplayFast.packedGroup 6 0xc2f58045008628a24bec36505bd25e65068a2a8beb11ac2fa44cd899a260458e8b24899b13344bc897c8aff15fc222499582fe0f5225ac9950969018603089d0932b2684094812113292f3e27f895696532c7c5948283166128ee39b871306fe1c2250ac46b08da229a506cb1106722c2a4bfc7a10452200a3c4c6e50de2139c4bf4381877a05441da4145811e0ab20a0c30d08ad04fe2468493100904e61388960826f0ce41c0404b809604fc09c81451475012e025813702822852025c04b14191dd63aa878904e21dd250ccbcf14321b3a63bc37106da1b4a583c3f516012a865838d83154127ce63b836f06da1bc24c9c9f3132535166c78d449c530c2422c82cf014606624dec18b1379066616781990595149e226840c85172de4293828a9c4f0bcc6bb4e25845a1cda62cc3bf18b1388e1fe83d49a1f343c1214e21822a142270fc1151c21387623582de97bb08a45ee8a5c9c37384470cc5ed14b9302607e81768af311ac5b642218a16153c11084650af104760ab811c980f0c6c2498c068a1308a42848e1089d31ce43da43af89d20eba170c0a7174908ee0b18242839b08ec0e68c0884730b8411c44338866102a5e7ca19179d385e4f08175076d2cbe0af8b2e9a97352c1974c7586d631d270ac7bb06d61aea709c7ef06d61b32708c2291b31383e381836b1145286611682290d6d27c64f88c1d143126360b4898c9c1b08b44ea4e0b97b614b417382d29c130c2422c4e0782da058c3614a1d943a0d52348c3830a6d099e1338d968c5f18bc38d81630d21381647681690e65380e3118e0182da1b6250eca1d06ad378e11685b48f270f546108c288e8b1d143c94d4b929a0e0c5e1433b863a0dfc19d4d1d84662e3a639c22d0f4d2fa61bb82f501ed034644388e28197032c068801a815f02bc6f142a185423722098c36b026103e60588be8803b025c00e404d81f2013258bc1cd1a392bce2468c7292ff11b424343818702352a295c3530a55072e0e58c4089c325fc2708b168a4b1494579462f82da18ba6ffc4930b4d37f629d8d42804305a40104b2d877e0b5459689829bf708a46f549ef818a27ba6fcc37b1bdd37de13883bf032e0f8a6fac0c509b137ce08181c29be3065c0d44def82d224fa6f6c5d1193a09126f5c1e91711375e2368c0698d308b45ce8c69171d213e6eb884e99cf0d9408a8ce698330db460c4de9818a17a26f3c5211a21379654783549bc70b9404d4b2384be2e52552c3bf07bd279e0cb8aa4927f279c49f44e189c22c8a189c9e106260ed26e3c3bd0a0e04226d0c26900620b3a6c7cd8f11f6106c47f4d8f882e106447c4d4591fa240c20a890097d30b945f443e18786106c1f0435997da0d625a1c06906e22d0c0e14b6b88d611b440a4a538822102c0ea843c8d2b1a5422c4a1d97f62daa4afc3f307a903c65298a1d01e2257a271c11502c608a41d784e31b31244e06d89129a1f2e440fe458d892607a42c645f98bf2103266acc7d08a5128e11684a287570da41d54467877e119a667c2a51b660cca052c2b907ae31340c0802f01490f9e1f38d8e998b046c08f815706a9310e004801501ad2f9603e8be4987f00641ea82689763028403842df892614c20bcc2df0559054e0a7815302f12d662aa845d07912c6e44388ee955f00640d981b903aa0792554c47708de0fea53ec015000e064204fc419013e17424decd0f0795261e2498c36885710ac5d8498384ae0f224bdc45d1691242610980cf03e908765748ab5043a291a444c36f0dad019603282e9187d191e53e89bc8a57055c295452f9a56103224ec983130e12744ba44e192fe0a244bd42bf920e242455440f786c60a5415f80f689bf368452f44c3835e087a16ac31904ae0db419142b9854a1042052c06d00fa02945be81b4852f371c1b7836b1141076e66a8ccf1141026e0ed8c4280d7191c117888880030b5404d82b90696046427084df0a5e130c14b800100d529f655781bb14f90bae0f1843d05d61042180c29f081504f609e830082b30564074430185aa0c024ccc99916b12a3e1628cc49333002c5ad497f92fe25dc1438b1a92ff0a0c142897e8ff7123c6f145dd933217723ccc7fb04521e623c9c79304521fda3a2c22f045a1d123a3c22f0e8d22264448647951e191a68fcd1f1a89378e24884930fbd00861b580209bc305c41db4ddf845a08bc3a1459b8156166a39cc22f0e711f663b982290fa11dee3ec82290ef537766b0842b08a9376e24684930f6937660968b809baf17bc2a14747845a1d1a4bcc287050625e26eacc2104c5217e1b7837110bd374e1168db89ba314845ce4b85842607d22f1c1e90452178a4f1c485170a2cea01cc03913c528d60d785fe93e706ec4f949e5835e12da4eccbb3167512d625a89d89343268451a812713c9268e1b5849302d232e24c8c127134525864b08990801f0dac0074dcf8106020411d4dcd891e0dc42984dcb9b961b0c1b386bc9b970dac1b787c69b93005c6cbc35b1b2e0d526e3c70106ce1c726e2c36b06ce1be26e1cdc306ca0d8435e4dc38d820dbc3e2435f86be1f6c1b586c086bf0d941af86c29b830da41b886c29a1b08b46868d429b7f312c2064d7986d614c267ac1c319ea0a6225fc4bf00d51a566bc84528d0319ec34086949b7b363c2e7845494532a8451481fb15d1)))) (q (q (ReplayFast.packedGroup 6 0x5f218dc169057f01a415f400f88de003a166c2cd0452090425b851b035a06bc282884114ba353c41f4225835e15c20bec295063a04541128350801f003c0be88430dc211ac41887b2801f05f40078a1310661ecc37081150636210a0bec6d502fa121c23483730aee2774332448782fa003c5c58373001e18341b28a130cc50dce0be84870bf620ec1b5884308d60dca243c17d0bda0dc41b2800f01d6121c2fd8843106620342ad838710a2364c1aa854705262f945f882470666104c135c24f04d517ee3d4817c8bdb17ec0be87b30ea611e441285ed13410c6e23c882510660c743d9846b0aee11dc23d884b06361d7a2fdc8190bf505f600786e10db611dc36e817d1437093c1964753822604546c98832890f11bc24386d59716003a336c0d3066a093c4cd44878cda286c3a986d5090e0dac3328163011620ea243c46b0aee121c418c9a310751b560bb8e0307fe29ca336c00f0aee1b54509866d106221541b28c3694270cbc411cd93070e2f0a336c4790daa15dc411815f02c60ef41db866f08f60bcc1c3866d186d208e41186d514520d941228bcd0a360bcc2cc83b5090a284a514c46b0aee32e236ac4790d721b8436a8623090a16542808dfb08f61a82510c0d317091d4e23585770f661d4c2434a1b90861b6c633883694270e1c419482390861b6c33387a982c6022a3a9c6b906d61eaa336c7a90ea607a41148ced10aa208c5f9866c8ea71a841b287528f531ae41b287a89423013c0fa4a0d80fa2d8a123c4a9029e091a4ffc07f011e05d22f6c2291c2217b46f54557845205b42ab8dea93a3023c21d4981814601c24adc069137901862e886dc8007000c03041cb8006072a065c003019502be00180ae8d2b000c34a406580060192215c0030855026e001809a9113000c556482980063402264c0030991206e0018c40902b000c50842e380060b8a408c0031771201e0018b648eef000c5a840938006024a00dc00300351d3e2ba856e8db305a412246d7848a11240af8e268da30e1c60545b3884e25120aacbd508f60d5c0aa8d6a8ab70e1c5ea847b1ad605546c943738aee33aa043c6d118ee201a007c46f0b66003c5b58087103a15dc1b9883b06ce14c42ad86d706ea35d437046d7903a20ec1b389a10aee16445d98e1109b7044c1ab4373903a1b841b785770b222ecc4d08e110226364a043c08706e6204c2bb8c3706d61b4a1b9c577186e04be1b3836f0db1021e00783870b66021c1db847b02be2e6c3a7411983d23844114812f0eee090c05c81250232136c1b940878b661b5c2bb8c8906de11ec3508087103520261c38c7106251b461b7836d0da11b5e40a85fb06de1b6a2d9c46f0b661eca304c15f1aed16ce3d284850b2e15dc4ed86b886370efc18d44eb832e343a18dc1e90b663842007c46f001d0b6608a8e1a859b11d43ab4131830235aa007cb6b001e204440e86d306ca2022007c60913020b6437b8b6b0aee003c419882913ba1b5a007cb6b063615dc40486e1107604540078cbb0b221264179824f0a9a13ac1a882cd0261206e23b86dc85b30b6440d8608905f0664417806c9037206c050c3090a6e0ef414d80a117ae0664417c00b16cd206e18484271552114a40cc577191114362868d9885b311bc16c460f84522d4a018c03117ad0b6616c88111036183c1b286d28c1f205430788190316309a307c577102a2dac2c585850826062c08181bd035a103216cc60916d6256c4c0860f105620c441788890aee162c5b681030962093c0d78449037e0b6417982cd80ce0a4c166460f96d6256c4c0860f06c221442f189a188f61d7a4c0cb6b1301256e5b5895b10662224404495b96d6256c4c0847b06c215dc4d084990a2627442bb8b3b035a30dc217884a93a311dc3ac49a186c20c6c2bb83bf134207a45a649a18aee30dc3af49818aee1ea43d98361090d256e415860f1085213e2e8818b179e15aa416c427081520262bb84868c1311bc23b8809109e256c12b836d0aee182464c882c92b70db42fd485d98323012427c811103a0d8c306480990122034403860f86c218362bb8c368c17062c5b746098aee17d22fdc577186e210a2f7c07313fe00bc1eb45eb87fa30822f4c81d1a12210a2efc1ad1a9117261c383b68b1b06b40df4577892612443d48ddb0b1a1eac1c38c030aed163624986b902d215de249857701161eca2bbc46f1bb512ce6d08b7c87632e5c1d841df89222d3a044c3c31435021e24983bf08d2121461b85970ac616341908a5480f3117c2f44043835e15da020c255077e213a001c4b3011201e4021804103be288452d80790006021c0ba453394a2256c0d28a568967000c2e44005882a1112001c0050426001400184b3042e1832259c0030bd6000c24285a10a4217ec120423d882a30d20fdc4910a6503c624c845d0531035e259836f16f101161df85ee801b35a45134005847a0114021804100062e1c3058609000a034c2ef85c902c603c4509860f0bd607ec60040058c12003400280d700860104087460f808a010c10882271801182e0af823d01162e1a304c0430082041c4a385c88bf708a42fd423d88ea0224043898108de08f442e860b07e21824117860e8c13000c0228c310c11182e42e89a10006182c4e88ba11695274620c84710c112686237860e93030224043846f047a) (ReplayFast.packedGroup 6 0x158c0b083210cda0c7e18f836f0bab35c43644321890a165c0c585c0863f12142d0852102d507e624285970b32158c5ac4119891e07e434f84850b2e16742ca85a109622cf42908119063e36bc31e83210d4e338c4ed8c37089209141b082f302be2f8c1dd83830e290c8624285a10a42165459e85970a160c84671847910650c8623c85d4863f04642428595167a165c0fc848f0c12276c3538ce3186e11e418f83210d9d1a9e2428597091e046430489db0a161e222f0c1611716123c61b8c970bc10c7e18f848f13b6229467187248d23303418486910a6e05cc417829a8d3f190c0fc8161171611e434f84850b42148425f8d11193d1a7e1c18b648c87123c0b08b8b0dd230da320c0d3182107e624285970a16123c30f84bf023218241b787891a3607e458e887883f30dbc58e847703f1182608c861f090a167425885970a1622c444e800508ee2dba2eacd111171046625f863d0742187c24285a10a42165c24781190612344458e82451b86182443c4119890612541a3811906de0db42ea41198a1611a408c8b1d0d7918f630f84bf163a372a0fcc4850b2a15242ce856d0d7e1ae40fc86c68c3f2e2c0b045d5963a1aea08ccdcd02321eda263c7110e4112fe2478c368577123c6bc4275955a1ddc1ea422b86de18820b0c1610456190c24285a10a42322c358422b82c212142d08521045609041148658845712142d0852102c209041148c8b0d9105ae12082290f950586234848f0f5205842428597192e30dc320861f0c7a37346d7863a82c312142d085210b3a15b42cb857509f61ea42478245048230dc645816b02c217542eb869f143206bc4ab822b08ee11e40df81890d5e1a9c1e18275080a131c15d84be847b1acc11e8ce90d5e11dc35b47a98f5207842418219157d1ea624285a10a42165c285848f08d22e5c5b68dcd0f5209145758c37146e057c32583650a8e0e1c3284b9b83e60cca5b6c4850b2e142c5b684850b2e142c2d085210b3a13d45758d110d9e1ae423b80491be21b1a5cbcb97090a165c23481770a16123c5cd8aeb1af2194a5cdc4830432058c52f4b97890a165c2858b9716da05b40454b9795d61b0a5c4c19704e20f8a5c3c22d18710c860f4832096df2bac3e4459b8b360a144b94b5186da09445a841f9863207e2599cbe51029207e007881e83f30f0c599827107c607e419e4a0b941626140798a7284eb0f0c20e827507bd2db6575862096d70c241694845801e211250ac46914292d662358b588a6b0dc429a446788d6119a5a3c009187d14561b685148c572ffc315816d0e2d1aae355816d0c3d2b9e5788af705062bf2207cdb3055e023c607840e90c3218461b483f811e20fa369c30906ba1b4a51bc245048228dc03544ab849e316a190c46907822d1c19084aa914b22944ed872091631dbc4588b1d0f991bf644f836b0df92b8e0c381f1195a0f3a570c6cf06ca1f9251bc1631431265e4cb836f06c21aa24cbc76b06ca1a924c8c2411a2234f244ecd1b10650ea622483a904891cc645a89db0e6121e6285883313b61b3a430c49308be123c36487cb1bd21962346c68d06d618aa42fc87906e21c92419c8b515d61f423ccc3650f05056618e837f19cd043e00b82ae8177043c05d81588f131acc3968aeb0d951256273849506e21c661b2885a8df71bec1b3836f0e311bee44e836b0df51bae5b5885f0dd51bb63c486fd06da1bb23c4c36f06e2218224ac49509ce20cc3c440bb822202ec087400195c62b845738a43000227023a3c7470f31262e4c58997132228da5b5c85f0df522be39589db115d141e28383d896cb0d5c1aa8bfb18a20d125b1c8650e060db4379486586de0dc4432463d8c7a0dbc30f4b25964a1db41b586a4945b045451648d198be18ea44dc1691bfd1d8e44d876306e21a9244dc36f06da1a8a2f0cdc50bc2226a112c1e9044905f60f4817c90db1b8c1b8880e8e230d9446846ef90da1bbc1b1871090db0dc41b2886c8ecb0dc41b287648ffb124c24787fc96a330dc5a7c45f06451c7e1b783670e3d2cbe0f48372964b0dbc6494b1d835e278a556c25b07a50ab62068411086a0ab252ec3751b3929364ff83b88197032c19749cf939e29340918a708a5f312c297468f8502058c0b4868e94b705a46934a51831e2422514cd2b18fd284e5da852d07b1277608682e10215268618c8ca28dd70db437541918032002c0c8440f86ae0ba46d941b7836e103a420c10b021e009c5ad483f8666366c1ab483386c61bd2418c07b19dd206621284528ccb02a422c40d581aa1992409c6bf06fe1b020fdcdcd03f61bd23a9cbe707791b565c183bc8da714dc34a8c0c817b02f408f409b82e6026a332c0cd0035198e1b783610e1d183611684068bc337141b78716825f04bc30686d28b4f0be440544e98bf61ecc3af8843001e2164274883b0dc211ac119857718e913a62fd8843001e21643d9846b0ebe08cc2bb86e109d220cc2c3836f0bc1161e2d38b2f0b0d17862f0881c8c1b04bc1b588128bf7003c24380108a0737442d040db81b607a41198503171117863af85ed02c62e2c33744db84662cf45d984db171d140e28185e10a16136e1ba84db1b3117b649f850906ea136a274c11506ca13a22b8c4850b4214846b843eb83060faa274c591176615f2243c4e904521ce43b04373835e)) (q (ReplayFast.packedGroup 6 0x38843c84a318d2618cc21a8c748c8b197432289e50d31278e3f782290f1908d611a8b52922705dc23588c30c561a5c4898790846b32e450e843483a728c4472414596fe074c11a8019028910d632e82290c890a9e1538435081507ee2348c37090a1bb427385970b3207ea352c6a513c61af256ac25d01a9267603680a313e122e6151801a913b10340318d3f003505e6213817908ae35646b5430586120c146b587cd96ea2dfc046873587322f520bcc1791a750aae15580d48ab315642c8472d933a19b2365c71f1c1d1836306836f0e6a1cb43658b870e4d183645c889d0c1a1f323ccc5c903ea2fc46c946b38f321aca1a8c76b0e7a1a9408a835095a31ba429846c18dee30dc29dc53b0d811f6e3ed84850b2e2a5e2348a970a612abe5128b3a952f372c2b88b248fb7120c1fa89348d83124c24886c10db21f6a540c4271af6114c6ac801902f129ee25f8571063d29e61278cce94870dd41aa423b8a4208ea3bdcddf0ef5183e235860e94631a5c3c887f50aae230a512c1ad057128760b1816d0e3927c6696814093d301a448349d78c660dac34946b1830a1ac24e6c8ad06de1ca24e4c413128920ce4f98832935322cc3e78aeb0ee1035e50c87d90e7e035c68f42f185e20e7a4d0c2f719d9267600a8d96928328641b287e115c208a43c347e1845e14e236bc9a90e75189e3f08632818f031c36b894a84cf189c13346638cc625024c8cc3d13da114a2bcc1e704f6006469d40458b1601142bc498b870205d41de496f829a368a11cc23904fd1ea63d48b0884d309a4131496b9a5e13ba4b2c04f151e0ef24a9c99d077110ce2198b75082122d60b1864a8e7708bc116873a907f06bc3fa4269854609a23cfc2370f3d04e650c84870e7e04e43a34627996a365441f862690eb03a40834143943221d41b58dde817322d43df40018286289452180b9000122d63b38aeb110122c645988ad083622ea455cd23100915e62bc88f887970efc1ef8c2b079522a645981af0f9d227644e88ab1501229624384c116290a8e55782a28ef71fc4114878e887b01f403f843c8e7f1cfc3bd489d917228c445a488b891a338243dc8a1116e0be44314801916e105c45d47fd8ffa2004453487994320dbc3ec45d58baa225c1b2870090cf0e0c50e47d98fb208b4117873c90a704543804833916622044d088c6905f1b3c03487c08cdb1044336840a9003094412a88768ffb094c12a88628dcb2cd437247f38bba28623f0c1690d251f763ee86f08fbf2c3c4ba82871615038e07184de8fbb1efc3b384e310dd1f562358c1284f709ec17781e7012206da3dec8891a751e7e035879e8f5325d41428b0a8f3f0e5c3408b108f1732946eb42ab855636ca3c4c49109261f8a3b7c49109261f723b2c49109261f823a4c8eb06f6231a392c1b305d51346268836f06c218a2068c39701a10a8e15184108e43334c1ab40d181a22bfa38dc4930fed03464438b1b01a20ddc4654719850e25c2388c3d107f519fe1fe8b008cc719fc4e6461f8cc62592303c069038512d625a8606899b00dc30f40c793ae27c2059c0b3018d0b2e16581e709991bf600b82688df32c7c598828913091b9642a880d05f220ea36bcc1d12a50fae2128da707d6353a2e1cb1f12ba170c4c244b5896a06944c5467f850e272221cc4391a9d0f9e0c183e70819131633f868906fe1a72260c4c509811ac61eb8889082109d62068063087209d46ad46af88721032353caf518c225c2175c2eb08191a7e5b483e5081519b60ea81b28be32a5c2f88a7a8cc72b4456a464387a2187a31ecabb15720a144b1461f99f609a22f0cb1f130a257414489ed1661170e1448b551661131626285e08a4b14942e189e912dd18264b98afd050e2bda2c7c58f15dd178653c885682cb19fc46081650e1117561b783610e25170e2e1828312d5163e4b8828515e90f26236858b0ace09541e4846118a9130626088528517094414541fb83f61c6437245518a6e0c246d48381175d0486606830902420e042c744bf897e0dc41b186c0897f1ee41b286ba869f1ef41b886c4847b158c2ba8c5b0aa234520b5c66311220d9437c412186120a6c29b4119824204640b5828f0f3e12142d08521173a1d220b5c11902421ac4633878a8243048430f8119097e0d3c11e89970ede172c0458ce905e6057c6bb816a869f12fc30f812102321d8c1848997069e0dbc24285a1011614840af82411aee28621a7c6a50e7a12140d7808b0b2e04b430a423d86de08f218fc7650d460d8c354416b8ee60dbc35b4161976e01b418583bc8243178425f8643023205843208b248233058408c8609024205ac24285a10a42190418f416b824204640b08b8b0dd9048608c84850b4214844c8863d024212142d085210b3a12c42cc84690aaa1a7c3fe412182c218243368641090a168429085970a9e14fc31e811906121a4468885d502d60904122822902be1f542a38319185a0dd44008d7702420d3c3ef469f8dae1fea336c119090a166423485550402124c400845d02c204645c584850b3a15b42cb853f08ee11e42bb866d16a2219c5c4887a8cdb222c5c488a886cf1bf41b3836f0e3518f608c84850b42148431e8d710fd518f624285a10a421b642eac4850b4214842ea4609823212142d085210c1235c43f94609823212142d085210b2e) (q (ReplayFast.packedGroup 6 0x1c243708be90e5d0ea608c83a8898f1f8c3df87d70ffe1fbc5f487b2875309ec0d784b70f1a1d7c3b3877917d21e1213dc4c70f39086e21382a707ae10342058b5713a6115c5c181b317562fe400a80e9021105ee020817b01420c24213827a82f701041d4817b065e175410d451386e617340f4437392a225540d081e8844b1e2438986f10d9a1ca435a872f1a060a5411241e981ce0a3c28981e9098e2bac70c83728a271d7c3b387850f3a094451644c791ba0b6447c428f8ff21d2c3f187bf0ffe065c14a8069152a26044d7421b86a21e24073846d194a162c24c85a916a6040c2898545051e178405c83c3118601a45a687b3043606fa1d4c119084e05ec184827b93a6115c5c18c0c82f7109c205840d028a2f54507817a808309ec182832f0baa28543c484990a26010213dc3050c8a14ec08c86ab054612142ce856d0b2e142c1fb81e109d209ec1d48c3706be1acc26382291c22300409287071bee1c9a1d4c4850b4214842ce84b1186e0d7c6b883a90eea2b4a355ca7b186d191619786450eca1bfc61b4645890a1684290859d09620914224815f05e60ef224ac495090a30dc2cb849108ba124c3b785630f8a260c3dc41298dee04a41a8c7010d9a1ad42368dba82531e2437b80e708da0d442c58cb9025237ca2abc30f0dca2b5a182c1ed1c450a3e14787fe84eb065c03489ac81cf225c3b888ad05b21f3a060c305043207d4073814b02ee030453e80e504ea046457e8913065e155a13ac5cd0b661aaa060c1f5029605dc0c6818f065e09d4698842702aa2274635852b018110ee5f78d9281db33f419940e7843207d4182843b02ee1f34446811901ce289c3228a0101da297a446c2a518511f362e686ab990a05dc4e18a9f1402297c09486ab032e0a0221dc219060a0e1c6c980bf0f9a0464322843b1aee0b9c4a347cd860a0e1c6058808844b0f0c11245c380d221f2073cd8d18d6039a182c21903ea170c0bb832f111a04c413ac11915fa24cc2ab4131884e0a9c53e819102621f34182800907f609d23e6cd5d08ad0a9e213818d081a22f415387cc922b2ea416942ad855a362c3738ad9095123ce1fd8b00826304c40bc45c3843207d42e181911ace211c2e1821903ea064415182a7185210841e983fd1ad630ec55f45c38b860cbc423c1190f1611b442348df87ee2b022e1c21903ea170c44688bd82f2226e1828d6b13a62dd2446c2190cfd21de6be898a8b8700240c0818d1ad6104420683f7094a21dc2748b730b8521de5ab83b490a70784560428f851e1cbc70f88dc908f2bf42ea843489c71ffc14786990e5e138c46e47dd8fba19ca41fc12316a520ce4e886728ffb20a4167479791660dbc3974601849e18043c5c7cf0ee222a425b450f963e143c41f41db8f12076c3c5469384e219ba216cd6d10b10ad650a82970bc60ad43c4800f04aa011215aca1515fa0a5c3e7877111522762123cb67056a151c048842d048d159e3c48a150fea23c44538791163e23cc65281e9143d0d463c482970aaa0d442d4450d8f12162c24c85670a2614322e4c6cd06de1f3a2a9ca150b16159c2a984990a26172461787290f2e239c114889a8b931e4455785e28aa71fe461787f486a315042a983510b9217d63808709108e1c722e4c5c9180e22f442388ce8b93223444b8bc111410d463e787d7108e1fba020c5e10baa1e24007804106a217d412a87cf0ee2387c44b450d8bc2143461787228a1b178461783518fea1e4470f88d2865302f406185d5049e345c2e483510f12155424c85410a2626a4652832886a3093c2868d1706a114362ea850c86a302f42e480c306a1172623687cf115a223444b881d04e2214c48a43518baa1e242aa85a9093216142a085530a26104c205840d052606b45488d03065234841a8450d8e662324401897f116e1e8446f8b79022a14322cdcaf715e2166c57345579462155c50e89ef161d10ee4ff843a886b32e45a98591086a1404349443b97ca10ec123414b870e172470b814b06ad0f2e13883ca8bd3223445682711039011623580448b5b1ff42f4454388d616b229ec9fb11ed14564f98afd0b2220cc5d980b90a2a26a2233c7fd13e621dc2338ca50652150c29e8567176602e462c85e091130f5c6d98cd911110dce1b987f88d8b1f9c0b486c491eb1fe43eb87bf0fea2cb43e742d5918a22b416a887c820327cc00787fd020117863fc872911b2387c3cb41238fea08a43c8410187ea271c0208a4b024629ac08085e0907f23cc47a88f1107e332a2f1c8f30fea178c3c8483f907e23ca461c9a919b6231c4618778963f2c7c3c8426784ce0cca461caeb0fad21de43b88f30fea1c8c3c888d3165e230a1b9c729118a23641b9887c963f23cc57587f480831ca4384870100821c8a18dc17706352c7635182290d7527664ec85909637218c03487008aaf1dc444687cf0aae2282233c7890ee2225c45688a70f9e26a468181e90a26119a58ac9ed12b90afe3ee8cab02ee2c3c50e82be9623124c63a410f8ab617241c389ff1b260d540878bee950320b45408d6a961f1ad438486cd0aae1c724e8c8730f7e1d9c2ab88688d27058c58740e781ce12a404689d0863732ac339863306361a4a587c6b50e1237ec3664b0991fe220c3d088c90e661bbc46f8b2f10052bf6249848f0ffd2b8646987230fea) (ReplayFast.packedGroup 6 0x30c01680b902fa00a205cc0a1160e004e0508003002607cc3cc80b901820c241da829b0af6129422b40c18172046400180c103e602843cc80d30652144205cc003002603040f980c9019e269c1ea88b907ce0ff43588309084e06c436a84568027000c06080c901a6033c05c801303e62222009c11913e62bf4073846d044a09ec0098b0918f6144a009c0130b15039e07387008183000c06081f31b5e310c07d814b108d03ee1eb83d50cda0b141fe83bd0702262c2138be7028103060508003018600b405c80c1021e00a608c87dd18f6138c07d85cf1ac600a40d7828f0d9900a64d88029156103ee55e89b500530a5401440c1805a030c40481e102322bf43ee89b5123e00a41b184348173000c05c855b105a35ac0a28bd5141e07cc1eb40b9800607cc71140a183de000a020c399017100a6389806910dd004e2588013088a06bc20a87f8804b0a5c3c58afd08da16a42a281370be9004e0818573037e332c2e14003818200940fa80030026010450a80a10052046416840ed8232054a05cc119056900a653e8427026205543578395005203a40838a0d0b5e2e0c22b40a1942a061c1fb80a10fb60a5c28689350aa502861fb85cd190a00843748935186d010653e8b0701da0fec26383331b2e0b1422c8bc5175601445c188748027000c01281f50182063c020832f0142046405c89dd00262fec07d8357020a044401c83a882230c142d783d105a504162658bd7022103ee08c82d8817300940fa800300820cbc05081190b9a061c06080b9075232144ee8bfb05be00e44b78c868173046414b8c7b01720d42050c427054e251416d4041800600940fa81870182010432080a10252223414b81e106a2247c09b40a182322234360402183c21ba401083508083010401281f501820cbc4ee85eb05bd010601281f5000607841fe80410232155c584404198521e4c6b382ac800700940fa800314fa2c1c0208309014210ec6bb40a184360282020c02503ea000c583819114fa01042ad8c871b2d010601281f500062c1c2e6821b023231ec1978a150baa07a41124003804a07d4060818d031e010407d8309020a05e412383871aee0a740018356848f226c12341798612005c1258b6b09962f5c4a941059b520f4471440fb81f60e1c2ad835706aa02fc643801717de046c083807b174903ee19785cd01f6046463d85d503d21c042368224800705cc5ec800305a60f445e240fb865e06342138179081a005c37382d517aa01f404689d3174a03a41d98106808319fc012c0c1008203ec13a8025020a16cc08c832f142a0b4614b82c78bc6054e1d482c702d2268c6f687f8820b009413a80c1008203ec08286e9142a054c08c85e303161452163c7ef0a7623aa0a9c0c1008203ec13a8025020a20b40a9815506ea14ac21382a10dd200e41a886e9090a165c16382d1035a35aa168c6e9090a167c2ae83ad0d4a12142d0852104822c7442e86c5096e1ab2163c7171c3a1b0a150c9810b56115a133c1831ad5054e2138153141a2e0c5ea85af08ad0416133815507f6109c1c98d7b08a603fe0588310804b09d4060804101f600942d981ed020a0b44150827d02320ea416384cb01fe00e4089835305f205a45388a6d142e0ce446287791c361f5a163c109058e2fec01c42c7858e0f5a168c2df0212132c66682d085bf2fec1ad4105820a28345c181a30be10096060804104ea03ec16f832f05b600941d443058b5e1a52012c0c1008203ec13a82df065e0b6c0f68951034206e41828025020a00e408982f902d2296452781bb13550c162f88bab015a260468c803885b7109c206840b05aa0aa416d42f98f1a239c70d87ee85bf0464213840d08160aa419782d505b701f418889d285ab2dd44a881b284eb030402080fb060a09d41fb81e105aa0cbc50a8297125620fc0c5855285ab0cbc242859707ee07844958a9684eb09d4655832f142a23d42498555107e157c2a085d105a909d61fb84850b2e11a40f0832f12562b420bdc78b052e11b41a8813782322bf465c816913c62d4a010c021116e25fc40188ed08da2c42010c13702d20084122887b05f2146423682df0f7d04de3c688e704ea21ca07dc34701d60e841c3832f01f6156c08c817b0612364c05f850f13da098c2d683fb163228145908a2f05b6051c09b450f870e07b46f283d682f70e1c1da40fb865e0c1440486d1001e011608c850f0f1601144e685c9109e1e5a022c1190a1e095457e8044808301040bd80fb098f0e6408c84e907f636f44c883a904f6131c29d89a302d211ac570453b91ce213c47244c78ff21d2c3eb827113cd0e661fd84271af6114c6a98bab01622eb439a42e98a421b6200cc4271ad6102c0a28bd505d2362c1cc8019011a06ca07dc17b0082086c050804102f6086c08c832f142a159c112827b0782062c07d895b0f7d086e213817d07f632320bec3fb150105ee02080c102f6086c08c817d0c820b6616c83a98d9a1ad44f2872e85b31fec073846d0752268c467878d05b2239a1d4c7e30fae1fbc1bb898c84f709ec3ff417d82f60304020821b023232bc63d83a903da25440d0835101ce0a3c236827b134606bc467878d118205f443943a987520cc205cc119051e09ec4ab81af09f215345d980b916762a443c689890ef10ea608c824f098e0ea4389871d0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x16742b68193186e1bec1f08366828b17c41228bab1aaa354c226868f0c5e0e74545849d034a0f8208fc24f040205143758a3f0dd902e624181e107fa2b6a01ac1290a5a005401a8483005a1e04241802d007202e4087c30902a502e65e3808a80732d8c61b4035890600b43c080b9090a064c43085970b3a165439888af0ada2cf4306841519ad005605b848109060f541fe852d02aa14b41ea848307fa02dc09481b102c205f40a589d303ea05e4242859d0a52093c00a811f1b3e082c2f8894317562f9c01a8039129219ec6f1810e82c30f541fe852d02c105e629680b70252120c0d8817b02f106c61ea83fd188605520bdc3d507fa14b40be817b002a05520bec9450572113462585f082f70f541fe814b13a607d4296802d023e367c10585f112862eac5f38039129218d20bcc48307aa0ff4296812902c333640aac52f026217c20a9cc0d13160e045f389f080cb0ed4606816102e60194167414b858a112c205412982520f5a05cc1e1017104a605b847f0251051624285a10a421674294848d045a052a09bc503090904a609484850b4214840a28daf04ba080409b840f065d051605b8481025228846d784850b4214841008137090a16842908595167a167429485970a16093c2468145029709140878d851169043e35f86210d8e043c35c4137826e09020a2c22d127a101c1ba841306ae088c2064137845a12fa094c3d7016e11fc05b8a21026e36bc2408483005a1e0412784850b3a16842948521025230da09bc0b708fe120c1eb83d507fa14b419781ef12e22a0c0d28a9f157e11346df412990da04a41b880e3048904a638586350e56043e138828c81c7058c33a40df88962d5c20540b78906033404883d7049e36bc05b80df090a168429080e30b2a2cf42cb853f023203740878407082625145ce8740821f037408c8c150a71038e5ce873c81bf02dc06ac4851bce168205bc483019a02446d7811907ae093c06a802d016e1adc3b984850b2e168429f852101ba09143c3816918361e3a05bc483019a02446d7811907ae093c06a8401005a12142cb859d0b2a168429f856d0a02148405b8a19048102de0168daf01ae0cdc1b783230656118423280b7018a11f4711844104821d1c24381970ad20f8c06f81c704de108c26940d78fb2090206ac4850b421484241802d01ad03364d381188123024401680cd090a035425740cd819a2d8c24285a10a422e2c51b40cd930e1fdc36787c112b6117461b4091819a00b4071811901aa101c2da841306ea10341eb895105aa02445bb808d0251038e08c83d507ce0f5c016823717160864296812301ab1b5c50c40cd805a03345b18469023217bc1eb83d5049e0f9c06a84930ae21da435b80690a6a0a4c24c841109fe163206ac6cf0f8201a461b890b121a24440d28bf9120903365c5811907aa00b41f383d704c2097411b810f043214b406680d50d6206c40918a7500d62eac5c180e282633564293412982360d5a06bc0d70481048e54d8a7e822311b45a9410f843207d2083c469090a165c29f85310926117c19287d0820b370470a41019a3e2ada07dc18b11ed03b643c801081cf11546ee8c7d10310246206840b0366024421040cf92a206e2060c1711bc2056c6e340bd84262afa05cc3fd129d028629685f080f3335422a406f8f7e0a543f1404590521ff440a83bc808300dc5e9403597be1d4a017c1e1129d00b623d80028053158c2e84025837a33dc1204021805e01ba001c4790005006600c871306c61bc200cc37106ca21ba009c18b0fa9000e23b8002801b05a428440038026028400180c3003200340108a150052009414b802d0b660b1a016c00d0042000c06180a1002600640148025052e28541638427052e285402280cf0d5e10340d68155094e00b4091892f16a500b60c5891b1689009608c85b3023220b412686e904ce109c61b8987126e247449883dd00f21f22010c00d0032004c0508003018600840168119004900b62d982da804300d4010804102f50086061802d006a0a5c01085cd01620f5c57e8600816306841f38994806b046401a8041854a0ae4576866c806b1ba40f08921186d003600c80130142000c0698db31b22010400680351226074c02285b301d901160bb80c3005a20cc18d8b0f143a01a44d240358006028400980191b66010400681190b6600d2006c24d01a605dc6c88c5703e636bc1eb8b41005a2b5412e84df190e099c0aa82a91ad60e5425381b101262afc00680b10c722344331404183c2237c0f080d30082046457e8daf1956247c11a404198ae0aac0c68e228033004c01480b9008202e401480130142000c0618019017a046402240bd884e20b415383d71ad60b144e9845703662eac5c18bf909de310a00cc01301721bdc0148003003204640f9837306a102e601480130006034c05c8daf098d02e6061802d0032046415f831a808b076c0734029814219fa009c00310460114001802901a6004c06184e907f602e41848c8d094a0ed205cca810232119a022c0030052034c00984e9008a000c009802901a602e427483f7019e09a405e84cb0b260b2a05ec0030052033c069801301720a8c13e826909d20fdc169830b16c2257205cc0bd005a098c24a81008053004c001802907f602e47048c8d1c52354c2bd8427029100a605080130006) (ReplayFast.packedGroup 6 0x11bc6cb879e85370a6c10c4295852a086214fc27b043202840e581ef021e098c14ac46f05290a3e0f781cb043209ec050827d051e0c2414dc48909790a3e13e8263052a2aa44ae427d858609fc4f68a4c839707bc13e80a1001e09ec49d8263051a039411b84871a2e14b40e5817712922c2c51586610672060a0e5cc0d061214dc4ff8be500620714167838108ae072c152843e84fb0284007827b03de0cd414d828f053e36f413e8055061a199214fc48904310a6e0078237090e05dc5438a65031618aa147c5510a6e30345b58151070a2cca13ec087051e09f41db8c6b12910a3e2bb86670c72183c324427d97ca2e0c2f8427b83da028413d852d07f207bc197827c851b001c37e427d968e0684017427b81420fe410c846f04fa01540ca8b7300fa02ac0048b290e4a09ea13ec46f04fa2c5414d427d846e121c58940a1843202841f98c1e830719c46368638814307b40f0818301620284146418383da060a13dc23703c622920c1c28d04f614b468b81ef065e078413e828f059217c40c189ba851f08dc14787de853b01f45e8428d83da0a3214ac23705290a6e24486f8852b1ea4147ca1900d61d1c3ec873f04e20314503428d843212241ec427d83c608dc2608487159909ee2378218807f058c700403b807600fc4b6416582ee297c0b28a1d0d261a3a031c07700c618742ff827b045a2aaa13dca350c3109d61fd864684df2d0c370410f93da09fc61e810e84a3094466840cb8196097419642699756354c1cf426792a231e41eb80170f79072e68581ca849b0b0c126835484c31d3c2014257993636246474247919623143eb8d35118d08ee4938924846b345c1e9422599ca0f4a0bfc17f0a5d088e1b88db68437264c4fc41b7812610ac63181b683f701fc14f8303033107e61df8dab14ba2a720f4c42d11f9076e434827110f9074e3a4890083972ebc0cc41c789962452047c08d011e10fa0c8c2a5096505161528db480732fec08640038072120c001846b0f2a12142cb85a10a42051429840398072024408c4145928209020a1cb0d07ba2a8a076c9c916950246152872c8073120c1e380030116061c01c8c4f0286004201cc08b030e25ec08c8091090600b40a28c4f01da1bcc01c8365090a21c42cb8563032103b60458187028a313c08c8483005a12142cb856301da064406a831e8323061c1e7824f0322120c0978b8b06662b8c5b885fb07fe166a0a2c0910116061c4bd8119090600b40a286f3186e2194648887f006610e20a2c08b030e12142cb8563079e07cc12781c70666074a048c08b190a120c016818703da08dc627848506e2165c50c856313820af41e7408b802a022c241802d0122217c24285a11ba20d3a048c0150116120c0168091186d038e24081188123123438d408b839602445108483005a05140e381db01c6022a0edc1cb012228840a284850b4214842cb84fb0402076c6ec8dfc83b7322c32541cb828a072c241802d03a62d8c4c387c083a7121410085a106de14845ce87b6839705140e3c6bb090600b409b86f283631e0461b4145836205120dcc18b192211fc39541b1812212142cb856306e2266c129847f00c105160a28a1b03f106160348b80828b120c016814506e20db45b181370d790516100814503f102460c281b1037212142d085210906000c68880908373120c00186a30ed21d8c2428b8b0b421cec11d863a8363120c016818504020246309848301210616241802d06420dc42418185090a16842908d110bce02420c2c4830bb202420bec1ad111d05ee2468ca882f301a414a89ca82c312ac1994145878e05120aac46f005904f6246858681e315ac078409d813a04f20a9c4830059052e20c898e828b095c129881e825f0e1415483548253263c67881258826325201ec53f0079047e6da832f065a092c207410788a20ef205bc3a30885025639f848704e21d1a032c4511ac21b52025c2a5128a294c21e82e5033100f65a7853080370dc41604015816e11fc24180b7002a0f5c1ea83fd04262e140648909025204bc032801b0902120c12783fd0186345c01e83750a6e35fc24183fd005a012c57a8afb0e32047a025cbf91ade2fda01ec4850b4214842cb853f007a0cac193836f06322e7435f403d890a16742b68de30f961f0c3d28c8f0f91006e241802d00ca02dc00a8213170a242406483d707aa0ff409781290902093c06181451a2e1e0412d82b70882030c07583a1133a0d7418483b5059e006c21b829b070a0e241498965039a12142cb85750e6222bc1e183cd080a104c02d81ad08ae06140e58bcb041e025401e804b090a168429085970aea1e040838731115e004412283c3079a071c20e82ff09da04945224065816e00541098b851212032424183d707aa0ff409780c30296274c0a980650902120c1eb83fd0296093c0948155054a05f426582ce82ab12142cb853f090600b437b8397065619f457f4153816e005424183d507fa0f5c5c28909019204bc0a589d3049e04a40618483005a01940a2c4850b2e168429f8521028a1c7c19541458e061b64451412f8252120c0168cd90f7a22243c081fa802b00541eb411f825e0802087cd5308ad02e60388d2d054100d61738876802b02dc2408129002a00d405c811f090612142d085210b3a15b401687810a5a043c1ea8145090a)) (q (ReplayFast.packedGroup 6 0x48e04d89e1175a1152037c21d15f201bc3ff409b808e0ed40a6847b0246026c2408171005614dc04e8bd9054607cc6a88bed043a27145828a03148e20bc0938812829b026c0158093029a12a40b9c119051d05361da809b089e2b02091c04713c216c404d809302ea053401681f31ae6071422a803108fe01ac574409b83da011a049c3f3009f11cc160848a808f257c0278c6f002a00b4023817102be00ac04983b5039a026c09182ed0335048e62282b50fbd024e023817118de00ac1d9812306b2024c07ecb5d07ad024e0158309002a011c1d9804f18de019c016809301fa084c1a2823712f2231c4658d1313d5024e00a804704e600ac0af8c6f005a026c02781730126009e5b0802703e9026e14f88591a1a1eca049c30702e605c4049802d0b1e2b9404d8b1703ae088422a404f802a00b40238c6f1a3e120410981f5009e08e41ea82ad0f361a9a0cfc3c304c20f7a0cdc39b07ad059e1e188cb1a26106c5d3414f83362162091ca8f07ad02761538354808f071402340838106021421f4047808e115c0a08be502ea053c0a68063861200541738c6f013a08640318951033e17c2031c48100c5027600a809d042212041eb819f00c6336204ec1a314e9011e637802d006300ac4f8808f02e900ae0158309008e02747048457024600c41e882cf081226ea091c04700560f5c06fcbd916d50276023802b0612274c5c14047981a00ae023818f005501964f987010e121bc40b2828a80570f5c023802b00ca17dc004852f0be1011e0238b5b1afa2d82023c1b707e601942fb8123085209fc06f85ef008e112c2068c4b013a00540c384850b2e13ec0d681bc813b019c40686e100d226e44df83dd1359011e03281b707e6037c01685ef0aee115c2098047002a097440688590dc2089c1b88069121e311a023c1b707a2061c032845708260fcc2fb812301be0ae401685ef078e110413284850b42148402386e3173a1ae2023c4850b4214842ce856d09ea1664234857704ce180c4078605101609041228047045206ac645823102ce027412c8ace84cf0dc42aa42658aee20343708069121e09ba12ec015101a1b8403482ad136d037e03285f7036e099c1da844b0532048c214827f04ca037c12e426584fe34fc629826504b9099e14c81b700ca17dc091842904fe0ecc27083d10d4e07bc1978266853301942fb81b7077a112c2068c4b024610a413f825d07a217c212ec3d703da163a0dbc3d5054630a2098c67300d218ca032c06505461044205844d18760f52091c1231a620a8c0c6813103da2afa091c48107ae0f54091844b01be34fc433412384ba0f5c239801507aa11e44d380b11a3e08dc4e983bd0702019415a81b702e6086409142978552103212ecd5f0bed06d60c081b5198e267a083c8ef02d21cda031c475005a018c14b893b020d066e63487b282cb1c2413886e0820f11d40fa83d707aa2d0412e8ad508fe133c1fe8af51a4a2afc0b2819b1706041a14bc1f3065d09ce0168063934e373c031422984e60f141ef4137826e1db43e38229052e12dc12081ad035e146c44f8505085e35345c94297826e1db43e382291146330425b8413035a06bc206889e850b177c5a241378f8e11d409b41c3877e004a09bc8a1005a04dc451401f845e330200ec5970b3a16842b184fb050a13d4290899b038606ac122801f025a0072147cd1f15d108ce0168481046e033403141c9839231f200ec01d012e12ea110c3fd07f611441e88a74834b27240d2421f993a174208ac22f13a902de20b80b7198503b608a86e90dee05543658b25045e087c07683670482146428584c31b95087e2df852102aa1b2c08a8d111649069611984a10b72142c512821e822b372c23a8297005a04dc365409193ea252c0d289f6800313f400040678ff20b6c3948b9d0a2e2cf428c84fb00ce21f41168069037e06b40d784a11a9223e2033c06709262e740c5851911e236bc4ed88ac80cf08b439482e5173a146428b84fb0a162cf44ab88f9051e024447384fb0c0e21f42b1849313b6070c456806716d6093c12f829911e102463948b9d0a3213ec303887d12ae23e411681150122236208ac379022a0882172cb9d0a3213ec47d81bd035a255c47c851d0962352422242df924636e2092c37914ee049444542db805a23f216ac22d00490a1e5368959050e29ba165c2cb10aa00b442b84850b42148416a42d988e60ae216acb9d0f610b4610a847305790b2e3d884750eba2f742388848858f328425142c596c2242402a42bf88ea0fea15cc2b910420afc3a88bdd0f4d0afe16282410a3611d42cc82be858b05546398826858707b400a42c1842a0af215fc48510490af610b80a0857311fc2388751104a00b406a8826856b029c5fb42ad90b208b43d942ab907621643d9837b18d10aa661d8454854f2a3c1e942a387a6375419781f307a90a865d4805108ad0a7e4258859083621420ecc1d907d2367a075c0eb17d62b1a14dc8d9032e1e1214ac2ef17c2114a147c46302fa17e2146c9171762243a142c46b0ac613ec298899b057a070a13dc1af0cb9072e1f28c3c821f120423d839e8143086423881ed014103965348a6d050a2562050c93b01422f6c02a8b7300fa02a400481b3137502860f781cb043209ec050828f02ee043c14f8295051a03944a4829b058a) (q (ReplayFast.packedGroup 6 0x161ed8029000a0fcc3d5804708e61f4c4c88271042e2bda023c00500520fcc2398046800b017c3d587ed08e21fa40318653009206ac27884f709f616240de8005088a06b46a487ea80c711c43f487ed00be010c09b846d01da01940f0821700c624842c282850fd501960f082171581017e0c386c300be1fbc02180ed026e1eac032824f00de085c32980c50092381c26c406f8052017c3f7819d0fd22c0423783f30fe21fb420c8b03039e2afa032c3d70051018e2478043026e11b4076802907e61fb420a858480bf0054014404380861fbc3d584850b3a13d40148015005a061c3f8848d0356012432986410f7636143614043808611d4238805e808711d40148daf0e8600a423887e9032e1fb43d587bb061e0bdc22485830aca33cc3f580b1154d00a603187e700861fbc014847f0fd100a624280290b2d010e3f384750085017e02f806380861f9a02fc7e90e860fcc23987ab046a1f4c1388dbd13cd010e3d580030fde11c402140478fd2194c3e987ab1426264425c40438e861fa4014856f0b2e37dc24287d308e61fba01cc3c10a8500ae20b8042804301941f9802d00720084037806507e6017c1f68047011a27cc03185e908da00ac02f806507e60fb40338081085a091c13882ad189102064288271118d018e03283f3008e017c4f9802b00720fb40338081049a337c04180b9010a023c03188b304a2231a047cd3300d226cc6b189b880c70f0c66f841b00c60f7c454856f08da14c2042c88110c6221408b87be810701941f9804700be27cc0158cdf07da019c428881d053e0f0c236855907bd020639786e10e6e1c24647856f0aea32041498a4304ad0196040803906aa0e1c01c80811b92008401c808117ea011c1aa806501360c34047838505e609e41ad80bf02260234041808512b9020e1aa83750106030c4a481090305020e041824f07a5023e5d2850681070d541ba8082811b011c01c802b023d020e0418c6d0d4204cc3a640838dc604cc4074081964e020a032c47f008e00e402f802b00ca0bcc1538bf506aa0d6c1ba811308ea0f4c033824f0102030c197808596ee365a040c08102661cbc370873704ae1c22040c881101a221412b886880cb00e4010802b07720e1426b405f80420edc023802b023211ec0408b9500be0194247846906ea12142cb8595167a14c45b18c9b0dd5020e02380210056337462e83b88103011c00a83d100be00e45bb8c211b2d017e00a81f306660f4402f40658056011c032811f00710196015806508f60462037c383076d0196023802b0dda06c2031c41b033d017e0f681f31b4a280a01cc03900420eda01cc03908e200e41f9806f00be00ac23782690102023c22a4039805a00ac037806304d200e41f68065011e2b72032c2f11792115a01cc06f1a16011c13480710072017c1ba802100561154040845902ae023c1798c6f172a093c03281ed03e61772040cd0b1792201a01cc483005a005401c806f04d207b4560403980de00ac1f6815304d200e404084568073011c015848302a601bc6858071002a2e9401c4081811e0bc2037c021077a011c015830d00e201bc22580cf00c601bc22584511586017c023806f08960c342288071071e0b8c05781d1137501be1868473071a00ac23e838b07aa06d40408455011a2eb40f6806e81030f546a3848103da05ca02fc02b008e0ac40408473071a01dc042808308aa115c02f80cb04e5021602f83ed01c60532040c08501020e7c0168085010211bc1cf406380c6020404280c1073e11bc031808501020274060c063005611cc119406380c6026e01083bc80c7104c031808d013611444088bab060e0c342648bcb018201bc023838d130200ac01081ed03de047463783d900ce22ac07e8bf9096a38940a1406f808e00ac158811d00dd0306183809d805a0e7a04dc473190611bc5d58bc8811b00ac2418d5302322eac0168481073d0196378872f0e1203dc38940638826115c179845507da0fcc0a0804700560dd4010802d023a01c404e808d02ba056c1c789ed0196019c14f809b04e2033c031884103de03044b0832d00c9032e0678014813b104c22b845507e600b4183802b073e038c209845705c611541f9802d060e0e7c0a0804700e200ac065809d03ae033c1f983ed01be07bc19789510902068206fc02d15ca120468f40cf87e60a8401c40cb87da0fcc4cc803901f90276209845507e60fb4033809d015f115c1718307021e115402383f3005a00ac11b821903ba2e2c0f680ce813b2a7c1ee8aba8137059c4634047981a0086023809b07a2037c0104031835e0b52010c021013600c402382e1012600ac01cc45107a20fb40c3802d03da07cc3c08335013a163c4f68481023208dc08040319846011a010c093005a011c04d809317b200841f68457006200ac0418187031a032c3c0809d0136115c02382e107a207b401c8524813b0274132403983960d041da4021876a024c0168021008e0b846a98bab073e07140f681f306860432010c021008e0b840e281ed03e600e41ad40218136011c01583d105c200846a98bab0126314415781550292005c0e28b8b02361e041ab84e106ea053c04ec087186d026e04d83b30d2a01dc22c409b805614dc1da82a7013a026c09180af044e011c5ec809302be00ac600814d8bca186430881790c2d) (ReplayFast.packedGroup 6 0x235406188e3090a1684290859d09ea165c27d85630316341405b8b8104820914032899b074206ac04c8023027601240b740df81c6061c06188e301be07dc242859d09ea046459b806311b6020447040e38186005447140df81be236c3c380c311c612142d085210b2a15242ce84f50b2e13ec00a8187048206ac0d382270092064c3458481042622fc108871504e20364303833d10e2190444c40df8186238c242859d09ea037c3458049002a061c0d540df8f0e033c1f688e10f0e030c47184850b3a13d400a8213030e0f440f081ab15720a242e540cf84262c02061c15508ea1e1c23888db17ba1f9205fc0f91541010e04585ac805b1ccc39784170e6d009601681550d3a08b42468b9d0a32142c2ba80c30cf211b4012869700861a6413d8d5716a6118c4eb8a3900421a6a021c0c30cf211b401681550d3a08b42468b5302aa010c05f80c30cf2275c1b08c1b0d1100960618679008600b40aa869d173a1464116848d0eb6062c1b080248187010c01681550d3a2e7428c822d0c66030c34b846b031625f4012c031004a1a245128698818736bc021c02d02aa1a741168131008606b413d8cc11a921a62060c46d173d02fe34e802d045a31a466089c90989016e2468b4280b32e94162405780b2015c02d84850c2a165a02cc05700b6016406181be80b3030405f805900b6057c0b48163019e037c25b800481bf0164060815f017e05a40b180cf00ae016c06f81550ba608bc02140df80b2057c06540cf8be61714065c217011d030e081851d0489030623a8058817f016402d84750bae12dc2ed40b988d6126202cc05700b606fc27c8bb30bfa016402d8c1702aa186a02ec26d00b902de00180b902aa02dc0dc40b9891a30dc24285a10a42165c2b180b9016e2e7464b899b06be041453c86c8817303b419040b7831612142cb85a10a420196032824481631bc40b48872813f2874313408585f6169a032c4fb1bb21702022c18b0a32146c2b184f31a82266a019c04902da06ac5c68244805b00cc0028155005a18841b5817702d20194022865b07e611c432a8ded0cad01160aa865f091a091428c851d0eb612c4022865480cb11d4035823714cd0116019800502aa197c01683ef003a195c17d8419088d00ce00e80330caa0114325825302aa197c246862106e2182a022c02d02aa171c032865b061211cc1da8471008901960198655005a055432f809f08e2195a019c03302aa197c24680210cb60194326822b0b0a2d4c20c806b08fe195a032c0210cb6007401981550cbe12343108daf0446192a019c02d02aa11d4035823712721224496402d80ca196c016865f0172106432b847f0cba00cc0018654806702c42ce84b100ca196c0198659005a197c20b844480670074058859d0962165c2a780650cb60214327802d0cbe02dc325898f0826102c14980330ca20dfc1b1834c8067197400a80650cb602c42ce84b10c96263c209840d0302021432785970a7e336c326802d0cbe052c32b8595167a148c019847f017e0dd40358b8e817f192c4c78413113a36b4310833306e2093c09440b78162167425880650cb602dc3288cb7128902e6058859d09620194222865a816f021432780b10b2a2cf42cb854f005a197c1bf8cbd0826102c149834d06ca1882032c0850c9e00b432f865d0162167c2ae80b7004200141bd8065197e1964209840b05262ce432889450c960eac00e40b78caa02dc23f86550162165c2b185d10cad02de001865c8163121432e40858162196404286550cba00b432f8065000a0084674865a8163021432a865d002a120431b847d0cae05fc0cb8219153d0216310802d0cbe19742428597091a0214326836f0eb5021632e8621005a197c2468c3713be0d940028d4b0ca101966028085074212142ca8b3d00ca24f2042c46905761882032c37908d202140328c04810b30141ba8575010a123c242859d0b2a12c459e8c3713be03b41b480b70c62188431683550c4a06bc1498b2314921a32042c3751b3a3202032c2bb0c5100a610f8240803b02c405c866b017e0b2c00e800f07e611bc33884750c72007c2098084803b02fc165818b003a19bc05c866b0aee019433483bf1bda1f544de812d0c4500761e38029090a15dc00e40bf81621924238866902aa383433840b9817e02c42378671083602e205fc0b1017e19c400f84750c7102fe23780b0817311c433440b18cde00b433884850b4214845ce8648808b30345f289ff061205441cf881b1316011415289f080cb109403240af88620c0201ec46d007902762488158813711ac0784037806e190a047c47308ea0ef41db896b16b62104003815b01d102366a18b911bf50046285817c801f1eb4422822d00220b3442287ad045a003c008c0111085003e046800f0f5902363d68845106e023416382d8811b20dc0b486da801f21145ce851b0b32121442181e108ea21145ce8517167a1464285822d001e1d5c11b8d991a3a0b7c55b811306920af44a6882a810b0a5c1ea4083994e1e32040c3ed07d501be1df84190b7216ec2de85630aca12c452a8a090506110a032c3f101cd018e24285970b3a13ec25881bd0bbe111202fc2a50865011e511896701de27f2021c2410c2a1462014c18b0ccd00762cb801d0eb5001600287ef008603b401682010fe1001600284710fd1)))) (q (q (ReplayFast.packedGroup 6 0x11040434043808601840178079005e0214031877e810f00bc03c8021090a168429080850d521b643be408582aa0354011407982aa008c06a878280ef0314453406583ee016e00184850b4214840aa87450481007640088b2801f016c032800f02aa00bc00e8b8b08e2213436e8759102e0dbc117846d0279007602d847305720074017815500ca11c442687af0dba1d640b1808c801f00bc02d847102aa01944268759107201dc007822f08d601942bb8c750db901de02d8093059601943ac8155109a20e411780771b5e0214676407782aa01944268759045e15dc0768111102d01d620c844480cb01940aa802f0ec22f743da406580ca0b2c017873913a9019602d8093001e00a4017873880c300bc08c405b805e016c08c806500c101ce020845280cb016c00a818702aa00bc03182cb004200ec1f684850b4214841208057048a08bc3aa81690d4100ee01783eb0075018e00a818700c5018601784e880b7055401788590ebe007c68884130a32142c3d984b7098606b4206885080b312446c3405182aa03ea023c05108da31bc0c383ed0042016426a804700621f3a02cc3ed004211f402c82a306aa0dd46364059910e31b2028c3ed004205ec07684d51955011e24d8c6d08fa074a01dc051008e377403c841300b200ec0108407045a001424285a10a42055436c8a1880b3055402883d5030e00ec010805780b2121402b85a10d6e0ba43c7405991d2319c3954057966e2ef42424051808e377403c8413007636f404981550042019c02881070f46065c52b8b831531014601d809302aa347c6604047812600ec0aa811900ce36f411b8d1f008e33044028bdd0f45011e209814308a611540e48046806b051c01a4047804226440f3829504ee104455680ff09ad010e0178002806b015c03a402f806a07b401a8215007600bc0aa8481057211fc1fd8041002a0aaa01acabf008600d433b81f50af62a0c55981bb1385010e01a803b030e00bc24082b9032611d40aa847f00820aac5df8484806b120401d8475006a11fc0204035805e0ae423a8155055612142d08521006a1b8c36c883c806b12142d085210b2a152401a803f973a001201aca9f197e2cfc1bd8227042211fc06c803507ba0cfa01dc03b10a607b4023403b808e00bc0678043007e00ec70481c502aa38a42a382a5090209a201fc475008e061c01780cf003a0554642803f0dc209940b181c500a100fe0178047030e033c01f8021001e33f46278b9b010d00fe00e8177007e29ca028c8590dc220344f4805a808700bc06780430042011c01dc177176a007401d81f11415010e23a8047030e00bc0078043005e12145a485970b420f0429080650dbd010e0aa8042808f11d401780cf003a0554028806103c2011c4a780591c1634dc04582ad01d5011e0f7802f019e00740aa8207040a011c1568aca808f022c705804680c311fc02881ef005e05540398a2900c2019c156802907aa003a030c02f019e15dc00a808b090a003c7058597129e02442b181c500c214cc095875a80e7033c02881ef005e00740048b7300e6253c0e28533012203cc4c24073819e2dcc02881ef005e0074103867707aa031c0e28bd704e9014601783d5001e062c542404390b2214401887b2807700740bb803f14c500d601781550f5e2e74426402f80a200ec1098035005e010c4bb807300760854109807701160124012407783da00ea039c02f01ce25742708051007608540f684ac808700ec0f7802f01ce257427080510076085419a81ed15260084184804280a300ec0f6803b042a084c0bb8051005e039c0728a6914da038c1418a6e80a3027c00a80b6807700bc073803b0b1d01061fd802107f900ee01d8051157d00ee017815503ea00ec265805901c62d0406f82d300f603241de84750116046c240872101a100ee01780e70b1d00be0178213007611d423f88f2807700bc109803b17f22afa01dc02f04262944020825b00e603bc23a820d049611fc073803b01c2331403b871103e630a46a88af915ee25cc5238ae9138a280c55a82d7012e049c05a407781de00bc1098475041e11fc07383d504421a9a020c0ef005e084c23f80e101ce010423a86a707aa360405e404187a21ddc03b8ac0805f11fc23a80bf01e20fe429680ef01ee010401781ed017e03c45834041840e01040fa40f7817e03c40f78b0681e302fc0788c1f017e2c04078c47507f902fe05f80f1057e0f441f98021002a05dc04f81ef14bd03c6077820b160102fe29680ef01ce03c423a80f7004205dc07c818d041618245fd82c90bba28a45318281017e2b0207cc17703ea0054103809f0a6503de07884750a5a03bc07380f7065e098c07c8309097903e660480b714e503de58080f1857e14b407780e707a200541f9802103ea302404f8207050e25641798a3c81df03bc29680f1042a03dc07c847f07f60ff400a8021004a05dc0f78948816f027c05b862a81f303bc29680f701e2082454640f783da03c623f80ef08ea03c43888b0081e314b458083fb07fa0054010802502ee137a077c15501de355405e40ef88fe11d410982111896033c3888b8515062acc55f81bb0af6270a073c0e70492133a073c48108fe09fc03f805913da354c30f40e381560162065c0cb01bf0b8450840c382aa1e3a04cc16302d21a0a011c83501be) (q (ReplayFast.packedGroup 6 0x12a041c155020e123404f80b3019608bc68885190a3613ec4ed8505026e190406f80b10a62181c22d818703fa31bc041405b82aa041c246809f005e003c02d80b3019608bc1208ced0a3203744ed8641026d016e00782fb02aa041c0b48ced045e013a00ecac514820d2c564400d803a033c00680c102aa016c00782f7005e02fc042c22f19d9010e11b8ab6803b00740068daf19fd0036063800d019e0dc402180bd02d20212021c37102aa0394010803b017213fc0c2400d803a0034606815f008602ec6a58691024100360638111017a055402d8def001a039a042c00f02aa016c17a83b1045e0442021c021007611ac00780c70882055402d80e5056e010c00180850bda0442021c36500b20dfc2c88bfd0a96222c2a68231008500360aa805b1bde0dd41ab80850226003200ec0c308da040400e4111805e02fa00ec15500b603942988519173a021200ac015003900ee00a803a808f00540234051802a0142087c015163500b600a802c804b005401240b1802a02c2041c0150105027e00a809e821b00540b24109802a28ea083c015020d019e00a8066820b00540f44103802a076a00cc0150031040600a879681ff005470940fd802a200207dc0150ba903e600a88b081ef005409f40f5802a3812079c01513e503c600a8d4481df005468f40eb802a34e2073c0151465039600a8cde81c7005465840e1802a32ba06fc0151955037600a8b3481b3005446440d7802a1f5a06ac0150ecd034600a8868819f005444040cd802a220a065c0150e39032600a8732818f005439740c3802a22ca060c01511fd02fe00a879c817b005447540bb802a231a05bc0150ee102d600a88ec816700543c64099802a240a04bc0151109024600a8804811b0054465408b802a23ba043c0151175021600a87fe80ef00543df406f802a200a031c0150f9d018600a87a080bf0054366405d802a1cda02dc0151201015e00a8708809f005435a404b802a1c02022c3570005010e18e833b173201741a6403b8e46010c0aa803b000623dc3fa8b9d1716146450a897c8087055401d8003004a058c3fa853d008601dc1d7404382aa00ec00187f50a7a36941d7403b91ee1fd46348375173a14642858357022615f40178790802b00bc02d8015031a063c0308483001e00ec02283d10086020401085790096112c2288b5b081a013c10c863c809f190414e81b280970cc400781f101a62d04292404580b600ec1e980cd002a063456a832e807700ec021c1e1008a2afa01dc4850b42148401d8d1100b601840408021008500ee0aa805b090a167c2ae800f004200ec02586b70186296c3b4404b80b6008407682008077011401d805b008a055424285970a7e012c24285a10a42035a025c48300c200540f08155001e012c23e805f0006037412783d30d3e071c31e404b80960ff411280028077016c0308015001e120c040803b0e2215e40e3858e808b0b0c02d404382aa016c00a818700ad00d60378a888067094c0074029805e0282011c2f7001d000e01a800302aa003c017802911a61c4c6598023004a01240b182430a3613cc0c581aa8047000c014803511a605540178cb30f0a1c4c0118033112e034c19a824f1a2232744cd403382aa008c246836f19f100a6019802f006a05540218891186611c401488928087010c017800f02aa008c02286a9045e090428c85631a0d01161b7800f00860554011848d0791010e0218217006600bc01a815500461c3c3bf816b045e01140af8169119a032c23980bb15c901160aa8023005e1dfc2368af2808700cc017800f006a0554011804f006600bc0aa8023091a010c268863f045e33e2021c00f0066012401780430d52265c3b5816304aa37d2021c155004600cc007822f0086058c37a825504820114148404382aa008c117893f06ea003c019804900c603b402183b505ce0c2c4ba85a3076d018e0aa8023045e123467c404f8e1e1dfc3428891045e058c062804901ea090a019cb8b005e003c01a8155004600cc0f0806305a201e4024896280670b4402783f1171600bc007803508e601e4019832d04fa1a9c18484510b6e33f40d08a748067003c0aa8177072e00cc04c8a6118ca1a0203ccbb5168207d2019c00f006a1c3c3868629031600ca031c6850c7e1a1c688822f008a33b2021c4e710b60dc437a4035806a000c02180790032018c3774079808600bc00780350006055403c806319662684437407983c20554011848d0f0608bc5a98237124501962d5890e80c705540118043005e003c23887e10482275428e84b11b6221aa021c0030086018c6d785d480c700d402180631b5e1bfa031c043005e055401184711b5e265c6e184dd003e045425b85df11ad010e01a81e1005e000c0aa8023091a018c0328043112e247c320821880cb078403280791b5e225203cc155004612345a989d512520fbc6d7889280cb00bc0aa87e10045018e0aa8023005e1f840aa8023091a0442021ccb316a500d600181550046123404980210e26233c657800f005e1e14659801f18da34446fc816905ba0df428c851b0a3e148427985050aba010c6d7889708da359415d82fd11ba0204033829b16f6107c10181a903d6012401a404389f6139443780691af203046948607026a116c0c480b303fd000e0178003008601943bf40438086) (ReplayFast.packedGroup 6 0x78400580230025006e00781e10016055404b809900ba008c034801384760194612400f83c20554001848d00ae0272001c00500060554039802f002a08dc007802500522b7c0ca802c801f2e2c00240038006003c0098155001600ec23581e1003600ac04b805100e900ae235806e80370554015805c8027004c007801b005708b402f401b8026003c001801b045e00bc06a401b807600cc009848d001600ec23580348027000c00581550076025c02e805100d2006c01c801300ce0efc67a401b82aa025c019803a802701a46d38d4f052606b40e0801a801f000c01d800f091a002c67c400f82aa025c02e82410a3213ec02886068007002c01e800302aa00ec2358013013233b4120800f0a42014404d4013891a2d4a001c03d000600340aa803f00760f0400580128007055401f800b0076010400185d100cd000e01d815508d600140398da700560a4c00180490eb6077c2dc831d171e0232020c55f02aa00fc005803b08d61552015c309000a01cc2128da7015e274c5dd800317562e0c01583b8807f0014039848d0922039403c8104807b055400a4011819a01a40644005800a002c01e8155010e018c0368dd3173a104c22d85190022103201ec00b08da00fc0aa803c807f055407b89db0a3200bc0778240800b0554002403d80ba374c02f4005800a0034247846d001600545a94005800a003404380fd00d900160028021142a0554017800b01ee03bc5a9400582aa00f4072803f01da00142368a15008200bc05b404182aa007c02380f8807f03b4043846d0a621464041403d81da012c0aa803f010e11b401e8da71a9e000c0d68491168a061c6378050807b055401f80ed0096019c01e8077007500f60aa808708da03b4045805d0a3200f402c824f013d00fe076803f0082116c50a802f00b6020405b8067045e13aa020c48d01d62d4a01fc48d01da012c23685310a3202446d38003008200fa048c067091a03b423685310a32022c01d848d01da070a045c05b048900d60c58155038614d401a80388097012c50a808b091a002c298851901222e7402f40918016022c0258a15007601be246849909fe14c428c8b9d00de2e02025c08b00420284025810f026e02440b4828d13022eac05689068143022c010846d0123123400580058a6214645ce824500be05a4002408b82aa01740aa8097010e11b407b80911346022c01080511685027e001840b082207545ba83d6813b17bc4884075968601d46428918811305dc04f8a5e80f3000c6d34039801a039401c407382aa11cc01780ef046e2e2c012821900f200b60168968809f01cc0274083820e091203bc0f7038501d603481e112222d0a039c06901a901be034807680af025c034805c8093038c04583770119010624685910a9a049201ac2931b4e019a007c283001d00c6144800e805b0124007402b868e0e7a00cc3470565000e1528002802b00bc077400b806200ac01a837101a20064005802d171600bc01280d501b6005201ac031005a0064015800b00ae2e2c012802f009e036c02f40318062055401780ef046e003c01580251c160284024896880632e2c005402b88fa002c041802b0032352c015802d00ce020c01a8021006210640078041020601bc2bf8a0880df00ac0208083003200d40078103049a019c0168021006210640aa83c3001a04bc1fe8b2b16be2b4a020c02b010600d401080310032003c033802d08320dc402b82f702960c5c2c183750aca0224006812f062500d60158015007600b403385d11ba215aa015c1550016019c041802b1b5e0cb46a5803b049e000c1b2805d00ea032402086d28057002c00780670106029401d802b061200d4037808d00e6104c02883ca80df0c24033809d06ea01bc24f85b90ac608f405a8a54813b0c241dc835506ae302c1498bf1001a0ccc20d826a806b020c015830900ce029401d800306ca0174084810d006a01be2098072806b2a946c4849e8057003c03380a5007601bc015800306ca01740848034805701bc005800f00ce029401d824d028a003407880a304e2041406b81f9050600aa037c0a50016003c033849700de032406c8099013a09c4001824d028a028e07881e30145029600580a5010501d652a85630b0201d2051c3f5165500c60648371019900b60aa805d06e2025a00ac07706e2017a005c083001600ec01080f3002a00b4018836f00db00bc00f80b68063020c005803b004203cc00a802d005e007c027400b801600340c58030801703cc04181fb078e02c407d8c1b001e0ffc051830b01663134265806d001609e44ae40b3854a0f1c2668b470cd9028e1528b7d059e06640c884cd0996028c58081e503b2253a058c0f301f60a940418da707f638a2018c02d01620dbc0188062816300c402f402d82aa021c1b7805c802b03ec0aa8413128a00b41b78014814b010426a4083814a020c05840a58172038406f80ed04be02940068c1101662c8c07f8db300ce0a4c11689ea810702e407680df01c202cc12f80a5001a105c05c80b3005e016c2d28082817300ec05980df01da038407f802f010617b40d284db013e00342b080d302c102d653c800c81670554045836b00b9020e04180b2816303241b580b481070dac027405b80b603d40aa8107013e00bc041848d02d2013c6368d11074a1464298846d1716))) (q (ReplayFast.packedGroup 3 0xbc0aa8237077600140268c0f001a1dec0058b69000100360178155046e332450c89cf14be0e9c57d400b805e055411b877b12f213f4382400580062e2c05380a900fe01ec03e8b01099600bc0aa823702162fec074801704f207d45ba803714fa071c022809308e20bac00c81390039000e0028b8b0006002c010802f04320222005c155000a000c01781e10016190410c80150085002e00d81e102aa002c002802f00e6003c06880d5019a31b426e822f003e05ec1ba837f001a248c022823f1a91003e00d802f001e004402780230109003e007801b03c20554005802f00c208bc0bd8923121e2e8c038400f801e) (q (ReplayFast.packedGroup 2 0x8dc5724001800e00040558004800f000c10b8b7300aa01f4004802900e62fac0298bb5099600bc0aa823703660e4403587d91432031410d4001899600bc0aa823700022d045b98055062a2fac003807b02361fcc55b4001800200165d280268003000c2398003014e0554000808f10610006053807b0996) (ReplayFast.packedGroup 1 0x500060b04000400588e6000a000c003000a00bc0aa8473000211c404a897115ea345c4f68aef00622bea002c02f02aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19985 : (runProg 6 (evenMask 217) (s19985,get4 s19985 0) p19985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h44 h52 h54 h64 h84 h90 h94 h100 h108 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s19985 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5583 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,Z2719,(R Z4420 u93 93)⟩,⟨⟨(R u71 Z324 71),Z5748,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1817,(R Z7526 u28 28),Z1817,Z1817⟩,(R u123 (R u121 Z3060 121) 123),Z4875⟩,⟨⟨Z583,Z5871,Z583,Z583⟩,⟨Z2055,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z2055,Z2055⟩,Z3572,(R Z5019 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z6876 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2423,Z3827,Z5484⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5675 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z7244 u24 24) u44 44) u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2848,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R u71 Z362 71),Z5772,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1902,(R (R Z7595 u28 28) u52 52),Z1902,Z1902⟩,(R (R Z3233 u59 59) u64 64),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨Z653,(R (R Z6495 u24 24) u28 28),Z653,Z653⟩,⟨Z2141,(R Z7815 u52 52),Z2141,Z2141⟩,Z3619,(R Z5044 u78 78)⟩,⟨⟨(R Z967 u84 84),Z6932,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2454,Z3864,Z5506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5694 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z7344 u24 24),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,Z2878,Z4807⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5800,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1949 u54 54),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3375,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z6727 u44 44) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u123 Z2232 123),Z3710,(R Z5423 u93 93)⟩,⟨⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z6992 u28 28),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,(R u57 Z2512 57),(R Z3974 u78 78),(R Z5541 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5713,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1758,(R Z7450 u28 28),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z4840 u100 100)⟩,⟨⟨Z522,Z5836,Z522,Z522⟩,⟨(R u71 Z2010 71),(R Z7735 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3449,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u32 Z764 32),(R (R Z6814 u44 44) u108 108),(R u32 Z764 32),(R u32 Z764 32)⟩,(R u62 Z2354 62),Z3775,(R Z5453 u100 100)⟩,⟨⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z7061,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R (R Z2635 u52 52) u59 59),(R Z4084 u78 78),(R Z5563 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5655 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u123 Z1376 123),(R (R Z7163 u44 44) u108 108),(R u123 Z1376 123),(R u123 Z1376 123)⟩,Z2761,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z328 71),Z5754,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1831,(R (R Z7557 u44 44) u108 108),Z1831,Z1831⟩,(R u123 Z3106 123),Z4881⟩,⟨⟨(R Z594 u108 108),Z6043,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z2070,(R (R Z7772 u44 44) u108 108),Z2070,Z2070⟩,Z3589,(R Z5027 u78 78)⟩,⟨⟨(R u22 (R u20 Z876 20) 22),Z6887,(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,Z2431,Z3832,Z5489⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5680 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1554 32),(R (R Z7255 u28 28) u52 52),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2854,(R Z4743 u78 78)⟩,⟨⟨(R u71 Z366 71),Z5779,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1911,(R (R (R Z7628 u44 44) u52 52) u108 108),Z1911,Z1911⟩,(R (R Z3261 u125 125) u128 128),(R Z4958 u78 78)⟩,⟨⟨Z663,(R (R Z6525 u24 24) u52 52),Z663,Z663⟩,⟨Z2161,(R (R (R Z7828 u44 44) u52 52) u108 108),Z2161,Z2161⟩,Z3656,(R Z5049 u78 78)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z6939,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,Z2469,Z3874,(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5699 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u65 Z1689 65),Z7367,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R u90 Z469 90),Z5814,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1963,(R Z7702 u24 24),Z1963,Z1963⟩,Z3385,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z6744 u44 44) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2299,Z3716,(R Z5427 u93 93)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7018 u44 44) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2581 u52 52) u54 54),(R Z4002 u100 100),(R Z5546 u93 93)⟩⟩,⟨⟨⟨(R u22 Z267 22),Z5723,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1762 u100 100),(R (R Z7464 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4844 u100 100)⟩,⟨⟨Z545,Z5846,Z545,Z545⟩,⟨(R u71 Z2018 71),(R (R Z7739 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3456,(R Z5005 u78 78)⟩,⟨⟨(R u32 Z774 32),(R Z6839 u28 28),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u62 Z2362 62),Z3782,Z5463⟩,⟨⟨(R u57 Z1248 57),(R Z7072 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u123 Z2657 123),(R Z4316 u93 93),(R Z5567 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5664 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1388 u89 89),Z7185,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4548⟩,⟨⟨(R u71 Z332 71),Z5762,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7578 u24 24) u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u62 (R u57 Z3130 57) 62),Z4885⟩,⟨⟨(R Z598 u108 108),(R Z6059 u24 24),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z2078 u100 100),(R (R Z7791 u44 44) u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3595,(R Z5033 u78 78)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6894,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2439,Z3841,Z5497⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5684 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1562 32),(R (R Z7283 u44 44) u108 108),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2863,(R Z4748 u78 78)⟩,⟨⟨(R u71 Z370 71),Z5783,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1921,(R Z7646 u28 28),Z1921,Z1921⟩,Z3335,(R Z4962 u78 78)⟩,⟨⟨(R Z676 u30 30),(R Z6543 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z7844 u44 44) u52 52) u108 108),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3672,(R Z5053 u78 78)⟩,⟨⟨Z1062,(R Z6972 u28 28),Z1062,Z1062⟩,(R (R Z2480 u44 44) u64 64),Z3878,(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5703 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1723,(R Z7409 u52 52),Z1723,Z1723⟩,Z2923,(R Z4818 u93 93)⟩,⟨⟨Z481,Z5825,Z481,Z481⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z7708 u24 24) u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3425,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R u71 Z740 71),(R (R Z6760 u44 44) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2320,Z3738,(R Z5445 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2602,Z4042,(R Z5550 u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),Z5731,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1773,(R (R Z7483 u44 44) u108 108),Z1773,Z1773⟩,(R u123 (R u121 Z3046 121) 123),(R Z4848 u100 100)⟩,⟨⟨Z551,Z5855,Z551,Z551⟩,⟨(R u71 Z2023 71),(R (R Z7746 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3509,(R Z5010 u78 78)⟩,⟨⟨Z791,(R (R (R Z6844 u28 28) u44 44) u108 108),Z791,Z791⟩,(R u62 Z2368 62),Z3787,Z5471⟩,⟨⟨(R u90 Z1328 90),(R Z7080 u52 52),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2697,Z4342,(R Z5571 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5668 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z7200 u52 52),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2830,Z4716⟩,⟨⟨(R u7 Z336 7),Z5767,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1894,(R (R Z7586 u24 24) u52 52),Z1894,Z1894⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z4899⟩,⟨⟨Z621,(R Z6359 u24 24),Z621,Z621⟩,⟨(R u57 Z2086 57),(R Z7801 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3615,(R Z5037 u78 78)⟩,⟨⟨Z928,(R Z6922 u28 28),Z928,Z928⟩,Z2449,Z3860,Z5502⟩⟩,⟨⟨⟨Z88,(R Z5688 u100 100),Z88,Z88⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z7297 u28 28),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,Z2873,(R Z4801 u100 100)⟩,⟨⟨(R u1 Z398 1),Z5787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1928,(R (R Z7689 u24 24) u28 28),Z1928,Z1928⟩,Z3352,(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z6593 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2207,Z3689,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z6985 u24 24),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R (R Z2504 u110 110) u128 128),Z3882,(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5707 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1735,(R (R Z7430 u44 44) u108 108),Z1735,Z1735⟩,(R (R Z2930 u118 118) u128 128),(R Z4822 u93 93)⟩,⟨⟨Z493,Z5830,Z493,Z493⟩,⟨(R u7 Z1993 7),(R (R (R Z7727 u24 24) u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3439,(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R Z6789 u44 44) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2345 u110 110) u125 125),Z3757,(R Z5449 u100 100)⟩,⟨⟨(R u71 Z1174 71),Z7054,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2612 u118 118) u122 122),(R Z4064 u78 78),(R Z5558 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5742,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1813 u100 100),(R Z7515 u24 24),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u123 (R u121 Z3056 121) 123),Z4866⟩,⟨⟨Z574,Z5864,Z574,Z574⟩,⟨Z2044,(R (R Z7757 u28 28) u52 52),Z2044,Z2044⟩,Z3527,(R Z5015 u78 78)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z6861 u52 52),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,Z2404,Z3806,Z5479⟩,⟨⟨Z1355,(R Z7107 u24 24),Z1355,Z1355⟩,(R (R Z2715 u84 84) u100 100),Z4368,(R Z5579 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5584 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z7135 u28 28) u52 52),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R Z2740 u54 54),(R Z4469 u100 100)⟩,⟨⟨(R u71 Z325 71),Z5750,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1819,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1819,Z1819⟩,Z3071,Z4876⟩,⟨⟨Z586,Z5872,Z586,Z586⟩,⟨Z2058,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2058,Z2058⟩,Z3574,(R Z5020 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z6878 u44 44) u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2428,Z3828,Z5485⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5677 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1471 u30 30),(R (R Z7246 u24 24) u52 52),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2849,(R (R Z4739 u78 78) u100 100)⟩,⟨⟨(R u71 Z363 71),Z5773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1903,(R Z7603 u52 52),Z1903,Z1903⟩,(R (R Z3234 u59 59) u64 64),(R Z4955 u78 78)⟩,⟨⟨Z654,(R Z6497 u24 24),Z654,Z654⟩,⟨(R Z2157 u44 44),(R (R Z7823 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3620,(R Z5045 u78 78)⟩,⟨⟨(R Z968 u84 84),Z6933,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2456,Z3866,Z5508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5696 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z7353 u28 28),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4809⟩,⟨⟨Z440,Z5805,Z440,Z440⟩,⟨(R Z1950 u54 54),(R (R Z7696 u24 24) u28 28),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3376,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R u7 Z720 7),Z6732,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u123 Z2234 123),Z3712,(R Z5424 u93 93)⟩,⟨⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,(R u57 Z2518 57),Z3990,(R Z5542 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5715,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1759 u100 100),(R (R Z7451 u28 28) u52 52),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2946 57),(R Z4841 u100 100)⟩,⟨⟨Z540,Z5837,Z540,Z540⟩,⟨(R u71 Z2012 71),(R Z7736 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3451,(R (R Z5001 u78 78) u100 100)⟩,⟨⟨(R u32 Z770 32),(R (R Z6829 u24 24) u28 28),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u62 Z2356 62),Z3776,Z5454⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R (R Z7064 u44 44) u108 108),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R (R Z2637 u52 52) u59 59),(R Z4092 u78 78),(R Z5564 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5658 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u123 Z1377 123),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u123 Z1377 123),(R u123 Z1377 123)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4502 u100 100)⟩,⟨⟨(R u71 Z329 71),Z5757,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7561 u44 44) u108 108),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4882⟩,⟨⟨(R Z595 u108 108),Z6047,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z2071,(R (R Z7778 u44 44) u108 108),Z2071,Z2071⟩,Z3591,(R Z5028 u78 78)⟩,⟨⟨(R u22 (R u20 Z877 20) 22),Z6888,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,Z2432,Z3833,Z5490⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5681 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1555 32),(R (R Z7261 u44 44) u108 108),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2855,(R Z4745 u78 78)⟩,⟨⟨(R u71 Z367 71),Z5780,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1914,(R Z7634 u24 24),Z1914,Z1914⟩,Z3321,(R Z4959 u78 78)⟩,⟨⟨Z665,(R (R Z6527 u24 24) u52 52),Z665,Z665⟩,⟨(R Z2162 u44 44),(R Z7832 u52 52),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3658,(R Z5050 u78 78)⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z6942 u44 44) u108 108),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,(R (R Z2475 u44 44) u64 64),Z3875,(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5700 u100 100),Z163,Z163⟩,⟨(R u65 Z1692 65),(R Z7375 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2910,(R Z4815 u93 93)⟩,⟨⟨Z470,Z5816,Z470,Z470⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7703 u24 24) u52 52),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3390,(R (R Z4976 u78 78) u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z6746 u52 52),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2310,Z3718,(R Z5429 u93 93)⟩,⟨⟨(R u71 Z1161 71),(R Z7025 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2582 u52 52) u54 54),Z4014,(R Z5547 u93 93)⟩⟩,⟨⟨⟨Z269,Z5727,Z269,Z269⟩,⟨(R Z1764 u100 100),(R Z7466 u52 52),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4845 u100 100)⟩,⟨⟨Z546,Z5848,Z546,Z546⟩,⟨(R u71 Z2019 71),(R Z7741 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3458,(R Z5007 u78 78)⟩,⟨⟨(R u32 Z775 32),(R Z6840 u28 28),(R u32 Z775 32),(R u32 Z775 32)⟩,(R u62 Z2364 62),Z3783,Z5465⟩,⟨⟨(R u57 Z1251 57),Z7073,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2662 u113 113),(R Z4322 u100 100),(R Z5568 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5665 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1423 90),(R Z7192 u28 28),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2825,Z4552⟩,⟨⟨(R u71 Z333 71),Z5763,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1871,(R Z7581 u24 24),Z1871,Z1871⟩,(R u62 (R u57 Z3131 57) 62),Z4887⟩,⟨⟨Z599,Z6173,Z599,Z599⟩,⟨(R Z2079 u100 100),(R (R (R Z7792 u44 44) u52 52) u108 108),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3596,(R Z5034 u78 78)⟩,⟨⟨Z917,(R (R Z6897 u44 44) u108 108),Z917,Z917⟩,Z2441,Z3854,Z5498⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5685 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1566,(R (R (R Z7288 u44 44) u52 52) u108 108),Z1566,Z1566⟩,Z2864,(R Z4749 u78 78)⟩,⟨⟨(R u1 Z389 1),Z5784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1922,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1922,Z1922⟩,Z3337,(R Z4963 u78 78)⟩,⟨⟨(R Z677 u30 30),(R (R (R Z6553 u28 28) u44 44) u108 108),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z7849 u44 44) u52 52) u108 108),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3675,(R Z5054 u78 78)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z6975,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2489,Z3879,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5704 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1724,(R Z7413 u28 28),Z1724,Z1724⟩,(R (R Z2925 u118 118) u128 128),(R Z4819 u93 93)⟩,⟨⟨(R u90 Z482 90),Z5826,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7716 u24 24) u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3428,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z6762 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2336,Z3739,(R Z5446 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z7043 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),Z4047,(R Z5552 u93 93)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),Z5736,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1779,(R (R (R Z7484 u44 44) u52 52) u108 108),Z1779,Z1779⟩,(R u123 (R u121 Z3047 121) 123),Z4857⟩,⟨⟨Z557,Z5858,Z557,Z557⟩,⟨Z2030,(R Z7749 u28 28),Z2030,Z2030⟩,Z3510,(R Z5011 u78 78)⟩,⟨⟨Z802,(R (R Z6846 u28 28) u52 52),Z802,Z802⟩,Z2370,Z3789,Z5472⟩,⟨⟨(R u94 (R u90 Z1331 90) 94),(R Z7084 u24 24),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2703,Z4343,(R Z5573 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5669 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1458,(R (R Z7211 u44 44) u108 108),Z1458,Z1458⟩,Z2836,Z4731⟩,⟨⟨(R u7 Z338 7),Z5768,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1898,(R Z7588 u28 28),Z1898,Z1898⟩,Z3211,Z4901⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z6363 u28 28),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u57 Z2089 57),(R (R Z7808 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3616,(R Z5038 u78 78)⟩,⟨⟨Z954,Z6923,Z954,Z954⟩,Z2450,Z3861,Z5503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5691 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1603 u93 93) u96 96),Z7298,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2874,Z4802⟩,⟨⟨(R u65 Z415 65),Z5788,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1933,(R (R Z7690 u24 24) u28 28),Z1933,Z1933⟩,Z3353,(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u7 Z713 7),Z6713,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z2210 u44 44) u59 59),Z3696,(R Z5420 u93 93)⟩,⟨⟨(R u22 Z1082 22),(R (R (R Z6988 u24 24) u44 44) u108 108),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R Z2505 u108 108) u128 128),Z3883,(R Z5535 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5709,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1744,(R (R (R Z7440 u24 24) u44 44) u108 108),Z1744,Z1744⟩,(R u57 Z2937 57),(R Z4823 u93 93)⟩,⟨⟨Z503,Z5831,Z503,Z503⟩,⟨(R u7 Z1995 7),(R (R (R (R Z7728 u24 24) u44 44) u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441,(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z6791 u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3759,(R Z5450 u100 100)⟩,⟨⟨(R u71 Z1175 71),Z7055,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2613,(R (R Z4067 u78 78) u93 93),(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5743,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1814 u100 100),(R (R (R Z7518 u24 24) u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u123 (R u121 Z3057 121) 123),Z4868⟩,⟨⟨Z575,Z5866,Z575,Z575⟩,⟨Z2047,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2047,Z2047⟩,Z3528,(R Z5016 u78 78)⟩,⟨⟨(R Z809 u96 96),(R (R Z6865 u44 44) u108 108),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2407,Z3823,Z5480⟩,⟨⟨Z1358,(R (R (R Z7124 u24 24) u44 44) u108 108),Z1358,Z1358⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4374 u93 93) u100 100),(R Z5580 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5586 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1372,(R Z7150 u52 52),Z1372,Z1372⟩,(R Z2741 u54 54),(R Z4471 u100 100)⟩,⟨⟨(R u71 Z326 71),Z5752,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1822,(R (R Z7529 u28 28) u52 52),Z1822,Z1822⟩,(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),Z4877⟩,⟨⟨Z589,Z5955,Z589,Z589⟩,⟨Z2059,(R (R Z7766 u28 28) u52 52),Z2059,Z2059⟩,Z3575,(R Z5022 u78 78)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2429,Z3829,Z5486⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5678 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1472 u30 30),(R Z7248 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2852,(R Z4740 u78 78)⟩,⟨⟨(R u71 Z364 71),Z5776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1905,(R Z7616 u52 52),Z1905,Z1905⟩,(R u123 Z3254 123),(R Z4956 u78 78)⟩,⟨⟨Z656,(R Z6513 u24 24),Z656,Z656⟩,⟨(R Z2159 u44 44),(R Z7825 u52 52),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3633,(R Z5046 u78 78)⟩,⟨⟨(R u20 Z973 20),(R Z6936 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2458,Z3868,(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5697 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R Z7357 u28 28),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z4811⟩,⟨⟨Z453,Z5809,Z453,Z453⟩,⟨Z1951,(R Z7699 u24 24),Z1951,Z1951⟩,Z3382,(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R u7 Z722 7),Z6733,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2237 u105 105) u108 108),Z3713,(R Z5425 u93 93)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2521 57),Z3991,(R Z5543 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5716,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1760 u100 100),(R (R Z7457 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2947 57),(R Z4842 u100 100)⟩,⟨⟨Z543,Z5841,Z543,Z543⟩,⟨(R u71 Z2013 71),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3452,(R Z5002 u78 78)⟩,⟨⟨Z771,(R (R (R Z6835 u24 24) u44 44) u108 108),Z771,Z771⟩,(R u62 Z2358 62),Z3778,Z5456⟩,⟨⟨(R (R Z1233 u84 84) u96 96),Z7068,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2645,(R Z4116 u78 78),(R Z5565 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5661 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u123 Z1386 123),Z7173,(R u123 Z1386 123),(R u123 Z1386 123)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z4506 u100 100)⟩,⟨⟨(R u71 Z330 71),Z5759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z7562 u44 44) u52 52) u108 108),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u62 (R u57 Z3125 57) 62),Z4883⟩,⟨⟨(R Z596 u108 108),Z6051,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z2076,(R Z7780 u52 52),Z2076,Z2076⟩,Z3593,(R Z5029 u78 78)⟩,⟨⟨(R u90 Z899 90),(R Z6891 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2433,Z3835,Z5492⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5682 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1557 32),Z7262,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2859,(R Z4746 u78 78)⟩,⟨⟨(R u71 Z368 71),Z5781,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1919,(R (R (R Z7639 u24 24) u44 44) u108 108),Z1919,Z1919⟩,Z3328,(R Z4960 u78 78)⟩,⟨⟨Z667,(R Z6533 u28 28),Z667,Z667⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R Z7838 u44 44) u52 52) u108 108),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,Z3668,(R Z5051 u78 78)⟩,⟨⟨Z1023,(R Z6960 u24 24),Z1023,Z1023⟩,(R (R Z2477 u44 44) u64 64),Z3876,(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5701 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z1698 65),(R (R Z7392 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2911,(R Z4816 u93 93)⟩,⟨⟨(R u90 Z476 90),Z5817,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1973 u118 118),(R Z7704 u24 24),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3413,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z6754 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2316,Z3733,(R Z5443 u100 100)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7027 u44 44) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2585 u54 54),Z4022,(R Z5548 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z5729,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1767,(R (R Z7470 u44 44) u108 108),Z1767,Z1767⟩,(R u62 (R u57 Z2971 57) 62),(R Z4846 u100 100)⟩,⟨⟨Z547,Z5850,Z547,Z547⟩,⟨(R u71 Z2021 71),(R Z7743 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3469,(R Z5008 u78 78)⟩,⟨⟨(R u32 Z777 32),(R Z6841 u28 28),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u62 Z2365 62),Z3784,Z5466⟩,⟨⟨(R u94 (R u90 Z1325 90) 94),Z7075,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,Z2693,Z4332,(R Z5569 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5666 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1424 90),Z7193,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2826,Z4614⟩,⟨⟨Z334,Z5765,Z334,Z334⟩,⟨Z1879,(R Z7582 u24 24),Z1879,Z1879⟩,(R u62 Z3182 62),Z4888⟩,⟨⟨Z609,Z6265,Z609,Z609⟩,⟨(R Z2081 u100 100),(R (R Z7793 u44 44) u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3613,(R Z5035 u78 78)⟩,⟨⟨(R u20 Z922 20),Z6918,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2443,Z3858,Z5499⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5686 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z7293,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2865,(R Z4750 u78 78)⟩,⟨⟨(R u1 Z392 1),Z5785,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1923,(R (R Z7650 u28 28) u52 52),Z1923,Z1923⟩,Z3339,(R Z4964 u78 78)⟩,⟨⟨(R Z678 u30 30),(R (R Z6563 u28 28) u52 52),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3677,(R Z5055 u78 78)⟩,⟨⟨(R Z1072 u86 86),(R (R Z6982 u24 24) u28 28),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3880,(R (R Z5531 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5705 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1726,(R (R Z7419 u44 44) u108 108),Z1726,Z1726⟩,(R (R Z2926 u118 118) u128 128),(R Z4820 u93 93)⟩,⟨⟨(R u90 Z486 90),Z5827,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z7723 u24 24) u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3430,(R (R Z4993 u78 78) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6764,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3742,(R Z5447 u100 100)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7049 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z4061 u78 78),(R Z5555 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1782,(R (R Z7512 u24 24) u28 28),Z1782,Z1782⟩,(R u123 (R u121 Z3048 121) 123),Z4858⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5860,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z2041,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2041,Z2041⟩,Z3512,(R Z5013 u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z6852 u44 44) u108 108),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2401,Z3803,Z5474⟩,⟨⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z7093 u52 52),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,(R Z2713 u100 100),Z4344,(R Z5575 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5670 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1461,(R Z7217 u28 28),Z1461,Z1461⟩,Z2837,Z4732⟩,⟨⟨(R u7 Z343 7),Z5769,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1899,(R Z7592 u28 28),Z1899,Z1899⟩,Z3231,Z4903⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z6411 u28 28),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u57 Z2095 57),(R Z7810 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3617,(R Z5040 u78 78)⟩,⟨⟨(R Z964 u84 84),Z6925,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2452,Z3862,Z5504⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5692 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1604 u96 96),Z7300,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2876,Z4803⟩,⟨⟨(R u65 Z418 65),Z5794,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1942,(R (R Z7691 u24 24) u28 28),Z1942,Z1942⟩,Z3372,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u7 Z714 7),Z6715,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z2213 u44 44) u59 59),Z3707,(R Z5421 u93 93)⟩,⟨⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R Z6990 u24 24) u52 52),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3884,(R Z5536 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5710,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1746,(R Z7444 u28 28),Z1746,Z1746⟩,(R u57 Z2942 57),(R Z4824 u93 93)⟩,⟨⟨Z514,Z5833,Z514,Z514⟩,⟨(R u7 Z1997 7),(R (R (R Z7729 u24 24) u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,(R (R Z4997 u78 78) u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z6802 u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2347 u105 105) u125 125),Z3762,(R Z5451 u100 100)⟩,⟨⟨Z1177,(R Z7058 u28 28),Z1177,Z1177⟩,Z2632,(R (R Z4068 u78 78) u93 93),(R Z5560 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5745,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1815 u100 100),(R (R Z7520 u24 24) u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u123 (R u121 Z3058 121) 123),Z4869⟩,⟨⟨Z578,Z5868,Z578,Z578⟩,⟨Z2048,(R (R Z7761 u28 28) u52 52),Z2048,Z2048⟩,Z3531,(R Z5017 u78 78)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z6867 u52 52),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2411,Z3824,Z5481⟩,⟨⟨(R (R Z1363 u28 28) u59 59),(R (R Z7126 u24 24) u52 52),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,(R (R Z2717 u84 84) u100 100),(R Z4415 u93 93),(R Z5581 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5653 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R (R Z7154 u44 44) u108 108),Z1375,Z1375⟩,(R Z2744 u54 54),(R Z4486 u100 100)⟩,⟨⟨(R u71 Z327 71),Z5753,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1825,(R (R Z7535 u44 44) u108 108),Z1825,Z1825⟩,(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),Z4880⟩,⟨⟨Z593,Z6041,Z593,Z593⟩,⟨Z2064,(R (R Z7768 u28 28) u52 52),Z2064,Z2064⟩,Z3579,(R Z5026 u78 78)⟩,⟨⟨Z864,(R (R Z6880 u44 44) u108 108),Z864,Z864⟩,Z2430,Z3830,Z5487⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5679 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1553,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1553,Z1553⟩,Z2853,(R Z4741 u78 78)⟩,⟨⟨(R u71 Z365 71),Z5777,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1909,(R (R Z7623 u44 44) u108 108),Z1909,Z1909⟩,(R u123 Z3256 123),(R Z4957 u78 78)⟩,⟨⟨Z657,(R Z6515 u24 24),Z657,Z657⟩,⟨(R Z2160 u44 44),(R (R Z7827 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3653,(R Z5048 u78 78)⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z6937,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,Z2463,Z3873,(R (R Z5523 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5698 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z1672 1),(R (R Z7360 u28 28) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2903 u24 24) u52 52) u64 64),Z4812⟩,⟨⟨(R Z464 u26 26),Z5812,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1957,(R (R (R Z7701 u24 24) u44 44) u108 108),Z1957,Z1957⟩,Z3384,(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z6738 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2295,Z3715,(R Z5426 u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z7014 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2560,(R Z3996 u93 93),(R Z5544 u93 93)⟩⟩,⟨⟨⟨Z247,Z5721,Z247,Z247⟩,⟨(R Z1761 u100 100),(R Z7459 u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R u57 Z2948 57) u59 59),(R Z4843 u100 100)⟩,⟨⟨Z544,Z5845,Z544,Z544⟩,⟨(R u71 Z2016 71),(R Z7738 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3455,(R Z5004 u78 78)⟩,⟨⟨(R u32 Z772 32),(R (R Z6837 u24 24) u52 52),(R u32 Z772 32),(R u32 Z772 32)⟩,(R u62 Z2360 62),Z3780,Z5462⟩,⟨⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z7069,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2646,(R Z4120 u78 78),(R Z5566 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5662 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u123 Z1387 123),Z7179,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R (R Z2769 u118 118) u125 125),(R Z4510 u100 100)⟩,⟨⟨(R u71 Z331 71),Z5761,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7563 u44 44) u108 108),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u62 (R u57 Z3129 57) 62),Z4884⟩,⟨⟨(R Z597 u108 108),(R Z6057 u24 24),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z2077 u100 100),(R (R Z7787 u44 44) u108 108),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3594,(R Z5030 u78 78)⟩,⟨⟨(R u90 Z910 90),Z6892,(R u90 Z910 90),(R u90 Z910 90)⟩,Z2434,Z3837,Z5493⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5683 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1560 32),(R Z7270 u52 52),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2862,(R Z4747 u78 78)⟩,⟨⟨(R u71 Z369 71),Z5782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1920,(R (R Z7641 u24 24) u52 52),Z1920,Z1920⟩,Z3333,(R Z4961 u78 78)⟩,⟨⟨(R Z675 u30 30),(R Z6535 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R Z7843 u44 44) u108 108),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,Z3670,(R Z5052 u78 78)⟩,⟨⟨(R u22 Z1032 22),Z6965,(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R (R Z2479 u44 44) u64 64),Z3877,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5702 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1712,(R (R Z7407 u44 44) u108 108),Z1712,Z1712⟩,Z2914,(R Z4817 u93 93)⟩,⟨⟨(R u90 Z480 90),Z5821,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7707 u24 24),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3424,(R (R Z4978 u78 78) u93 93)⟩,⟨⟨(R u71 Z739 71),Z6757,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2318,Z3735,(R Z5444 u100 100)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7031 u44 44) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2586 u52 52) u54 54),Z4030,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5730,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1771,(R (R Z7479 u44 44) u108 108),Z1771,Z1771⟩,(R u123 (R u121 Z3045 121) 123),(R Z4847 u100 100)⟩,⟨⟨Z548,Z5852,Z548,Z548⟩,⟨(R u71 Z2022 71),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3470,(R Z5009 u78 78)⟩,⟨⟨Z780,(R Z6843 u28 28),Z780,Z780⟩,(R u62 Z2367 62),Z3786,Z5470⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),(R (R Z7078 u44 44) u108 108),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2694,Z4340,(R Z5570 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5667 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1436 90),(R (R Z7198 u44 44) u108 108),(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2827,Z4644⟩,⟨⟨(R u7 Z335 7),Z5766,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1893,(R (R (R Z7584 u24 24) u44 44) u108 108),Z1893,Z1893⟩,(R u62 Z3189 62),Z4892⟩,⟨⟨Z620,(R Z6305 u24 24),Z620,Z620⟩,⟨(R Z2082 u100 100),(R (R Z7799 u44 44) u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3614,(R Z5036 u78 78)⟩,⟨⟨(R u20 Z926 20),Z6919,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2448,Z3859,Z5501⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5687 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1601 u93 93) u96 96),Z7294,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2872,(R Z4799 u93 93)⟩,⟨⟨(R u1 Z396 1),Z5786,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1924,(R (R Z7688 u24 24) u28 28),Z1924,Z1924⟩,Z3341,(R Z4965 u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z6567 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2189,Z3679,(R Z5056 u78 78)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z6983 u24 24),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3881,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5706 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1729,(R Z7421 u52 52),Z1729,Z1729⟩,(R (R Z2928 u118 118) u128 128),(R Z4821 u93 93)⟩,⟨⟨(R Z488 u78 78),Z5828,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u7 Z1990 7),(R (R Z7725 u24 24) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3434,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z6783 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3756,(R Z5448 u100 100)⟩,⟨⟨(R u71 Z1172 71),(R Z7051 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z4063 u78 78),(R Z5557 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5741,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1802,(R Z7513 u24 24),Z1802,Z1802⟩,(R u123 (R u121 Z3055 121) 123),Z4860⟩,⟨⟨Z573,Z5862,Z573,Z573⟩,⟨Z2042,(R (R Z7752 u28 28) u52 52),Z2042,Z2042⟩,Z3515,(R Z5014 u78 78)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z6859 u44 44) u108 108),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,Z2402,Z3805,Z5477⟩,⟨⟨Z1341,(R Z7105 u52 52),Z1341,Z1341⟩,(R Z2714 u84 84),Z4364,(R Z5576 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5671 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1469 u30 30),(R (R Z7223 u44 44) u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2843,(R Z4736 u78 78)⟩,⟨⟨(R u71 Z361 71),Z5770,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1900,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1900,Z1900⟩,(R (R Z3232 u59 59) u64 64),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z6493 u24 24) u28 28),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z2136,(R (R (R Z7813 u44 44) u52 52) u108 108),Z2136,Z2136⟩,Z3618,(R Z5041 u78 78)⟩,⟨⟨(R Z966 u84 84),(R (R Z6928 u44 44) u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2453,Z3863,Z5505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5693 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1605 u93 93),(R (R Z7303 u44 44) u108 108),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2877,Z4805⟩,⟨⟨(R u65 Z424 65),Z5795,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1945 u54 54),(R (R (R (R Z7693 u24 24) u28 28) u44 44) u108 108),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3373,(R (R Z4970 u78 78) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6716,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2214 u44 44) u59 59),Z3708,(R Z5422 u93 93)⟩,⟨⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R Z6991 u24 24),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,(R u57 Z2509 57),Z3886,(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5712,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1755,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1755,Z1755⟩,(R u57 Z2943 57),(R Z4825 u93 93)⟩,⟨⟨Z515,Z5835,Z515,Z515⟩,⟨(R u71 Z2007 71),(R Z7734 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3446,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨Z758,(R Z6808 u28 28),Z758,Z758⟩,(R u62 Z2351 62),Z3763,(R Z5452 u100 100)⟩,⟨⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z7059,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R (R Z2634 u52 52) u59 59),(R (R Z4074 u78 78) u100 100),(R Z5562 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5746,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1816 u100 100),(R Z7522 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u123 (R u121 Z3059 121) 123),Z4874⟩,⟨⟨Z580,Z5869,Z580,Z580⟩,⟨Z2054,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2054,Z2054⟩,Z3534,(R Z5018 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z6874 u44 44) u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2413,Z3826,Z5482⟩,⟨⟨(R (R Z1364 u28 28) u59 59),(R Z7128 u28 28),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R (R Z2718 u84 84) u100 100),(R Z4416 u93 93),(R Z5582 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19985 ok19985)
