import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116985074618007563) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 8265060173910305767468) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206375243971) (lf 8855401042256591503444) (lf 129206375243971) (lf 129206375243971)) (lf 57731273269289)) (node (node (lf 1302673) (lf 1053941275965161500) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 9371900851529957670964) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (lf 8523800663)) (node (node (lf 1777825) (lf 1026943867054456860) (lf 1777825) (lf 1777825)) (node (lf 450601) (lf 8634040096878999814198) (lf 450601) (lf 450601)) (node (lf 16711885015) (lf 7010429357724455305228) (lf 16711885015) (lf 16711885015)) (lf 3195173)) (node (node (lf 1351717) (lf 7896161319033439420456) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1080980466318344264) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 792726999885283370) (lf 6510223393) (lf 6510223393)) (lf 3178845))) (node (node (node (lf 1089541) (lf 1117010363385823243) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 9150611997831264501844) (lf 114912724082885) (lf 114912724082885)) (lf 1630363545429098570)) (node (node (lf 5436219409) (lf 1144014369366392860) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 8486511179185817124916) (lf 7583703081) (lf 7583703081)) (node (lf 5704933397) (lf 9150666049822886068324) (lf 5704933397) (lf 5704933397)) (lf 2039929)) (node (node (lf 102265185853586) (lf 1117021358502264860) (lf 102265185853586) (lf 102265185853586)) (node (lf 12550824107) (lf 8855464076158700388406) (lf 12550824107) (lf 12550824107)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (lf 3178801)) (node (node (lf 99517145063557) (lf 8265123222106065813544) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276495052932) (lf 1053965465221333064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 7305793463174249873470) (lf 15504023779) (lf 15504023779)) (lf 3178857))) (node (node (node (lf 73735) (lf 819747494782369820) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 9150404814656219037748) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989319) (lf 9371927891819419615318) (lf 6375989319) (lf 6375989319)) (lf 110621361578709332567638062)) (node (node (lf 12013707411) (lf 131948912115740) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 7822257256844736544822) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 6125057697579801018376) (lf 122610110882003) (lf 122610110882003)) (lf 140204243140798)) (node (node (lf 6375858207) (lf 8412526037910170271784) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 7896161328929044070458) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 7305631310497920057364) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 88859811120682653817520134) (lf 9150620980841263448104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 7896161338824648720460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1603338648727093284) (lf 972881980096708670) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 954857684640038940) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 7896125296833490157620) (lf 11611234469) (lf 11611234469)) (node (lf 101553310987325458780586000) (lf 8634085152666482901082) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811091)) (node (node (lf 12147925125) (lf 1053958868151468060) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 8043699250522946633782) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 15100813457) (lf 7822257249148155150376) (lf 15100813457) (lf 15100813457)) (node (lf 401441) (lf 9150639005135377612858) (lf 401441) (lf 401441)) (node (lf 140202833862815) (lf 747687705076613156) (lf 140202833862815) (lf 140202833862815)) (lf 3244363)) (node (node (lf 1035927981531652258) (lf 9150395803058917769260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 9371927886321861476428) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 972886378143219782) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 1035926877187244043) (lf 286731) (lf 286731)) (node (lf 7046766601) (lf 7896161321232462676012) (lf 7046766601) (lf 7046766601)) (node (lf 129207314768067) (lf 8412697198885266473044) (lf 129207314768067) (lf 129207314768067)) (lf 66527500738633)) (node (node (lf 1695903) (lf 837769590141796380) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8486466143189543338036) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8855491120846208843872) (lf 14430150867) (lf 14430150867)) (lf 7986667575)) (node (node (lf 14563844233) (lf 1117015860944044060) (lf 14563844233) (lf 14563844233)) (node (lf 991285) (lf 8265123229802647207990) (lf 991285) (lf 991285)) (node (lf 16711950553) (lf 7674512144379207122956) (lf 16711950553) (lf 16711950553)) (lf 3260711)) (node (node (lf 55528894341157) (lf 8486457129393218813992) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1008923970718318664) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 882798992432857130) (lf 123710025113761) (lf 123710025113761)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1117015860944044043) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150666019036560490540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968260804) (lf 9150621005030519259220) (lf 114362968260804) (lf 114362968260804)) (lf 129207851638955)) (node (node (lf 14026940557) (lf 1026922976333217820) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 8486529193584326639668) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 9150666050922397696102) (lf 119311307530437) (lf 119311307530437)) (lf 2040054)) (node (node (lf 981886983952621714) (lf 6641602578033813061672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 9150620988537844842550) (lf 105015911211163) (lf 105015911211163)) (node (lf 745549) (lf 7231979437793722482700) (lf 745549) (lf 745549)) (lf 3326257)) (node (node (lf 125905692565637) (lf 9371927866530652176424) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1080989262411497544) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 882809987951788094) (lf 15772475619) (lf 15772475619)) (lf 3359083))) (node (node (node (lf 9740061023700435124228) (lf 981877083783626780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 918833285130944564) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 9150593984532266614870) (lf 14027448519) (lf 14027448519)) (lf 62129856913489)) (node (node (lf 1728659) (lf 1008918473160097820) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 8633913996089433210934) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 765686710423339016) (lf 135804653084887) (lf 135804653084887)) (lf 3252619)) (node (node (lf 14966595743) (lf 9150395800859894513704) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866527) (lf 9150539925943575281722) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418591) (lf 81371243282452) (lf 69825364418591) (lf 69825364418591)) (lf 3522881)) (node (node (lf 100616656707747) (lf 9372026945722454507560) (lf 100616656707747) (lf 100616656707747)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909249589412) (lf 104460987465790) (lf 125909249589412) (lf 125909249589412)) (lf 3539313))) (node (node (node (lf 112711552868493) (lf 1080958476085461020) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8486421107193269551156) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 9150612001129799385178) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 954862087049461892) (lf 981902372551442460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517749035156) (lf 7896161326730020814902) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348809) (lf 909801898499457032) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 2885984291) (lf 963862685005971496) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 963882476215304264) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 855774096133701668) (lf 140202699612367) (lf 140202699612367)) (lf 3178833)) (node (node (lf 57727112241189) (lf 7896026213243641315372) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 9150593979034708475980) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108012517094375590) (lf 108859033976902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 8486457131592242069548) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173263995074) (lf 8412724220483030745172) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 66528037642281)) (node (node (lf 1140957193) (lf 963870381587218460) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 9371909858729212428340) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 9372026976508780085344) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 50031738724379) (lf 1080989262411497500) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 666609718046916620) (lf 52232909840411) (lf 52232909840411)) (lf 3260715)) (node (node (lf 88255274414894044227608580) (lf 9371900844932887904296) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125908377182403) (lf 1080981565829988424) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062240) (lf 93465871188010) (lf 123709958062240) (lf 123709958062240)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 1080990361923141643) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 7822239241346715402292) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968211596) (lf 9371999948313946046548) (lf 114362968211596) (lf 114362968211596)) (lf 129207784521898)) (node (node (lf 11879587985) (lf 1144016568389681180) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8634112153373526245428) (lf 132503030833297) (lf 132503030833297)) (node (lf 118761551708308) (lf 9372063010803357253738) (lf 118761551708308) (lf 118761551708308)) (lf 69826438225983)) (node (node (lf 18143888187405) (lf 8412490009113151242280) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482925) (lf 9371999931821271629878) (lf 1482925) (lf 1482925)) (node (lf 794653) (lf 936825695286984716) (lf 794653) (lf 794653)) (lf 3473717)) (node (node (lf 8412490009117514285188) (lf 8855446054063609479208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 1117019159478976584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 891817186803892286) (lf 15772442787) (lf 15772442787)) (lf 3539307))) (node (node (node (lf 9740205152083120300038) (lf 1053934678895296540) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055082509) (lf 1008905279020531764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9150621006130030886998) (lf 14966972615) (lf 14966972615)) (lf 1657386792662138960)) (node (node (lf 29139004465171) (lf 1080976068271767580) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 963870381587365942) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7674701293364533772296) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 1564831) (lf 7822239234749645635624) (lf 1564831) (lf 1564831)) (node (lf 1144019321196298414) (lf 9150566947541339553850) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195735) (lf 7453250302382673575962) (lf 123710025195735) (lf 123710025195735)) (lf 3227975)) (node (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745223) (lf 9371900864724097204300) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 909834883848290372) (lf 61029942616135) (lf 61029942616135)) (lf 3473779))) (node (node (node (lf 112161729937549) (lf 98960878764060) (lf 112161729937549) (lf 112161729937549)) (node (lf 1433647) (lf 7896161325630509187124) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 9150666044325327929434) (lf 123709085556881) (lf 123709085556881)) (lf 1728691)) (node (node (lf 1499295) (lf 1117010363385823260) (lf 1499295) (lf 1499295)) (node (lf 12282388647) (lf 8486457137089800208438) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769429) (lf 972852293685411848) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 12013838499) (lf 1080956277062434856) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1035940071326974024) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194654) (lf 7453277330577507614758) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3342673)) (node (node (lf 2751782921) (lf 7822257251347178405932) (lf 2751782921) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 122053173510238) (lf 66527500755045) (lf 66527500755045)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 1117004865827602443) (lf 1335443) (lf 1335443)) (node (lf 92919873962120) (lf 8265105209906579554348) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (lf 108807751456828358694338600)) (node (node (lf 3288473609) (lf 1035927976698888220) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 8634058110177997701172) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569875) (lf 9371981942711529554020) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 85232590957989897410068490) (lf 1080990361923141660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 8855446061760190873654) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 6125039685380314759180) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 125905692565667) (lf 8486466136592473571368) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1035947767908483144) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 891809490222497840) (lf 1859683) (lf 1859683)) (lf 3359079))) (node (node (node (lf 11074183301) (lf 1117024657037197323) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649251) (lf 8412535051706494795828) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (lf 69826572574823)) (node (node (lf 1204243) (lf 119852807815196) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 9150639001836842729524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721043) (lf 5903588682303826657288) (lf 52232775721043) (lf 52232775721043)) (lf 1720444884026638398)) (node (node (lf 4228128799) (lf 7527082322370501181480) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 954865381221662778) (lf 8523341883) (lf 8523341883)) (node (lf 12839366270349736509468) (lf 7231817312605183361044) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3391803)) (node (node (lf 1368103) (lf 8855464068462118993960) (lf 1368103) (lf 1368103)) (node (lf 117661570228418) (lf 1144042956669141064) (lf 117661570228418) (lf 117661570228418)) (node (lf 57731139018789) (lf 8191291221909447508030) (lf 57731139018789) (lf 57731139018789)) (lf 3285391))) (node (node (node (lf 106507) (lf 810742494416699420) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1080962874132201524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 9372026971011221946454) (lf 62127843418185) (lf 62127843418185)) (lf 1974448)) (node (node (lf 10182836931262867980292) (lf 981901273039798300) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 1035927976699035702) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 855758703373565960) (lf 14967038151) (lf 14967038151)) (lf 3227913)) (node (node (lf 53328528777233) (lf 8486322021404397453352) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371806279240076607646) (lf 9371972912422530613306) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025162959) (lf 855771897110446112) (lf 123710025162959) (lf 123710025162959)) (lf 3424585)) (node (node (lf 819750800968704162) (lf 8264952087519248678956) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57729796874309) (lf 8412697194487219961932) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798918) (lf 107759522349124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408249))) (node (node (node (lf 647185) (lf 981883680853491740) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8486457135990288580660) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8634103170363527299168) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147495)) (node (node (lf 1319061) (lf 1053962166686400540) (lf 1319061) (lf 1319061)) (node (lf 1107989974220161190) (lf 9371900852629469298742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 6051198665889813790732) (lf 136903762043093) (lf 136903762043093)) (lf 3293467)) (node (node (lf 15235080355) (lf 8412634124301227360296) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1008922871206674504) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 855775195645329446) (lf 1843297) (lf 1843297)) (lf 3490135)) (node (node (lf 26940786647049) (lf 1035922479140896812) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 8265105231896812109908) (lf 113813212455107) (lf 113813212455107)) (lf 62129454243913) (lf 136347495137287))))) (node (node (node (node (node (lf 155653) (lf 1035922479140667403) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 8412634126500250615852) (lf 3288670217) (lf 3288670217)) (node (lf 129207314784459) (lf 9150548947436481200212) (lf 129207314784459) (lf 129207314784459)) (lf 66528037642341)) (node (node (lf 1433745) (lf 1080962874132037660) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8043744285419708792884) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (lf 8523800631)) (node (node (lf 1777801) (lf 1035951066443415580) (lf 1777801) (lf 1777801)) (node (lf 991287) (lf 8855401025763917086774) (lf 991287) (lf 991287)) (node (lf 136904298930389) (lf 7231790286609372577804) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 29140078370853) (lf 8043735271623384268840) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530236715075) (lf 1117009263874179144) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 7231979454286396899370) (lf 53332287299617) (lf 53332287299617)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1035947767908483083) (lf 872488965) (lf 872488965)) (node (lf 58826892337187) (lf 9371972904725949218860) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724082829) (lf 9371972926716181774420) (lf 114912724082829) (lf 114912724082829)) (lf 1630363545429098538)) (node (node (lf 9731940489) (lf 954865381221548060) (lf 9731940489) (lf 9731940489)) (node (lf 62125695639569) (lf 8634085131775761973300) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973385285) (lf 9372026978707803340900) (lf 5973385285) (lf 5973385285)) (lf 8121032793)) (node (node (lf 119857371898002) (lf 1144042956669141020) (lf 119857371898002) (lf 119857371898002)) (node (lf 12550824091) (lf 9150611981338590085174) (lf 12550824091) (lf 12550824091)) (node (lf 999919527894007962) (lf 7305676342096147333132) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 125906229469349) (lf 8412697174696010661928) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 1117015860944044104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 7674728344649111994430) (lf 15772459235) (lf 15772459235)) (lf 3228009))) (node (node (node (lf 319495) (lf 92363808899100) (lf 319495) (lf 319495)) (node (lf 1053944579064430763) (lf 9371765743541136310324) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731143) (lf 8412724221582542372950) (lf 7449731143) (lf 7449731143)) (lf 110621361578709332299202606)) (node (node (lf 14161191059) (lf 136347495497756) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8264979114614571089974) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 738665112659066888) (lf 119311441748167) (lf 119311441748167)) (lf 17114579134)) (node (node (lf 10805829787) (lf 8486313014205142695976) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 8043735281518988918842) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701855) (lf 792714905257377812) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 88859811120685952419553286) (lf 8855491090059883266088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 8043735291414593568844) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 972881980499361854) (lf 125909316706469) (lf 125909316706469)) (lf 3441009))) (node (node (node (lf 80999653353768227677749252) (lf 981879282806915100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8043699249423435006004) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 8855446081551400173658) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 811059)) (node (node (lf 14295408773) (lf 1080980466318344220) (lf 14295408773) (lf 14295408773)) (node (lf 12148170917) (lf 8265060179407863906358) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348821) (lf 7674737322161552801800) (lf 53332287348821) (lf 53332287348821)) (lf 3260685)) (node (node (lf 123156108132496) (lf 9150422822457658785832) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926021586976) (lf 9150666026733141884986) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245099727) (lf 765702103586127908) (lf 122610245099727) (lf 122610245099727)) (lf 3260747)) (node (node (lf 1384489) (lf 6863008545114027376684) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 8412724216084984234060) (lf 57730333810761) (lf 57730333810761)) (node (lf 135255434215622) (lf 972886378545872966) (lf 135255434215622) (lf 135255434215622)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 1116991671687872523) (lf 548875) (lf 548875)) (node (lf 97318121824421) (lf 8043735273822407524396) (lf 97318121824421) (lf 97318121824421)) (node (lf 981897982156300482) (lf 8855419056655101018196) (lf 981897982156300482) (lf 981897982156300482)) (lf 66527500738601)) (node (node (lf 1695919) (lf 100060390408220) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8634040095779488186420) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9150639026026098540640) (lf 14698586323) (lf 14698586323)) (lf 17114800375)) (node (node (lf 14563942537) (lf 1144037459110920220) (lf 14563942537) (lf 14563942537)) (node (lf 8120606761) (lf 8412697182392592056374) (lf 8120606761) (lf 8120606761)) (node (lf 1117015867454570708) (lf 7969660049559096819724) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309863)) (node (node (lf 55528894275589) (lf 8634031081983163662376) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1026938369496236104) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 891806191687614506) (lf 123709622460577) (lf 123709622460577)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1035953265466703883) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9372062976718496792620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 9371981933915436531796) (lf 936861435992506508) (lf 936861435992506508)) (lf 15772434634)) (node (node (lf 10805715081) (lf 1035930175722176540) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849705) (lf 8855464075059188760628) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 9372063008604333998182) (lf 117112149942421) (lf 117112149942421)) (lf 16712122584)) (node (node (lf 18143888236565) (lf 6715389554328785485864) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 9371981917422762115126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 745501) (lf 855760901994168332) (lf 745501) (lf 745501)) (lf 3375413)) (node (node (lf 125906229436549) (lf 8412724196293774934056) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1117018059967332424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 7674737351848366751806) (lf 15504007363) (lf 15504007363)) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 1008898681950502940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 954862082686779444) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 9371954913417183887446) (lf 14966989007) (lf 14966989007)) (lf 62129856913457)) (node (node (lf 12013756563) (lf 1026932871938015260) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150422830154240180278) (lf 12148170899) (lf 12148170899)) (node (lf 14967054551) (lf 792708308187611144) (lf 14967054551) (lf 14967054551)) (lf 3318163)) (node (node (lf 1302683) (lf 9371756729744811786280) (lf 1302683) (lf 1302683)) (node (lf 140200551833775) (lf 9371900854828492554298) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 6125039693076896153626) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 127004935774371) (lf 9372062974519473537064) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933703852103) (lf 8634031101774372962380) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 7674737355146901635140) (lf 125909249589412) (lf 125909249589412)) (lf 3359091))) (node (node (node (lf 112711552835717) (lf 1116987273641295900) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686285) (lf 8633995059783214399540) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595533) (lf 8634112174264247173210) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 1302675) (lf 1008923970718318620) (lf 1302675) (lf 1302675)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 7969930263337716285448) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 2886000675) (lf 981877083783888936) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 981896874993221704) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 855774096536354852) (lf 140202699612319) (lf 140202699612319)) (lf 3211601)) (node (node (lf 3288670247) (lf 8264961094718503436332) (lf 3288670247) (lf 3288670247)) (node (lf 99135754527527676485877828) (lf 9371954907919625748556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135255433986214) (lf 972891875701358672) (lf 135255433986214) (lf 135255433986214)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 126450682888203) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 8855392013067104190508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398212802) (lf 8486511196778003169364) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129453998121)) (node (node (lf 2214731789) (lf 981884780365135900) (lf 2214731789) (lf 2214731789)) (node (lf 855780697969082534) (lf 8265123228703135580212) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14430134467) (lf 9372063005305799114848) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 50031738740763) (lf 1117018059967332380) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 9371927874227233570870) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 6125012663782550487052) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 95119098552483) (lf 8043744278822639026216) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377247941) (lf 1117010363385823304) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709957996704) (lf 7231979457584931782704) (lf 123709957996704) (lf 123709957996704)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 7896026217641687826484) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (lf 129207784521898)) (node (node (lf 14027071633) (lf 112155286896668) (lf 14027071633) (lf 14027071633)) (node (lf 132503030800529) (lf 8855473082258443518004) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112082825364) (lf 9372063014101892137072) (lf 117112082825364) (lf 117112082825364)) (lf 1720444884563640414)) (node (node (lf 10477894764999764770828) (lf 9150359772062875484200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12483723436) (lf 9150666024534118629430) (lf 12483723436) (lf 12483723436)) (node (lf 696397) (lf 972854492306014220) (lf 696397) (lf 696397)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 9150593959243499175976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1144040757645852744) (lf 127007486173379) (lf 127007486173379)) (node (lf 8634112179769926238370) (lf 891817187206545470) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162479))) (node (node (node (lf 11342520453) (lf 1080956277062172700) (lf 11342520453) (lf 11342520453)) (node (lf 1351106279510458404) (lf 1026919677798449204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 9371981935014948159574) (lf 1712209) (lf 1712209)) (lf 1657386792662138928)) (node (node (lf 29139004465157) (lf 1117004865827602460) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824099) (lf 981884780365283382) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 7969849198544423469064) (lf 14967038163) (lf 14967038163)) (lf 3383707)) (node (node (lf 1826975) (lf 7896026211044618059816) (lf 1826975) (lf 1826975)) (node (lf 1144019321196298398) (lf 8412724206189379584058) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025195727) (lf 792718203792261146) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 100617059360931) (lf 7822230229749414133804) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964745) (lf 8043744298613848326220) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 7969930296323065118788) (lf 61029942616103) (lf 61029942616103)) (lf 3539315))) (node (node (node (lf 112161729912964) (lf 918833285130780700) (lf 112161729912964) (lf 112161729912964)) (node (lf 3288719403) (lf 8043735278220454035508) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 9372026973210245202010) (lf 132505178579089) (lf 132505178579089)) (lf 135255098540210)) (node (node (lf 1761463) (lf 1008926169741606940) (lf 1761463) (lf 1761463)) (node (lf 12819292327) (lf 8634031089679745056822) (lf 12819292327) (lf 12819292327)) (node (lf 66526426865737) (lf 74774173515784) (lf 66526426865737) (lf 66526426865737)) (lf 3227925)) (node (node (lf 15235063971) (lf 1116985074618269736) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1117004865827602504) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 792724800862027814) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391829)) (node (node (lf 7046766631) (lf 9150422824656682041388) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57731273498697) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 1035944469373550603) (lf 1597587) (lf 1597587)) (node (lf 96768366002312) (lf 9150548925446248644652) (lf 96768366002312) (lf 96768366002312)) (node (lf 42336231399437) (lf 9371954912317672259668) (lf 42336231399437) (lf 42336231399437)) (lf 108807751488355205487591464)) (node (node (lf 5435957257) (lf 1053942375476805660) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 8855419039062914973748) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 8855491123045232099428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 120407194820755) (lf 1117019159478976540) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414162721943142426) (lf 9150593966940080570422) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489244874) (lf 7231844329804901122060) (lf 122060489244874) (lf 122060489244874)) (lf 3440941)) (node (node (lf 125906229436579) (lf 8634040089182418419752) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 1117012562409111624) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 936845486496284720) (lf 6913040483) (lf 6913040483)) (lf 3408231))) (node (node (node (lf 13221666949) (lf 1144050653250650123) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715875) (lf 8486322028001467220020) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 8486484176279750525014) (lf 7449747535) (lf 7449747535)) (lf 69826438324327)) (node (node (lf 1812111379) (lf 123151745351708) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026295952) (lf 9371999930721760002100) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 5682263782215928414216) (lf 52232775721031) (lf 52232775721031)) (lf 140204310257855)) (node (node (lf 6375612447) (lf 7822230227550390878248) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 1116994970222919738) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 56628540153895) (lf 9150611973642008690728) (lf 56628540153895) (lf 56628540153895)) (node (lf 126457663250626) (lf 1117024657037197384) (lf 126457663250626) (lf 126457663250626)) (node (lf 1603338648727339076) (lf 936853183077679166) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309935))) (node (node (node (lf 221195) (lf 819749693805658140) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1116991671688036404) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9372062999808240975958) (lf 62128917192781) (lf 62128917192781)) (lf 16174940336)) (node (node (lf 12147925139) (lf 1008922871206674460) (lf 12147925139) (lf 12147925139)) (node (lf 3557187621) (lf 1080963973643829302) (lf 3557187621) (lf 3557187621)) (node (lf 16577716439) (lf 7305793433487435923464) (lf 16577716439) (lf 16577716439)) (lf 3293449)) (node (node (lf 6509830173) (lf 8855256902879259574312) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 9150620990736868098106) (lf 516145) (lf 516145)) (node (lf 140202833862871) (lf 855771897513099296) (lf 140202833862871) (lf 140202833862871)) (lf 3490121)) (node (node (lf 1035923583082487970) (lf 8412526040109193527340) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535120437257) (lf 8486484170782192386124) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798886) (lf 909835983359918150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633))) (node (node (node (lf 647199) (lf 1008905279020367900) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8634031088580233429044) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 8855464099248444571744) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8121147479)) (node (node (lf 1220745) (lf 1080983764853276700) (lf 1220745) (lf 1220745)) (node (lf 450613) (lf 8043744286519220420662) (lf 450613) (lf 450613)) (node (lf 14564384981) (lf 6124985642184786214924) (lf 14564384981) (lf 14564384981)) (lf 3391773)) (node (node (lf 12013887651) (lf 8486421100596199784488) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1026937269984591944) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 891803992664358950) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 57727649128485) (lf 1116987273641525292) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 8412679184486756958292) (lf 120410416455883) (lf 120410416455883)) (lf 62129454243881) (lf 136347495137291))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295883) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 8486421102795223040044) (lf 7046832169) (lf 7046832169)) (node (lf 129206509461699) (lf 9371909876321398472788) (lf 129206509461699) (lf 129206509461699)) (lf 62129454227529)) (node (node (lf 1695889) (lf 1116991671687872540) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8265105214304626065460) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 10805747849) (lf 1053965465221333020) (lf 10805747849) (lf 10805747849)) (node (lf 8120623145) (lf 9150548930943806783542) (lf 8120623145) (lf 8120623145)) (node (lf 15101272277) (lf 7305577262904345001996) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 55528357437477) (lf 8265096200508301541416) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 1144030862041055304) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738332016672) (lf 855777394668585002) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1117012562409111563) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 8634112170965712289876) (lf 112713566560397) (lf 112713566560397)) (lf 1630363545428901930)) (node (node (lf 10805715085) (lf 981886979388424220) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9150593965840568942644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704818709) (lf 9372063007504822370404) (lf 5704818709) (lf 5704818709)) (lf 1693419988264484952)) (node (node (lf 119859250970779) (lf 1117024657037197340) (lf 119859250970779) (lf 119859250970779)) (node (lf 12550758555) (lf 9371972910223507357750) (lf 12550758555) (lf 12550758555)) (node (lf 794715) (lf 765688909446594572) (lf 794715) (lf 794715)) (lf 3244337)) (node (node (lf 125905424130181) (lf 8486484150990983086120) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276964839556) (lf 1035953265466703944) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789635) (lf 7969876249829001691198) (lf 15369789635) (lf 15369789635)) (lf 3309929))) (node (node (node (lf 581639) (lf 918826688060915740) (lf 581639) (lf 581639)) (node (lf 1053944578930204834) (lf 8633913994989921583156) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449862223) (lf 8486511197877514797142) (lf 7449862223) (lf 7449862223)) (lf 110621361574202983892762670)) (node (node (lf 1269907) (lf 954875276826345500) (lf 1269907) (lf 1269907)) (node (lf 12282405043) (lf 8412553067204515938358) (lf 12282405043) (lf 12282405043)) (node (lf 14564384979) (lf 6494001586253917896712) (lf 14564384979) (lf 14564384979)) (lf 140204243140798)) (node (node (lf 1319071) (lf 8633886966795087544360) (lf 1319071) (lf 1319071)) (node (lf 140200551866551) (lf 8486457139288823463994) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 7674755343157132083220) (lf 69825364451415) (lf 69825364451415)) (lf 3375425)) (node (node (lf 88859811120685952352403462) (lf 9150638995239772962856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8265096220299510841420) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369781444) (lf 999903577860980798) (lf 15369781444) (lf 15369781444)) (lf 3457393))) (node (node (node (lf 81000833945388945089052676) (lf 1026915279751708700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 8265060178308352278580) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461298487312) (lf 9150593986731289870426) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1666396739890462770)) (node (node (lf 14295670933) (lf 1117009263874179100) (lf 14295670933) (lf 14295670933)) (node (lf 12148170901) (lf 9150503894947532996662) (lf 12148170901) (lf 12148170901)) (node (lf 48934106603593) (lf 7969885227341442498568) (lf 48934106603593) (lf 48934106603593)) (lf 3293453)) (node (node (lf 1335331) (lf 918826688061177896) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 792723701350400036) (lf 140202699612375) (lf 140202699612375)) (lf 3342667)) (node (node (lf 26940786663461) (lf 7527091331768779194412) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 8486511192379956658252) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255434215590) (lf 999907975907491910) (lf 135255434215590) (lf 135255434215590)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 1035927976698888203) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 8265096202707324796972) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576194228418) (lf 9150566961834990714964) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 57731139051561)) (node (node (lf 113261375897744) (lf 918834384642424860) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 8855401024664405458996) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 9371999954911015813216) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 118757994430600) (lf 1035953265466703900) (lf 118757994430600) (lf 118757994430600)) (node (lf 991273) (lf 8634058111277509328950) (lf 991273) (lf 991273)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 8855392010868080934952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1035945568885194824) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062288) (lf 891806192090267690) (lf 123709958062288) (lf 123709958062288)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 1117018059967332363) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 819754093060210740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 8855491114249139077204) (lf 114362968260748) (lf 114362968260748)) (lf 15772434602)) (node (node (lf 11879456905) (lf 1080966172666970140) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 9150611980239078457396) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 9150666053121420951658) (lf 119311307415701) (lf 119311307415701)) (lf 2040024)) (node (node (lf 18143888236557) (lf 7527046293573482151976) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532085) (lf 8855491097756464660534) (lf 1532085) (lf 1532085)) (node (lf 794709) (lf 855760902396821516) (lf 794709) (lf 794709)) (lf 3391797)) (node (node (lf 6641602578041397330052) (lf 8486511172588747358248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1053968763756265544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 7969885257028256448574) (lf 15504007331) (lf 15504007331)) (lf 3441003))) (node (node (node (lf 79791760605864921497911300) (lf 1026913080728420380) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 963869282075738164) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8855464093750886432854) (lf 13893198023) (lf 13893198023)) (lf 62129856716849)) (node (node (lf 14161240211) (lf 1035940071326973980) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 9371783759039157452854) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 7231979435594699227144) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 12819095707) (lf 819747495990444072) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 9150548933142830039098) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424395685918) (lf 7231844337501482516506) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162439)) (node (node (lf 100617059377319) (lf 6715425585324827770924) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 8855392030659290234956) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369535652) (lf 7969885260326791331908) (lf 15369535652) (lf 15369535652)) (lf 3391859))) (node (node (node (lf 94567664820356) (lf 1144008871808172060) (lf 94567664820356) (lf 94567664820356)) (node (lf 11611185293) (lf 9150503893848021368884) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353743) (lf 9150621008329054142554) (lf 132506252353743) (lf 132506252353743)) (lf 1859795)) (node (node (lf 1499283) (lf 1026938369496236060) (lf 1499283) (lf 1499283)) (node (lf 4228309031) (lf 8265096208204882935862) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882121) (lf 936823496263729160) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 11208532131) (lf 1026913080728682536) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1008918473160097864) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194702) (lf 891802893555384356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244369)) (node (node (lf 26940786663433) (lf 9150404810258172526636) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 114356592115792) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 136347495497739) (lf 1335429) (lf 1335429)) (node (lf 96768366002340) (lf 9150539918246993887276) (lf 96768366002340) (lf 96768366002340)) (node (lf 1679437) (lf 8634085149367948017748) (lf 1679437) (lf 1679437)) (lf 66527500509225)) (node (node (lf 3288473613) (lf 1008906378532012060) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8855473108646722584676) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 85231410240267290920763402) (lf 1144039658134208540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8412724203990356328502) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 7231817308207136849932) (lf 122610245066955) (lf 122610245066955)) (lf 3326251)) (node (node (lf 99517145063587) (lf 8265105207707556298792) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 1144031961552699464) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976446263456) (lf 855780693203468336) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 1144040757645852683) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 8043600170231632674868) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 9372026969911710318676) (lf 5436465227) (lf 5436465227)) (lf 62129856929895)) (node (node (lf 14027202705) (lf 116553870278684) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 9150620987438333214772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551593620) (lf 5460866824533992112136) (lf 118761551593620) (lf 118761551593620)) (lf 1720444884563640382)) (node (node (lf 1302559) (lf 6715425583125804515368) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 76973196771340) (lf 696349) (lf 696349)) (lf 3277113)) (node (node (lf 8412526040113556504708) (lf 8486529186987256873000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1080992560946430024) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 909831585716060222) (lf 1876069) (lf 1876069)) (lf 3244399))) (node (node (node (lf 11342585993) (lf 1116985074618007580) (lf 11342585993) (lf 11342585993)) (node (lf 1351106279510458380) (lf 1035926877187407924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 9150639020528540401750) (lf 62127843434569) (lf 62127843434569)) (lf 1657386792259289136)) (node (node (lf 46732801187861) (lf 1144026463994478620) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1008906378532159542) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 8191210127429340741640) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 14966841503) (lf 8043600163634562908200) (lf 14966841503) (lf 14966841503)) (node (lf 1144019321196232862) (lf 9150593969139103825978) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202833862875) (lf 972862188887408666) (lf 140202833862875) (lf 140202833862875)) (lf 3293511)) (node (node (lf 127005875298467) (lf 7896017206044386557996) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 8265105227498765598796) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 936856481612562500) (lf 57731273252903) (lf 57731273252903)) (lf 3252619))) (node (node (node (lf 253969) (lf 954862082686615580) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8265096207105371308084) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 9372063002007264231514) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 14429905043) (lf 1026940568519524380) (lf 14429905043) (lf 14429905043)) (node (lf 16577454263) (lf 8855392018564662329398) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769417) (lf 5682263784414951669772) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 11476983971) (lf 7822338313941447966760) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 963886874261880904) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918370892693662) (lf 7231979452087373643814) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490133)) (node (node (lf 57727112241161) (lf 9371783753541599313964) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918090) (lf 9372062994310682837068) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 57731273498665) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 1117009263874179083) (lf 1597603) (lf 1597603)) (node (lf 96768365985928) (lf 9150566939844758159404) (lf 96768365985928) (lf 96768365985928)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 3288604689) (lf 1080963973643681820) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 9150566944242804670516) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 120409073901723) (lf 1144040757645852700) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325099) (lf 9371954895824997842998) (lf 12819325099) (lf 12819325099)) (node (lf 122060489244826) (lf 7305631306099873546252) (lf 122060489244826) (lf 122060489244826)) (lf 3457325)) (node (node (lf 95119098552453) (lf 9150548923247225389096) (lf 95119098552453) (lf 95119098552453)) (node (lf 954875284410613892) (lf 1026943867054456904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 972874283515314224) (lf 7181475939) (lf 7181475939)) (lf 3424615))) (node (node (node (lf 13221798021) (lf 774711497837576220) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 8633895980591412068404) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 8855419057754612645974) (lf 5302214727) (lf 5302214727)) (lf 69826438324303)) (node (node (lf 1220755) (lf 125351037042716) (lf 1220755) (lf 1220755)) (node (lf 1080961228892078224) (lf 9150666023434607001652) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114775774)) (node (node (lf 4228112411) (lf 7896017203845363302440) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 9150503897146556252218) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034775) (lf 6125039689778361270292) (lf 53332690034775) (lf 53332690034775)) (lf 3473723)) (node (node (lf 88858040197222780681601030) (lf 9371972902526925963304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200121538) (lf 1144046255204073544) (lf 126458200121538) (lf 126458200121538)) (node (lf 1603338648727339044) (lf 936853183480332350) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342703))) (node (node (node (lf 352267) (lf 837764092583575580) (lf 352267) (lf 352267)) (node (lf 11879686315) (lf 1144013269854912564) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (lf 16174940336)) (node (node (lf 14295408787) (lf 1026937269984591900) (lf 14295408787) (lf 14295408787)) (node (lf 3557187605) (lf 1116992771199664182) (lf 3557187605) (lf 3557187605)) (node (lf 16577650887) (lf 7674728314962298044424) (lf 16577650887) (lf 16577650887)) (lf 3326217)) (node (node (lf 10625756950164884652048) (lf 9150404808059149271080) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 516129) (lf 9371981919621785370682) (lf 516129) (lf 516129)) (node (lf 123710025162911) (lf 972865487422292000) (lf 123710025162911) (lf 123710025162911)) (lf 3162443)) (node (node (lf 1035927981128999074) (lf 8486313016404165951532) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57730333745221) (lf 8855419052257054507084) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214755541699262988326) (lf 7969930297422576746566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3449251))) (node (node (node (lf 647215) (lf 1026919677798285340) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 8855392017465150701620) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 9150612004428334268512) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8121147447)) (node (node (lf 1777813) (lf 1117012562409111580) (lf 1777813) (lf 1777813)) (node (lf 3691421737) (lf 8265105215404137693238) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930391) (lf 6272559594774731063308) (lf 136904298930391) (lf 136904298930391)) (lf 3178785)) (node (node (lf 15235113123) (lf 8855355982071061905448) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1035944469373550664) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 972868785957175334) (lf 53332690018337) (lf 53332690018337)) (lf 3473755)) (node (node (lf 2751766537) (lf 7822338316140471222316) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 8486466160781729382484) (lf 129206509478091) (lf 129206509478091)) (lf 66527500755017) (lf 819747494782369803))))) (node (node (node (node (node (lf 548869) (lf 819754091852234763) (lf 548869) (lf 548869)) (node (lf 57727649128457) (lf 9150503889449974857772) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 8265123246295321624660) (lf 129207314800843) (lf 129207314800843)) (lf 62129454227497)) (node (node (lf 1433759) (lf 1144013269854748700) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8412679166894570913844) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (lf 7986798647)) (node (node (lf 14563942549) (lf 1080987063388209180) (lf 14563942549) (lf 14563942549)) (node (lf 434217) (lf 9371909859828724056118) (lf 434217) (lf 434217)) (node (lf 16711885013) (lf 7453151215494289850380) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 55528894308389) (lf 8412670153098246389800) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 981902372551442504) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179345) (lf 855777395071238186) (lf 123710025179345) (lf 123710025179345)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 1035951066443415563) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 9150638997438796218412) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 8855473099850629562452) (lf 114912724033677) (lf 114912724033677)) (lf 1630361895557480490)) (node (node (lf 11879456909) (lf 1008908577555300380) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 9371954894725486215220) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544182333624451366932) (lf 9150639029324633423974) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712122584)) (node (node (lf 119859250946194) (lf 1144050653250650140) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911276699) (lf 8855473083357955145782) (lf 105015911276699) (lf 105015911276699)) (node (lf 745557) (lf 792710507210866700) (lf 745557) (lf 745557)) (lf 3309873)) (node (node (lf 125906229502117) (lf 9150566937645734903848) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1053967664244621384) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 882809987549134910) (lf 15369789603) (lf 15369789603)) (lf 3342697))) (node (node (node (lf 1122313) (lf 954855485616750620) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 9150422829054728552500) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027448523) (lf 8855446079352376918102) (lf 14027448523) (lf 14027448523)) (lf 1974385)) (node (node (lf 1466515) (lf 963882476215304220) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 8486340043499488362550) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 747672311913824264) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 12819112095) (lf 8855247895680004816936) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 8855392020763685584954) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 972858890352525332) (lf 69825364418639) (lf 69825364418639)) (lf 3473729)) (node (node (lf 96218610196643) (lf 9150666016837537234984) (lf 96218610196643) (lf 96218610196643)) (node (lf 57729259987013) (lf 8412670172889455689804) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781412) (lf 999903578263633982) (lf 15369781412) (lf 15369781412)) (lf 3482023))) (node (node (node (lf 112709673787525) (lf 1035922479140667420) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686309) (lf 8412634130898297126964) (lf 11879686309) (lf 11879686309)) (node (lf 101553901350691461298454544) (lf 9371954915616207143002) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023651)) (node (node (lf 117110136283269) (lf 1144030862041055260) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148056213) (lf 9371864823832450269238) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882133) (lf 891787499989942280) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 2617548835) (lf 954855485617012776) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 954875276826345544) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 7231979450987862016036) (lf 122610245099679) (lf 122610245099679)) (lf 3391821)) (node (node (lf 2751782949) (lf 7822239236948668891180) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 8634085144969901506636) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008761233574) (lf 999907976310145094) (lf 127008761233574) (lf 127008761233574)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 1035930175722176523) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 8412670155297269645356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173398221003) (lf 9371927890719907987540) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66528037642313)) (node (node (lf 1187857) (lf 954863182198259740) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150548929844295155764) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (lf 16712130775)) (node (node (lf 1269787) (lf 1053967664244621340) (lf 1269787) (lf 1269787)) (node (lf 1405189058061565992) (lf 8855419040162426601526) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6376087627) (lf 666609717644263436) (lf 6376087627) (lf 6376087627)) (lf 3195179)) (node (node (lf 88255274414891845003001860) (lf 9150539916047970631720) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1053959967663112264) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976446263456) (lf 972870984980430890) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 1053968763756265483) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 7527091336166825705524) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713499443340) (lf 9150639019429028773972) (lf 112713499443340) (lf 112713499443340)) (lf 15772237994)) (node (node (lf 14026940553) (lf 1116994970222805020) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833321) (lf 9371972909123995729972) (lf 132503030833321) (lf 132503030833321)) (node (lf 118761551708356) (lf 9372026982006338224234) (lf 118761551708356) (lf 118761551708356)) (lf 2089087)) (node (node (lf 15944730714125) (lf 8264916056523206393896) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 9150639002936354357302) (lf 1532077) (lf 1532077)) (node (lf 794701) (lf 891789699013197836) (lf 794701) (lf 794701)) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 8634085125178692206632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768226848774) (lf 1080990361923141704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 8191246185913173721150) (lf 15772442819) (lf 15772442819)) (lf 3457387))) (node (node (node (lf 9740205152082650513412) (lf 1035920280117379100) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 981883680853655604) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 9150611998930776129622) (lf 14966972619) (lf 14966972619)) (lf 62129454063665)) (node (node (lf 1220629) (lf 1053954470104891420) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 954863182198407222) (lf 12282388643) (lf 12282388643)) (node (lf 14564384967) (lf 7305766411889671651336) (lf 14564384967) (lf 14564384967)) (lf 3350935)) (node (node (lf 14966579355) (lf 7527091329569755938856) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 8265123232001670463546) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658223678075989245982) (lf 7305631313796454940698) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 127005338443943) (lf 810742495758942252) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 9150539935839179931724) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 891820485338775620) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 112159850864772) (lf 819754091852234780) (lf 112159850864772) (lf 112159850864772)) (node (lf 792728653582860428) (lf 9371864822732938641460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 9371981937213971415130) (lf 132506252353741) (lf 132506252353741)) (lf 1859763)) (node (node (lf 1761427) (lf 1080981565829988380) (lf 1761427) (lf 1761427)) (node (lf 12819292339) (lf 8412670160794827784246) (lf 12819292339) (lf 12819292339)) (node (lf 53332287332425) (lf 972852293282758664) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 11476967587) (lf 1035920280117641256) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1026932871938015304) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 90167336304676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293521)) (node (node (lf 57727649128487) (lf 9371765739143089799212) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 118754638626904) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 1035940071326973963) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 9371900847131911159852) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 8855446078252865290324) (lf 44535388921925) (lf 44535388921925)) (lf 108807456308923179341512744)) (node (node (lf 2214731785) (lf 1026920777309929500) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 8486484157588052852788) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 85232590831888008332066826) (lf 1053968763756265500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8634085132875273601078) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 125905424130211) (lf 8412679160297501147176) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311429) (lf 1008926169741606984) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709555343520) (lf 882802290967740464) (lf 123709555343520) (lf 123709555343520)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 1117021358502264843) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 8264961099116549947444) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 9372062998708729348180) (lf 5436465223) (lf 5436465223)) (lf 69826572574827)) (node (node (lf 7674638256168252833928) (lf 117653516124188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080961229026328744) (lf 8855491096656953032756) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 5682227753418909384712) (lf 1761367) (lf 1761367)) (lf 1720444884563509310)) (node (node (lf 2214846491) (lf 810740296735686696) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 630813) (lf 6125012668180596998164) (lf 630813) (lf 630813)) (lf 3359035)) (node (node (lf 8412526040113757855876) (lf 8634103139577201721384) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1117021358502264904) (lf 127008023109831) (lf 127008023109831)) (node (lf 55531981545509) (lf 7969930293024530235454) (lf 55531981545509) (lf 55531981545509)) (lf 3260783))) (node (node (node (lf 92368641532036) (lf 1144006672784883740) (lf 92368641532036) (lf 92368641532036)) (node (lf 1351104630041640972) (lf 1053941275965325364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 9150666042126304673878) (lf 53331750395977) (lf 53331750395977)) (lf 1974480)) (node (node (lf 46732801122309) (lf 963886874261880860) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 1026920777310076982) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 855758702970912776) (lf 135804653068487) (lf 135804653068487)) (lf 3211529)) (node (node (lf 1318945) (lf 8412535045109425029160) (lf 1318945) (lf 1318945)) (node (lf 1144019320927797406) (lf 9150611983537613340730) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195679) (lf 792721502327144480) (lf 123710025195679) (lf 123710025195679)) (lf 3342663)) (node (node (lf 127005875364007) (lf 8043591158634331406380) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 9150548943038434689100) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 972885278631592004) (lf 61029808136231) (lf 61029808136231)) (lf 3375481))) (node (node (node (lf 385041) (lf 963869282075574300) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8412670159695316156468) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 8486529217773582450784) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523817079)) (node (node (lf 117659959279762) (lf 1035947767908483100) (lf 117659959279762) (lf 117659959279762)) (node (lf 16577388711) (lf 9150539923744552026166) (lf 16577388711) (lf 16577388711)) (node (lf 123709622509781) (lf 5903624713299868942348) (lf 123709622509781) (lf 123709622509781)) (lf 3277083)) (node (node (lf 12013854883) (lf 8265060171711282511912) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 981901273039798344) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 7305766428382346068006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359063)) (node (node (lf 3288670245) (lf 918828887084433452) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 8043744303011894837332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528037642343) (lf 126450682527755)))) (node (node (node (node (lf 106663500726404) (lf 1035945568885194763) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 8855464092651374805076) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 61030076604459)) (node (node (lf 5436088337) (lf 1116992771199516700) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 8412724202890844700724) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933445) (lf 9371999957110039068772) (lf 5704933445) (lf 5704933445)) (lf 9372063017957162926262)) (node (node (lf 120409073868947) (lf 1080992560946429980) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 8486529194683838267446) (lf 12819325083) (lf 12819325083)) (node (lf 122060489179290) (lf 738667311682322444) (lf 122060489179290) (lf 122060489179290)) (lf 3522861)) (node (node (lf 125905692598437) (lf 9371909852132142661672) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 1035951066443415624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181492323) (lf 96764406071344) (lf 7181492323) (lf 7181492323)) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 810740295393411100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199746654370) (lf 8855256909476329340980) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731147) (lf 9150566962934502342742) (lf 7449731147) (lf 7449731147)) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 126450682888220) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9372062981116543303732) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 5903651732698609958920) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 17114775742)) (node (node (lf 6375596059) (lf 8264952085320225423400) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 9371864826031473524794) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 7231844334202947633172) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 8855473075661373751336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126458200178887) (lf 1144050653250650184) (lf 126458200178887) (lf 126458200178887)) (node (lf 1603336999258325028) (lf 8191327250706466537534) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473))) (node (node (node (lf 614411) (lf 918828887084204060) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843385361) (lf 8486511200076538052698) (lf 62127843385361) (lf 62127843385361)) (lf 16174940336)) (node (node (lf 117110136283283) (lf 1035944469373550620) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072917) (lf 7822338321638029361206) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 7969876220142187741192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 15100813471) (lf 9371765736944066543656) (lf 15100813471) (lf 15100813471)) (node (lf 4228259873) (lf 8855491099955487916090) (lf 4228259873) (lf 4228259873)) (node (lf 140202833862863) (lf 6494001601647080685604) (lf 140202833862863) (lf 140202833862863)) (lf 3195211)) (node (node (lf 1035927981531660455) (lf 8633886968994110799916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166948361) (lf 9150566957436944203852) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 936857581124190278) (lf 127008828350631) (lf 127008828350631)) (lf 3473785))) (node (node (node (lf 81605370723245044590002182) (lf 1035926877187244060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 9371972933313251541088) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523800679)) (node (node (lf 1319049) (lf 1144034160575987740) (lf 1319049) (lf 1319049)) (node (lf 8120623157) (lf 8486466144289054965814) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 6493920523659648335884) (lf 15101272279) (lf 15101272279)) (lf 3211553)) (node (node (lf 8338730055520019054755) (lf 9150503887250951602216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1053958868151468104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 91266847932454) (lf 53332689952801) (lf 53332689952801)) (lf 3539291)) (node (node (lf 7046766629) (lf 8043699245025388494892) (lf 7046766629) (lf 7046766629)) (node (lf 120410282221763) (lf 8634040113371674230868) (lf 120410282221763) (lf 120410282221763)) (lf 66527500754985) (lf 1080956277062172679))))))
set_option maxRecDepth 524288 in
private def p28841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a361758311069d3a1636c80509ce70dcc1b886729c671b6402449c98d2a219e2ad86bc8fd739dc36d80488fcf02cc23c47e5806a3b8a3f1ce8d07551f760218e728fab010c43346c7808a1b1a114c05d04511f4e21c8eb08fa3017c75a47cf80be3b223e5c44513911f1e0228e988f7b10dc75c47bb84f63a123dcc3e51c650136020804c80930104024404f8082013a025c041009501460208050822b016c08a41bd808606f2115c05d0455045e02d81168233016c08c43ad808a0eb21d5c0450755018e02c806287e7017c1f943b1808a0ec21d7c045075d070602181c0838b010c0e241bf808606fa0e1c04303850fc602f83f087eb017c1fa406580b20192116c05d04590fde02f83f68f671f743e7479d8fba1e723acc7dd0eb11e463ee87908ecf1f9c3b347198fce1c6237dc7e70df51e8e3ea87a28de71f5437947898fc63aca3aec7e30f651d2e3f1875c8e931d2c3a4473f8e961cfa399c74b0e651c7e3a5871e8eeb1e243ba475b8f121d6a3d7c7c70f5d1e7e3e3879e8f271f1c3c946cd8fd61b323d4c7eb0f511e663f587988e871d0c3de47a78e861e9a3c3c7430f0d1dc63a187708f0b1e143dd47a58f0a1e923c1c7b90f051cd63dc87348e031f9438046658fa619923c0c7d10cc91b363e586648a731e0429c40118d9a0042738c0431ce113e634784f89c5b0dd47164ee7815201b2772c5af003d1c763e3871c9dc70294136806c9dc3006c1dd4edf829215da2b9c5730aea3b7624885209db702cc23d47658e861d9276cc0bf003d38860178e2093af275c1848a1c9daf05140464ec182da06c2376c0431d8101fe376807e9dab02d4769c44901193b4605a8ecf88960232444c33b11113b3632684629d971d3436a4ec986d63ad2433c86700fd39c613d8e709d8f02d47614ec58e9e1d7e3f2875e9d870a1c0464ec185da0712373c04100fe1b9c3f186d5009a001473942b1856202324e4c6b10a9d270e4df89c30c76272275fc28901193af622585769d7718d45dc4eb980820f3c1d546eb8dd601fa75bc76908c51bae37586d900991bc6378807e9d6b187c1fb46c980821b22759c6e700fd39ce73981be8f9b1f9c3e686649d6315fc23342bb8c8e0aea433c86703851d063dc87408e271e143894eaf82a20be23abc7430ead3ab60b781ac8dd31ba403f4eab81020ad2114c31304513aa614583549d4f01741144ea585120ad2751c7ed0e731f9c39c4e8b8e261e143724269814e09a474546cb8d961dc2734c28903b11fce1448e688ef71f9c3bd47db8fba1f6a377c6ef00fd1de63bc87890fe51dce3f387729d43073417c473783a20be2369c6d30e6d3a7e237865c9d3b1a042a086b69d370b0c19f83169cd7029473547e98fd61fa472b470381461c0a73ec0811cd51c3e115807f1cfa1c3a74cc16b0bae0712383c7d50e0d1b663ea86d89d2f1fac39b47238e1e1c8c15246df8fca1b7a737ce6f05493a56703878c9d2716f473cc6651cf21e32748c0a91d1700d40364e8580ba010c0b58e8b04561c14741c7e50e1d219e74287068e17010c7454703805601b2367c86710fe062448646cb80fe1b3c37846c78e061c2c36386cb0daa1d5474147518dd601fa364c07f0dce1bac36386c90daa1d44741ce8300993a3e3ea87509d1b1c2c3c287549d1705ac0df4e89804602447364e19805e3862391c7e50e453a1e223808c9d0b1f5437547278d961c9a741c007075539b6024807f1cda1b5237bc7b90ded39ee73d87029d031f8c38146f58fca1bd23a6c7e30e9939fe03f86f51cfb1f9437446fd8dfa057273dc7e30da939e63f587ca9cef1b2c3854e758fda1eae3f387aa9ce71c2c03f86cb0ddd06de1478242835f06bc00a81b69ce305ac0de4e6f80fe1c84736c7e30dcd39ae019806c9cd305b40ec4e67852239960b681da8f8b1fc432986d18da21f12731c6770d6a382670486a49cc3005c00e81ac9cbf00c470c4e5d88a610a272dc4510aed0d4e228858c86a30d4c043835089f313e43554e5982ee05e43394e578cee1ada396c7e70e593956201842c897b1a141d484bc9ca705541aa808b0ae9394634886aa93b70c244ed47459c5e007a369c6d30e89393e01a81b09c9b1a0c35b4de389d20ea46f147cf8f9e1992725c4730cb9392634586be9c8f1a343544e4581620ad23bbc7eb0eed1cbe3ee872e9c87006400d85b29c830a3c11f4e3f851a090271ec393085138ee201842888ff1acc32887e90fd61efa23bc477010a11fa130c16f04c208fa70fc3751c3d38e62268375082538de71b8ceb079a339271bce3319da0f446714e35854a1c0c3f187209c670f8c1e58ce69c630eec34c83b89c5f05c40b986729c5b11341dc4e2b889e104a714c0c30935389e34586aa9c4b021c0b14e238d1a1aaa710c0ad0422015a70fc44d081538760d185cc9c2b0dbc70a4e1b889215c61b683ba8adb15c4044856c9c3302bc02b4e1788920eea70ac4211c27111c2054e1188920ee2707c1ab0336007a706c175047d382e3ec878f8fce1e3a704c7d71c0f1fac3f44e058a121aaa701c66d0cd2178a700ce01182e139c6234e0189d613c46004dff891a123c00f4dfd853a19526fdc2c3066e0c526fcc175051a0782568cdf915a213d457e4df989d613b456a4df786060c344ad4df5853a094a6f9c45908ba2fa21f5c3a907d5) (ReplayFast.packedGroup 6 0x3b1621e836b07623b141fb4fa9887e0dac2eb83b09f4f175c1d74fa5901a104a7d1c28102821d427d0c57b0a993e7e0a6832902413e7633f86b49f3702c40a3808c9f3302c40a4808c84b70a1c12d8f9782de08fa7cacf95199607c46b94f95840a07ac1018cc69f2718243018bae9f0717dc2fe85f117511fa63f487d69edf124c26b83790ce53da62ce85be8833106420b8d029ecf194c36887de80231d940084f5f816602946844f31886e0f3c79883ae82d3187c0b44ea7879e0eba745c24d00c63a2c7534f5d851e02327adc03d003d3d4e2d58f518d3619ca7a6c4430ba20eaa7a4c08b010a076c00a80569d27052c06280f69a63131c41ac451077d107e226841e857b0534194828f069d0ade15e8083056d20ce23d859290631424356482f8b3616f2415c6390d69209e2ed88238f321e3240fc59b1d25206e34886a8901b124428e47f7817e04821d2c6370d6904ce3fb8133106614d429888271036140c1d24809891612ba20fc37507750e961d2841f0cd212bc7b748038cd21aaa1d2c13310660e94401833110120bec355869110191c6e2dd86fb8f221eb21d2c6fb1ece3dbc1c080cf072620ac7a9805900ba062412b871b0e5e1e4417086630b7d0e6e1cd80170749205e01b842510270dbc1ce46a78d4e1df633385c68df71bec7b7477b871216ea3b3c68f0d551bee2588669083f04cc3558832826704cc7ae881b083e13842588489102613b440f4661891612c220fcf5b1056107c3ec877d106a19dc37d451388063c8220fcf5b10561eac20f8f45105d107e7af841f1e9a209c39c87f70a6e14d47b48817103638ec2018395085a3d2403680a70cb9107e7ad882b1062180c3bd878f0266016420f88270a5a206c7c984b3070214bc2dd88170b32204c22e862b084a1084698441f906204cc28988171f061dec3b3805f00b23e4c25983811ea2107a289cf5b105620c4301877b0f1e04cc3be883500b6017c7ae881b1f2612cc258838109ee16ec40f85990cc2144c7c588229f271df441a805b00be120424584891046207c289c5450a253d6e0998f5b102e1fdc295853510463e2440d4f91891612ca7c7c33906313e362d18f8b880618aa7c4c48b072612ca7c3c1a305d13e1629d86b29f0714cc40d4f818cda171c2e2803d06e20e727bfc197003d3df624484b09ef30b14174413382663dbe40d8f5d8a6a1fda38cc4030a4104ce7ae882309161fdc2988537104e205c099882b0726163e28284ae826704cc7ae882309161df441a86770b1e12bc27086fb9ede1a922c7c7f70a6e205c298882702663d74411877d106a19dc25688130c121a94276881f0aa23c84210825581f2163a099c7f70a6e205c7ae88230916033c02d805f00b201743ec87d70df61c6439c87ab1c0e04cc7a4880304ae09540c08f79080620bc7a28627105616647bdc3930b953de67ae88230efa20d433b851b0a760d7c35b4f7788de165a7bac53b0a39189631b86249ee7168c3154f718806146a7b7c60910253db600f85a70b893d962d3801e9ec30a3c1aa4f43870216ea407c5a70b4a007a3bfc48b0a351df67a688270efa208c2aa8f610efe1cfc02d805d1eda147436183350632203a3becf4310623d843bf873f0efa1c7402c805d1eca3d2602d805d065e0cc47a44f439e9a209c7a1855f0ac23d843be871d00b20174294881708de197414a82b104aa200a158c2a905613db633486bc9ed714142c64f6988de14dc40b415782ae164a7b0cf4d104e3d847a14f679eb6205a7b2c8031ec70a7412a4f6180b6017c29d85550ab6208c40f84870a253d7e4118f5d8a561fda7adc5370fed3d0e7a186bc9eb31c7c12b4f57870210a27aac669029a1b027a9c0e51011203e18f880e9ea311644094f4f846e18b27a6c5310fed3d2e2d185c69e93203c4048f4785820c6a7a2c05f00ba3cfa3edc7db0f593d0e34588330d2e0c0c4064f41889611d40464f3f8b3a189a79ec0430eaa3a3c73b8751001206fa79dc0a501193ce63cf878080df00dc037434186260d0279bc40f08260dbc2184f3586d60f54799c3ab1e633b2c0264f2f829202cc7674f2d804e026410383e100993cae2d4862a9e53009c1e483ab1d96012a2b1c5630922146a793c14b018a0482792c6490ba218fa791c0cb058e0482790c4910aa2146a391c0f7099604320a1c0bf024b050c09040cd82420494066851a82d3092c0b487229e3f12dc2a64ee58b623b9278ec5b30ce53c6e14582b89e331a5c35e4f1786f20ddc3394e7b9cf606fa78ac489095d3c4e22883c09e2305440464f0f8d2a156c3604f0d8dba1dc42334f0b8b461712746c27b02d6017402187510dde1c1c3898e8c9e130ad404584789e0f143408c4f0582aa0d3a781c28b02aa3b42780c0bd01ed1bfe01e839c8dbf173c1dd415d82ba019436f86fe9dff00bc02b4efd9ce60e8277dc36d07713be613a85d30c9618fa379c4511df11b862d1863081b3018c06c86f30dc13be626c83be9def11441dc4ef585820c52779c4d907713bc622484789ddf0db426383b89ddb00741cf4eeb87ca0142774ce2f036138d613a85d30c9638d40df46fd8f121bf275bc7891d6d3b8e1b683c09d1b06f4746822c9d9338bc0da4eb99cf639c275ac6d900993ace052806c9d630d9c1d54e998d2a1af2391c2730e4608aa051c0a300ad)) (q (ReplayFast.packedGroup 6 0x141c25750c18286164285fc30315ad42f60a68354a1770c1c4e3493b861a24ea590c303164142e6249801ea16f1a0c19d86b494630c0c51850b5860628d2859c37d082542b61a290aca1630ac432e50af8d32137a27ec4fd0d1e137a856c6970d8942ae0f385daa1531a4c2f650a786fa0dbc2e250a58d360be2851c4f109e62e82850c5f71fc5427e30786a4a13b18e42fb8e62a1370cec51e4a37860628da84cc6030ca5158e2b18412a12f1eac84ac7c10ca1379e2a28de6a12719fc31c86b2a12342446164de78752379a848c6391849423e31b863b175d320e31b863b1905423631b863b184d2dd627584f516e9378e48d88c31bc623c2845c01f05aa125624a8672a0fb1a2c35e4e378b3a41f47ef47b99c6e1ee2844c3091831421e2a28c44a10b00f41d04eb781423ada841c3070612271241fc30d107d42062378f36a0ff0ce435a507d8df6189a83dc635185541e612e865ca0ef0ea42ec50758f5a189a839c33916ad2a467ec86a50cf62a425d6cbad176941c61dc85eca0df18dc731506d89ca2eda835c2fb164541a6312863720cf1ebc3f886b494730c0c51c5065872e418e0d485caa0c30c24650505f8612329282ec2bf0f661eb282dc30d128d416631c8f9ca0af1f6c7f150559186180c4605053910a4146181886ea09f05d41468246a09b13bc27884e31725403e1818a3c947f28fc1818abc9bc718ec6f14a4386122482516c3031485209e516830314b508ae139822a800709dc001472382a61c8a0aec5ef104d024e049815ca01719fc8074fa380863e8a7d0c4391f413cc604d8f30868309f41a04f2588863c9271ac1ef1c693aee2298eba8d970f543655009a012402a745c13f1d153e9e2218fa69f2717c47c94f9b85163e6a114c27d04511f4e04f87d28fa310fc3e847cf887a1f3a3e5c1410f951f1e13f87c6a04310d4810501b829e406a12fc0a704bd412e2f7882ea0330cec72640a3851e4062015c02b014538361468e0ca093103c206848b06de12ca823c5d70d8d3d667a281891eb13d1e02d805d1e8d3bbe2288eeea08b062412b4f599eb21ec2821c2cd05f13cce14481de83bb05b40ee41c19e6607023f5c7eb03851fce10587f29e033c0408646c79e661b1a820c16703ce06f20e2c16b038940fe2b2880ca07b00e4074503b8612221a81cc6850cf61a046555037816a02c42ca50338c0a40ca803c6050bf2183c64b4ebb879e40525d9cbad1d762eca5d6c6390c6e2eb27ffc69b0b42178a2fdc5fb0bee18444b745fb92e617ec5d84e379ffe38da3dccfff19da1ee46774fffa00e3ffa81ad033175618444b650338c26183c4dd50318bde18143018bb09f072eac7c18ba49cb7134472d502f8b823f34329502d82de06c2815c48b0a3940a60a787f6a04f19cc73990258b5a007a704c6771c121aca811c36d1c2140861b4841707e138fe0ba8e3e9e330a0417687d490cb025c024485986aa3c641a7483d8b5e10043154183907a060c42c818710c9060e0c1818510f920f641e884d031220fa80fc16d03c1209e2cd882f0c72209a12fc25f203b00dc03647158bae1c520aec02902b940060b39000a03714640915019863a098280bc49b0ce5405680a83db07c2377a80acdcb07ce373a0aec13102b9404e2e28e578cda12ca365c3cd1cad11963658464a02308946fd500f8c721762806c3d107ba336a805d00b1b9a0fa46e7500b87be0f846f0500987920f541e98dd6a00f0f4c1e783d51bd540160b587dc8e1709ec385500399ce0f14670500183ca3fc27ffcfff07ca0f9c6f04fff9bba0fa46ef4e57878e33726a7c6af096e15d268ec5a10b8d345e3af87048bd7166c2dd45e78bd6199c2f34cbf997e353c0978d1c997f04c40958d16997b19dc3594cbb8672395a65cc36b07e132de65b8cbd196a04b465d4cb7996e32e40978cbe996f04c40958cb69ffb06242e04f33801e00147994ffb890612f2794c3671e513fe63a487f49fef1a2c3544ff58b4217a27f9c1b3066206c27f8c2750fb91b1e36381be9fdf19b4338817e9f7f091c197824091db23b427589009d6b059c38ac283037d1be675a876c8dc70dbc20541158d2e1afa031ce5903b1000e189824d00c60454001800d0e29018e37c86f70e261b8c114800500c53a2e28881188e2b09cc745456389260a8e1be8672838b09ec0e2429f80760e7a14dc0c909aa03da14cc3fb0ac508ae02285d700be187c0b5822b0fba06fc3dd870d053e1d0c31f422b853208ac38a8e830e861ba4151863e85330a6c14c8fbf0c7d3fa64e48fe89f6713dc7e080f91f653fb67f685270a56238a7f6cc0b0a6a23ea7f4c67b0cea3fa461e8feb8aaa1af27f4c67b0a5623ba7f3c30915193f9634986bc9fc719e43524fe18d3a19ca7efc3891fbb16742dd4fdb8c4239d43594fd98cee1a927ebc403085d204e2e385c5007a204a7eac69d09bd3f4e31b871b8b3a1c6c3104fd18c6a167c3104fcf8a0a19827e6c7910f853f2e28386aa9cf739ec0264fc98d261afa7e3c4590ca13f1627e87669f87381c35a47318f261cc27e0c4f71ef93efe3c286ee9f7b34ac1278d689f7716742de4fb989123ede27d84b08047008c0244fb58f5e1cf279ac43d1e693ece2ad85909f631a3c28086aa9f5f0a340ba81da9f5b0a240b6820b03b505ee0bd817d0ce53eae02e82730ddd) (ReplayFast.packedGroup 6 0x21e280ccb150a4a2c2a7bfce0b0d493db60ea85ec9bc70cbc6f14dcb87c60f741e88dca988715146214de3a26e164c8aa91348e5f1cbc3c882e122a616fa3d6c7ad0f3a176214fc48b053d085e10b91110646085c1c9848b09660ffc87480e31ed92f162d381970b8d2a9e2d085c4842f0c8c245851d21d20cbc10b8bc522b22a9c8a48f6b1212406425783951db20b4c17d889f01e638b47bf8927228e378a80cc3ed09163dac48488c307fe21ac0c4859d21d2456c31087ad0f5e1e443f885bd0be6246c7f29019124d456e7bf89270c76246c18382fb10aa456c44f501989f623c42a09019113e0b3434d86730b5a457600f839501c612ca8a4d15722992a9e191832f042e122c28e8bc522b214c45538f6b143e06242988ba307fe1674245851d21d20fb48b087ad0c4245747bf84af22920e5476c82d305f6409c34d8b1aa2c316743c882fb0b7a3da458d85f307020b3464284b30d3619cc2d6915f81c6007a8aec5311efe324c31d8c85060e0bec4d98b1b22b713ec0e88e2d0bcd456648985370a622fb47b58c7c97d30bec4f64bc5978a3dac8a84bc5910a2a9e8ab8be8842f0cbc184821693b31a6433942178646122c28e811d21d2456c1ff89d910fa21c43048bc5110e456455384f5042d4566245851d10e221f45e288870c120ffc08e90e909c2085a5e2d0ad20a1085e43e859d07da3f6482b83030fb221fc437878f059a1a6c2de85bb0ce606040c183810b5a0744259801f0bce00b4019821708620aac76a49d98646122c28e915b0a6245644ec8aa78646122c86a84af072a163424584af0702167428e90e907da294476c860905a63f743c687930f521f7c3108f7f154e2f147ec902709da1a6454249d987f61414245851d023a2764528860922ba2a9c8568a36a2bb13842ce8fd90fb21e3c2de85bb030206141c0893f0966042410e821905663afa8add15714c90a7e257866106de0a7a8acca9f1ed711bc7b55157a2aa103400e80170a0a3b628aac4471ed5454e1c080cf09654546552914f8a6222128a6cbe911a614bc4844be98a6e14c45f4514ba21a246a8a4cc93221a32125f1cbe30a5e14c44654be397c614dc48051478d36409a5f5d14717d614dc48551478a5e14c446a4a65a28e299429b887aa28f14bc2988872a28b299c29b887ca27b122c01e9081807212ca191c32f227a0c8c84088d89ceb14ac5394c078c76443473a8f9c91b32364292852b11b52366603853111b1450e2948bcea2830b341955057a21a17c482b513f890630fa479c53511e523e629288f8a27b14d4191832f210223ce293852d11e544de2239136a26b104c89a8f36a27718ec33f86b2a21307448845139860e269a4a5c30d129542068839081226f11bc2075081a20e103c2c991070826420489ac0171d6544ce3d2875486473dfc1914349823a0d2428e91318cd21b02897c52d112944ae184889ea2531e643eb4f7f8d861af4334831f0a390c8e191912910ea3dfc17d86a90d22223a7bfd129064621d418488e486470c8c88f8f7ea113167c31d90769eff44a4191912b21d242241ff8a75060e0bec40d89511efe3d92896c53118313d962e685c7072e3d92895c323223e44a419783ed2256422453a8531182a304450681890b3a2de489785bd0be644b2897c5310f1a1ea4886912d9c8e304a844d12914ea14c48444a758a6229d2895c531183544a6191911f225614d4896852d225144b689585350a5a0c24484512b864614d4893846f0b1a04042c94f7f834a3dfa7eac4911fa944a617d881b1129449e296887aa24b11bc2c9512388de1632890c6710655447e2378656a23b0acc88dc2ab0119445e34d86a8a0bb18247ef4bc5954e18ec5504323864642b45e2905d111e0bec43a505d86462f1482e90ad0a6e0bec56f4bc78a6e2f1a82ecbc514bf14dc52f4bc5864614d427e90ad0a660bec44648c98a66232a27ec53310e50c8e46484fd10ea231429788db21c60c2419188e489fb23245e2853714be438c1848bcf0647441c206837b06fa13f428e83230ce61a4474948c98a6614d44399111119214d429988d5119e438c1f688cb0b3a0c244699107081a0dec1be84fd0a3a231c19184830d0219cc348868d111a417488b5119806a01ca88bc8d5221a2332151c37b05454456087851ca227139c2788c42a223429c887d107081944362cf863b0c41442e05a82b4a2131a6c8215107888e195a882c39d0b95440e4648bc5118a14bc46d4bc58a6214dc5e248c98a6614b429a88c8a1c3239429b8bce946328c48708a7e94630c2451851018e620b82829d05321ff0c2486e50fd85f62c6a87dc5f11fc5437e18490dea1f3435c44250f7861220fa87acc8b06122a8a879c37d0b6543c6229858ca1df0bec57250ed860e25fa49cc30d127143ae223865ca1d3126408f851ca1cf111c2064b8f89ce13cc5c750e5859a3d4a84dd09b1575438e1ba844d0819438617d8af6a1bf0c1c4d950dd85f6227a86dc2fb162143664a48301148123ae27388eaa1af0c1c42a50d58842111c257848d0916104a869c44708f943460428412a19f18542fe89b4a143111c2c64de78c76379a3edcfd10fb64282866c6030c122962865c413088e10c2835c30920d53b6625784b106de3b6261cc541187143263018605176d431e1b790c2a18b1eb43c88fdca187))) (q (q (ReplayFast.packedGroup 6 0x40e486c5249861a485a876d0ed14d9491e1628f52a48b48d432e4253844a094a90fc5511019103e207922d243d43ae91690eaa4870ea462d5241872212342594f098cae3c2432c44958d32125291cce0d247148fe18089ec93c70cec19c89e29fc348047f0523d889615d291dc6690bc948e62f391e91c5948de14382429fc312447f05179a3d245e2916c08b245948d6143862ca4670a1c11f518b8102462a755c0871d5548c6906922f85160ad2784c0b51e1148b604282b4a31f05bc12241718cde05c48c7522b86de007a882c015003a4412914c37b0815489e28284b4a43b19b42e54c49989213d490e51cb8102472a8f0d03923c12fe65fc85209ff71ddc7fd522588a20eea905d20b1455488e5b28337166d48861ff842892bf0c34181895e99cb0f1c672513fa2fe1482242c485227e303290fd0eb081d48765678ad509e22b7290dc69b240219ca90cc30712e5485e1848936a42b1ea43115213860e267249dc3091275484619c8b48a41f0324339520d810602041aa520b996208945b244c18982132471752098d3a1252903c309125148162828596a4070b24165801ea4030b3c168801ea3ff112c32d46b98d661ae433f833916b524f6184893ca1bf437c17c51fd8a8230fa18cc3390d6e3a8c18c50df851e05441aa493fa1be24fa4a5c94b06120c1c4e551fb890e151425e51f98ce20be2277c4ef15ed42de5a88dfb16213e5685b8f950d6945d68ba86a4a3ef11641f551f586720c528f9c98f060e29fa8f8c33b1f2b0ce45654cc59f2a082410281f31989030606080c30ce51a0e33b86829297252c55f51ef8bf625c45d785ff177524fe552830d127d47b619c9058a1b319e4629495d926a257486c4935861224d28f5c4970819273e18489ce9e6f2a342768a5897ff0e245dd43f9885a3cdc1fc8e2a971f2e3c5bf84ed17fd2e1e8f584f309ce2e1a8f5cbf709da2dda8f4c6990bc9479e33b867b18b12cd633b867d166947960e48feea3bf087c8ef51e388da15da401c8030961478633f8c50a3bf0fb43135083a1062ae20c3c189030e24ca8eec36d077946fe8df8abca3b7167431051d98be632a28ebc6090c16180c4b851d586060c2451e51d3868a04528e8c30914f92c3e1818b0e9ecf18dc7b38fd8a38f0c0c57a438b8716471a8e7c4530c0a195283bc63520ed47365148189157942563c79094a333466412c46838d021a0c58251cb810a15da8a1d1cb0a4e450a8e5cc0d0a662f7a8e4ce792095471e1c48b72a38b0d1c35f4485890a121c601446988e211a40464e4f82de393a8e1c4eb17f528e61848a38a3830ffc00f5101831244047b451bf8c0a296a8dec6990ce640962d590249897139c62551bba2a6007a8dcca8509da29428dbc38d09651de601e839f003a06c225fc779097d282627584f1141146d60ca81a1003d25561818954a3670c0c4a84a2d861228b28d8c309150146be55f82fb166d46b61848a9e94ef0c2453b519ba33637d287ed0fd154942d618490b4a3573f948d4c659234f3c0c32b50efa1de29b28d2d0db15394316862919ca347028432682791cdd46863528e0b1f753f0e7e187bea303167424186cd0f1a1cac7b484a505c1320e641918119211ece15f86890f653fe67fc8362987b14fc2a08c3ca33f141c2585067a0ce46762ce8622a3373eec8ccc71f0f2d465e2b483fb0a3d465600e849aa32717cc41751919e2e0f028c7c5c5007a06b28c6c0850ae91d1e3688746a317022423c4b1986062c628c4c30d129d461e24986729eaf0fb47ab4b8d8cfe2e328c2c29d0ca5460e3cc87bea30318d4643517f889e10322e4c5a10b9145f600a801d07393d462d08f50a2ef45dc2fe85ff12cd45ee0d285cc926b0c0c1868934a2ef2df430a8988a09b169c0cb85ca89bf38e426f44ef963613bc56e4c4995da13cc56a4c198612257617d895c97f3113c2ba4b7597f241345ba917697f32fe48bd8c4897f32fe460c84ed16f145ee27384f3171145e61dc85e698932e8c2728c48a2ef300c2748b82a2eb19dc33e8679165545ce2758a4ca2e3167c31a8622a2df183c52a516d956e183c52b516b810a15ba16ac2d305aa007a8b4c45d1bf92576183895ca197432c217516786de10328b2c2d30b4e19ca8b1c69b22af0744887c5a10bc91cde34d8736a20f120425750f58c7217dc32850c3861243f2813c1d50bc93dae2a286b29bc70df42e24c9b9ffa3f346fe4bb5803e0b4c8134ba78752402a521c5310a5e233a208c36f08210c8e19186030c1e2e9a191cc9b0c122ed210bc3231486378c10b49df865e277a47cc53111f1290e1918217091614747b59156842f290c861821714ca2f9c29882fb1036226a551c8810a622a8a861ca430646141c86a865697cf2f9c29b89049487085c87a90c30a62290a863c2ab0425430e2988880842f430c19190c7042d30e629f8c38a18f441c209837b218d430e19182170916431c8878323042e430c8b0c4210cad456e3488fcaa187122c86151118512196210bc323042e378c88851598cd61af28aac59f192d198e33182e0a2a71a6c2d68672a223444410b9136806700cc053806ca293151429f8c48a26f44d4632852b121144d6292853111f93db633686691ed924f6186893ca2230c8c18482171bc621ea549c30315a121ee888887b0a562a4a888c5250a62) (ReplayFast.packedGroup 6 0x31421092771a0633e42dc83dd214147fe324864b1a1233fc1458ed4a0bf10ec04d82030c9a3c340284d45811a47fc35e4bd98566197c057821c96bb14ac5ec4aafa0be2aba4b0c99106722582595cb5d066e2caa592cb25066e2d62562c33b06722b12563c33b06722b1a4fac4cd098619ca4f1c9e313de0cdc4fa44d789a2135c72c41df9a8a077a8f8d1f12445407e1818b249a8b407c10e4417882e351420d8d08882f107420b8d068df3026c37c92a8a65f10dc2c183cb08cd4cb600b83baa657157c35e5329861225023b5c4172552187c3b5875f07e54c9e01d80e8a553105c95453258612250a991c28303ea1b9a6b0c03100ad331e1b783a09983331c6b082091981331e0fe81ff198d4c860af859082e305c40d74ac386720cec561531f8a5a14c4423531d8196048298dcaf9066e2d2a98cd2350cb12e363408b8ca62f0f3c1e18ce09bbb0f646ee45018a1214042b6531590260e6a989c5350a6e2f22988c48913b14c3e335866f0bc548561298225242a1c5a80ac1d1043534ee1ea90149a3304bc68c4cbf997e34ea2dcccf90b72340a986c6930b52178a8e0c48b0966038c97180dd23814c2e0e882af0429395e1c98e571ef54c26304867b26094c1e00d849725631484958851aa60b3dfc7ee4b4f8c1241725a1c8e50a5a2422452c5310a5a2372451c8a50a56149c45148a5914a14d45a148a7914e2d3c29888a4914f14ac29288a698cf23fc2988c66a6070e341ff842ea6030fec2a9851aa0c70e648314c618b4e06647bd48f991f224142958c609d33159474c52ff8bda38b431552fd87fa18aa546ca8d08ba293297dce0b20954be617d8adca4270c249094423884602a4223847a9cf339e42dd52f78daa0122765cecb009d109e213806ea5eb078410952f382be15742c852f188ea4bba4b4c4f312d14bbe0b0859686370b04112831aa5db0e9474a8fba9c93195c7248658a5d705542b7519b844a466a263c4c71c594ba61bd851508254b9e1a29108a5cb122c25892e38a424b86814851aa5bf05ec1204eed802a3bb20d3c1a71a394b761c984aea4bb497400f52db889e3caa96cc6930bc94b5e9009146a0ef17e483b4e49a0fa3c0c72444bf8d0212fc35b505da0ba13cc7bf52d59f8213dc969c03b095d4b4619f82c306294b362d4862c9a2717bc31c867f08fd0a06237842882630bb4140412b826204ac68942818502070a8fcc3ff06fd411e33491f89ae7110c8234d5f88920efa6a6cd4d040a07fc0f98d5e9a9b35340f381f71ae535366b281eb1ac134f628e840a9a37163405985909a2b3454097812b1a35345668a81311a9934ee69d8d049a6f34dc67d4d3b9a8204b469d4d379a6e04b469e4611a59a184496889b90bee26d2968c5f10c0626fa308c5ff0c16184464a52cda59a25cc4dd8605138d4b369668bbb259f183465052cd8c2617ea95ec02525794b2e1038050a58f168c96352c9847618b2963d2351da14b160bd823ea587053419480cca583113c37152bf82f6390295ec1f900914aee040808908f54ae606480f6a2cf111c8b352b787da146a95ac121255b004c95652b385860c5a958c14f02414abe2e192a4a55b006c1cf42d7803a006c16b8e72a557224c294888c851b05d414681d8a54311341ba83c0a143174c75a870d0f4e185a517cf3d07562816005800f0fb9280e1b7917e93fb111432249e58aaa14724e8c5532142146a496c303061228ba17fc92d13fa281c95089d113ee18242fe8a03140a168417f925713c924b64fe8a0725422744185892ca55310d423152a5807a06d2500c1d5035927f63568a010a0e27f2500c6ad0a5a142450052a1a54a4a84503877d14061aa43468a050be627da3bec1a30ef94a86950830313c94a9695089e5125a4a941828a06a54b391c4968a050c0227da950d2a11036281a950d2a125494a9e0d18d1ca54b24b42ff8a050d3624b43548a070c2a27da951c3b50bd14a861628373140618244fb437383462f1470e85c705d20dcc01d80db003d0df6336851d0a420df48bf529f889e102a7e6c6511f9a16ea94ec63920964a6e7e690989e733ce42ec52998b52179294bc43108fa0ff421752958f3e1fc23bec77d0d514a4e82c8e952095425e84b862089bf38ac26f5291807a48aa947cb2905f62ad2766c0a11d991bae02086eaa51b06b41968e40a51702bc767c1551d9d4a26146808c82fb090c11f817d0c554a1e062901aa50b168c31652838a0e389a940c09900993d3e2d48f4ea4ff0b0418b527d87923752939c38124e523ce072850a82bb19fc0ae4341827a0d0246cc8f311b149ee3488e048fc7175c3f18714a4f30f6c013804aa4ef00bc3a252758bce17942d583b8a4e71e3c2e0527180760e72937c68b1c0949b602a808ca4d706042e052698a0a12c2933c2950cb1499614e8362a4c70fec28d50a38aaa164a5bfcb8f0aa2428c5bf84f518291fa63f48fd8a4c318b470685ec99cb402466f8ce519dd497e20f8e17085149769009208a4b70e4c2e25259872e45ea92bc69b03a2179292ac5a507221712861d22b0a41000e04a8002946f430c51b5253873245ea928c5a7032e493e0e4817ea49b0be4925c0f106a9478633b91e0a3fb168c4098f7298931a6c2f444ef989213ba8a4c5a70332171a632d14923fa3192882c5a72209461e34e9186a1b3)) (q (ReplayFast.packedGroup 6 0x3bec68147dd8fba15363c4800525ed13460468f5d04e20a441458cfd19f633fc02e816b200a06fc04c8ff10e1a13443a183e71df2342430f854d1a0d150e14181f508661144224844d0c8634346848d0707ce026c373854308cd4c8e2e883d51d960eba974c62d25d14a2e02b8cb49daf02c476b4463886e00941f38e1f0dba1dc404d8d110c92119c2978462a50f0bc43398e73019237fc24d46178c92343a1b3cd0306ce185a8f4c20f0e4e33fa8d1c2831a21459e1428d10a2673bfc67c50b386b63402850c3e120430eec1b68d02a00b174c688457d9a22193404583b50af93ade3268eb6a0030bcc6804fa785e603dc063920e85eb02d417a4f9f8a4215da7adc61d048d17562ea8d0e9e5b02b40464e35879e0f4c68485871a15118605a8d09016233dc04780850102340c20c927907b61b5436e874b0ee24084230850d0af215fc2b78d0c80fb01f417acf2d1a1101f617a8cb500f201f421980f31c6a1fae1758efb1abe0ee468185cf0d363c5c01382f119f607c43f54ec784ea09ec67f8ec719f90bd607980ff1eb634247948d0105de0bd471a8f171c213d6e0798437086a3414797ce2d1a0d3cb621d8d109e530d7467b4e359c6a3412792c3751c2124be7398f5a8b07343425d82a489af04046854179804a3cd20bbc015003a05e40bb8f2502ea060404280ab015e02b467f826f02ea33f41258d0b1a1233dc2c1801d0772135c2ca8d0f03f624ba792c9f50772021402b4ecd82da08340ed4ec584f2344271ac4431a21387e04d804c8fc705b47f940a18142193c23347b58e4234423d0c3cf079632d40858d0a8c2f174468185b9078e3d3489986168e4b17441b5861f0f9e3b143b084bb1d1e342c7a683d5020632d230dc44f25d104ce02f81331a0e11342f3433d80ba4012115cd0f04560f44152c1031a1508ae687864b1cf6175c221822b013a33dc0858d0b0d46186c3d0874d1d02387a115cd0f0c960a0c22185d71cf638d43da863f0c3a190c0578295145e04d419e8d010e4a0a9468687e308960dac7ae822b1a0d39ee0f78d0e9c6b175c2218e8f0e0e387e1d5800f0e292dfe050828303da0f3c6b9422b99fe33f413d822b196a02646b983c91a061da621091668457111c67f8cfd04f605ac2eb81bf0e1a1d0c22181b9015e343c325864304563404149835f0d62023467b81491a1908ae3ab85d7088608ac686872919ee042c68584bb07a20eba394c09d0276353a115c64b088e09ec0aa822b0e521da467b47298e861d5c221858902161ca41e88d0a83cb079412587ba845709cc0b585d503de06fc38687430eae055402e864b0e42110c11587a31a12341c04e844b19ee162439483c70fce1dbe2108d0289a301d42e981ef0e161c343a184d10c3a187c683876f1c711c962228d4f02764282152c64b0ba607bc13a804302ca0024007800502d633f41478241048e092419482a519ea1c9474786d91e9a01346828cb516fe3434222813f0f452dfe147845102aa4a2c7ae8d09015610ec8d1813719ed134677c8433088610ec222843f1a0a34246868d0709a205ac67e828f1e5e4cca268c3751a1a192c2e981ef04ea06e40df870d0f4e186c7088e17098e13448f48d0b096216a45bf90b29a9f192c2e981ef04ea1e8c02e805b001233f467a8e35037e0ca414782490e1a090c3a1861d0c7d1e8e13a87dd200205ac67c80a319f900062e9800126451dbe0f7813500f61dbc229854d1ebe33dc09b813b1a9d15361ba844d0c96174c0f782751eba33f4385870d1d021d0c36a863f0c3a438c2108d031e5a153465a476f8c96174c03d813504ea34243908d05089a0dd43b78e1f1a021e8c7ae8cfd0e161c343b887431d9a18fc20a861d0819387e0a0813d1a9f343428c8cf48edf0dd4226864b1c3e104c20a861d08c63be43c2876e8f4734243908d05052a196c325827503721e8c67a8137027e33dc68684d9254202ac08081610436388c68586611c02271a3d1c5d300f6146468680c51f3e33f4385870d0ee21d0c23385430c85000600080091cf51b9e02f84350dcd1da609b928719e91ca62eb8fa71a9e190a393cd0f0e4308142e883cd0c9a028421b872107563a3c39347218c9a02841e684370e421c9e3b693348e430d9c681800f000e193413c80a10e420a9412485d1079a10dc36c87070f4601340df8617196a33ec2da80310e4e33e41258cfd1c7e1874792875d0ed24cd2393c20d1d811c862e883cd04f2193405084370e4a1c843948e8f0eba1dc47a683af1e4a190c766846706ca0dac2a0861d082a341c8bf8d0c8db733fc13c864d086e078c05083cf1a1e4cdc36d8727054a09241ad83611a0233dc0a38f288db71d5436d8f4d000e0132794cd7319f60a440b685d10f4a1e1430b86430b6a1abc79483551a060cb49525337808e087299acecd0a5e119a999c36119ed4cc69118cb52553040c68583d11a1d488e1ea8d0e9f4b38840f38cf88afb0a1421d83b9077612dc26c84cf0b9e343468586b10282190c7d087830f6d15366888e111c2e12dc26c84cf0b9e343468584451f4a340414286b10282190c3db87830a9a15f4850c0ff19ed3e966888151015e11247ae8cfd04fe384426c8d0d088a133c6858e170b9e13547188d0f011a0a441458cfb22f233fc0b585a903de06fc38687430c7e187c6838fa521c6) (ReplayFast.packedGroup 6 0x31c68080c519ea027c0f78d0508a211346868d071a2204fc30f8e8c83df091c684817919f602740ac8cfd1a2205ac21980c519ea09fc38a85d70e1a0cf43ab813f03de34341b5844f1a0d091e04e815919fa10cc0bc8cfb018a33d413f8449089634146888d0d0bae04fc19e409d82f233ec0628cf50192026c6848d110892112c2238d051a1a148c68385d70a2208a404e8cb5012e33dc0808d0b07a6499c5cc409d99ea026c68484471a0e112c6868511089234442f380ff19ee027467f8cfb013634242248d050bae2694108858319f108a673d8cff03e23e9465a4159886605e467d80c519ea09fc0ac813f026e343467b8451089603fc6888d051a1232d42eb87a1268505662198085018e34040bc8cfb0086031467a805b04fe1bbc3a88e770f0a3a3c6888159089a111c6828d090bae07bc007871503c639ec67f82290c3a0aec31f422980320c7412341ef88660eac3de83cb054a32d20acc0c519ea016c13f843302f233ec021807f0dee34443a88e8f017200646838159048e0c447458d0d08a234142eb836b26620eaa0accd071a2210cc02d827f00861bc43b287511d1e1bbc3c2861d1ee605642888d0d08a2112c6828d090bae0dac31f83ab08b20fca0acc4330036004c1fb83f506d210541cf8d02822f027c0f781f519fe3cb465a40c7818a33d409e817919f609fc05c8019013e3444063808f0136023468484490896111c6828d0d1a0e175c3588511045212ec68581170f6e1d8c4fe87cf0c3a3efc67e4117813634242258d0d088e341c28880790dee1e0c08b854b02b20d060808cf684533ea43a987ca818f34440628cf5027a05e467d804300b609fc11483410dde01fc3a88e770f063a3c06384b7074e34142eb83b1001e1bb21d3c4b7018a33d409e801b09b2133c6868d0b0d623e8470b8d08818f031467a805b04fe04f40bc8cfb00860d0437787851cee006c1d38d0d018e175c1de8d04818f1ac40bc8cfb04fe00644fe861d1f7e33f40e282eb018d0e9e0bc8cfb0086031467a805b04fe04f41a086ef1cee006c7898d050bae0bb478c90411cf607c467c8cff1c4232d21a0c445088610fc6868d051a0e136495042299a2205e467d8043018a006c2e782290d321a4c34d80c7068210ec2218d091c2234121a0c61d0b9e344467a813d00b609fc377807f0f0a1bdc32286b11a1a4b6c09e80b9013e15dc28683390231031e0628cf502f233ec063827f00323efc67e82ed068108a62e78d11018a33d409e833502f233ec021805b0192031c13f80b90036004c00c86730b5216847df8cfd065605ac18983a7045208b4124861f1a0e18a403f833d0dee078c08c81b10a1a33e471581851a1a1b143588b588c53006c222843b088634342f0cd091a0a136470843a780b609fc05c87111d061bdc3748119088610fc2868d051c72341a1a0c13d066a010c02d821f062607141958ac90e121c1c3a087510c7a0d020bcc0ed0192031c00c81e102f234142ef85e10ce505e600c81e11a22173c0ec80c519ea09fc1d386291f3232d439286c9027e3434227844b1a0e34240bc86da8e4b110c05c801901363424223844b1a0e3434687836b0a220f541d587250e9e33f437a875f1d160fdc1888f5a8d933e6465a8d110886078c2e7805b0d913e661d380ff1fe24bdc67b4629803234440ec809f011a18a465a91e9015e3422314c09f011a023c00c81e11a22110c0ec81e30b9e031467a805b04fe18a4364d2230d9118a604f808d027e04dc6868cf71ebe3e6436d427f84fe3442142d22300a105e668281e103b21fcc2e781e31fe233e465a81791a1d09fe1428d0104fe413c9a382710032027c31481e1261a0d5a314c2851a020bcc9a3427f9a220a146808271013e459c683844d011a413c9a3801b0026006413f827919fa33fc314920903c207642f082ad047e422c7d35209a2ce341c226904f04fe33f4314801b05a248228b3d347268a459c800534587da413c9a3827100323cac0f0504fa68e344413f8cfd209e0a149a25347a34633ea9a2c31d1a014ce635e932f8cce18aa2a1c5d3050607d40df870d0ee21d0c2a151798b5a0a6c34d9026853716b400e8019013e03dc14d83b70d3239648bc5289859e3db48a9528183da4a022c1ccfb02ce341438a870d0eae4a242c189f91a120a94954c09b19f634140b387150e1a1dc407f8cf70c2e4cba944c4430bae4aa41d7404b812e012a933c3a70bcd001e3868e810eae1b541d58007009d3fc610785e693f303fc67b89f91fe233fa4fcc44b015e27e4685858724ce11f24fcc44b06ba341468783d1267233fc68780af1a0a344432589f91cbe3bfc67c81fb06cd27e66878d051a22174467f80af013e02349a29289041a073c67e826f19f2092c4fc53459a0a344467f822b19f54ce607f8cf71fe33c0c9a0435d9fe20ddc00d80ff19ee027c37984d901ee3d4c1ae82ef1a013fc62288ef283d3027c13882791e5a33fa0a2c1e903de33e47108cfe813f3fc40a28f288137026c04f9338a68707c4363534186ba340299fd33719694cf614a82149e0f091c20983111e0d4cee044808108f9026604e8099267333dc07f8cb4a66f03fc9995335888a3442102c20519fd1d4e3c18752898f110c222843f1a0a34342638d0686bf0d7c67f52f786c233fa904d20907713fc60a88d009df3)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce6878133040a04cc687809f015a3afc0a28cfa8267027c0998cfb266e33fc0568ebe826703fc67b835d1a1a04cc680835f06ba34340998d010d6203fc67b813b088a07a404f80ad1d8633f4385833d0e121c3404d87830e86342432189fd0c8e187c23e8d070af23c7c7924133888a343c07f8cf7013e1ca467f828b1e59010e07f8cf7013e4cdc67f8043013634240998ed505164d02099c1e3266e33fc1088cf9041e160c6884043a66e33fc1078cfb23463444687809f266e33fc0e28f2d0866083c67d8043042233e40f180ff19ee174c75a870702661d4409d8d0d0896040c2288d092552342a099cd0f19f6174c09941c5a66e33fc1078cfb03c6343c07f8cf704e20a2c1438d111a0233f42e98139067a10ec22281c51a1107be2e88d10838b27e4686418b886e0f0c7584179827633da0b4ccff0c9e02642268d111a0e05e40b6817519f233f40fd816882f3113468384511a1a344404c807503c2076c0f1818b267e0f9c0bc418b828240020bcc04100be09e42198eb70dd61064010836d003d027604e8d0d0872026c7d68cf9004a01242268d111a0e343c1f382010c92013437c86dd1a061dc41b684670af6342c26783bc813b1144024845119fe027426c83c0813b34c468583e501360d941b683751a06341c21a809d03c63ebc67e8d110c9a1daa04ec36d1a06009c1ba8d071a62342c1f2809d0df1012604f8ebf008f3eb467c8025016233dc05a8d09008e023c03a81791e66078c0248d0f1a221b741f386170ee21f4c3918d0c82f302c467b813185e64d02025c025011e012c0268cf703f202c467f40a183da026474240978142343a03cc5a30b9501de04b8cf7008e026467f809b1a1201e403b809f000e3b5476881c51a22341468687550ba20f5473b87a5026205e468582090d464c8c30c8021000a00942da81bf19f233ec0b6820b1fe505e604b8340826312ec26b4007996a026467f807905120a1c6888cfb19fa174c0fa870b026234141ea8006826332d404c8cff051233ec0fa8d110ba60a1c67e870b1d021b5438687a70e121cd41458d01012e33dc04d8d090202342c17681310d460fa41878619009e0b642da818b0042009c67c81b303de340a098ccb5012e33dc0bc821919f60bb404c8cff0136342403c81e31a22174c09887090e1a3a0439a87570f4e1b540e282a70202342c35183e9009e0c3c30c80070042009c16c85b51a0a340c0da81efa2f2386a0e2c09f011e026c684809919fe344476a808d1a0a111c0ac836b1a0d05e604c8cff0136342404781e3013e0a24105820f1d7e3b5467c8cb5088e344468280251a0e0f541b58ecb02b104a60948cf482b30f547a6413783c6014208bcf3d140a0ec207ac5870add02e62248d08813b1934688407f88a2113468685111a0d01d6688807f013a33fc14582870512340467e8cfb00ea1c1405c85cf05da071205cc0750e0a01fc04e8cff051233ec1458d01050e33f405c8d0505da1f1a05cc07f01163b8203ac0c519ea01fc04e8cff051634041438cfd06260a2467d816b00ea022c13f80b900363a0c37a822d0232187430f850d0826341a04ec09d19f601fc063c2912165027603f8083002602740f181ed2515027604c807500fe022c0628cf500b609fc00d809d1a1a11140638cb501ea341436f8099067a33f41478f191a0103d6393822b1a11031e03a8043018a33d402d827f0dde39dc0638d050a9a1c52063c07f0116031a064c0272041031e00d80ef0771027600d809d0876110c2f0409d813201d404e8d0100ea031467a805b00fe022c00d8ef31a0a175c78c409d8132353c687407580fe022c04180c519ea09fc03a807b026e04f467b8d0101fe3e6c1488d11196a33fc67d81ed013a34146b983d309ad027604f84d11a1d01fe0628cf50036027407a8d0500fe04fc7798d0c80ff027c04e808d00fe33dc7af8d111dae33fc21d8117011e031c680817919f6031467a805b03de1e8a03fcd110c52031467a813703de03246838d11022e027c04e808d011e05e467d804300b609fc05c801b003201fc37786f70f0a056419e864519fa187478341ef81ea341404e801b0dbd05660628cf5026e027407a8d0500361abc36f817919f6010c0628cf500b609fc04f809d011a023c377878500fe1bdc07a8d050192341c6888117018e340405c801b0faa0bac1ac831102321434209861d0c7e47fc68740f59a22045c04f809d011a023c0bc8cfb018a33d413f85d7088603d2064cd11022e027c04e808d011e05e467d80c519ea09fc21f80c91a0a175c07ac0f519ee04dc0f740f5811e03fc7af87a11ae632d2064c09d00360ee406486af1a2210fc04f809d011a023c0bc8cfb0086031467a805b04fe12dc26c8d0d027e144403f87830a9d0326688843f013e0274046808f018e34040bc8cfb0086031467a805b04fe02e41148d05019203d426c83591a1a0c4409f8e7f1d1503261148d051a2210fc1f68117013e0274046808f018e34040bc8cfb018a33d4064827f0172006c1e085cf02b23e7c68642299a2205e467d85d7022e027c04e808d011e05e467d80c519ea09fc21e81ef026e33dc07f8f5f0f421b1c65a41efa66228ba0acc04300b604fc3ea807f05d61bdc1ac83111d15045e04e817919f6045c687409d82f233ec114817919f602740ac8cfd0866) (ReplayFast.packedGroup 6 0x340c0268d10804f00340008d0900f634140218cb5000e026c67d81ed013a3be2006c0011a1202e403d8d05013633ec0038043196a133c26c8d0b1a1a0f942bd80a10eda025a004c0011a1202e403d8d05000e026c67d8275008632d40f68099013e045c67e800d1a06009c1ed809d0dd61b5402f80091d02341c0de844d1eba0bb4680400d822e33f40008d09017201ec6828007013633ec13a8043196a0264020809f06da00343a8805f1a0e11347ae808d1a0201fc2be8e2c80ff01ec682805f1a0e11342b8400d822e33f40008d0900f63414003809f001a0eec7ae808d077215f4680400d8e0e01ec682844d1a0e017c00683bd0b9e0322006c043196a010400380990172026c67d827500f634142268d0700be1ba437a81ed0116045c67e809f0252340409c86af06ae3d841758311065206f467a800d00fe046209cc4b7000e026c67d82750132010c65a8041017201ec682844d1a0e017c37887430f0e07b40008d091a221934737824908a23434045811719fa3e843208d0b0c3a130c26692de82530d6c00341178002342405c807b1a0a001c04d8cfb04ea010c65a81ed0132010404f805d02d60cf47d587510b9e1c4c3c286d9013a340c1b6841f0776341c688808b0c3e1934116864106723a34680409d804e0f6c70f400180f634140218cb5000e026c67d81ed013204a42e78e1b1a06009c0008e330ec1000603d8d05089204a42e783bb06ca357c0008d071a22027c08b809d1eba33f403a87d10a1a1364686813f024633d2094c0011a0e344403d8d050892027c08b809d1eba33f430f809b19f605ac05c800704ea010c65a81ed00ea1c2c382870d1d061d7c3a1822d0c7e0c44323847b082a0fd428681130251045e0008d0700be0324003809b19f609d404c80011a0e017c0218cb5008202e403d8d0503da173c70d8d03004e39b2064c0b9000e026c67d8275008632d40f6809900821f7204ecd010892027c0a081391a1a33dc37984d90b123f242ba4001813601ec68280071a22027468080b919f609d40218cb503da026471684cf09b2342c68681411a1e0fa4000409d80f634141ba8449008632d4003809b19f607b404f8f5d19fa384420f85cf013a1c2c6818e81004e1b5494083df099e342a05cc07b1a0a01d404f807d01ee136499a8d0c80f701d404f80c900f602e425b807d01ed032604d8cfb0baa010c65a800703da09d404c80c782ee343a05cc0c7087a110468380b91a19031e003809b19f609d40218cb503da02642ea8116817302e4684844b008632d406383c91c6a1dbc23c40c7800e026c67d8275008632d40f680991ae6344205cc007013633ec0218cb516fe344204dc007018e026a04ed2cd0ed1026e04f809d1a123a1c68380b90136341205cc09d1a12027c769409b808632d49118d0f06d6001c04c8043196a344404d8158813b001c14a809f1a1e023404e81690f6a341204ec043196a343c1f380070c9e081c229829500ea027c04e8d05076e196c4b881d101ed02763da800681371d5c36e92ca800f33fc0038d0e80ef108423d404f883e10ba026c45307b6105c37c83691c3e18d436a874b07e501261f2857b1e1a387a003c043196a001c2e7804d19f6012402781ef1a09013e0218cb5013a02e2026d005000f010c65a82091a22010c65a809f009a013c67d85e702ce3b0c0468cfd000e0a2c02e870b1a021c1c74086d500a2010c65a83e107d2340c6858eef098e3e8c686404f809a34440218cb5013e3afc03b8d05261e0f5404d8d09088e341c1b581590eae1b7406487f319f2009402740c9808632d41b581590eae1b741ea869b028a013a04dc043196a0f5403a809b019233e43f9816d0d3624bc681818b004e1d5c36e8e1e80ef10cc03a84510766343403b8021003e075414d4077808632d4144809f1daa34241f386490136387c36e87710fa6119c67b857b09ad01360218cb5013e013467d804905123eb467c80770192341476a809d1a11071672c81da8193010c65a80251e6a341c22384631a1101366888043196a027c14181671d86023467e80070e163a0436a804d1a0a110c0bb404d808632d48508043196a032402641678506010c65a809f011610cc03b81771a0a3b54228844d1a123434683864907ce1b9c2a1813f028205ac67a8d0119fa0ca412d816719f105de1ea86c680ef010c03b8cb4828b010c65a8075004e0094099cd0319f21fcc0b682f1125d010e0218d10815b3e9c68040438086343c05685cf0ba6174467d8d05028a33e476680830265051668780ad0ba234142e98cfb0b9e010c0a2808302ee076a0a2cd0f008602b42e785d11a0a174c67d813380ae3d2499640ad815a342468781331a0a010c72f8d03078e010c72f80af1a1e3bfc67c85b903fe25b42e4896e815b04cc6828d0f0e4233fc0568649008638846b08cf903fe0d9a099c0431a1e04cc0428449089a342468381c519fe05147108d611a0610ac20c85c90b720f645b741458266343c0e28cff03d2010c0a28f4919f507a607f8cf708a234342248d090afe010c0f48593135907a62268d070892342404280431a1e38846b085b9085610642e48978838b04cc2268d0700be03fc67b84511a1a04ec2248d090afe343c324809b08660214021829504f2196c0e287ff08ca358420c41c5810a010c68781fb2265)) (q (ReplayFast.packedGroup 6 0x9e613c8fc0875b0ef46f043ab94f614d44404037806e3aca1d3c53514f50dd634b900e86d3195c2378a6b0a6e22021b3c52b11010d962cd877a86bf18040dd8d7a86bb13b452b4359891644f477443579a3611ec2c64341853a17dc31c87c521250cf633882cd059e0484861432987360c6e1d0803708590c4e2de873104e90c468418309061a2512187ca3f05f60c2459942f585ea32a431d8cac85eb18dc31c8ca685df28b48d742ed995632cc31a8cb0808301640208e88857715ac28f8f550a350a9604685690a3e146c06686690cda42b436282bd0c650a6e2cd9093252a402a148c637212a3f72142cfc30ca1027e31c809e8507017438742559f8213dc2a88f210ed2095213fc3811186234c1c989130c0a3f7213cc0f90b2109de0dc933c84eb0b04170425185220782124c56509223dc2123c9e91036286a116c1890f1e1cb433185bc8457012c336871882cf0ce474e415982b2059a114c59b0d0a1992107c48b08064b8c259420988064b8a024c5a3009601e47eb816f006a098c02442078d264caa102cf17077108061488f0483ff006400e917d1eca0e820fdc03b1df907e601b8efc83eb3a547ee41f382a20a441a741f1844a45c2061c0c3217107be07284b103db19c4246848f236a0ba20f4c6231f6a0c520f3c2c5248e46ea0e1d2e11db9048e05f812283833c5c1de41bf8932125c707418b946e43f20bcca8d150905de19b8dfb0da60d8a0b5cc65192505660f98cc08013002480381590c1217f464a4159a00e0564650416995ba0bec52d4167998207c40f38cc282b316d480391d8828b01d43048f7e8283007441e8244827f100c31741398b62012a09bc019002606c2099d1990b7904c6155865882530e542594119858a03841744117861a045c4e4867b0cfa2bec33a86bf0d7a15842af834b011a264c1848a8302c2015447481190a6a2fda08cc50501ca043208bc6770cfa2c4c33d80f31881032614e92650e8e194a063c5351171002e0058d271a3e092c69240b98a7a3162059cc3b0a82317a056cc63187a31ca050ce152582163204fc5ef0b363f3204ed32b25e2023204dcab10bee2ada04cc10f062614841f68c06812f0b040c4831b044a411409782e080ff122496e407d844a4b4203dc78f0b3a3eec16d87cc80eb18242e0406382aa15d2028cfd7071a013600f85b1047a012e2018630809301b404180a91c760902023cb430a6a44b2021c4291dce10ba013c66f0cce0be2010c6350b3e4852007c19f1a39003621c81410f11002e0058d81049e3592005c251049a358a004cf831f2640c45dd400787fa3caa002c16d125d000600280f3000e00140008043196a002467d80470d320032004c001000e02c40028043001600243a68001000e02d46848005096e010c65a83cf086e17541d7400d80121d340008007016a342400284b70106010c65a80470fe6173c67c8025001a018c26a8d0505ea3a9a006c001008632d400380470b9e02d468480b1000a12dc0f18f31001704342678d048013000400380b51a1200140478043196a1b540048cfb008e1a640058d0b099e13146828e59079e003409b8e68801b000400380b119ee00240988cfa801700140008043196a001c0048cfb008e1a6436a80b51a12023c03a83e5009649e409940098daa010c65a81f10002001c05a8d09000a023c0218cb51dd6342c2678d05079e0142003c005001234142678d0b008632d400383e500163422003c0050012341426c8d0d099e342c0218cb519fe001c67d80a10eda002c68484390af6025a005ccff000202cc999400999fe001c67d8275008632d40f68005096e002436a874d1d02002c2ea81bf001e0eb2005c0090daa33fc0038cfb04ea001425b8043196a0f4c68585d50996002c6864009808632d467f800719f607b4000808f0509001e67f80050002023c0418043196a01d407980091a0a133c26a84dd09b2342c72c80631a1a07840f183b51a22007c68784450042192c0248006801300140798cff0002023c0418043196a002436a92bd19f205b40ec81e3050900263a6800501e633fc25b80091a1a3b1402180010106002c2e781de801711043a68001011e010c65a8041075e0ec41e7800b1ebe05e43c44009800a12dc0008083008601d426984db0e4639647af87a103c210dc2e783ae800b01d404f80f7001233fc0028cfb05e642ca002c0051a0a17540048cff04ea010c65a81ed000a341403a809f01ee01f4000808f018d00260028d0500ea027c07b807d05d600040478043196a02d468483cf001234041798cfb03e2014436a8e810baa0702004c00101623ca2002c075013e03dc03e8001010a010c65a800502023bec00480b708c23cba004c075013e03dc000808f010a010c65a80b50fd633fc7088d5f1d8e09dc2d5869b015a33ea002c00100860014003cf5f021900166888d0b000e33fc13c8004800f010c00080b1021900160218cb507ca114c03a809f01ee01f4000808f010a0a5432680b702c2080c82f80510af61b54686875d0aea1abc34b835b0c8634042e782ef232100060218cb5000e01ec68280011a12002400284511a1a344409d8cf70202342c1f2857b20bd001600680011a1202e403d8d05000e026c67d8275008632d40f68075013e03dc17580270daa3a040de81c3000a173c9508ee31a0e) (ReplayFast.packedGroup 6 0x16141c684f911860ef43c683a91bc21e64366900b0972121c4938de50aaa23f22c2c4af096a1234247846105ae08d48f2427f83a21a6c2d482d10b0a12bc25a8671091a09fc2304585872a0e34900801f04ff0b5c11a817e80f709bc1f589130662221418388550a0a160449282fb113e105419788af05820244478861d0b3a01ec0e88265072a0e3413f878d0d9a12042264265901212bc25a866d0ce21234247846121960b5c132817e80f7167448d807b0f3641dc461407b923617bc3c7807b09f2441a2c0c2af1d3d15f62018f2a89d308142f64425a5ba19b47bd426fa29a09bc1f5cc6107d6067c7bd8e570b4a11821f5c33121f109be198888521ae44dc04888f1065e22bc48483eb0fea059c49387b10f161e5c489832f1e4e453419784410916105428e85210e32465c29d856b07da248479f821f09d215f4212827f04de0abc492457da29a0cbc220848b0b02242440484b309c21614229843108c2042413580690426071c04644e98302064c7b4838108c212ca1f5c3eb0c9224921f5c733229a24241978331012223c489a848b08820fac2e784e9025212cc226905289d3221417d857d08c10fae2208913115e246c2f7864b070213e4461879509d211741f5464b8916221440484b3019e0bec13a889f021211840c0863f839208622c0c9090662221419785810c7e244c8a68649124a0bec1b0889f0c96038c06e9025226e122c220921a8c971054461860508ba149432a88fd0f82122c220878f025212cc13f921b0b522482324c331110a190e30b90d68c7f0cc44428629801e435a2c0c91b226e024447888c312120cbc245914d0c52244c31f83810b022484320cf270e3116062f984e91fba1e542c083eb8eb60faa31fc48b101203f42594629865e18a231ec2350b6205fa314c39318c2470227cc64712360e041c98913001217aa0bac52b15350246314809102ea44dc048817509f22362136c26504da172c40b86308c6714ac5cb4629812205d41988623861221ea30cc0ab1dfd0636380818c8c2f0abc32c4449946a14ac437428b86aa0a2c32e435388920d4a2f0c3f3003d160e1978ea90b05024607980908bab44ac437455d8ace2222048c4ff02ea0cc40488767075e165c2938a3101f23f020bdc4ff25e5024627f80f301221d9c0ba817a89b727241a842d78326067400f4003825e000a0bdc3311462149c1d7409189fe0cc419784891f8209e478a80dd0aba105c07984db05ae13e423083ab02f609bc76882a712b9008e0488022838718144924175865e13340ba81c28b9314c486e88848afb227c1f9891a82eb0c242be8edd0662153c53280f302e9070e7d8914d0386011a2dccb550a6222ba2c1cf6104dd15fe49f931f060e0c348a7457d865e3c9a2bdc337256515c686691be82eb3ec41988a3102ea25722b3c339066e22822a7c535224d15361848a668a9726ec1838aac8a870c2449c44cd8aa21332291c55122450a66793903e82eb0a641978441092213ec26a84af099a064c212817483870a64197844109220cc4079895d09f63ee426a8193095e070c21284cd02eb159c26b826f02ea08bc288d26d0425137695692b089b324b487744d7854e0ab404644d588c23ee2269c73304e9134690f8551024a164a267d06115551336793880c89972b1459244c794a60c245d544c5821e3dd2261c33924fd12f623084b0897740a4092859488fb0cfc72644678cfa19dc58344658d061a2459b446398ca31d2230c0dd22bd113607692d6853717bc14d4445879a4c5a220c3ff260d10fe336923a827b46ac7e44003827a000a21cc43d197107ce17981f2886f098c72744358b524b62219c5ad259110ae0b992ae884f1abc8f043f58d420fd220cc48925a9105e054842687ef32f435c42d185a2483a1fac67721b10d262b5834887e70b3c8a943b38c12433a1d8ce2d204610b21d7d0b523490eae01c874480ef111c03b43a78a3238aa1bac6670cde07021b8c0e51f710da62b486bc8137026c551435d83aa05fa04dc09b06b90d9e24384bc8137026c55c868f151612dc52b809b15720dd41b48ab70d161a3455d8ab1106a18e42fc83a91bd10d7604d8e0515710cf62cc85ba81370eac28288810136038c330835c81370ebc04d8505060628f4350831106ea05241b38abb0a760da455b80f90cc212c476f8dff1cb6022c94481c91562411c1a089df06a9026e2828375013603740718153060628f40798303147a0d9c55d83750a760da455b8597089615dc24588090ed20cf4290914707e640a21aec52b1531026e282836715760dd429d8369156e19847e084b5096204345458371091e00c40a992b9003e396c7b68ab1013618e41ae8e0886cf0dd42aa836715310dd61d98369156e0dd455d83b1074e2a2c27f83f5156203cc33f863921360a121face2315720ebe18180f314790e9e1ba83a721362aec34083b107660da455b82850c722ac41d78ab90a12388a1d8c369106245b455c43afa01e0e9e1d8837515760da4340927b15720fdc3eb8e0707ea151454c83af11020edc1d343f595760c3435b83f512890fde1ba8abb0d020da455b8a5709da427a1facabb156e0cd419c8a4522120fce558834113bd09e62828278876f20243b4877e8767114c1d8c8810b1a14141d343af8a0a0eaa1bac37520fa2ae21bac3750d79))) (q (q (ReplayFast.packedGroup 6 0x18b415e89e48f8b3fdc3e247d18b361a148e4422d894a08b2066c0cd0a3d1f163e287cf97061f2e29a88c28f8b1f143e3c7c70a6a14b445d47c796f214c445a47c5818e1f1418183eb159d1f16063853507d60c0c445412f8f8a04bc5b347c58a6a14cc45947bd96f614d445e47b7858a08123dac46f0ac242c23d3c535117d1e96335866f05921afc720862c814b11bc891859707f20294759826f002e38aa3d1c5a924c11e867169260841b08347dd40c7818e2ddc29588b48f333d5c8ed40c78a4e031a3c5c309149d1e260c082e88f0f0c2452a420d841a1e5a3c1d32b1e8242c23c0c28f02fa1dbc95f474d8c5e1d34316477b8cae196499c862b1e06199c35f4771803246523b7c66902961af23b6c5370a562daa024c76d0cd201223b6c4030b4618c419287188ed70e341ca804c8dc3122c37083250a41014602883951fad1d9e7c0851a8ec73dc433687648093168c3b180488ecb100c02592c30a3d1d8e0258397047a0c8424c438b97060e2c5d547618cce3faa026c39f0e32047c026475f8612294a3aecee50ce51d6e184809a8eaf122c2aa850513ca3fac3bf858d1db2199c1db823d0c591d560b090a28ea706548da85af09311d460b18f008e9f101c152474d8b5e4a7a3a3c5550b210c6e18d8e3a8e8b0e342574743816a3afa3a0c59f20ed1cd67bf85c08e630894862472d8c76419a395c63523091ca624184a68e4f19c425947258c6a1942306cf8b0cda3dc2300c59b0bde16ea04bc78d0f2e3a5c38f8733012d17d639285f5192e18345d845f58c0217d45d5472592e626ec2f989c08e431114676927d1bbd1c561768dc88e270e1c0a244459d761114673410b8726404a055c0ab0216358425a4711a2ca422a387c5a702da171a386ca091432139c50646fb8df6476a384c8a5182214d448046e79c22195a2efcb630c0a2cea191c323193a4324656420d8e3e094a0ecc1d923ae40d45d48615137107660ec8bbb259e271a0ecd033206a181c4b941b3805e05b4106805703b2020c0428ecd0366177c384836d24021b9c1dc470b878e3772384c02f0e091c1e6eb8de1078637aa382c5c51fe51be637c830924311be652d86f7861a24da178c2f101e61bd624c9286836705b4017820d03b2015c04181b31d991bc6339814b8a2a113c91441238296126409146ef924e23f42a288f08ddb355c693812d1aa51bae14b82a11451119e33d84668dd337fc25946e7a30e497236fc6df06060c044ce46df92a60c3458246dd861a254224cc673092f126424b801e8db71b6c591830d12ad1b6e181830113751b6636c8301061a227a36cc841060621521bdc37b248d1b5635f85768da7139c2788994836705b47ff8ec1066206ca366c9c7053a24ca364c1fd10c905262cb81490b191b1e81e93270b951ae6044840a816f01540b080b68d6311d432e46a397761a361848a588ccb31ec62685411945198e1848aa0846b16c411a862c8cab37e4316464f99063222326ce0d036e0be2193c6570cb202d4752414d829a0c9c98e45678106022c419455d8aba159c458464b988631fa321c5af0b621182314c2170efd160e6ec8d890c3e37420ecc05701060762097c5370a6622d206cc189252502ee87085350a66234a04aca21145228ac9498a24805300a404a824d017604bc06c42ed85ea0bb227cc46f04ff197c21680a704dd04ce14b8185026509be216901d085101ee2aa8fe480df0cc44428643012223c4037807b0cea1a04493826f11ca149c7f588fc84df01bc5a1407b80de011c03788e500f609b629388fc80f72494461809111e201bc47284830662221419788af058209b44898605071239e403d88d30b3216747c5892084db01ec469806f06622214137859904da248413f90d684db4194197844104da100c025842d046a08c400f84690932046c38c426f812223c403788e5118601ec46984830662221419788af05821e043cf826f1f1a2482137c92520ee18a448d407b80de14cc472406f80de09bc2c7807b0916026627c88d280df0cc444290d700f6234c294826f11fa3f3c47e848b00de09bc19788af0662221404888f1019e00ec17d889f0b060264395827503020374958836f245619269008585846a16c49274583866a0ce449385818d2e155436040999d2e381c245927f021e279481589270a761a0435b406f8662221486e807b11a60cbc037801b091a0dbc95884f880df01ec46984f900de2484137809907d71a5c7f54099918612a41c0807b11a60cbc4578331110a024447889270d02026448d800f073e244c009913d25624c2c1f689250c0a3f4a037c06f124109fe2ce859f1226003c48d406f80f6234c1378331110a0cbc457809111e20fac037891b0d0a026413f848b09f314a447e427f8d2e0fac258867308c2169c77640998b3e0b0449383390c76301c0f486b507de1fb447e873909160264261406f865e074434d82f901da03c416b827f0b064834037427f840e09fa1f5c671059e12f213fc69b03a20be41a6834b01da023416b82ad04cb0154109407b84de0cc4442809111e20bec183889f10aa141403d86750d0a1a0448d892703a209fc1038265072a0e3490082f9069a0d2c046846925dd01ee13783310a0a2214183885505f6227c1f58913065e22bc160809111e21604492807b124209fc48d859b0bde) (ReplayFast.packedGroup 6 0xe619385c50072196e076880e807303cc19385cd0d42042c28581a9005e00e408680f1101a391432d410ba4aa0e4c08585c50b4e11823dec4fb00fd1bd630586568cb7196c305c47308d60232178c327154e347437a803d0b421a6c305803d0b421a6c8be839d06da0bc47fa46f5864e2a9c68e803d071e1a6c2d080f30bca075490086f48c174954301c5e503aa2502263c697069a2422193ca530f7a180c305832711161a8445a85fd098d294e193860b0c061ef430485f111161e1a527c533119924361848a788f7b293c48685fd0f7924361938a4f121a14d460e4a4f8c120c9c2f887a716f928f688e8e4b0119180e51e8a53149e17f451e860294a7293c2fe8b9c94a328641374a4f947a0c9c63b85311219291663b852d183928fe1848a88947b0c9c2f88609173e18242f883270a6222fa0d8c01d002e06c2325c64b18b928de815844f14591e8633792c50c59182e19383b38766182c1d987a112d928d60be862e945f3e4495a902a945b122c9714a19810246324d6c48b0ce525066ff921a90fb470c60846f7930213ac4c2457181ce26b2193c6f701e615c443e869b064e25022d5c575096212bc1c684608aeb12346ff8461072a12d225ec5ad0979053e2ba814f0a4112f633685ab097907e621481f9085928365c584e716f525062f385e50b561b9a193c331064d1bde43e830d06121bdc304894094130ca41404a05a5a612c243ec0f310f91d3e279874e93fb0eac259487d8ae221f44fe846d0cad27f60e8869b24e927e60e8869b1fca17942f385ab1ded21f618488fd10fa29443048a9e90fb14c4438860910f927a61f6877e92af122c4ab493780aa405247ec0ed11f915c635080090d42076418489370d4203b42b888fd917223f2093c0bf024d277e7f491e693b315447ea49378d4224dc00449ad81be007a49bc9370d4207640e8843f132a22ea49bc9370d4207640e8843f0c1e1a84263899581da22e40f3496b8a6a149c47a4957a27a3b224a9c309150d2536184887c928b125c0f349378d42002247ed02524ad22f6076801e91770c2455548b98342046245ac309155122ce181830d1299030e06189d88927124c8de476d8eda22cc45c47f590b21fd445a8168916f100c14048b590b22b74180897311161f3a42cc303128a0c0c0b4830d129a2164445c50503dd21664458535159d209e27b8f148f8b0fb479047b58c6e1ebe11290668f031ce474d473d8a26095238ec0e51f9d189e41388b4854b0a9494187c48837167439d873d0f221c743d785bf208a106c31346038a6222f2152c7b5054a180c3e2885914b61fd428287810d2e4be242cc32d0f6b1ed415287f5974614c446147b58f8a0a94282896f12a6230a3c0c2b10f010a9615287b50fea0c245288531126d1fd619682a48f6b0a9430187c50a0a0ac419681690d2e1e068e2809c8563158499042a5854a0ac418488710a622942158c7c5054a14144b782b08e6b157c3da42b1861227a443842a58e6a1e043fa83030f8a180c07283710a6214ac42c894517122e5c1528f790cf619845d0818109c246842f882b08feb1f1407287f5061a1a5c1628f7912da06840ca88178dd203b449747358f8a039445e82d90c060c0c18689951116210c27084fb1ef222dc0c081a1032a19ec374881707021cd23c0c6030f8a0cc407285051f9e49a425a86690ce2123c3c080a51dda222649782e88f4317fc5d247818fa6447c3a6c6bf0d7a1e043a6478b8b523cac34987a08c671e343d4919c8c0722ec71388890d4622243e2863312ae14c429581690d2e03cc3c58feb0c062e8a3c5c78b1735180e0b488fd0c051d5e7e780e30ead255e44484c68c6724dc3194889865a18ce45d8e2711761f144ab87c511760c0c1868309132a25ac319816901e61f1445d896b061222244d6463381ca19842988632932b210c4458871058a03944ca82e892d725bc186830913be0c0c4f480e5096214ac49c848f091a25ac8da8f7893d314ac52749df908607bc43849579186255c4b78952932b06840ca8dff096125be245866113ca155486046038c060c244ca493791860c241968870916714a445948bb8f8a141c3e284fb126e13844b788bb12ae26b63e2896f11760c0c1848945132a0764004857110f721ec07292471ef2269607691b4932b14c42958b8914a22e5c33d80e509161a947bc84b30fb20604939499381ca3de245dc8c3117622dc82a8303061a0c2433d86a51116210c43887d90d2e03947bc82c50a4a1e3c0c081a1032a22e42de8599093125be45e85311739255e2988ba292a714ac5cd4945911614c456a4939911614ac569485990b214dc2988b6c90b322ec29788b2901b020c71241478d86051c42c4169901a05a249bc5050f8924262b086c091fb0c2444448a586963f22444d17314a1220614f877e90f719b492b4865842a3cb410c44e98cda19c4274460b8c1617c44b748279186139c45b4071814e01c2099c59b00c204ca3ffc2370ffd205e2f8813d117d203618488268fff1d3435e47f5a17e2eaa3f5c5551ee11d3e293853316d50aee2aa89e523d6147a158c13d173d0a96201813f0e9e1f7415d82310562392c15247dd880604fc7c5817d0cce1f5614786be8e9f022c04280890e9d0af636186bd0cd2199c34b851d057a18b23e9c5551fd61d8436186690d2e)) (q (ReplayFast.packedGroup 6 0x4a49014ab7962e14c444d4ab1867241ba555c89b0a6a2bca521ca4317cd29d60e58a74921f14c44874aa9915214c45a94a138d261262456c0e51f81156e2ad859480fb30b461a8a1300fa2d1a434c89d123e21a480888ac950b0c0c58148cb919614dc5ae4a75846605fa52fc52b1785296644784e71121240e52c852d0a6a240a52ccc130a62237a527ca752626293a27eca5909fa21d252cc53514bd233e52c88e10a66233a52cc5350a6e2f2a4bcca591509241e426853712f123be47789070a56318a477c4eb0a6223ba551caa311c614c460b4aa38a5a14d4483467d8cf619f45814a85979a14dc47145f18be22a12325cc390c9523ae47584f118952a7e08e8520950b2b1c59541df83be086a464c56b0efd04ae69b812b1a32352a43ec8c915091856889887c8a7f19e430a40b3816614fc8434a8d86061822542cbc711b929d698988de923b247429a8c2a93fb397c2e649cda63614cc5738337167d270e181888d911a14c454f4985930a239c29988d4930b14d429b8bd092e30c0c4acc9fd15da14c444748458a6214bc42248c98a6a232247dc53720a12236446852f11291bde18489cc8c13182456f8537111d182629a8533111917f64b885350ded17de53a931f1309069e30485fd034e0c0c2fb45fd8c1e18242fe81a700720c0c5934609807218244e146158cf619f457f46098c1223ec54692550c2a068c9298bc5240615c417446158bfa18540d3803912b118262fe81a70c122a1452788de8c1317f4304861511f6069c88f8a45154649645e2870f05960dca551ca7522ed2a362fe8609034e00e41818b1e84f3154413c4a3b8a5214bc62f49598606256247dca3b11f517de01c8ad90bee2b6a51dc5fd034e00e44adc309060628ea0d3c1a711f700e44e148d1891e383a3dcc7b911a214a447d47b98a6e14ac5ee414d8aaa05320d3c0390c2a183c0d387b90c122c84953895a8e23168434c848909ee106478a83910e211b067f48b34829b0534360495b8c1e069c3508039061d1ee601c895a834f1ee401c8a8d001e069c49a46cb9a761b2c66d83d919c5253e27d84890e8a1352439c8730a5221e23f9c5370a562b823dcca8d129e1ee492a8aa707320b542d09311007234743f98aa6929f2a343dc85a124b6347430a80390666068c18188410a6e253a54fc53715c52a363dc8a8d15462a7a465c8f50a52232a551c6090c2a1c74445911f12f214a44d14a9f8072182454dc3031533225c2988b14951b00e43048a38951719dc35a495b8606256a52cc5350a6623423dcc7b91a3a296401c86a11462068c4598615236529d629a852d109529663dc8d1d14b2068c35080390a6a1b6252cc6a1007214d418185d494af14b40c54a53861228ca3f9c6590fe6195c81185e693fb14d4897411b892e046c29049d989da13cc5fd47b98f720c0c01c88be93871a843fa494195ae13cc57740c3a04a030a45fcaef0a6a225a3dcc0390f4f1a8430487f48d4740942f245ff818e1a5c26385050139153e2e18a52895b196c2e342ad855a015410e43278a9e29d443a42f1a23a1962063c34b022900e62ff82f1018e00e419384ad0f721a8a256c1a31ef238744a084ad08491a8e35185f722dd17fe2ff860f0bee0bc406383270f4e0e4c8b18b710c1e17dc29b88be8f4f0c9c06382f10bfe17dc307810b154e2dc429785cd173e06940cb85051bfe12ba178c327018e1e9c17889c30bee183c52b8a5493870c9c01c80c70f4e0bc44e185fd14ae29624e1ca5715651e9e3d385ff0c1e17dc1788b7c8f4f17fc17885f70c1e1e9a2ffc2f105b200e42ff46a3956617f452c46039e42438c4ec45ff8d421a8c2fe85fe818f00e42fd80c70c060c9a429c53b256d031e01c80c70bf52036083858c818f0c9c2d0869b101a171c0cd82c503561264429860f018d214e186803910a614d44c649bf874a270c35a4975821a397c2cb497192ea14dc42346f78a6621122d3c5a50b4e15c22ffc309156517ee37b86a10bf625c42ff8bae8def185430785fd137d1b4e36986f692f703b470746ff8dfe49548a480bc92cb118493440398072195a3dcc6ff178a37fc92a897a8dff004c1cc89fd0f7100e619386ff00722a1c4b242878a5614dc5ed424184820a1c32c4a87978a495492980bd803e37fc05e926892f7168490d4965807211bc19386ff0c0625ec543853712ca17fc5b84a87908617fc45f4a49949214dc43849fda4aa1714336866713f9180e92a869b154e34742d0803d0c052a1609785fd26251bfe32c86570dfe0aac159803908da29ee078808c8dff00e488f8a7b064e2a9c2d086ff06da3ffa4bdc6150bfa213c29b897a94f704bc30a85fd2626213a53cc4f109ce2f52535cfaf0c59299e88881da91d7306c2758c0491b723ac46d4941978a0b140d18e1d0b8e0ba42d2857124e100e64a083270072295c532c30914c9295e16283728dff171437f85c694a712a43394941807220341988f08901b0bc492486150bfa4c923dcc5cd0b8e0e64407470f803e203c363c38f0b8906662e6838f1ec900e61938039071e0e5c0cc8bc5117906661938039071e0e5c17880f323ba042c52985c301da03c4707801f0d8e066438789410d42142c086880d1c8a182c66287b9242d294e0768f649283397c710865e80730c9c2e2803922f6196a484c60b0861) (ReplayFast.packedGroup 6 0x302429588dc8eab131c10388a508d21d54046474b891628bc1b785208e7b25dc29b884a87e314e43a583f08e5b212c29589a08dbf0b3422092008dbb3d4c2f044ef854a29720b4c6dd060605a444d84ef155614ac38e8b0c8dbb0c0c0b48ab689df05a48ea442586b6194a12ac5511e42124456a4169884a09540b483030d420dcc36c85350db9109612a83030d42294a12ac16909de0c0c12a88d10e3a1fca12ac30302d213bc21287bd04aa209a212c4ef02d2141418186a1084a175429b84d88a4714143ab896e82d313bc18181690e7a22fc27781690dbe13fc4e483030e7a069c304888f0a463c841f6884106621cb429a889d10b60a747e984a31ecd1cb618184ef02d21cf436f830d13920cc44208677065a1cb2420caf90a6a228236fc30309de05a439e88bf060613bc0b4873d034e1b7c186885911220cb4396853514b22284420855d1cc6059c31d88988e5b0c0c27781690e7a279c57c89511582059c11283390e5a2bc2448c33102d121664478609029a0cc4448889705d2060442c91a0912f3fac33489e5065a050a448c5550e8e428c89284e108a60a943528b4f0fbe2bd44f386d11bf91cf6282871d115a039425a8381112e24e446d8afb0a5622420b4ca3909de0c0c35081690e7a294e51885350ba91cf635088270baa14dc295892d0e7a42d20b4c4ef06061a84529867b02d21a842828ac90ba92a66735806d08e2165a277c3030d42270c277895911a22b8244ac8950a562c223c4ce571ef60374071880e89df0c0c3508ae70f122b4427747898606256457389c30606069c1b880e50dbe23bc54c91a10bea1e22574c29704192b9e1818ae38d422b860c585310ba92b461b88ad08dbf19ec35086df02ce14fa393c72705d124161ad825291c3238429685351209234607288d095bf395c1c98c6103521ba256dc73d104d05a60b48a3095b313ec78a4169969e05a256ad0e3215d284e2d08a12949b0b2c16485cb071e0e5c00f490198ba14ac4804a0d941a13cc2768a70941b29342738a4a884b2aec21292dd159a0e4c730848b141a12d2569cb3909da2d02313c6a111ae13b43134a63980213b45c04a0d94c6432a4ecc9d9141905d60ba8882959f447432e4acd98c215d496e4abb87264b74826857492eb495405e40ab8a0a12d455d80ab12e92b260b488db0702202429590b495771414258810d091e057c07b4ab98b3a39e21b9c37303462a1633785c691a30e4c2d388ef11a212ca531ce7d1cd61c0c7804a378d8e383c0cc4a2f891644fc81549e38722480a12ac2550fe5277e50b872b18550a2622e872483c30a240f047f38fe64aaa4adcdff04663fba2d3cf7b0b4e395a2fac67115710ece1d985f488cb19ec232491f889e4ba20a6c66b029923f623784308d93009436446c78b4a1b1a477c48d236d238e0b7928c83ff00540ff48db89da4c2243dc95b251d1d06342874089e314ac53144eb91b613c427588d689b7136c78748598d42216418184f309da2ba2434cdb119ae0f246d348678d3219bc95192028f0328b420680890fee28da0b3c33102cd1b061538214829b19c40a689e488cf02245174167a54e23f40b384671116447c546467d873e12d2233c97102ce04f4072837113862a4c0d384670d4a1f643c78303153207b425991b715720e0493582e882cf19f4162869b01da03cc0b389e325ce193436089df054a21ec4bc891111c614d42958ad518151b0643d8aa28cfb059c0d386c10cfa1e0443386a50fb21ce419691c70a6a21a2433c91f238d1e06445832d0cfa069c3c086a50fb21ce4434853116311e0607284e10cc223ba360c167034e1a84196837110ce1b044e487f5238e149c2798b0f16421a9490f905d0fb2043c5968caf0f022d7a433c37110cd247e2738a8491c7069c471905d123d01f603e8af49223307c29a891090cf2c6429691c682cf219c0b389e3858a1a6c0e882f902a2278c4f7c32d1ef23aa44f5c0fb0425278e45c869b03a203b41629025132b46d478b85ec9283278c5ca84e717091ed624891bc82cf219c35087f50f6a059a470cc150a6223820b3c32d132a069c4f5894102ce222c1818aaa82cf069c23386a50fae381c1818ac9162e059c58049eb89da13cc4f58a9293c713b42798c04932b119c4ca901f13c6222c1818af9169e2cc24f1c1a70d4a1f7c3688303163a45a44f7499589da13cc549888b18091f16646852d18611ed635087f510ce069c55d832d115a1ed43e28303155625068378f67053a278a3e2c32d034e407c4ca83030f8a2cc23dac8ad065a13cc4ca86770606250456089e715e60ce43da4995915a0c0c57c47c5959a27bc293822516261f1471b490b98ce1494295890a90cf1a4c4338acf15a6081c0e884e989d2265256bc4ed09e63fac46b852b17ed2b4e43382c50d26074417c8345036e03b456988d922062b5622088b903a226548da8fef003d2b4e43d8866959f03cc433c32d10cd23d6292853111e9219e349886711160c0c7f5888f911e14d42938892911f2bac295888e93d70c0c4458ae890cf219c1818971054a2a4c07289eb1f220e0454c8ab726122bf4298889093d703940d39019111a2adc4f588a7053a08340c08ac785d22b1633891b71571243e4878c78912f225c2958b0a90cf1a4c4338abb86e225c24f5c85b0a6227aa55cc2c90ae2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c0c083510dd237fc1c08421096219cc270867509960f340b5890b028a192a1e6cdb91b5e0f346e244cb899605148f8455da2060cb403b81a30ea20b9c0ca81a1134215746ff84b102d20d442838714934305a4723914c8ea301dc0d181a1032a0b9c07384678dd2440a073c39f255a48ac55b407781ce01dc174866f149a119c03b82e901ce2b143a8866b065a05a41a8833b0d521c52472c431085e4cec0578e868ea305a4723804688cf039c03b82e9158a19bc472862a80cf0ff401f8067134202c60469235043901de1968351016201dc072875102d2119c3be8b750a160bb48f88dc288cf0cb407280e708ce233422088d888cf039c19884670e06015421890d3085d119e19680b100ee0394198833b06a226a423387c6935301dc06d933b01ed1d4607280e7065a0cc406d80e11dca1d443818055252e050400f8bc511991d46058833100ee038406d8751042627fc07b40779f62039450180e5065a0cc405883791e9601da472c40311b11d466fc88d480ef02c4073832d06a20cc43fa80090676036c0708ee50ea2239410e88690c5602d403b40dfa3e21c52058c0e7065a0cc472380df01ca280c68e85a901621d463818055252e050446640b18a1626a43a88f01016208724d4c9ff0439037e72382e501ce0cc406f89a9140705a402349a98d3234740fd80e1025a10cc0e586ab04261c0c02a8431085e4cec74346ab80660ae405a843081cf039c52282e90cd61aac283910288cf0f6c1df83bd0116021400e89a881cf039c52944118822280c233904881cf291417482cb059219bc3358671065a0cc431580e7220612cc915803103c21e8e71687a28abb15745f585311585039e52282e90ce23edc88140df85ca4c4407380df20492916072910286f3107c52283790c552b566c18d67049e34a2568cc750a4e30da52fc0ad01664a4c32549cd9b9236cc1ea8cd892df30bc614863b186d208e6d98dbd079e33623e2c59b0bb2208c2de464f8e1614b43278c8312de1f12448cc2f11222d22385c70b211a42422e9cc1d184618e460f45d18ba617446bb43d994be27346d083d91b55297e6d88a5f1b7501e60d18078958316bc0a0c1410e9d2ade2d7862a8be317c426591f10b82382c8ba47e788f21f9c4efc0550219223e05784928e1730d483d8c3088c70c0c44740b38166118a1b0cd5d06c23672383c7071b96277c6ea83cb1b9d1c1e383870b1ba60f346e649df87ae0f146ef47518a161d42472ccd71b760f3c6d8471580121c523b6c50b16ea15b40b58dbe870b2adc1c28c2080fb1db47dd878d0f1e3a5c3e0807d25da277a3b6c76d18590cee2ae8535067509b61368c0d0a562392191cf6906450cee98d833906762b020f0c21d03c20862564c49725610e161c2838917d92ade1c38389179d116e6f9845a955714ec88a8316950336146ca824d1a5517c626585f123e1297e1e18da6939b0f341e38da283bf021c4ff81de8c13273419d860894bb36dc66983cf1b59296614f8a2c94a705a48a6497d8a562f7a163c2c7240605044be4a458776107c0458a3494774b342d492391e5528be00d895093ff021c04082b893cf334c1e48dac9363021c4b549a985724bd24d0c0870572087242cc859184125f6337874f240525de220801e92df18e4640496b847e18b24a8c409256124e661988bf8a6a249242bc87d12f2293c94989848c43476c8aa86208e9f1004318453d97f2147224ac70923422382059c0b318de14f462944638166321a22ecdf102d731940b584630a7a316a1f4cc8f0a5a30ca1f3c9a90a56215a1f1c9a70a5621521eec45d07ce0fa41ee83e319b9124e6729009201a22fa001cd9d1aaa363c6e08d47000634ca1edc4930e9e0f241ed8daa8927368c66683cf1b4104b62d48492800332fc65b83c91a2a000449c812d1a71124e24a8493003d24e669f83c91a8123de2d493108497330c665824b199111761f3845d07be0f5c676445d99c20f946ea445791ee115c22e897c91ef26c422c897687cf0f9c47b83d907b633ba47bcceb07c237aa22dcbbb16e6116c5d148e9810a09ba3a7cccf07863342390c7210e9d237681688d59dca18b21f3cdd71ba60f9c66f48cd80760e82463cb8f18aa41b461748a1924214d4617461f9bae33bc67283db1abe37aa2c1c61f0b060f2445048979e2e007a37dc6fb1f751c865d988968d971b2c39048c58bf21814522461f99d2332430f8cf2917f402480148ad933a0ea44e048a19bd2376c30f8d8a913b315c6388545196518d631b8284817318dc31a8c52815b02e40564897a11e2ef2448c225142909b629a826c90b314d448940ad988e32442a280ac817330f405c80ac8edb30949498c308e9f2eb45dc460389ce13cc27085330e9e180c5b442878eda216444b8287113a2244844852b11a922765e9852b118d221e4438e56913711bc39a8592913328ec5ed852517c9225e294853711fe23a484488f6850f0a1c466489197c22dac8448bda910f0e4c92090cb006a1ba4630806d010a02a42098e3c90eb297c462487391ce14ac607485f898e1a5c063809c89e321cc29b84f090b7216c29b852910c5216e42f852b13fd216633d81170a5614a44634847908e21e42938874908f14d473a4841910e14d454047bd9092149c4234581868a16023ccc78f0f561e647ee475792d6) (ReplayFast.packedGroup 6 0x4c03e86a90cd60094174832d0cce4c64130862c804b0cb4198807d1c8e03ac7d8833b00261ab41a882d903c60b9c070810702122f640f0821900da00740b281ff1bf21b9c012813b0f8d01f60758a03065a0cc400980eb0186046c19d87f504860d4451d8379044606540d082e303220f64773842f0802007c0c7807d01de142a111c2e90cde0b2416581410c56007c1fe80531362447432a821281870dcc0758a0301d60cb406183310e060384172824303220f32061c2e70186088c5e281e08447030c196833101d60cec07080db05ca0d443fa8a0306f2064403e82230a15030e196833101d60b9c19d80e101b60b941218351147608640b481cb12ee030c3b6424381d6440a111cee513ea079609d8868839f141c35640eb802603940e7812d11de0cc456282e9236a4584075865905560acc305826e839f039408d8fb906620cb40e78eed255a07b444584b10a0e294c51d869f111219bc4d880f6839f0394096418f9c42196208dc1a30235063617482c903c104ee09d8ccd07aa368209dc3e1078e333a012ccd71ab235a46c286c9004a3ef40c686d681bf23f405d4077a5223b94315402da46a0ae2009c013106201da009c7f5065a004c01681a30276037c356832d002600b40d180770276142406f413b827600b417181a10346004c196833106f206440c781cf0d5901f603e81e513cd073e196802d0662004c1bc81a303420b8c09d819100ee14240c7c351067600240c741919dfa17c41cd418f9b62369c43483c50206370206fc16906a2037a09dc077005a0b9c0ca81a11bfe49a2016c077106200b203ecda1199a0f4c6d2403182a63c02016c01300ee0cb41a8802d006205a48f8871500fa046e54282e881630e644f1407d85da35ac198832d05b2078c01d888b016201f40848e1b1b8636cc1e88dc881631c542da82ed19b200940588db50236105c70d8d2d1b6610f41e988a11b86161c2c58dc71ab604ec36480410dae09c43808243031e06441118d868237208c1b683bb11d20e72058c41f0ed2208a018cf4b006101f60828422806301f40098331065a0e6c01882e91582233203ec0130062019e07282e8805b004c1968351039e00b40b482ed23e236a438a85cb0cde169417480671b66497c05d406787920f1466c81091b8500b60e7801306620cb403c800900620ba41bc802c80630cc4196866f059225ac91a8655042900b61a8833b1b4e36c443483c502123702009ce470fea019c0b48e47065a004c0d181a100fa158c0168031074100b61988e4700ce004c03e85630342010c009832d00ee391c03381a300fa0f6c1a8816923e200b422382e7099a02c4716844108e246d408d85e687b705a4136402d87b2438c71c8e2d086215443f28592802701dc723832d00ce05a468e83df005a004c219839b065a2334018c44104d9004e3b4836f119a0e841748013006219c4335838702be03dc27f84d109bd00b672383df065a019c0b4802d07b610ce174867105964ac413643db805a0f7c03381691c8e0cc41ed80e11dce10bc05d43db885202ea016ce4707be019c0b4833107b61c0c01682e90866111c057847b00a61824901443382d210c405d402d87b60f7c03b8e47065a019c0b482e5005a04142118447015e036c23d84331c5a09b4220801f0396179a211c1090b2d0f6e03b8e4707be0cb4033816923e20d442f482e905960f6c211803f2406158c304c3ff04d90f6e1ed8e3909a238b22f4c3df1c8e0cb4033816906620b9406d80e1204a158c1368441003e072c0bf92370425158e0b480ba88671a643da856287bf01dc07282e90ce249a20e7c0e50e4d04b60f684b28237073c075808c80cf0cb403b8e47023601f403382e3032a06840968f2b05ce02c47958403058f118c13641e587be0f1466740b18fea0cec716835107360f6495d844708f63b6c057810d1e4e03dc95c8587003634f2033c0770b520cc421982e9059618ac0f282c707fa100c02980671c2a0e1c0af816101610e1e391859283cb0cb419885a908660ba4335862b023601f403b8e470c3a0d440f1839b0c1215741c381e525fd0e1e1c387f48abb16a4706862c870f16a4335862b070e38b42f4438782f63c8c90f838683cb0b2c16485cf1aea219c00b81e5047e020c045847b09a2102a0f2cd671b0615740f280711b2510ce08d807d065a16a4198864b0282233406d80e1003e10cc0e5864f8d5627aa325c07d1c8e2a3405d455d95aa1eec6c1438790fa0e1c1c488748237068c7a5407d911601de1968351066201dc0c082e7032a068c0d0855d0236192c723875106761c2403e88d90c9e11041d08da880fb0cec4ac8aa30f8e240c34388c5071201f23a8cdff233d192e08d8169008e01dc08d832d032a15740d082e711de37fc8da84cb129e192a191c3230b81192e0758f270a79132e0b4913682d72d5c1128a208237157403b82e30342068c198832d02d6046c2658efd0be30e8433381408997132c3e344fb9fae3b9c71d44cb86760de41a883d91dce0f367eb88d882370cb41988077032a15740b581a103460b9c0c088ef1bfe1ba48da84b107020f342838dff09620d4400484fb023615b46e28a5f1215046e2018f71023648f452843cd89c2141c2f8416b85c606840ca8e47025a16a4315840311b215b4716832d03461fd417181a1032a)) (q (ReplayFast.packedGroup 6 0x9161218039015a02cc07381ed11b222e427082c51ef20f1c1228b8f12820db454c824f07af298c27384f31721093e31b8d6f1b2234d412781fe86db25045c780731fda0e6c1b686371ade37646c88d3507ae093c20e89f686db0fd44c288a3119e0ce431a41ed81660db40ca818101ce090c07988b9015a125c07691b5088207b495883ed171e25044ec80390df6180c846436d8486039c07980b3117202b41628f7901b60db41e3c1c9042a27fc91b8ea9004e05fa1b6c497003e4ac422083ed13b200e44c288cf149e25e47e9910d180e128c3d583390f820db2073c0e704860b141e48697015a13841e3819503923de407982f913d603e40a882b9016a02142cb856f0d790f1e1218697058a02b427080ed1172007c78b8e7307921afc1a683dd01e60f1a1eec6bd0abe0234152805509250f2634b834b1d41039e12180ad0d42039a059c32d016507b6475861509d63804386829d253a14dc53c8bc881670f740c083c9048622e40f680ed1dca46d40a088a301660ce442b43dd848622e47bc80db1dca0f444b581c90432085402a802c87a3073491a82148793090c1e488b901da065424b895123690f2612181ed01e622e405684e1058a3de406d8ee5054619a49588403080e102400f81c902fe08ec1e383570aae21921e3c6a116e90a8e24c81c921be05fa0f6c0ad04861a8445c80e703da065434b82c501da055a0f6c8b9058a3de406d80f30d2e3b940ab8673003a38a20abcee5003e0a8c31540e787d63a645ba40ad84860b140ab80ad0d36059c2d4867301ca07b2056c32d0486055c1e883c9032a0684073807700720dc444580ac80ef039437480ed00ed039e1e481950302090c0ab83d100720b1407383dd0cea1a7435287d90fae1e3c3d58e0701ca1c747c883810b820f1c554890f19762ac433240e782ae122c1e481a1032a28bc2b8864101ce1ba2056c3f50d4a1f5c703890b11f2229c65d8ab101590f7e0f686e90ce6390c44443dd891626b41ec90f325c50f664d68f911c8624ba1e6c2c505d206840ca83cc87ab1a5c162848b08064b8c17282e887a30f240d081950486055c16280e5079b1a5c40b43c98486264c0ab43c79932328c5ac8a2303e2327a1e2c6a523421f643c7882f18d6149c61243798b3218aa165c59b0bb5055e1968243058a0b2c0ab869b03a242940b380f302a216a41aa85ed01161eda0abc2cb06f2090c01c88d9114607fc7f680b3053a3f6419c87df0fc21fa436887490a7637f41b1845302ad0de61658243007203cc1fa86a50fb21f5c3c78e0706f225e448883c5186a309c5a3833919763e7429d860d0e150f1629a89190bd60e24460437987ea1a943eb8e070fbe1b441bc83c50a6a174c8c28a0e878b24541e488a886f30fd435287d71c0e1f7c36887d9078a14d41b683c723da32ec1bc80c3149d0f1e3c7891d130a285c2f583791bfa0e042298e3a86db0db45a583bb16890f161fa86a50fae381c3ef86d10fb20f141e383c9956247b465d8a4f0186245a1e3c7ab0f1e24744c2886d0bd637f40f8838108a638ec49143c586da22c445583bb8c724612165c2430d2e0b2c0e8816701e60e762d492fe85970e7416588d9048600e47f186a5022e14ac29388de873b0b2c46c8243117200e416287df0da2131c34b81ff1fda37f44e481150d7a0d2c2af9191054a3bf493684448597090c1f5824300720b2c88187091546240c47090fb0cf21f6c98287df07da0e043688e5d0e490b2e12188b90072440c384890321f61f643c782cb0bd502ce439853501650de6385918513e228448f68a1686db217429a89f086a7114c3cc41ff83fe14d42958a0a85cb22e416280ed0ea50b2e1c084fa853f14ec87842438486222c1218463002605a40f28a8c84e305343a38feb05d20986334814313c9090e1218970821f15ec0878dfa848705a419680131386090c3c588f7107a17d2121c9c30d4203941b8812d11de1fd429f8a93070217d454d82e903020512115c48b00261a4c2d489ad05961e8c95842238cb2195c919801d1c2507fe430852710c507962aa87610fd61d94898410f843e043c11541e1853e4b920c7c41f0efe48947b7883482f73b944d6413b985204d629a891a81d709bc0418a34818714ec30640b38a4e23fa027cbd70a66300a020c3e507a637b470d8de8804b104426e401386e6004c012883101d60cc4059870300a60154077856300260094418833101d602cc381805300aa03bc020804f0d3e063c32c805306620cb415580c305d219c43d040ef88de10c4663826e81870b9406d8109020a164477286f10c5502ce009802510620104027832d01d60cec3fa835100fa079488f839a80fb357c32b404f80820cb4198801301d60094418833b0fea0d440bd84ff009e0e6c03e80550ac60de41ec846d0cb20aac7618e870c5d01f61cd87f503ca0f7432c835308ea446a027c4ff08de448c2ac8ace80830cb400980eb004a20c41988a3b223e158a012c0eb0f8e004c03e86a90cd60094174818f065a004c03e86a90cd6009417483310186463c0d08e470efa03ac7d8833b0d5a0d440f1865905560acc105826901de013c8ee83a106de110421685010c16273409a804102761744059413b9b5e0f5466a40419b62361466b8d2b1af2110c13d8040809f013c0f240ef8736079477886568187) (ReplayFast.packedGroup 6 0xf6432b846b084223243bf860b223a1aec0f6829281df00cc89b80378716041c237888b06e600dc2aa814d21460f74174816103421f94077403788de00dc1ee85610abe2b3a01bc88b08de03d401b828111fa1c0c087801b002e3acc1c3410f9c56104c892808b028d00de1b9888b08de043c00d836f085a1c0c01b8386821f0e8419481a11c56456417441078662041c019810f07d6077c1e2c0e5008d077e083810f07d60b140198f87008e3de40ca8697058a0e2c1ea83d8821f00cc08780e504d9071e0b385ca821f00cc08383cd04d9041e08382e7020e060412884eb071600cc087804703ca06360c6813b038e14d4489892510d60f148cd8920838f28546108c33185e0a742f7820c831b22bc29a8b48821f00cc1c5871d1f220a9400483810b7206342e0878d0f1e3a5c3e0810f0a6224948b4886a821f043c647418d922614c463e410784a2063406d80e1071613cc2208033008e09c42aa8109020e164c00f81df08d2071c10c410f990a287c58d872b021e322a128c03309a209b20c6c2e9059219ac128818d042a015425144d191161342279c0e5158d13ae1c580330346234408d84eb008e036c07082710aaa041c40785930b96108497180cd819a3d5428f44eb8716234426ec03304d90fe623483f889a300cc89b44a39e361afa23dc3970b9511b6019804683ff1f540ff44678b62055a222c66702fd110e36582a481134b8c206917f01121fdc28e443d87521f12219cc0318520ea45c1442397da14dc489441199620ce45b04405901e171a1c5c4050026206c019841101750e161c2838a882300cc208441fa0e6329220ec1c9039a25aa0ffc1ff0d7d105e34b84c7265644740468475016d05ae0b58c9c804b122c0128f908823222c8a64405882210148814411880a00cc93780ba81eb0cc43d280f505d110164459283006645321fec5f319090fd62df8f690b36329a128c2510d7d088e3bd874d04460f7e333862c878b246c2f78912815b19a433380ad09664ab4776922b0c550d3e33489e4854715841a7428f847e3904043808b0daa1b12056c0170cce02b499c862d04be1b0a143c62d0c5e16bc205425f9c820a3c1a7801d0d7100ce19880328487101431541ff9e0a1af2019c373006500ee00581fe805b00ec33980c107c2072407989eb02fe126c016825f016a39520b3ce73202d02b694f862a806702b40198167027a004c34d81d1253100ce1968032822f0acc1374033848603cc1218033022e07be0728f7911de2692019c0ad022e090c350803309c22dd47bb8161117201b40774033815a045c12188b90066029e05380ef05661ac2053c06d014e1ac2097d0a3082500ce12188b9022e00cc01c82c5015a04bc1fa86a5092a1f6447088d90e1206043d5859d1ef2036c4bb81c902fa19a433392e323be05fa097c8b900720b1434b80ed025e1f643c788e111b21c247dd844106d2060400f8f79039227ac17c8151223904be3528fe30cf631142968bfc822f045c1b8812f0486045c27088b901ca12c4246867c825f04bc1fa8243022e03947bc8181006600e44458be32342290a097c243022e00cc16280e51ef21a5c0ca88b907bd045e12180f3048600e401981ef0302045c88183f5025e27644a08b8f1f761e3452786031c0e18ec83f8ad2825f090c01c803303de045c881812f07fa0fb40d0819501da2b2208bc24301e60a9412186970d42045c56b8b74822f090c01981ef00720a1c0c09103054619ec33c81170a4e2ff2151c3c50ead0a1e1f5910283df090c079803303de090c01c9103054604be1438b87025e13cc2958626850f0fd4467828722521a92151c2a3025e13cc27688d70a6e2f02151c2431ef2036c45c81ef058a00cc1fe83ed256219a433682a287fb233c43e8a4f20ae2612122c493054907be1218f7903de082e07d821883df090c17981148067090c01981a103de03b446a41ef815a00cc196825b0cb107b6105865882fb0b1475781ec8067090c7bc82c5065a05f405688b901ca036c0f78245006611bc46c40338cba00cc0c8843087c33b940a0801e848b05f419680ad04860b147bc88b901ca036c0f78245003a16c41f08e130c550f86315929f07c1091619682431ef222e406d824511a90f8688183dd901a164a122ce0d246627aa0f7cee5054619a49718409080e007c0e480fb01e24474109417d815a090c1628697018e1afc35e834d02fa06540d0865702ae3d0430592ad05ce119a0bec0ad04863de434b86bf018e0cb416288b901ca036c46a81571c1a4afc0be801d01e607bc24d41f1848a1d3432e8667246618b207ac0130cae065407a81f107ae1d341228667156e088c31643d788de11ac1b6862d0cce1afc97586bc86db3e5c7208087049f15bc36141f18fba07c42048ab683e31f4c32b91b501b60af42b487e681eb195c0f8824f0e9a09143338ab70c5a10147cb808701ea3904361424f88de142a122c74d1c264cba0f8c7d30a1507be15e84070ad6447428840e782120862059c78d0f52229c44c88f90f7207c442d40ad816602b427081ee816702b412180b302ce074434d85a905a20b1417c81510d4203cc073899503db0b144f782f881cf16a40e8869b21523c5c1dc820716e902ce196824301e6090c01c80ad0166039c0f6875707ea09140c08b8f12820f5c97683391145))) (q (q (ReplayFast.packedGroup 6 0xecc0c2820d0059049608889a6821f006c164814d0cd60a3c337862c81ef006c1718a84815b3e24443401b803602b4023801b015a25c2066c16903dd006e072801a815b006c05680fd0e8e09847f540ad80360b9c056801b01ca447c1118562815b006c07283db0036038406d80e500260adc46a828d1a9a0082038c74704e2050c0df89e480c31494424402d96b622bc0998b3c80431ef429585351305006e174801b004200b44b88046805b004c09b802d00c208ac2458f9122c24ac2030c01303ba060403d820902d2103c36c81df00e20f8a016c013036204dc0ee81810c2201843fa83bd005a122c958840302d2068c0a0824300f22ba40bb402d805a0c3489b4061802601ec0308a5280f7004c0a84061856e04dc0ee802d198a00bc46e402d8db214c4396402b80563acc086402185d2006c01080611406168c0168f8b04a1018601082e90336006c00981dd030223449209119077a01ec0b4918f04b6018412f816903be01c436c407b8b4618b498c823e8043006c1748181002601ec46880ad03da03347c683e905420c044f68b291596008459740cd86022c6c2928b10815b05a47c688d880f701ec05691fd1e4e097c1be8812815b01ec00d82e90cc23e442a7867509c2004c15b80ad061a0684129852f17e502b600980ad136614bc4bf40ad802617ec35287df0da222cc1818457125637f46fb407b85d2004c0d5801b056e060403d8169034606843dc407b9ee647f4920807a80370ba4009801b026e06c405680cd08de03dc7f5817d214503de2378201014a043c2828a08819b0ba400d80ad002606c409b80f70aaa1f4c12d80cd256103de174801b015a004c100816907c602ac0c840ad802606c40ee8181056e02b407b8fcf03ca05a40d18cc50e06421477f8471086103de00980ab058d02b60568fcf0ac61d842aa81370c56101c7f5866913ca04940908081106502b60c080ad02d2068c18087f2815b02b4546826c80370ba4097911f002602ac19180f7002602ac00d8169032103de88f8013223203dc2aa81bf0fa6146c0b4918f25420186030885481ef004c00d816907c5006e00980ab033607c4942801b049e021c07b412f80260ba40ee82b703760a8c17286c7198a1c0c30c8eff010602040428471025e029a172c2a3002602ac17283238aaa06fc3b088130a350b960b481810f72077c150830103de2ca40108aca8547004c05585a31ee60a8c055830d04d906ee1748181002606ec0b481a38346271a0ddc0130156168c7b981bb0547079440941bb802602ac23181ba85271b4c4d9899d09c6263a12fcf270a42147c2b592b884a3168c9428f73049e101c128425ba1d61032129c3011635094604184792489093e7cb9105047d01864e2893312c625fc4b988ad044a0184691424396b62b2c5a683a906bd08c64d9853110a908ae32c8657245a3aac05a922f049d08263a686670c5a18ac12f86c3089e4a7c2b7801d010e08fa100d11f044501c60b4829700e207bc12982250e2e3a5c6fd90b70a4a2c6a0f7c301165d07b64c7853510a906ee4d38527131d06460c883010a4e2c42038cb5b15962d4459e8b6103760fbc0308d7100e234820efd23f126502b693480ad0a0a19b43b784b50c623bb414741a188ee116c0d041a3938a270449989630d9a00820d0c2a11b36065630991ee83232bdc180898e831b04dc46e417d824a0d3a0a8c7791f2104b647a890082371974134825b086200f446a402d8336168c942802d04860db203dd285253e238c3614033a48206c2016c1f107ae18b49228f9680270cb40168e4700f603cc009807b1d3204b4019811b008d04b6009807b00663ecc136411b802601ec0198fb3226d01ee0168e47005a01ec00982c50d36074417c815106aa022c274407b805a27e4019811b04a203947c8838100660cc41b9807b005a04b40128ac505d2060409e814106461e343cb8e970e3e16e403c8177202208946fa8b3282ef24842988c8a8283244c6508a2102d631f45ab8b2302b60a740bb412d84a208ac016411b808e01ee016807b058a1a6c0e8811b117203b41f5817d032a125c36e411b9116137203dc02d002600cc445807b04d9041e9668fe51f9208c415140f58d263f2410085e481df157421a402d81de206c01640ef80263fdc016c32d0059029e234842c80f321ac2988a1e806f0ce43d7402d806e01e4016803306e6011c198838b01c2029a01bc079071600b401b8013066200cc7bc811b0342029c0234079806e004c0f7838a80ef490c5df402d806e00b40798012805b01dc1738077006e00b400982c506620e2c03c844101b603841e3801e80f313740728077805a00dc009833100663de40c081a3031a00b401b801306623de48c781a3030200cc176812d070200246c8920b02d6109c1fa878d0f1e381c3e083f70d6a14ec20886fb07da143c3bf8c6d18e21cac50e402d871600dc0098331058a01dc072802d01b60384772841d028246d41e881910c9d00b601b807701ca0e2c00982c5066200cc0d180790b460e3c0168669041209b203bc03700260e2c7bc8077080618ac33382e480ef137401b80131ef206540d08076806f0cc4083803707160b141e486970d7e0d3437a4037806600dc4e4804706e200de077803708d903be1c5810711a2039409680ef0fba2b141748195231e) (ReplayFast.packedGroup 6 0x6a0ffd26f003507ce35789be824719c409141a183423b220f8c2d314e907be0c4841a83bf150c87640bf817e12ea0eec6391f8d071e8e59036836f154c203877e83470c240c8c19109da29220c8ca610a6e21da0abc06702ae299208ac3090229055e0c880670a0a068c7a581570381068e0338191036e068c0e0c30909e1068e7a581a28377487425741a38732068c20241b78b9619b42c741a788c23e420d1c11f0e950646033817c82ff19ec33c8a3e82fb0c2427e41678ede18aa0b1c93b09ce24f20abd2e50cc220241b7878082a3259c2768980827b41bc84e8916822b46e427a9172821f0c24506410d932226244b0882b131902ce0ea835d00e3411c0788f6080cf01c403340b188de0f72033c6a1004a169c04e4025804a02ec01280990e3a4532012ca8d00ce19c400980e524d2009204ec0130db214d4040406780ce02ec0338a8c81030c348d9403b82a64c82019c6eb0d99006e196801a805311cc0fc401b803603cc014813d0662004c01983b30102006c34b80330026027401d83eb06b206040588293061a011a058c047120619e424a409d8162006c014803b0066004c04081370d2e0b14063809d0cb20b9c0178e45021902c600d803b0066004c040869707d60d64285408180361a5c162803b1ef202041b49191006603ec058409d88ce0af431585150ce5020600d869700763de47f588f2807700a4019803b0102027400d40818036217c00d8697058a4cac8c88013036204dc282810309360a948428e2f01ea1b2c1eb874c8077006c01480c701e21a5c0098f7901fa00ec04040b1848a006c34b82c500663de407281fa8077217c00d4033803600cc076803b00360b1434b81ab033604aa01dc03b003600a404ec6970026031c078808183221af201dc03305ce006c0148697018e03c404e801b058a1a5c014932b01e200cc07681210356066c0ab81010076155489282ba8077006c34b82c5006600ec07680808077006c2ff8028806700cc00d8f7901ca004c0d1403380363de401480fd10bd00a60a8833100361a5c05980130076043c0d8801b0d2e03b4014803301620adc1f585f7198a10fc93b410f80360b14014843f1ea102c600980e506b202c47c840338662043c01982e7007500ce00d82c500521a5c0768115002600ec01981b109360adc93b81628067168401985c4822b006c162803b00521a5c07685e50cda16b449784b2807700a400d8f790232036c01d811503aa251208ac01b06623de406d81190d2e0b1417c8115058a40940f3817f092d04560db817d022900ee00d8f7901ca2364014801b1ef20394162811901b60cc40d381bb040e075c7068013056e03c434b9025011a059c15281d9040a00ec4478706807704243658ee7007506ee00d802902323de406d86970d45069e34b8f510b42071c0be864d06ba284a014c02902a303cc00d410f821e006a014c01b021e00a20a0c30d0bf9043e34b80b383e61afa038cf790232036c2024029805201c400d8697058a039407d80fd0d7a1bcc0a882a480e3006c34b82c5005203e407d80fd01c20394076801306620adc0598071028206040cd8cc50526055c08781a706c1050601480e1095a006a059c01306620adc01480fb01ca058a014c01b00263de41988029016618440d881bb07d6070401e814083830e840a041bb8026006c1988f79016606c401482b70d2e03b424d81a1005e058e66280208167006c1628f790d2e03b40cd81ab016604ae40784988167006c162869701da3de4014808180663de40d5819b0026203c38240338b86059a014c01b06623de434b82c5002600a44d683590b863e42014c01b058a004c19882b71ef203c434b80ed024206ec014802f006a00f466284b5020214140e081dd054900a600981bb0c22006c1628f79066200cc15b869705f20d2c7cb818101e203b409082d91fe606840b981df03de1af448f8f13010215bc0368163089609bc0f884b500520e048a680b30b8203bc476812b03d61bb20f8c1030952110a0f7c697244e14143bc86bd00560fe20efc01b1ef206ec0098331031907760008061109506fe2828d1a8377004c00d8f79066200cc4bd41a3808e0c342fb41a180263ba2053c469014e3cec2cb40299b3a351c6c78d55005234ca0c8c081056a3512040c08122d505f67f285151e55045634b92bf022905460fd849280370cb400d414d97da31a41f78c9c8287036c070801e82830a941de850b028238643834141854a2dd4285861e826718cc7dd412f846e0f7c3ff410f856e33140d140f59c5e3c72008c36b002210e2066c3011651006e00d8695019a159435e40cd8036272426580f5019a006c0878249226d043e07a80cd229903d6186801b0532004c01083710035033626d801b8662006a04cc0990a6e25f2012c88d060a00b200dc02500361a4c0ff92cd02d2011c7f2869303fe4b340b4855504d90096066801b0d26004c07a80e51f2202c41ac84f3004902c62d080b1135903d607a810f226d03d600d86930a0a039425886bd0cda03d2087c0cd02d103de4d7853110a103be4d5853110990336077801a805b211439e401b8662006c01680cd01ee132c22085f5140503de00d814d019a05a4136801b005a0394562402d805a294c066c7a5003500b607b801b00260534087816911960f8c0ef80cd052e)) (q (ReplayFast.packedGroup 6 0x1e7c3ec878f00fa05e40dc81810346188a0dcc2090699068e0fc81a30b3617ac1d483810bba20247c881b901cd0b2e03d80ed058f188c12fc48b060a097c87283f308c1097e245830502520b3436e425786120c344a39169125108268c981a282f33f9c18481791bfa27520d1c309154227748b48ab280f701ec12f817d00f701f42da807b0a0a068c009899301ca1de425a41c18b2e478c2c841a380f614142da807d004a08ac40481c080f701f42da8a650026264c072807b06790516350801b00260b8a03ec33100f9029e34d920105f2075445e40858392064c10a407d8122021449e867b00fa00e40d1924909da1a943ec8773014e07c449d83890906129c29a814505be20fa0f8c69b0a0a12f42f281d50b55029e92484ed0cf61a840ef871303020092042c0f3034601f40e8869b0412021410480a703e1082617282c683470b24532825700f902e688f802480fb02440d1826b127a082405c817f00721a842da924900fa13b41d48de10a0a24ec5a783890622373c1cd82bb05b1068e30b80b982fe082401c80b9127a492427681a304d60ea487b82770a6a24ea13bc505040a0eb2135c309061a250a0d1c025030209aa05cc1a302fe00e405c810f06960c8c3ec87df0f1e1e7c368834f030207e413b82498b6e0e248d8890d0492474213bd3050b76166416c8f8b0eb507e62da868d03f21e1c31c82cb04ee42621a7c34d069e0e2403a434fa3a2412c486434d8d1a412c3c3434b8412068c05c819d87d60b6205cc0b9017b067401f40b9841202dc2828205007202f490081c90326161410a8219052a0d0c1c083450172236c3ad40b98eb63f743c787c11fce02e484c43458d1a1e1c390929b0c010d0e07d84b4816f14141028697098e1af42af80b707920d0c0ce9200834700940c9819d058e00940c0817f041200e42828dff095e0e042e087930fbe068c3524209812208221a1c1cd0d81082610486a1127e14c487b433d861a0182153c52f03bd082610482c884d71a943ec878f105e1c4c19e42098c2e04540bf80390d4a1f643c78a6504120b3c0e481930c7a085410c875b054e3f741c0826b11c9082601c8a65065e04540bf8209007e188c22081a707024c14131875a841300e408a8a6502fe06048d0875b041203b416b4053847a1b7c1e48a7a807f014c01f433d861229a219dc37b1e550ca6186898a861714cc0ef42e38cee19ec186899e83f30c24277408586160b6404281f908820d0c88441f9854e074434d80ed05ae084c02990250635021600982d901e216d405b8469010a0b8c16683fb03f10b8e1aa904705c50c8e1848a90861703c410388a5016f11a404684d700d202da171c2e305b107c6282820503a21a6c07684bd05ae0c2c18d924b059a07c42ba86728637022c838430b83a21cdc82382cf12c9095e076832f0615029e0788257063614141f58207114a081420980a686374b9c00980ed0617188c182c48b08820fcc8ae42e5802629942828025033a064c07680130b6a0b5c6ff90e505c901ae1c69220807f01ac0718395007d098e076883d003d0826104838d0802098c21742e583c20702171d30101190b66184884685a70d1482142c986120c9a163c01302f9093e31b83a50c6a0d4c3f6423d891615a4931420f907a18b411e801e813b1e9c18186a1013a093c00d820f15c509c697d8fe2841f0c0c350809d049e006c138816903ca083a127c6a112be004c177422d88064b9204ec303013a0a4c11680ab013a118a055c01306e20394055422d86060274107c309089107ae423830b00410356160818901aa0b8204ec2710b6a02740b4820f03d60146245832f0e320134151811f01c63b9c028420f865a24d20f5c6a1002628c452b80130d4228c40b4809d04e2144c127832f09ce3f643ec8303045a1bda0aec1eb02b9030e441853514f9027613881690806027410792e5070213847ec87d90f1e0cf47c5409d8d4202740b486af04e21a84518852d0316144c12784e70676030a116c78f0a6a21bc1168ffc8187030c3f4404d91de122c7c8812900990af6237907925990aee2378403085a09ac32e42a389161dac71d42a18806083c1c083790b750a66201831a85272254298829280c31cb4298806085271494449428d880613e2138c28d04e2004c147c30323110a363508271002614dc36c4271925a0c2447d422b9dda4a92012c157004a08ac009830d120d08ae012815703230c248a241678cda059a012c0250322004c4c98140832305f40e0822b14ca1414404848b140a00941f580f30072055c0f0839f21ca0c240c88a6e845708ac532852f0a6e004c186884a84570094350822b0a6e14cc138801b1326239a138c1c107d640ea130c4ff0ab508ae012822b132608ac12fc013028108ae012803904be0b340be81c1091649a428280ed01e6038c36e830903230644115425f82ae05f412181c084af1a5c0e8839c84a31a5c2638250830b061412b425b8b52486a128c0c70f061af2083cf4f020d009612880251269094e10f91f484a30c24350801311f61362127c309060628ca124d0f50786402a122c59b0f221e74855882e8487141452c8fce846f166c5d3422b9fb213c411587d91012166c3c78f42845729a429b887e804b1a8401241f18b5a07c2111c4b708c908262d7874e840b12343a24201a506) (ReplayFast.packedGroup 6 0x4a0c0a84011809a185c02680130056058c4778fb900fa00fc0088507096a12c42d5839500e3064c0e4895b00e1004647783bd082a16d400482ed065e35246f4806f00220e047c880458ada1172008c04522a216e40bb85310a560b7c06880d302661c6c4148227002100fe026816311de00fc1ca80752402141c2d580e78326161201fc8ef096619c424782d7007e161437440758056058c4778395240244dc2458f8b0cce01d203ec0ed05ae0cbc01f807d0bc101ae0158183229901362da806b2506058c015804d226e037407182a50d2e004c079823d12ae1b7c029825f232203c41e4805510ca08740e4874308c20e34365404d80d64a0c01585b502c644dc47786970026122c4ab8f9102521b7c02989ad00aa0134226863f0b650136026833280d700ac40d913702c6042401581b901e6073407186df031e01aa04bc2f91e4e394c815406b81ba038c245881b002601e48a8806b0cce3e2c0bb809703e6051204bc59d0312122c97185b907da0b04112872f20e901ae36f80130b6a255c0bd809701e218a40a2923d00d5025e40d8013012e25dc1c081c901cd0736084881b02c600ac0dc80f3002616d44778f91070207343338f8b028a025e03c915102ee16e40c480971ed105160098629143203c40a2923d074e09ba04bc78d1d2e025c160822523ea249a0e6c48b025223bc900866101e6004c4ab89ad039a072413185b2839b0be40788103028a431c18f90bc8213058c015810922b644da084d15b021106f63218f8a821316d40dc8009037a038c36f818f0916143420a81090cce3e2c17681771bd207340e4846103e70e348fc41cd83c60bac6bf820b03021bec09984391a2e39c2084c0790b6a06e400481bd01c61b7c0c780dd0916004c4ab89ad0eba082c1768177039238fc6b784610b5643cc0c4838d0212160c52d407780ee32aa0dec5b50cc2141c004848b09660e0407988ef077a04a428684150026078c175833301da013400f82ed02ee05940e48de9218a1c6c6bf827b0872345c0de41b981da097c89b81838a0e388a0bccbd707522fba0b1d15b02a300ac8a6407d891a01f20a2c48b0a79046e1fe8ba2822b040c10c410d96a22a7461f8c6d0582062407bc685103d01f6338866d0cd2074439b831b249501ee33692a502de18b2038c1c900e23fba03ac6730b62098a015c0f300550186196846f0026264c282871d026e046c052402b80ea004c0158061061a0544273896880c300ac03a8013061a00840a280390d4a1f643c7807b00c201f42da80f7030206c484291a10b7a166408683290a6a2142086cfd7086e012a07bc013004200e435287d71c0e1f643c782c50d42006c1968f790232110406d8143017203dc29a884306ca213a07bd11f021902e636e90250165018618680130bed00ae03a8145058a1a8400d801300f601f401c85b513260cb4072818100c2141438e92690b5612d4334866d002a05b4078838100560be41d88335241a3aa46248eff198a063488f85c107ce1e343c98e070fbe2a2c0f98fd90e4213b44cd406180f601d40728013132606041968145007202e4186806081731384330833c80c31a948d087d900c21e3c15080f680eb02e408a893d02c601f401c867b0d4a1f643c7893b0b6a49241c48535030601d20a4c309121a46c44e983bb23a1045605c807b00fa00e42da810f022a05240bf86a50fb21e3c1848179054a073434b803902fe1a943eb8777121a29c435e83eb0a760d9c5394179821e0c240bc81b9149505e6184817f0d4a1f5c3bb87df0da21e7c3ec878f0b6a05e40e6c3890a6a17042f586ce82f305fc4868a71236247ec2f59193211229cc1c08249116e026a0a4c115017201ec0a4875505b1052603e8039021e0c8c3ef86d103a21a6c184911f02f205240dcc53510e1052601c807d0d36043c19187df0da205e418487d90f1e3f7c0a44179861247448d889d3230a05d631b8149873a026a08ac2c9017301f42da8115035e05d405c8115127a19ec01c924909da1a9403e814904d61a8449f87d90f1e16d48c985310305052608a807b067a03b412f411582ea01ec03e8115027314142ff846f1eee448c0a4816104de113c2bb80f91f9d04560bc817f00720454352807d03720e04311811502f205fc0ba807b00fa00e42da8f9101c607340738181036a46840b781390eb5073624581cd0392069c910844107fe2a7c30541b98fb21e3c0dc85c081cf20240738f9083731f643c785b50bd61b3c298866282f301ec07681f1058d05d60ba893d0cf601ec03e8039249213b40bc81f104ee0ea413541798d4a1f7c36886a104ae24fa0bac07d00f605e428285ab039207c40fc81750411068e28285ab059e131c1e48469034505d603d85050b5605bc0b98181040a0ef400c8039061205d479b821504e20e0425581b90d2e0eaa138c5b5095e0d0c8238493066a295494984ee837301f401c85c10f1e1f040dc4215807201f418481750b6a12d41c085c10f1e1f040dc82a509da2a0c2958876837318b40dc417582ea09c443f852b152d082610a8219041601542588f1b208d07e60e4850500fa00e47e7852310120e04105818102de170409c87930f1e1f7c3e0832303730c2404d8f37037213b4544872b13a906e64e7829d0689068e28280f90b2d05e61658115007205fc35287df0da2)))) (q (q (q (ReplayFast.packedGroup 6 0x181490881d10d36093c099405598061a045c18605073a30bc0fa83a4809701ec00885b500ca012c34b84c7054a031c9958417223a02340548f3b00aa098480a83bf011d024e2938a9c811f3a7c1cd86ca809701ec93d8011002600ac06b802b002201ec032808f012649ec17580f30026012c06c8b3b17262ec4160848304521ccc06a40d98be604d2025c04b16762efc5c98bb113f62e341608483012f062440f404b8026012c5a68c5b048e314416084270312166c40f84a10625012e1c4848320721394299804b144a27cc04ac59b058239e2025c52703123ff4086878d0f2a3a5c3ba84a705ba2ae473c881f194e16646558b5b17de094c0254093a4f630dc6148b83142a2d2490885f30cfe06241609193103e1e3424080f31c0e3a5c24286b7098a130a047d27b002603cc88f808f14da14cc53f408f9476023c049804f0a662fd417f8bf1012e2cf2049ca3b011e024c1c48b3b177e2e4c4fd8097176d024e51d808f0a6a22bc0478093223e013a049c2c10906024c5158a270d022ae2049c2c10312447c2998bf5012a2fc2047cc37142a2d244488c2f06723bd40f7911f179d019603d927b0022004c01585b501260a940328009011e035e53f85351109023e008807b139249ec0158013011e035c1c4927b005614d407b8ffd0f2e1ccc45781890a6a49ec16082750942036447840f7a4f621aa06cd27b03121f4448d40d7995247345b182c11392315c24180f6811f49ec6148c33142a2d240c482c101e6300c3e883eb09090196049807b24f600ac008801300ca29fc299852714da1d5454e406580f603cc2da8093054a49ec0158011002603640a284c7114a081c046816124f600ac0328605071227cc64d852708a6428c5a840658c0a0e2426388a5040e023404785cf0d5e49ec01585330a6a149c03289d70eaa281a032c1891ffa01943cb80d709a501967fe878f0f821e5c38f8189053a326c8cd8df5230a096421d822100ca19143c286e4828b49ec299852717e61d5463840d98b6a0a946198a15169218140c4919b0f1630ba049c07b24f6004c015809314b62af44f08abf148e0ce430280d1156a18e433f814481a3004c93d8a5b0c0a1a6c07981d1151e1a040ba8144812700ac03d927b0b6a004400981510012036406880f30af205cc0498b5b167604245a64093884e05ec0498a1b02c631420bdcbb113f6058e19c86390289024e24182c10712139473c85330b36024c51240d18b6a00240688cb3195247345b1859b0cfe0b0418984a11cf1036661b8c29186628545a4833901b10546015807b24f6004434d80f303a2058c0a88b93169a286c302818923360e7462a41518056004403d80f302c649ec34d81d102a215e40b9817b0f960e2430284e50a6614d4049886a82f7177c59d89f307120a740c4902f0a66149c31b8b3d16a215f45b040938d02120c0c48ffd0f1a1e543cb8e070eea1d2438f84a706720a7435b836304b2152404941738b6a2efc5158b650712181429981892336326c5688bf51962114c560829882c749ec34d81d1117e05466198b83142a2d243028189233604ca0a2cfc32309035652d8b3b13f603544614133873a30ba094c81b008d025e0c4809680eb206c03a4109846e03d63cf879d0fe21f0c02040d3808a0a22068cbff186502de16f8728812f0b0404ac6812301010631c8040810b3a54300407b9036004403ac02b008d0136298806e808b460c3a04041884a416201fc69705a500460088505008217fc01f85ab1eee00540e480f302720abc0c9807104260414934403f802249ec01585050b6a00fc19781e1013100fe0158011008200fc0e485b524f6011407184611bfe021201fc0f30bfe00fc0268505091603c407c81c0809b00fc07d8505095e16d4009822b24f6084c86382b301e202344e8809880830044020804d00d302dc05e8505040a16ac0c9807100d249a2026c02b0022010493d85050b6a011407180dd00f611846ff804d00ea021604c8505095e078416682f71ce501ee00e819300d101362da8dff095e48ac04c81e111022a7c2a984d6808b3f3c04c4041802200ac022804d034614142d581c9008a010403ac0fb0435010628285ab039216d493d81f1041205cc0c0800901e6011414a89ff042201040e38f1b0572411c0459235095e15dc17683811be240bc44e4041852a16d40048505037a202417683811bde40bc679804117750136015801124f601142da809901c6141400981e110120b341cf822b1ce60bdc10540458a0a49a43348671008a131c35e83c90abe02340b089de808b141425a926924f6004c2da803f0b5607c400481c90412411c0c0816f066a0254022821b0e0601ec1768d351b2209346cf40459f9e3f0478d91cb037d00fe7e7927b01310046026803f103600440b180dd01c600ac89b82af065e25dc0c981c913d500fe0268011007e058c03580e3005616d4022928300a644da034c4610392082a029c05301ea01a49814045809a004401f816300d603cc06e80e3005616d48ad800905da0cbc02289770dbe064c0e48085012e0974222406b907a0374071846105ae192201fc1830056004406e80d100d500460158011250601342da803f11de01d4069913701eb02f490086970916014c07a82ac81a74a0c07680d184be44da03ac0bd2402039c45e403f8022) (ReplayFast.packedGroup 6 0x25b4000884c805f00bc0ed4037937a26dc4b689b5132e379c4d1402f8ee20712015cfcb0e11009e384801181e6039c198802700ea039c40d8011005600bc01b85b500360b9c0418779244e02ea041c32d00c211bc0d89085086200d4078828b014d00de01b8033056e0cb4173808301761c7404c408383e2463c2da81b1210a07646c08d431b2e129444840378b6a06c409b869b058a16a43398f2b006e052c05d871d0a0a384c2c64037880607c424d402f9036039c0158027058a006c1968f791326046406d80b9128a09b2013c0e7066200dc07382e7006e039c40d801b002200ac2da8027010a196413485b50022206c073801b00ea00dc09b832d004e00ac042802f016a022c04381b103021964754904724d209b495883ed081a23f41c083f50f1a1ea445086211e7e25bc9058535229500be0b68a66804f039c196803700ea206c00d80110056020c01780b1010e19647548027246902c600d832d010601e43349269016200d401e80de816316d40c64079858a4932017c02b0022206c073801b00ea00dc19680830b6a060430882b700f23314017818c810716d47608a6b007a19b4259826d0c8202ea01bc81b01ce006c008802b0b6a0cb408c83310162021405a808301b200dc02b8158806f00dc49940d983a6299a05ac6592216195a058c0e71ef2036c198811913260cb403a881b0036004401585b501b219a408681330162254495884070806050c1d1823b01f203c407e808d0b22165c1d98385016a3d040198d968163049c0a8801d047604940588a350cb248b420540b18162472c15a8658824b184401982b71a9a354c42a812512c505461f09233047e021c04580f90aee19642b3413381ce04647bc80db11a9043607381191ef2036c772801114d503667bc80db02320cb4162801b01b20be40788f6111a903667728a6a810b184404240379396270406c89c512c618ec01b408580660adc0844079939621544e080850a56271c4d38537051a25fa03ac0e7066201d42da801100f2043434d881b005604ca03cc01100f2206c2da83b280f30044086881b0056039c0238181065a08c42dc914d226e01e414b820d091619040bb413386b244da086c81b0056039c1e28f7882130bb46cf40e78056206c08680e70212221409985230a562a72084c81b002200ac86b802b0022206c09a802b0022206c08680e70a46058a073c0e7103600ac008810d0212054444240e7903600ac008810d02122afc4428949157a039c55a853714da07c4099c53514fd042601580111036435c0848135002216d440d810d00560ecc0ae90d6821300ac008881b21ae04d40998109021a00ac008881b21ae16d4282832f223e07840b1c52b2271042601580111036435c4a590bb026a0c1c084415d83e20512084c10d103600440a2881b002200ac4b981f101e627040849212826704cc01580111036435c0868151a23e051629b81de826700ac008881b030e16d40d782b7006604ca09ac53523e504ce0ec8d64821b206c01591510022206c49f802b0022206c29890d681ef18dc7ed40e78c0e19fc31c82450f86194c0fb815c81b319fc3408998810b021441740d79aca080c0818cc281ab14f446c40d1859e039a054c5031ca102562d483b508020e341bf407b8f821fb4020404f8b36344c4299096809718dc35a860503e9004603d927b002200ac025804f0b0209b2042c78d0f1e381c3e08040809f012c197804f00f649ec00880130056021407980a90a6a02ec44288c3123617cc04a88a110d6249c46188f1123618ec0c484270879025623785b5012902a62da8c3718522e0c53f8a151806109c2f9818907521f144b780bb08de025641e829904d90216027807b002203cc015927b010a14d42da80091236249449388c3021223c2042c5b5001230dc6148c3317060424601404f80960cbc03d927b002200ac0278055a23e02ea027c02b0026004403d927b0d3603cc0e8804b22120cd40278535012a01540e188c280ab14d4136808500a9025693d8013157a27840688abe810b120c4784055817614d4435818911e214d449388c3066a24942728681097e4bb429d87631141013e61b8c33170629fc50a8c030d0218140c492ed0265012e03d804b009e0abc02a8697098e031c3588d4480ab012c027807b00aa004401580a924f6004c61b8c2914fe2d2419c82c124f62e0c2f9859b0cfe16d404a80f3010902561c0838505020fb41368c07057630ba042c5bb1cf21e3424084851c0e3a5c55586b6809f01ec008802b009e019693d83eb04d9013e02a807b24f6004c01580d5009e296c59d8bbf17622eec160867f0b3647b43f6878f0f9a127c300404f8096015406a802b00f649ec2da80090022004c0488533071202142938065009d021662b8b4d18b6314404291ec80cb0e24241903909ca025406c806501ae1e6c5ad823716c9036655f81091569035e1608ab91cf216642cd8c6d1f16329a04acabd16c60254654404f97de013c5f9810917e9035603d927b0b6a0024008802b186e30a46198b83021203cc60140558096185c03d804b00aa131c10388a509ae24dc04640a9a4f6023a02ac02b002201ec025805500f649ec015808f8a6a01ba032c78f0ee6170416f84a680ab49ec0e880f30d3616d461b8c33242201541c2927b186e03cc60186811706)) (q (ReplayFast.packedGroup 6 0x46401380391a9a3ebc00580730e062a6412581fd01ad00e64268535130d00de498830d144100be00782c501ca004c4c981b1026e0cb415b802b003600441de802f0e3a141493492270cd219b44448005007600f40b782f900f2483404580570aee18b46628036805f003c072899300260adc015801b002200bc33484b1096600f43f18039007f040c6624039932e24c44d589bd137626d44dc8541068100be00780111326004c1ac812c8057004493d802a8047244c5ab8c69029a05ac0888d50801f003c017927b009a00fc0088047004601048a4803906150136008802f24f6003c02386ff0045011e092854a808317342e281a90cb500be007881b0afe00bc007881b127e042c153403f927647ca01cc38f072e22f2017c00f00220494017400f804602440118617001d00be40d80230022013463e400f804600bc0cf803f008e055c3c4819d0072003c011802f008e067c0ab8789018500e6011802f033e011c0ab878902bd003e011802f001e011c0bf8039033e055c3c4810f0d4a1f5c70387df0da2014c020890d0a6a0152020c0390081014e011802f033e011c0ab87890b463e2c16c4047804600fc93d802f00ca2af449c927b001e32a40cf8505008e06ec65683990722167c4ba920103924944117821f00a608cc65982ed01062d8a032c023007e49ec017800f033e01a4035810d00ca49ec03d8cab0d0a30dc1768bbf157e01dc6588ad1090617e42cf80d900e23ce203dd27b05ea49ec03e813b084e17e41d480890b96477403d8d6d118e13942cf80df14fe12e416d8f388113109c2cc80f50bb101ee213838123ba01ea03ec08f170501ee2fc83a91ada01ec3b9807d01ea422203ec09b016e30ba038c2db1ad901ae034803f24f600bc05d85a31f1609b2034c023007e49ec017819f0a0a057402381bb07320e444ba920103924944119822f00a601c493480890131014e34b86bd05f209742af82651e21011e06885a320c625d201fc03f059204a401fc81b004600bc0cf878902ae4532017c03f005e49ec00881910022108a01fc01117c600be017927b007e004402381451299011e0088858807f008c034802f8022011c26787090022011c054802f01da097c03e80b8805f0044023806b155e02a401180bd005e00fc029807d8a4a049a035c011008e02a401186af00d601f41978441025902a68d68c7c80d7011c0088023005e03e401f4047802200aa01fcc7d189e2eac64b80b5193900be06880bd00d623bc45e402381e602a4011802f008e004409281571cc2150c49e80390d421be407384ed0a6609ac1de893b075214146f0402f8272004401180a9024a039c02381350d2e031c2ff83330b0200bc01f4135804602a409c8011024a039c135893d0d421be4276804708de00e44a581351fb2449490287d70a763fec49d4139804602a40a58151127a19ec01c86a10df213b484f87df0da204e42a184591bf904e60ac80230152054449e867b0d421be4276909f0296004409280391296042c49d81eb027a168409c86371f160c4209cc7df0da24612054c0470152008c09c8bc5223e055c0d28162827304e40088191004504e600880a90046011c4a68139028902a60548023008e052401281a5032e058e4ba817c829302a40118039008e458c0ae8159029204f40afc309108104f608783230fbe1b4429a82d91f1a0154061c3090185015609e835b00a90526087803906461f7c368814882bb141455d40a98022008c4a9875f09da253405485370a9902a60088023129a02a40a2c53514ed02a601180390022254c33d88bb0d4a1f7c36889db008e14140f885ab040a22d41de81c91bc235f42eb918480ab194c7b38639122d008e011804700aa49ec87c80a9028904d60b0815f04de1974916922f1d8603b408083330b1a406c8a040a9a1f2042c09a40558046011c008927b0a95008e0798022808b13dc03f4023804602a4023881b00a9008e0119163008a05668e98332808b02a4011881b1272206c09d881b008a0436601853511e1011640d80450175036641a92a1077a0ddc28d404581b2206c3e785f904da3e341769185008a228206cc81b01b102c69508d5f016102a60118a87008d008e07980110046206c489810d0022206c489804702720562011c0110046216493d80468047004402380a91226008c0f881588047011c00880a90a0a3284510829d1756244c6278c9700120ea401181598a6e2fb2011c1e305d608142d583bd039236646bd8209042209a40b78ce71a5e362c75c8022821b14d461040fd8bf20772053cbbb1452315c6548b63195a0ea40534047808e0b24023801101fa04348d641518612416a0a5c30d240d04ce5e292590e1d049e1848a94824b0c3499440fd808e0b2407e8047021b042c53240fd8022011c07cc531129902c68ee8428808f02c440d80f9127e206c008804718f9039e34d915701cd03e640d91368163206c058915081cf1a6c5538d1d221e00f450040df8d02037a058c3070161037e89d9295211102e629889128163206c118881b226a206c0588047a29a02e402340b18a6202c206cca150a6a21aa05cc393209a3e440d380e30171034e2d1925a81730ffc02140b58bf2034a058c81b0022244a053c2251b1902161ba91dd0b89020e160833903d100ae348802a80eb06d495290808003) (ReplayFast.packedGroup 6 0x1fe842807b9d2210ba017c02f21d204ca017c32f0052065c12081a5092e1b1c01481a505aa04cc08f852106560fec0aa82f0805300a40248029005e047c0cc402f8052171c2e6866d0a421da432b4029805204fc03d832d042e0ffc1d3802f0cae01fc195866b011501fe781865880f700a403f808308e6021c08e807b1d9e147a041c029027e00bc03f846f065a182c041808901171aa40194089865a19a428d923d010b1a3c0194083a38a1a2c019407f865e09fa017c32f005e01fc09883490c16020608b865e80ff00bc197802909f2196415982ab04de182c235811d00f6147c76e806280f704748908a9e805f00a419683fb07fe085c28c807b002a00bc0aa911d0cba11bc210860b068e48f456c805480db085c335832b02aa1aec88e865d08de01b491e407b8cae108488f83ff00f501f62b58131147901ee0d3805480db132486a80548053447c32b832f0052100c03d84730842090411c8019002a38fc036865880f70cb410b406d8c360cb415a806d01d20454257406d9f220152014c3250a42122c014842d08de0152014c32f064a0c74014806d04de0054237846b0a4219b4334851f1f161afc7df80870ae500a61928521091619a4190802880f30004520800100f2227c000853501562bda03cc001163614c444f40738d4201aa038d0cb00da4344021406b80020c3a00ec8f10752230a00bc01d002e06d201dc679007501a60a7856c80cb100c19f860d0c5e14ec10f8e4d1d464b42030c0011462004c040405786720a1202ac00112b2015417d832680ab00044ac8013060217da029c00110f6014c00989c080a70004066404d80021b6a023c6810c6e3daa01dc6870cfe2cda002ca5d00760012020c001146100fe0008a3880770f941e98daa807303944014037800224d2019c00112b900be16a832a804b009432b4027866605c4195402580563c2c7a584470dc6009c2d19315205600940b680c525210096000802b1e160dbc22385a31e961b8c98a848b004e40ac0178e310bce009401981cf0d3d00ce0158f0b088e168c7a586e3262a122c013902b005e1a3c019819703362572019c02b0b463c2c98a836f09a900be3398e2f01964a42015d0e70ed2378a013c027258e1962013c4471e161b8c2ab918a804b0094361844f1e16195c32c86e30ad64b1a012d0a722fe1b0a011c00102d1007e0b781b5002640b2008c89f0a6a14c40088af716362c4456e840303ca122c2898f71160a14ec00f8b290752008c59982bb09f1008e5948b37053618ac2d18b22803f00442be8b10802314ac44f400f83120b041128f690f1a1e5c74b871f120a0c52005c00b00262a947be80cf00fe31f400787970e6600440488a1e8023062400082e1057e2c6a007c20509122814007801f0016004c55284af070201fc63e8091143e3ff408d869903961a8a007c0dd1ef9002e4d98371154a0bf40008b1a800b333c1e58cd0800303cc005869b0002168400782c51a3a2a9c0cd82d1125d0006007800b0002036c07090250d36409c007800b0d36000407282c503f60042000c00f0026002c000911700360b141968331000a1a6c17c92310cb1004600780130016000488b80db01c2079c81280e5004e1a6c16281430932048c19d837b0502004419881b080230b14008832d004a0cc43268022800b004400780130016000419882c505d204dc34d81d70fc6001401a80f1121221f41ac88ca8003003c00080039fee006a000c00b001e0b140008f5100061684162819b065a02ca001c00f00161a6c0008003058a050c73982e70b99000e005869b0002003c16282e90b42066c90788890b89000600783310022003c009800101ca00e415b800b007e036c07090250d360b140ea88970bc500060078011000208040ff87088003003c162832d00161a6c00082f901e20d54045869b0f6e179a000c00f005600bc162801306620ba409b832d00161a6c3f181b31c1a001401a82f300260cc416282e9026e0cb401380f10242004401b82b703620764540841f13b2000c08080010f6e38442288592805f003c162801306620ba4005802f03e200ea017c00f00260cc416282e900161a6c1ac80110259002e017800f05ce003c00580331036019c4c980ba8067003c005802f01b628da017c00f058a002c40d802f0066447c174819b035625d4009814112ea02ea019c02f0016003c16282e9033606ac4ba8331065a206c00d8013010a01048fe918f028200ca020c00b001e0b14174819b03561b1c45e4033856e00cc0f682ed02120654053402f801e002c40d801b005e0cb40788f27008219a406a4041801e0b1417480ed035600bc0cd812b11b100be16282e9248225ea005c011001e004c015800b00720c3442c400b8016003c015801b00260cb44c980e5066200bc030803b8ef2489a017c011006e03bc1868913194a313c20f8c7d052e3a740ad8ff88017003c198800f002600ac00882b7005e002c01d80e100723b0401fc0fb198900ee009800b0362004415b8709007600fc84283bd008203fc77f80af0b2d0106662849312d900fe00882b7007e00e201dc01100360cb43848013001606c409b8037056e18447d78ec11cce06cc7328035007a2a04078808b083e04841e0800113b2000a000c0010b1610c443e4001861a0002005c011002600dc15b86111ef2))) (q (q (ReplayFast.packedGroup 6 0x4bc05680b9090e024c15f87b302220cdc39d83168083008c020911f010e4cac35f874d063a0a1a043c02302ce199c044862a80830104043409b804614a4010407fa2461cd40524067804e01fa026c0010146009c17d80670026026a016c02d009900de0168036805f00b4017405b805a016a041c02d01050076016801c81cf00b43774053805a014a03bc02d00ed0046016801081c700b421940e1805a08c206dc02d02f1035e0169150813300b404c40d5805a1c52069c02d04d901be016806e81a300b417640cd805a47c2065c02d1f29031e01687f8818b00b462b40c3805a2d3205ec02d151d02ee0168bce817300b457240b7805a29b205ac02d17ad02ce0168bf2815f00b442a40ad805a234a055c02d124902a6016886a814f00b453f40a3805a2cba050c02d15ed027e0168cb2813b00b45fa4095805a2d92049c02d1679023e0168b62811b00b455f408b805a22ba042c02d124d01fe016897e80eb00b450d4069805a2212033c02d1389018e01688f080c300b444f4055805a263a021c02d165e2ccc31b8b36807b00b455f803d008500b6000802c809b00045f4402b8a0a00aa01fc04d0026018a01bc89f0d1223c2016c169005a00fc35085a3006e01540ab806700ea14cc0304067832e01a44ba4055806e00b401f815d007e3e3401086a10a4e018201bc055007e034c4e1402d806e004c350802d00c214d4039402d8026009c01f8067033606ac4688975005901d63508025002601d201fc0850d4200fc009804c809300d4849403d8c6e026a017c639009100ae01785aa804300ac0108831007900be197807f014900ae010808b005e14c4015408b80020a4a015c001004221e417d889280430234009808b0056004c0138020811b0004009802712a9022e01389a680ff16c400c8015046a083c199407b8a0a16ac2d88019002a0ac403f92fd0116023203cc5f90c1e014a02fc05d00bd01a60d28078808301ec020805500d2008c001868b012501a602a80410046000c034407b80820154011800300d2015434580230082149c03d40418d16000c02040698a4e01a2045c23b11a9022628280a1095d021e32c86bf234e1af203cc47b02ad007e00f86fc801b007c006405f80021fd2024d2cd00a5009e180802710620122013c0270093012418680788093078c024405d839e20c402a405b924a248431b8926803f000402d801f06120c3440380130ff9016e181801e80b328b456f401f803e009c418801f80be01743fd801f1072022429885350a6e20a440e881900462b6c41d88210d020164402805b106e41a419c808680b7016440280890ff614c44148023107614dc40c8535103a2b6c41086810916016c02e832f1ee2204429d831880b302243fd85311052008c41d8535103a14dc40c801f1072017c02c805d053a3d8c38b871f1d2e1ea43e4808f0c4a204441b8403102a1b8441691cf054502263fd852b1049007e3fd8089002e20b400f883701163d1440287b1065e1cfc0478810803f025441287fb003e027c199800b0139027e04a88250ff60aec04ec5371031025629587fa811f016c02e8f471f1e202c001883a803f004c00f8800805f0bec017408b9e8a1ec438f808b011e202c0098800811f016402e81848117016402e8f58811314c44144087865e2042042c0010139018e01f80631559020e341822318b5020614f809e80e32b34038407f82c211c49024071840a02b41c980e3101201c203ec0010ba901ee00090da803f0c1c00f407580020a3a039c0010db101b600082ee80d3000485a4063800241aa014c679005101260008c18808701cc55e403d80020eba01cc5f923ed00d62cd86390fda1fbc3f8878f0f3a1b44300900b07861942017c02f004e2a92017c6a1005d00c6244809504b500be000818a804f009c356402b8a0e00e2013c50700a9008e1f58feb0cd227944e48e92803718dc39840178036447c01180170a36154c2ab82f1004e006c00b8f21223e008c28d80010cae161c23a80311dfe27f200bd0a7002d008e2458f80802f447c013801722fe439c2c9401b802e008c00d8505223e14248a1401b8036009c2c8401b803600ac2b08131005e3d0432f402f803600ac2af802e805700ac01a402f8ac2447200dc01b005e196200dc02b0066006c01ac1531d7a195a015cfc50056447c04c402f9f8a195c72485871d7a1a9c1338eaa8057005c0114027804e162c32b4027804e162432b40278002005c891858d004e00ac0b48098804f0edc013402b8cae162c35640298cfe1a1462d402780561d9a012c00109b1005e88f8016803f0c0403c40179ee63d2c01280a32509002e197832d0052002c0d78049002e085c28d86690115005e0148017003e197c134842c803f00a4197832d0016005c00f803d035a3ab488f846b004e39240194027805e124428b8063004d00be717808500d1007e03d8428802f00a4197832d001606bc0248e61074e010c8d48026801700a4196832f0016100c09f8049003e005c89e80868017020c005861b00520cbc196802f002e0e9c1fd804300da255c0d08035007a23f402a404382de0902005c083065e00bc014832d002e13e4040846b00fe122c89e804312ae01f403a842b00d23f84260868f02d2002c0b485c8810f01fc8428428810700a4197832d005e005c10b86290102) (ReplayFast.packedGroup 5 0x5c01480270132017c03c8053006a18e433f853700c6116407e847f0f8614ec3ac879d0e8201340db8f0b070200e427083568013002400e40418026019a00ec003004e0264121807e80130cb40048537002301a417d807c80130094001c01100a6009c03f805f00a20024001804100463ecc010852b0152022c031806901561a1424382c1003a01e404b803e8013009c02f805300fe002402284f7104e2b6c01f8381004214ac04280550037447c055400980fe447c02f805300ae00fc2f9806500120084295808501ce0122004c065004e017c0298057007e17cc028801100fe122c06c8059009a034400483a900ee01d4061804f0786006a02cc48b00b1019602b8051004e017c008805300fe02ac062852b0752008424580d9001201661168f710806161c075400981a2002202bc10b004d0146013810b004e01fc0288adb004214ac19680f320a501562f9807f01020122028c03f0022014c03f80510006010401180210a5602a403180ab00d2121c0c487d1057e474c0304051804e017c029803f0be6004403f8051009a0154005871d01b2034400483a900ee031403a80bd0092062429d89e90df50156010852b010a039c06f806280a300fc029805500a200842958063004214ac013805f0be601fc2a28049015600ae196802a80a301440134055804e02142958051004100461978010801300246f44029815614dc0594011802200a401ac07f0132008c0428537013900a602f801100aa00a4198803480ab024c29b808a806b00d429b8024806b014c33f80ad015601e431c845900ad00a603f8099004e005c1214011802201bc0104011804e017c029807f15b6008c0148011012a447c047801d200e18e401f80350002032a008c07f223e01fc011802700020d44066805300aa004402680d5180e0fb402c401180ca004202ac02700fe2b6c06c802300be01dc04f801d200e36c201dc00100c1009e0008027007614d487f403b804e0bec0504027804e00ec00980690a6a029a002c351019a001201dc0af0a6a015200ec07f0216034c011864700a6017c03c80871f1a013400e803b016237a201dc59f00463c8407983ed00761eb47e8401d80a6167c02f807901a601fc00e8f210aa213fc1f6909708a60f2c1e7859501fe33c200ec01d00a5021e7c680d0803b038c29a801c80ff01fc01380e080ff004c06b800105f62b82037c52b00dd01060118041010e01fc937850501a5021e937809b010e000c05b82fb0bfe02e2043d26f013602ec29a80ac808301040438e9f065e226c39a82a9028d021e9378017007e0104128810700a6166c00189c90136008c01080b7016a)) (q (ReplayFast.packedGroup 4 0x1fc28280e5040a12c41dc8e028017000c013807f001616a400780150032083a005c02700fe0034005802a801b0cb4013800d021600fa006c06b009a01fc006852b0042008c013805f0012181400b808d017a00f434080290702141440440298b3a16ec7e9878d07da381c7c2877e802f0cbc03f800d0a5600840118001004e017c302804d0b3a14147e78809019e0e042dd878f0f8200b488082bf00864612007c5050b5500360018069001a43fc9738032801b02ac013805f021600fc302804d0012018c0638415093a01fc2bc808500b61a040068383001e1efc329835b049d003e3408e070f52011c35991db0a8e0fc2006c6810c0a16742dd8291218a012c3c6845f04fa381c02386b3001a14e2004c003004e01fc7e084f7083212244138699002e081400480dd17690026013807f002e2b6c010852b001200fc41383810006022c0148f2b009a0244054800f06e201a2014c02700fe005c56d80210a5613dc10280030d32122420c84df006223dc03085f5003b0bec03440178012000c34c802700fe209c244841909ee3f0404c82551e4210242d480c1176a0782004c02700fe209c001839301321c442664003804e01fc001809904f2000c03f80990012005c0148053006a18e406c801d00be036c02f80791bd10076001807f0012) (q (ReplayFast.packedGroup 3 0x9c02f8009000601fc2828071040a00fc2ce80010042122c01193010e3a3f3c40492e5001e0fcc1dc842107da020c05f80052056041429d8f7700da03dc035400180fe009c282800700e200fc005805f001214ac031808b090e000403082c3001a181400d400d809a00fc004803700c2009c03f8ab90702489c072801c800f002c013805f001201fc003850500f6003c1168165004214ac055808b010a039c085803f0c0a00ec004852b00c61a04063861d00fe15e423e833f0fda1fc439c86d125a24acc10f8113005e0a14329845f08aa09cc00f80c90505001e003800b000601fc15e8332800f009c00180070012) (ReplayFast.packedGroup 1 0xba00040018537004a000400185370081000e039801300210006003804d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28841 : (runProg 6 (evenMask 217) (s28841,get4 s28841 0) p28841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h75 h76 h78 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s28841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4183,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z5261,Z986,Z986⟩,⟨Z1903,Z5758,Z1903,Z1903⟩,Z2676⟩,⟨⟨(R u71 Z320 71),(R Z4948 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5381,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z5036 u78 78),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5477,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u76 Z2278 76),Z6892,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3489⟩,⟨⟨Z864,Z5148,Z864,Z864⟩,⟨Z1712,(R Z5669 u100 100),Z1712,Z1712⟩,⟨(R u46 Z2469 46),(R Z7641 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3742⟩⟩,⟨⟨⟨Z35,Z4615,Z35,Z35⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨Z1951,Z5777,Z1951,Z1951⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z344 7),(R Z4965 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1200 32),Z5398,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 Z2143 46),Z5860,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3071⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5052 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u94 Z1478 94),Z5496,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6965,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z904,Z5165,Z904,Z904⟩,⟨(R Z1762 u100 100),(R Z5689 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),Z7769,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4906 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u69 69),Z5325,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1995 7),Z5795,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2849⟩,⟨⟨(R u65 Z421 65),(R (R Z4999 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5421,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6793,Z2216,Z2216⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),Z5082,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z5542,Z1579,Z1579⟩,⟨Z2407,Z7075,Z2407,Z2407⟩,Z3610⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨(R Z1817 u67 67),Z5708,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7792 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨Z267,(R Z4927 u78 78),Z267,Z267⟩,⟨(R u94 Z1107 94),Z5364,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2052,Z5819,Z2052,Z2052⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z480 76),(R Z5017 u78 78),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5456,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,(R Z6861 u116 116),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u76 Z802 76),Z5105,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5582,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2437,(R Z7499 u116 116),Z2437,Z2437⟩,Z3665⟩,⟨⟨(R Z969 u67 67),Z5206,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1834,Z5731,Z1834,Z1834⟩,⟨Z2659,(R Z7828 u116 116),Z2659,Z2659⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4295,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z990 28),Z5268,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1914,Z5762,Z1914,Z1914⟩,Z2680⟩,⟨⟨(R u71 Z331 71),(R Z4952 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5385,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z5847,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z587 76),(R Z5040 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5481,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u76 Z2287 76),Z6896,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3503⟩,⟨⟨Z882,Z5152,Z882,Z882⟩,⟨Z1726,(R Z5673 u100 100),Z1726,Z1726⟩,⟨Z2489,(R Z7665 u116 116),Z2489,Z2489⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4667,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5310,Z1044,Z1044⟩,⟨(R (R Z1971 u110 110) u118 118),Z5781,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2764⟩,⟨⟨(R u71 Z364 71),(R Z4973 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z5403,Z1212,Z1212⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z651 u69 69),Z5057,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,Z5501,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7001,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3551⟩,⟨⟨Z909,Z5171,Z909,Z909⟩,⟨Z1773,(R Z5695 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2544 121),(R Z7775 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4913 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z5352 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2884⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5005 u78 78),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u121 Z1270 121),Z5427,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z6827 u116 116),Z2221,Z2221⟩,Z3322⟩,⟨⟨(R u71 Z740 71),Z5086,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1595,Z5549,Z1595,Z1595⟩,⟨Z2420,(R (R Z7172 u116 116) u119 119),Z2420,Z2420⟩,Z3619⟩,⟨⟨Z945,Z5191,Z945,Z945⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7796 u116 116) u119 119),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3832⟩⟩,⟨⟨⟨Z289,(R Z4934 u78 78),Z289,Z289⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z2058,Z5826,Z2058,Z2058⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z491 u78 78),(R Z5021 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5464,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2247,(R Z6872 u116 116),Z2247,Z2247⟩,Z3384⟩,⟨⟨(R u1 Z817 1),(R Z5129 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5654 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,(R Z7537 u116 116),Z2441,Z2441⟩,Z3689⟩,⟨⟨Z974,Z5213,Z974,Z974⟩,⟨Z1838,Z5736,Z1838,Z1838⟩,⟨(R Z2663 u116 116),(R (R Z7832 u116 116) u119 119),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,Z5272,Z1008,Z1008⟩,⟨(R Z1922 u69 69),Z5768,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2684⟩,⟨⟨(R u7 Z335 7),(R Z4957 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5389,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5851,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z609,(R Z5044 u78 78),Z609,Z609⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨Z2310,(R Z6900 u119 119),Z2310,Z2310⟩,Z3522⟩,⟨⟨Z890,Z5156,Z890,Z890⟩,⟨Z1746,(R Z5677 u100 100),Z1746,Z1746⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7687 u116 116) u119 119),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4699,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,Z5317,Z1053,Z1053⟩,⟨(R (R Z1976 u110 110) u118 118),Z5785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4978 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,Z5408,Z1224,Z1224⟩,⟨(R (R Z2185 u110 110) u122 122),Z5871,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3231⟩,⟨⟨Z663,Z5067,Z663,Z663⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5505,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7029 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3568⟩,⟨⟨Z913,Z5175,Z913,Z913⟩,⟨Z1791,(R Z5700 u100 100),Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z7780 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3809⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4917 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1088,(R Z5356 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z446,(R Z5009 u78 78),Z446,Z446⟩,⟨(R u121 Z1277 121),(R Z5445 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6851,Z2226,Z2226⟩,Z3335⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5092,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1601 u96 96),Z5564,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2428,Z7337,Z2428,Z2428⟩,Z3645⟩,⟨⟨Z952,Z5197,Z952,Z952⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨Z2619,(R Z7806 u116 116),Z2619,Z2619⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4940 u78 78) u100 100),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1129,Z5373,Z1129,Z1129⟩,⟨Z2071,Z5835,Z2071,Z2071⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R Z5027 u78 78),(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u75 Z1381 75),Z5468,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2254,(R Z6880 u119 119),Z2254,Z2254⟩,Z3390⟩,⟨⟨(R u65 Z845 65),(R Z5135 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5658 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2450,Z7582,Z2450,Z2450⟩,Z3696⟩,⟨⟨(R u28 Z978 28),Z5225,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨Z2668,(R (R Z7852 u116 116) u119 119),Z2668,Z2668⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5278,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,Z2690⟩,⟨⟨(R u7 Z340 7),(R Z4961 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,Z5393,Z1194,Z1194⟩,⟨(R u121 Z2128 121),Z5856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z625,(R Z5048 u78 78),Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),Z5491,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,Z3528⟩,⟨⟨Z897,Z5160,Z897,Z897⟩,⟨Z1758,(R Z5682 u100 100),Z1758,Z1758⟩,⟨Z2507,(R Z7716 u116 116),Z2507,Z2507⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4723,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1060,Z5321,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2830⟩,⟨⟨Z387,(R (R Z4994 u78 78) u100 100),Z387,Z387⟩,⟨(R Z1232 u96 96),Z5413,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2190,Z6716,Z2190,Z2190⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z713 7),Z5077,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1557 32),(R Z5522 u100 100),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2370 46),Z7060,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3591⟩,⟨⟨Z917,Z5180,Z917,Z917⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5704 u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2576,Z7788,Z2576,Z2576⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4921 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5360 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,Z5815,Z2042,Z2042⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R Z461 u12 12),(R Z5013 u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,(R Z5449 u100 100),Z1288,Z1288⟩,⟨(R u75 Z2233 75),(R Z6855 u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3353⟩,⟨⟨Z773,Z5097,Z773,Z773⟩,⟨Z1605,Z5576,Z1605,Z1605⟩,⟨Z2432,(R Z7459 u116 116),Z2432,Z2432⟩,Z3654⟩,⟨⟨(R Z964 u67 67),Z5201,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1830,Z5726,Z1830,Z1830⟩,⟨Z2634,(R (R Z7817 u116 116) u119 119),Z2634,Z2634⟩,Z3859⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4944 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5377,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z5839,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z5032 u78 78),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R Z1389 u92 92),Z5472,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,Z6887,Z2271,Z2271⟩,Z3447⟩,⟨⟨(R u65 Z853 65),Z5142,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5665 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z7603 u116 116),Z2454,Z2454⟩,Z3722⟩,⟨⟨Z982,(R Z5253 u100 100),Z982,Z982⟩,⟨Z1898,Z5754,Z1898,Z1898⟩,Z2672,(R Z4113 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4235,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z987 28),Z5262,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1905,Z5759,Z1905,Z1905⟩,Z2677⟩,⟨⟨(R u71 Z321 71),(R Z4949 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5382,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5037 u78 78),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5478,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2280,Z6893,Z2280,Z2280⟩,Z3498⟩,⟨⟨Z875,Z5149,Z875,Z875⟩,⟨Z1715,(R Z5670 u100 100),Z1715,Z1715⟩,⟨Z2472,Z7652,Z2472,Z2472⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4631,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z5302,Z1030,Z1030⟩,⟨Z1954,Z5778,Z1954,Z1954⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z361 71),(R Z4969 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1201,Z5399,Z1201,Z1201⟩,⟨(R u46 Z2147 46),Z5861,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u28 Z3091 28)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5053 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u94 Z1479 94),Z5497,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2347 u125 125),Z6975,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨Z905,Z5166,Z905,Z905⟩,⟨Z1763,(R Z5691 u100 100),Z1763,Z1763⟩,⟨(R u121 Z2538 121),Z7771,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4909 u78 78) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u69 69),Z5326,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1996 7),Z5796,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2850⟩,⟨⟨(R u65 Z422 65),(R (R Z5000 u78 78) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5424,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,(R Z6804 u116 116),Z2217,Z2217⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),Z5083,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,Z5543,Z1590,Z1590⟩,⟨Z2411,(R Z7126 u116 116),Z2411,Z2411⟩,Z3613⟩,⟨⟨Z942,Z5187,Z942,Z942⟩,⟨Z1819,Z5709,Z1819,Z1819⟩,⟨Z2596,(R Z7793 u119 119),Z2596,Z2596⟩,Z3828⟩⟩,⟨⟨⟨Z268,(R Z4929 u78 78),Z268,Z268⟩,⟨Z1108,Z5365,Z1108,Z1108⟩,⟨Z2053,Z5820,Z2053,Z2053⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z481 76),(R Z5018 u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u94 Z1319 94),Z5457,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,Z3376⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5113,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5584,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2438,(R Z7510 u116 116),Z2438,Z2438⟩,Z3666⟩,⟨⟨Z970,Z5208,Z970,Z970⟩,⟨Z1835,Z5732,Z1835,Z1835⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7829 u119 119),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4307,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z997,Z5269,Z997,Z997⟩,⟨(R Z1919 u69 69),Z5765,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2681⟩,⟨⟨(R u71 Z332 71),(R (R Z4954 u78 78) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5386,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z590 76),(R Z5041 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1409 28),Z5482,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2289 u100 100),Z6897,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3505⟩,⟨⟨Z884,Z5153,Z884,Z884⟩,⟨Z1729,(R Z5674 u100 100),Z1729,Z1729⟩,⟨Z2498,(R Z7671 u116 116),Z2498,Z2498⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5312,Z1046,Z1046⟩,⟨(R Z1973 u118 118),Z5782,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨(R u71 Z365 71),(R Z4974 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1215,Z5405,Z1215,Z1215⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z653,Z5058,Z653,Z653⟩,⟨(R Z1499 u125 125),Z5502,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7007 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3563⟩,⟨⟨Z910,Z5172,Z910,Z910⟩,⟨Z1788,(R Z5696 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z7777,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4914 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R Z5353 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5801,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2885⟩,⟨⟨(R u65 Z430 65),(R Z5006 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5429,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2222 75),(R Z6837 u116 116),(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3326⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5087,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1597,Z5550,Z1597,Z1597⟩,⟨Z2425,Z7294,Z2425,Z2425⟩,Z3620⟩,⟨⟨Z947,Z5192,Z947,Z947⟩,⟨Z1823,Z5713,Z1823,Z1823⟩,⟨(R (R Z2611 u118 118) u122 122),Z7798,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3833⟩⟩,⟨⟨⟨Z292,(R Z4935 u78 78),Z292,Z292⟩,⟨(R u94 Z1116 94),Z5369,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2059,Z5828,Z2059,Z2059⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 (R u75 Z520 75) 76),(R Z5022 u78 78),(R u76 (R u75 Z520 75) 76),(R u76 (R u75 Z520 75) 76)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2248,Z6874,Z2248,Z2248⟩,Z3385⟩,⟨⟨(R u1 Z823 1),(R Z5130 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5655 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,(R Z7538 u119 119),Z2443,Z2443⟩,Z3690⟩,⟨⟨(R u28 Z975 28),Z5215,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1839,Z5737,Z1839,Z1839⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7844 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4495 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1017 u92 92),Z5274,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1923 u69 69),Z5769,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2685⟩,⟨⟨(R u7 Z336 7),(R Z4958 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u119 119),Z5390,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2123 121),Z5852,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z615,(R Z5045 u78 78),Z615,Z615⟩,⟨Z1461,Z5487,Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z6919,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨Z891,Z5157,Z891,Z891⟩,⟨Z1755,(R Z5678 u100 100),Z1755,Z1755⟩,⟨(R (R Z2504 u110 110) u128 128),Z7697,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z5318,Z1054,Z1054⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u71 Z369 71),(R (R Z4991 u78 78) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1227,Z5409,Z1227,Z1227⟩,⟨(R (R Z2187 u110 110) u122 122),Z5872,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z673 u30 30),Z5071,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5506,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7032 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3570⟩,⟨⟨Z914,Z5176,Z914,Z914⟩,⟨Z1803,(R Z5701 u100 100),Z1803,Z1803⟩,⟨Z2556,(R Z7781 u119 119),Z2556,Z2556⟩,Z3818⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4918 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5357 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z5810,Z2030,Z2030⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z457,(R Z5010 u78 78),Z457,Z457⟩,⟨(R u121 Z1279 121),(R Z5446 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2228 75),Z6852,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3341⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5093,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1602 u96 96),Z5566,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2429,(R Z7351 u116 116),Z2429,Z2429⟩,Z3647⟩,⟨⟨Z954,Z5198,Z954,Z954⟩,⟨Z1827,Z5717,Z1827,Z1827⟩,⟨Z2620,Z7808,Z2620,Z2620⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4941 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u7 Z1132 7),Z5374,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z5836,Z2072,Z2072⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z5029 u78 78),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u75 Z1384 75),Z5469,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2256,(R (R Z6883 u116 116) u119 119),Z2256,Z2256⟩,Z3415⟩,⟨⟨(R u65 Z847 65),(R Z5136 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5661 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,(R Z7586 u116 116),Z2451,Z2451⟩,Z3708⟩,⟨⟨(R u28 Z979 28),Z5233,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1894,Z5750,Z1894,Z1894⟩,Z2669,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4571,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5283,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1931,Z5773,Z1931,Z1931⟩,Z2691⟩,⟨⟨(R u7 Z341 7),(R Z4962 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,Z5394,Z1195,Z1195⟩,⟨Z2131,Z5857,Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨Z638,(R Z5049 u78 78),Z638,Z638⟩,⟨(R (R Z1472 u30 30) u61 61),Z5492,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6938,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3530⟩,⟨⟨Z899,Z5161,Z899,Z899⟩,⟨(R Z1759 u100 100),(R Z5685 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2509 57),(R Z7725 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4731,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1062,Z5322,Z1062,Z1062⟩,⟨(R u7 Z1987 7),Z5791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2836⟩,⟨⟨(R u1 Z392 1),(R (R Z4995 u78 78) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),Z5414,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2194,Z6732,Z2194,Z2194⟩,Z3256⟩,⟨⟨(R u7 Z714 7),Z5078,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1560 32),(R Z5530 u100 100),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3593⟩,⟨⟨Z926,Z5181,Z926,Z926⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5705 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7789 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4922 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5361 u100 100),Z1103,Z1103⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,⟨⟨(R u76 Z469 76),(R Z5014 u78 78),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1290 28),(R Z5451 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2234 75),Z6856,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3357⟩,⟨⟨(R u32 Z774 32),Z5099,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5579,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2433,(R Z7460 u119 119),Z2433,Z2433⟩,Z3658⟩,⟨⟨(R Z966 u67 67),Z5202,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1831,Z5727,Z1831,Z1831⟩,⟨Z2635,(R Z7821 u116 116),Z2635,Z2635⟩,Z3860⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4945 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),Z5840,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z5033 u78 78),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5473,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u76 Z2272 76),Z6888,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3452⟩,⟨⟨(R u65 Z854 65),Z5143,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5666 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z7616 u116 116),Z2459,Z2459⟩,Z3735⟩,⟨⟨Z983,(R Z5256 u100 100),Z983,Z983⟩,⟨Z1899,Z5755,Z1899,Z1899⟩,Z2673,(R Z4115 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z988 28),Z5263,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1909,Z5760,Z1909,Z1909⟩,Z2678⟩,⟨⟨(R u71 Z322 71),(R Z4950 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5383,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z583 76),(R Z5038 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1403 28),Z5479,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u76 Z2281 76),Z6894,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3500⟩,⟨⟨Z877,Z5150,Z877,Z877⟩,⟨Z1723,(R Z5671 u100 100),Z1723,Z1723⟩,⟨(R Z2479 u64 64),(R Z7658 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4643,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z362 71),(R Z4971 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z5401,Z1205,Z1205⟩,⟨(R u46 Z2154 46),Z5862,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5054 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u94 Z1481 94),Z5498,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6980 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3547⟩,⟨⟨Z906,Z5167,Z906,Z906⟩,⟨(R Z1764 u100 100),(R Z5693 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2541 121),Z7772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4910 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u69 69),Z5336,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1997 7),Z5797,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2851⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5002 u78 78),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1265 121),Z5425,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u75 Z2219 75),Z6807,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5084,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1592,Z5546,Z1592,Z1592⟩,⟨Z2413,Z7158,Z2413,Z2413⟩,Z3614⟩,⟨⟨Z943,Z5188,Z943,Z943⟩,⟨Z1820,Z5710,Z1820,Z1820⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7794 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨Z269,(R Z4931 u78 78),Z269,Z269⟩,⟨(R u94 Z1110 94),Z5366,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2054,Z5821,Z2054,Z2054⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u76 Z482 76),(R Z5019 u78 78),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u94 Z1320 94),Z5462,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2244,Z6865,Z2244,Z2244⟩,Z3378⟩,⟨⟨Z811,(R Z5127 u100 100),Z811,Z811⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨Z2439,(R Z7520 u116 116),Z2439,Z2439⟩,Z3670⟩,⟨⟨Z971,Z5211,Z971,Z971⟩,⟨Z1836,Z5733,Z1836,Z1836⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7830 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z5270,Z999,Z999⟩,⟨(R Z1920 u69 69),Z5766,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2682⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4955 u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5387,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5042 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5484,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z885,Z5154,Z885,Z885⟩,⟨Z1743,(R Z5675 u100 100),Z1743,Z1743⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7672 u119 119),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4687,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5315 u100 100),Z1049,Z1049⟩,⟨(R (R Z1974 u110 110) u118 118),Z5783,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨(R u71 Z366 71),(R Z4976 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1220,Z5406,Z1220,Z1220⟩,⟨Z2177,Z5869,Z2177,Z2177⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z654,Z5062,Z654,Z654⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5503,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7008 u119 119),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3564⟩,⟨⟨Z911,Z5173,Z911,Z911⟩,⟨Z1789,(R Z5698 u100 100),Z1789,Z1789⟩,⟨(R u121 Z2548 121),Z7778,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩⟩,⟨⟨⟨Z164,(R Z4915 u78 78),Z164,Z164⟩,⟨Z1079,(R Z5354 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5804,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2888⟩,⟨⟨(R u65 Z431 65),(R Z5007 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5430,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6848,Z2223,Z2223⟩,Z3327⟩,⟨⟨(R u71 Z745 71),(R Z5090 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z5557,Z1598,Z1598⟩,⟨Z2426,Z7299,Z2426,Z2426⟩,Z3642⟩,⟨⟨Z948,Z5193,Z948,Z948⟩,⟨Z1824,Z5714,Z1824,Z1824⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7799,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z4936 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u94 Z1119 94),Z5371,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2064,Z5830,Z2064,Z2064⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R Z5023 u78 78),(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R u28 Z1346 28),Z5466,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2250,(R Z6876 u116 116),Z2250,Z2250⟩,Z3386⟩,⟨⟨(R u65 Z840 65),(R Z5132 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5656 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2448,(R Z7551 u119 119),Z2448,Z2448⟩,Z3691⟩,⟨⟨Z976,Z5220,Z976,Z976⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R Z2665 u119 119),(R (R Z7848 u116 116) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4507 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5275,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,Z2686⟩,⟨⟨(R u7 Z337 7),(R Z4959 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3056 121)⟩,⟨⟨Z620,(R Z5046 u78 78),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5488,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,Z6924,Z2332,Z2332⟩,Z3525⟩,⟨⟨Z892,Z5158,Z892,Z892⟩,⟨Z1756,(R Z5679 u100 100),Z1756,Z1756⟩,⟨(R Z2505 u128 128),(R Z7703 u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,Z5319,Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2826⟩,⟨⟨(R u71 Z370 71),(R (R Z4992 u78 78) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u96 96),Z5410,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6713,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z705,Z5073,Z705,Z705⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z7036 u116 116) u119 119),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3585⟩,⟨⟨Z915,Z5178,Z915,Z915⟩,⟨Z1805,(R Z5702 u100 100),Z1805,Z1805⟩,⟨Z2560,(R Z7786 u119 119),Z2560,Z2560⟩,Z3821⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4919 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5358 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,Z5812,Z2036,Z2036⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z459,(R Z5011 u78 78),Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5447 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2230 75),Z6853,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3351⟩,⟨⟨(R u71 Z751 71),Z5094,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u96 96),Z5570,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2430,(R Z7393 u116 116),Z2430,Z2430⟩,Z3649⟩,⟨⟨Z958,Z5199,Z958,Z958⟩,⟨Z1828,Z5718,Z1828,Z1828⟩,⟨Z2623,(R Z7810 u116 116),Z2623,Z2623⟩,Z3854⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4942 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z5837,Z2076,Z2076⟩,Z3018⟩,⟨⟨(R u75 Z535 75),(R Z5030 u78 78),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1386 75),Z5470,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2259,Z6885,Z2259,Z2259⟩,Z3443⟩,⟨⟨(R u65 Z849 65),Z5138,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5663 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2452,Z7597,Z2452,Z2452⟩,Z3713⟩,⟨⟨Z980,Z5234,Z980,Z980⟩,⟨Z1895,Z5752,Z1895,Z1895⟩,Z2670,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4583,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5290,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,Z2719⟩,⟨⟨(R u7 Z342 7),(R Z4963 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1197 32),Z5395,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨Z641,(R Z5050 u78 78),Z641,Z641⟩,⟨(R u94 Z1475 94),Z5493,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6939,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩,⟨⟨Z902,Z5163,Z902,Z902⟩,⟨(R Z1760 u100 100),(R Z5687 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2512 57),(R Z7728 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4904 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z5323,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2839⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4996 u78 78) u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1234 u96 96),Z5415,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z5079,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1563 32),Z5540,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2402,Z7069,Z2402,Z2402⟩,Z3594⟩,⟨⟨Z938,Z5182,Z938,Z938⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5706 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7790 u119 119),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4923 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1104 94),(R Z5362 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨(R u76 Z470 76),(R Z5015 u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1291 28),(R Z5452 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2235 75),Z6858,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3359⟩,⟨⟨(R Z780 u12 12),Z5100,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5580,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2434,(R Z7484 u116 116),Z2434,Z2434⟩,Z3661⟩,⟨⟨(R Z967 u67 67),Z5203,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1832,Z5729,Z1832,Z1832⟩,⟨Z2637,Z7823,Z2637,Z2637⟩,Z3861⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4946 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5379,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),Z5841,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z5034 u78 78),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R u28 Z1396 28),Z5474,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2274,Z6889,Z2274,Z2274⟩,Z3469⟩,⟨⟨(R u65 Z856 65),Z5145,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5667 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z7628 u116 116),Z2461,Z2461⟩,Z3738⟩,⟨⟨(R u28 Z984 28),Z5258,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,Z5756,Z1900,Z1900⟩,Z2674,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4255,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z5266,Z989,Z989⟩,⟨Z1911,Z5761,Z1911,Z1911⟩,Z2679⟩,⟨⟨(R u71 Z330 71),(R Z4951 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5384,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z585 76),(R Z5039 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5480,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u76 Z2284 76),Z6895,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3501⟩,⟨⟨Z879,Z5151,Z879,Z879⟩,⟨Z1724,(R Z5672 u100 100),Z1724,Z1724⟩,⟨Z2485,(R Z7659 u119 119),Z2485,Z2485⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4655,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,Z5308,Z1041,Z1041⟩,⟨Z1963,Z5780,Z1963,Z1963⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z363 71),(R Z4972 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1209,Z5402,Z1209,Z1209⟩,⟨(R Z2160 u58 58),Z5864,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5056 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1485,Z5500,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6990 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3550⟩,⟨⟨Z908,Z5170,Z908,Z908⟩,⟨Z1765,(R Z5694 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z7774 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4911 u78 78),Z141,Z141⟩,⟨(R Z1075 u69 69),Z5338,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2007 71),Z5799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2878⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5003 u78 78),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1268 121),Z5426,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z6816 u116 116),Z2220,Z2220⟩,Z3318⟩,⟨⟨(R u71 Z739 71),Z5085,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,Z5548,Z1594,Z1594⟩,⟨Z2418,(R Z7168 u116 116),Z2418,Z2418⟩,Z3617⟩,⟨⟨Z944,Z5190,Z944,Z944⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7795 u119 119),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨Z286,(R Z4932 u78 78),Z286,Z286⟩,⟨(R u94 Z1113 94),Z5367,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2055,Z5822,Z2055,Z2055⟩,(R u121 Z2955 121)⟩,⟨⟨Z486,(R Z5020 u78 78),Z486,Z486⟩,⟨(R u94 Z1331 94),Z5463,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2245,(R Z6867 u116 116),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u1 Z814 1),(R Z5128 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5653 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z7531,Z2440,Z2440⟩,Z3672⟩,⟨⟨(R u28 Z972 28),Z5212,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1837,Z5734,Z1837,Z1837⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7831 u119 119),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4403,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1002,Z5271,Z1002,Z1002⟩,⟨(R Z1921 u69 69),Z5767,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2683⟩,⟨⟨Z334,(R Z4956 u78 78),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5388,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z599,(R Z5043 u78 78),Z599,Z599⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5485,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u46 Z2297 46),(R Z6899 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3519⟩,⟨⟨Z888,Z5155,Z888,Z888⟩,⟨Z1744,(R Z5676 u100 100),Z1744,Z1744⟩,⟨(R Z2502 u110 110),(R Z7683 u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4695,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,Z5316,Z1050,Z1050⟩,⟨(R (R Z1975 u110 110) u118 118),Z5784,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z4977 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1221,Z5407,Z1221,Z1221⟩,⟨(R (R Z2183 u110 110) u122 122),Z5870,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3211⟩,⟨⟨Z657,Z5066,Z657,Z657⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5504,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7020 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3566⟩,⟨⟨Z912,Z5174,Z912,Z912⟩,⟨Z1790,(R Z5699 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2550 121),Z7779,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4916 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1082,(R Z5355 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2897⟩,⟨⟨Z440,(R Z5008 u78 78),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5444 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2224 75),Z6849,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3328⟩,⟨⟨(R u71 Z746 71),Z5091,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1600 u96 96),Z5559,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2427,Z7300,Z2427,Z2427⟩,Z3644⟩,⟨⟨Z950,(R Z5196 u100 100),Z950,Z950⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2613,(R Z7801 u116 116),Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4937 u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1125 u118 118),Z5372,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2070,Z5831,Z2070,Z2070⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R Z5026 u78 78),(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R u75 Z1379 75),Z5467,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2253,(R Z6879 u116 116),Z2253,Z2253⟩,Z3388⟩,⟨⟨(R u65 Z843 65),(R Z5133 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5657 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R (R Z7566 u116 116) u119 119),Z2449,Z2449⟩,Z3694⟩,⟨⟨Z977,Z5221,Z977,Z977⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨Z2667,(R (R Z7851 u116 116) u119 119),Z2667,Z2667⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4535,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1019 u116 116),Z5276,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1925,Z5771,Z1925,Z1925⟩,Z2689⟩,⟨⟨(R u7 Z339 7),(R Z4960 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1193 32),Z5392,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3057 121)⟩,⟨⟨Z621,(R Z5047 u78 78),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5490,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,Z3527⟩,⟨⟨Z894,Z5159,Z894,Z894⟩,⟨Z1757,(R Z5680 u100 100),Z1757,Z1757⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7710 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z5320,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2827⟩,⟨⟨Z386,(R (R Z4993 u78 78) u100 100),Z386,Z386⟩,⟨(R Z1230 u96 96),Z5412,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,Z6715,Z2189,Z2189⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z5076 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1554 32),Z5508,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7055,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3589⟩,⟨⟨Z916,Z5179,Z916,Z916⟩,⟨Z1808,(R Z5703 u100 100),Z1808,Z1808⟩,⟨Z2570,Z7787,Z2570,Z2570⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z4920 u78 78),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5359 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,Z5814,Z2041,Z2041⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z460,(R Z5012 u78 78),Z460,Z460⟩,⟨Z1282,(R Z5448 u100 100),Z1282,Z1282⟩,⟨Z2232,(R Z6854 u116 116),Z2232,Z2232⟩,Z3352⟩,⟨⟨Z758,Z5096,Z758,Z758⟩,⟨(R Z1604 u96 96),Z5575,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2431,(R Z7442 u116 116),Z2431,Z2431⟩,Z3651⟩,⟨⟨Z961,Z5200,Z961,Z961⟩,⟨Z1829,Z5723,Z1829,Z1829⟩,⟨Z2632,(R Z7813 u116 116),Z2632,Z2632⟩,Z3858⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4943 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5376,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),Z5838,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z5031 u78 78),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u75 Z1387 75),Z5471,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2269,Z6886,Z2269,Z2269⟩,Z3446⟩,⟨⟨(R u65 Z851 65),Z5141,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5664 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,Z7598,Z2453,Z2453⟩,Z3716⟩,⟨⟨(R u28 Z981 28),(R Z5247 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1897,Z5753,Z1897,Z1897⟩,Z2671,(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4603,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R Z1947 u54 54),Z5776,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z2735⟩,⟨⟨(R u7 Z343 7),(R Z4964 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,Z5397,Z1198,Z1198⟩,⟨(R u46 Z2141 46),Z5859,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3069⟩,⟨⟨Z644,(R Z5051 u78 78),Z644,Z644⟩,⟨(R u94 Z1476 94),Z5494,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6957 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩,⟨⟨Z903,Z5164,Z903,Z903⟩,⟨(R Z1761 u100 100),(R Z5688 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2518 57),(R (R Z7732 u116 116) u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩⟩,⟨⟨⟨Z87,(R Z4905 u78 78),Z87,Z87⟩,⟨(R Z1070 u69 69),Z5324,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1993 7),Z5794,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2848⟩,⟨⟨(R u65 Z418 65),(R (R Z4997 u78 78) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u11 11),Z6764,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u7 Z720 7),Z5081,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,Z5541,Z1566,Z1566⟩,⟨Z2404,Z7074,Z2404,Z2404⟩,Z3596⟩,⟨⟨Z940,Z5184,Z940,Z940⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5707 u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7791,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4926 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨Z2049,Z5818,Z2049,Z2049⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z476,(R Z5016 u78 78),Z476,Z476⟩,⟨(R u28 Z1302 28),Z5454,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z6859,Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u76 Z791 76),Z5101,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u32 Z1614 32),Z5581,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2435,Z7490,Z2435,Z2435⟩,Z3663⟩,⟨⟨(R Z968 u67 67),Z5204,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1833,Z5730,Z1833,Z1833⟩,⟨Z2655,(R Z7825 u116 116),Z2655,Z2655⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4947 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),Z5842,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z5035 u78 78),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R u28 Z1398 28),Z5476,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2275 76),Z6890,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3470⟩,⟨⟨Z859,Z5146,Z859,Z859⟩,⟨Z1706,(R Z5668 u100 100),Z1706,Z1706⟩,⟨Z2463,(R (R Z7632 u116 116) u119 119),Z2463,Z2463⟩,Z3741⟩,⟨⟨(R u28 Z985 28),Z5260,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1902,Z5757,Z1902,Z1902⟩,Z2675,Z4177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28841 ok28841)
