import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22844 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954848891365916700) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 116556688949312) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 828737102924939272) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1071964470836248644) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 112158642372648) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1026932873683042380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631447) (lf 7453250294686092181516) (lf 122609976631447) (lf 122609976631447)) (lf 3375405)) (node (node (lf 5704491029) (lf 8486484153190006341676) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 1103500665089097736) (lf 4362543159) (lf 4362543159)) (node (lf 6510338129) (lf 7969741119849947774998) (lf 6510338129) (lf 6510338129)) (lf 3359083)) (node (node (lf 4228112407) (lf 8486511179185817124916) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 7674476113383164837896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941739) (lf 828753595599355942) (lf 1941739) (lf 1941739)) (lf 136348502523968))) (node (node (node (lf 1335435) (lf 954857684640038952) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1053965465221333056) (lf 11745468587) (lf 11745468587)) (node (lf 15101206735) (lf 909801896486158344) (lf 15101206735) (lf 15101206735)) (lf 991329)) (node (node (lf 385035) (lf 1035953265466703912) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 1035944470984310868) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7969903243938975268876) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 1237015) (lf 1116987274044571692) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 1103475378200330276) (lf 12416630964) (lf 12416630964)) (node (lf 15772475619) (lf 936831191234428950) (lf 15772475619) (lf 15772475619)) (lf 3449251)) (node (node (lf 123155906789520) (lf 1008906378532094006) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535120437257) (lf 6051207670890045292552) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 6789194546121779052586) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1053954470104891403))) (node (node (node (lf 13221568645) (lf 1035926877187244072) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1053954470104891464) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 1695919) (lf 8486313016404165951532) (lf 1695919) (lf 1695919)) (node (lf 9002839869819446395028) (lf 9150593986731289870426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 6789149498030877360148) (lf 1794139) (lf 1794139)) (lf 3440973)) (node (node (lf 5972877321) (lf 98964502741044) (lf 5972877321) (lf 5972877321)) (node (lf 69823350956063) (lf 1103483075184492586) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003074083391570215076) (lf 747687702794911780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 4295294987)) (node (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 6125057697579801018376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 7969876242132420296752) (lf 974899) (lf 974899)) (lf 7822194192156302082076))) (node (node (node (lf 4899086345) (lf 123151745286184) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 1117018059967332424) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 8781343810401557757964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925)) (node (node (lf 1450129) (lf 918828887084433452) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 1053967665586847844) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 972858889278636052) (lf 69825498701911) (lf 69825498701911)) (lf 3424599)) (node (node (lf 14698111123) (lf 8412670159695316156468) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 134704133701702) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 7674728330355460833316) (lf 1925227) (lf 1925227)) (lf 954862086377865268)) (node (node (lf 8412526040113556504708) (lf 954875276826345536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 7674593206973476683784) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 7674755362948341383224) (lf 2040053) (lf 2040053)) (lf 963856087936139292)))) (node (node (node (node (lf 548883) (lf 1008892086894460956) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 1035945568885194816) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040714443) (lf 8191183105831576469512) (lf 16040714443) (lf 16040714443)) (node (lf 16712130777) (lf 8781623064364780814404) (lf 16712130777) (lf 16712130777))) (node (node (lf 112709673787525) (lf 1117009263874179112) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055115281) (lf 8265105231896812109908) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002144061571222) (lf 7674638245168773726220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522861)) (node (node (lf 117108525670547) (lf 8412724198492798189612) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 1103496267310956556) (lf 8120639543) (lf 8120639543)) (node (lf 15101272273) (lf 7969786155846221561878) (lf 15101272273) (lf 15101272273)) (lf 3506539)) (node (node (lf 1302679) (lf 9150611980239078457396) (lf 1302679) (lf 1302679)) (node (lf 56630687899719) (lf 6124985639985762959368) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 8191183122324250886182) (lf 1941733) (lf 1941733)) (lf 8456241163))) (node (node (node (lf 1597603) (lf 1035922479140667432) (lf 1597603) (lf 1597603)) (node (lf 15772016811) (lf 1053967664244621376) (lf 15772016811) (lf 15772016811)) (node (lf 1008921229322190992) (lf 1071931485487415304) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 1187975) (lf 1117021358502264872) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 8634058128869695373398) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 6493929535256949604372) (lf 8120901717) (lf 8120901717)) (lf 3162439)) (node (node (lf 84023517546408279781031942) (lf 8412535051706494795828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 1103489671851704356) (lf 16644513974) (lf 16644513974)) (node (lf 15772442787) (lf 8781623039076013375510) (lf 15772442787) (lf 15772442787)) (lf 3219847)) (node (node (lf 2617548835) (lf 100064014368822) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095304) (lf 6789077433839769534472) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911023) (lf 882798990151155754) (lf 16040911023) (lf 16040911023)) (lf 123153758814219))) (node (node (node (lf 11074183301) (lf 100059853537320) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1008922871206674504) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7231799293808627335180) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 3288473613) (lf 819749694476828716) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 1026940570264436826) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275482) (lf 6789194534027151147028) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178833)) (node (node (lf 5973155861) (lf 1053941275965325364) (lf 5973155861) (lf 5973155861)) (node (lf 105015575691422) (lf 1103486374658949176) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780423) (lf 7453250307880231714852) (lf 65428391780423) (lf 65428391780423)) (lf 123154362794024)) (node (node (lf 55528894341157) (lf 1053942376819408950) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478159274122) (lf 7010501413119470108680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 7969930285327948841008) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774704906270769180))) (node (node (node (lf 79174032212100) (lf 136347495432232) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 128651317035080) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 6789140486433576091660) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 1812111379) (lf 8043699245025388494892) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1103458883646619656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 7969930269934786052116) (lf 123710025195727) (lf 123710025195727)) (lf 3473755)) (node (node (lf 156132597514252) (lf 954862085505450036) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042054213) (lf 1103503968455868496) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545428901930) (lf 936838887815823396) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 100064618348598)) (node (node (lf 56628540153895) (lf 1026932871938015296) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027697860) (lf 765686708141637640) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 8191327247407931654200) (lf 8121147479) (lf 8121147479)) (lf 1035913683047809052)))) (node (node (node (node (lf 1138821) (lf 1026906485403975708) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145828) (lf 1008926169741606976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 53331750412361) (lf 7674701293364533772296) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007277) (lf 1071971067906097222) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 1117010363385823272) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 9150566961834990714964) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 7674674273965792755724) (lf 1777753) (lf 1777753)) (lf 3326257)) (node (node (lf 117110136348821) (lf 8486529189186280128556) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639465) (lf 134700107087892) (lf 3825639465) (lf 3825639465)) (node (lf 7181475939) (lf 7674674279463350894614) (lf 7181475939) (lf 7181475939)) (lf 3342703)) (node (node (lf 12819095707) (lf 9150639001836842729524) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 7010429355525432049672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 882796791127900198) (lf 15906676909) (lf 15906676909)) (lf 123154362794056))) (node (node (node (lf 2483101701) (lf 819754091852234792) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 126452293746752) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 1302667) (lf 810742495222071340) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 1008923972731666518) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 8781325800401094754324) (lf 123709622509781) (lf 123709622509781)) (lf 3342663)) (node (node (lf 963857191810515078) (lf 954862082686713908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12013887643) (lf 1103503965503078436) (lf 12013887643) (lf 12013887643)) (node (lf 195719848542244) (lf 6789149501329412243482) (lf 195719848542244) (lf 195719848542244)) (lf 85766202163211)) (node (node (lf 11476967587) (lf 8634031089679745056822) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7453160220494521352200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958097) (lf 8781623050071129653290) (lf 1958097) (lf 1958097)) (lf 136348502573176))) (node (node (node (lf 73735) (lf 1026920777309929512) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 1117010363385823304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531270608053633044) (lf 7969669056758351577100) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 5436219409) (lf 94562832351276) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 1053962168028708954) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 7674674278363839266836) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 1269787) (lf 8265060178308352278580) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1103500668310323256) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 792723699068698660) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 810742494416699403)) (node (node (lf 125906229436579) (lf 117653516124224) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 7674584199774221926408) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 882806686732550200) (lf 2007219) (lf 2007219)) (lf 8043591149838238384156))) (node (node (node (lf 221195) (lf 117653516124200) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 954875279644983372) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 7453223273088327909388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 12013707411) (lf 9150503889449974857772) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1103473177297993736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099679) (lf 6125057705276382412822) (lf 122610245099679) (lf 122610245099679)) (lf 3375461)) (node (node (lf 10537361549) (lf 9150548929844295155764) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 5534653800828964536328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307900137643) (lf 7969930278730879074340) (lf 130307900137643) (lf 130307900137643)) (lf 116557292929088)) (node (node (lf 127005875298467) (lf 112158642372672) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 6789194527430081380360) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7969876249829001691198) (lf 8523800631) (lf 8523800631)) (lf 918820090991411228)))) (node (node (node (node (lf 1204359) (lf 1116978477951549468) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 1117012562409111616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396576851988690042896) (lf 7674728314962298044424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438225983) (lf 8781623070961850581072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 119855223881768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482931) (lf 1008922873220038740) (lf 1482931) (lf 1482931)) (node (lf 66526426882121) (lf 7969876222341210996748) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 954862087519248530) (lf 8634112148975479734316) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524816023593) (lf 1103489670912180246) (lf 66524816023593) (lf 66524816023593)) (node (lf 15504023779) (lf 882787995034877974) (lf 15504023779) (lf 15504023779)) (lf 3506547)) (node (node (lf 14966841503) (lf 918834384642506806) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 7674512142180183867400) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 972868784883286054) (lf 69826438291535) (lf 69826438291535)) (lf 9060728904))) (node (node (node (lf 4630683653) (lf 963869282075574312) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458380) (lf 954875276826345544) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 1433735) (lf 7896017206044386557996) (lf 1433735) (lf 1433735)) (node (lf 99517816152213) (lf 1035945570495938646) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687700) (lf 738671707447132180) (lf 123159866687700) (lf 123159866687700)) (lf 3195211)) (node (node (lf 1543675913) (lf 1026919677798383668) (lf 1543675913) (lf 1543675913)) (node (lf 11946770586) (lf 134701315047462) (lf 11946770586) (lf 11946770586)) (node (lf 15369789637) (lf 7674674281662374150170) (lf 15369789637) (lf 15369789637)) (lf 98959536488459)) (node (node (lf 12013854883) (lf 963870384271835190) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 6789095448238279049224) (lf 129206509478091) (lf 129206509478091)) (node (lf 1712305) (lf 7969849220534656024624) (lf 1712305) (lf 1712305)) (lf 810733698323644444))) (node (node (node (lf 1122439) (lf 4832362536) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 119855223881800) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 6493947545257412608012) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 14026940557) (lf 1026915279751872556) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 1117015861346893920) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 7674728321559367811092) (lf 120410617757850) (lf 120410617757850)) (lf 3473749)) (node (node (lf 10671595675) (lf 9150503893848021368884) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 134703328313412) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 7969822192339821985828) (lf 1892581) (lf 1892581)) (lf 1026915279751708683)) (node (node (lf 810742502000967812) (lf 126450682888256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 6494001586253917896712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 909828284765225016) (lf 1859795) (lf 1859795)) (lf 810733703289798684))) (node (node (node (lf 1269899) (lf 8456306728) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 8412724216084984234060) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 8781388846397831544844) (lf 119311441748119) (lf 119311441748119)) (lf 3195179)) (node (node (lf 14161207443) (lf 954857687458938924) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1103489669972656136) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008928926708908190) (lf 7969732112650693017622) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506533)) (node (node (lf 1302559) (lf 8634058110177997701172) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 6493884492663606050824) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071986469458690218) (lf 792724798580326438) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125353386082368)) (node (node (lf 1035927981061849222) (lf 1026937269984591936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7674638242969750470664) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 909834881834991684) (lf 16712130791) (lf 16712130791)) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 548869) (lf 963856090620674076) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 981902372551442496) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027448523) (lf 7453313342881852227592) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 7969903274725300846660) (lf 16577650871) (lf 16577650871))) (node (node (lf 80999653353768227677749252) (lf 981901273039798312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 9150639015030982262860) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 7969759128750899150860) (lf 135804653068439) (lf 135804653068439)) (lf 3440941)) (node (node (lf 5704687637) (lf 8634058105779951190060) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 1103503963624030216) (lf 66524816023607) (lf 66524816023607)) (node (lf 123710025179345) (lf 6494019608349008805910) (lf 123710025179345) (lf 123710025179345)) (lf 3391851)) (node (node (lf 6375596055) (lf 1008905281033994292) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 7969624018563054534664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726117) (lf 7453313359374526644262) (lf 15906726117) (lf 15906726117)) (lf 136347495432203))) (node (node (node (lf 1597579) (lf 963864884028997672) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1117015860944044096) (lf 11611234467) (lf 11611234467)) (node (lf 15101206733) (lf 936823494653034504) (lf 15101206733) (lf 15101206733)) (lf 991297)) (node (node (lf 647179) (lf 1117018059967332392) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 9150639019429028773972) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 8781623033578455236620) (lf 6510288981) (lf 6510288981)) (lf 3178821)) (node (node (lf 5838659603) (lf 819754092523339828) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 1103478676735262756) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504007363) (lf 972859988790263830) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 15033680028) (lf 1026920777310011446) (lf 15033680028) (lf 15033680028)) (node (lf 48933166948361) (lf 6124994647185017716744) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943847) (lf 7453277332776530870314) (lf 16040943847) (lf 16040943847)) (lf 981902375571374166))) (node (node (node (lf 10000375941) (lf 1053941275965161512) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1117004865827602504) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6051207673089068548108) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 7600842271574581133446) (lf 8633886968994110799916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1098977826827436180) (lf 1008926171754922074) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905947) (lf 7674593213570546450452) (lf 52232909905947) (lf 52232909905947)) (lf 3457357)) (node (node (lf 5973155863) (lf 918833285130944564) (lf 5973155863) (lf 5973155863)) (node (lf 11732696719070564040734) (lf 134701986136112) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1892455) (lf 7969741127546529169444) (lf 1892455) (lf 1892455)) (lf 9328656424)) (node (node (lf 29140078370853) (lf 1026920779055136822) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 6272631650169745866760) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 936845484885590064) (lf 811091) (lf 811091)) (lf 8412490002516081475612))) (node (node (node (lf 4899282953) (lf 125351036977192) (lf 4899282953) (lf 4899282953)) (node (lf 3154468903) (lf 125352782102600) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 6125057699778824273932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490077)) (node (node (lf 1712273) (lf 954857684640268332) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 1117018060370149476) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701855) (lf 999880487445512212) (lf 69825498701855) (lf 69825498701855)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 8486457135990288580660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 134704670638150) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 7969876235535350530084) (lf 61030076604459) (lf 61030076604459)) (lf 1026919677798285323)) (node (node (lf 1026919682631049348) (lf 963882476215304256) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130306155323589) (lf 7969741112153366380552) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 7969903268128231079992) (lf 2007269) (lf 2007269)) (lf 981870486714056732)))) (node (node (node (node (lf 548899) (lf 8486529180390187106332) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 1053959967663112256) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8781478916191355863048) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 936859778536783942) (lf 16712130745) (lf 16712130745))) (node (node (lf 95118293082253) (lf 116556688949288) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 8634040113371674230868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270019068054) (lf 7969786150348663422988) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178801)) (node (node (lf 117110136283283) (lf 8486511174787770613804) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 1103472078591655956) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709958062288) (lf 7010591492808599076886) (lf 123709958062288) (lf 123709958062288)) (lf 3539307)) (node (node (lf 1564831) (lf 1026919679543509044) (lf 1564831) (lf 1564831)) (node (lf 98530627489893313900199942) (lf 6272559592575707807752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941709) (lf 8781478932684030279718) (lf 1941709) (lf 1941709)) (lf 9329164352))) (node (node (node (lf 7158066364012550996100) (lf 1053936877918584872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984035) (lf 1117018059967332416) (lf 15771984035) (lf 15771984035)) (node (lf 1728595) (lf 7674755336560062316552) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 1302673) (lf 128651317035048) (lf 1302673) (lf 1302673)) (node (lf 1387139475112869924) (lf 9150566962934502342742) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6510288969) (lf 7010438369321756573716) (lf 6510288969) (lf 6510288969)) (lf 3211591)) (node (node (lf 118209782145171) (lf 819754096684089396) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513972) (lf 134701180829732) (lf 16644513972) (lf 16644513972)) (node (lf 8634112179769926238370) (lf 6272631660065350516762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3416479)) (node (node (lf 2885984291) (lf 918834384642572342) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 7010438362724686807048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411994831) (lf 8781532978078582079530) (lf 131407411994831) (lf 131407411994831)) (lf 1117018060974129252))) (node (node (node (lf 13221666949) (lf 100060390408232) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1117009263874179144) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 675616914617319436) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 5435957261) (lf 7896026213243641315372) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 8634112174264247173210) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224209946) (lf 7969786154746709934100) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211601)) (node (node (lf 5973155849) (lf 1116991671688036404) (lf 5973155849) (lf 5973155849)) (node (lf 35738356228145) (lf 1103489673193881656) (lf 35738356228145) (lf 35738356228145)) (node (lf 61029808136231) (lf 7969759141945038684196) (lf 61029808136231) (lf 61029808136231)) (lf 125351036780555)) (node (node (lf 88253503491431971867082756) (lf 1116992771602710582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 7231862342004387381256) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 8781623053369664536624) (lf 2023669) (lf 2023669)) (lf 810733699129049116))) (node (node (node (lf 9664798854) (lf 8456241192) (lf 9664798854) (lf 9664798854)) (node (lf 7449600047) (lf 136347898544200) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 7010501415318493364236) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 1812127763) (lf 8412634126500250615852) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1103463281693196296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 8191291198819703324692) (lf 123710025195679) (lf 123710025195679)) (lf 3490139)) (node (node (lf 1279038238836817932) (lf 8043744285419708792884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530236715013) (lf 1103512764549021776) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630361895557480490) (lf 972867685371658276) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618414134)) (node (node (lf 88858040197222780681601030) (lf 1035940071326974016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697804) (lf 7453250292487068925960) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 8781623057767711047736) (lf 8121147447) (lf 8121147447)) (lf 1053928081825726492)))) (node (node (node (node (lf 1204357) (lf 1035913684658733084) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 1026940568519524416) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 53331750395977) (lf 7969849198544423469064) (lf 53331750395977) (lf 53331750395977)) (node (lf 1999084) (lf 999917870841004102) (lf 1999084) (lf 1999084))) (node (node (lf 112711552966797) (lf 117656200593448) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 981901275455766612) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 7969822179145682452492) (lf 48934106603593) (lf 48934106603593)) (lf 3391797)) (node (node (lf 117110136283269) (lf 8634103141776224976940) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 1103496267847827476) (lf 66524279119913) (lf 66524279119913)) (node (lf 7181492323) (lf 7969822184643240591382) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 14966579355) (lf 1053941277307781172) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 7231790284410349322248) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 7674728331454972461094) (lf 15906480301) (lf 15906480301)) (lf 125353386082376))) (node (node (node (lf 1409392645) (lf 98960341893160) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1117021358502264896) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 8781587002582412951560) (lf 5839151171) (lf 5839151171)) (lf 3227913)) (node (node (lf 1433739) (lf 810742495758942252) (lf 1433739) (lf 1433739)) (node (lf 1387139475112755220) (lf 8634103164865969160278) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136903762043093) (lf 6125057704176870785044) (lf 136903762043093) (lf 136903762043093)) (lf 3408201)) (node (node (lf 963870385950048390) (lf 963869282075672628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12752142506) (lf 1103512761596231716) (lf 12752142506) (lf 12752142506)) (node (lf 1603336999258325028) (lf 7453232287984164061210) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85770362912779)) (node (node (lf 12013838499) (lf 954863185017077814) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 7674521149379438624776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958065) (lf 828759093157494832) (lf 1958065) (lf 1958065)) (lf 136347898544139))) (node (node (node (lf 188423) (lf 1035927976698888232) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 117656200593480) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522401300) (lf 6051225687487578062860) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3408153)) (node (node (lf 9731940489) (lf 954857684640202796) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1117012562812010586) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 7969849205141493235732) (lf 122060489244874) (lf 122060489244874)) (lf 3375445)) (node (node (lf 10404098780955983101962) (lf 8412634130898297126964) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 1103512762938409016) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 7453277329477995986980) (lf 15504007335) (lf 15504007335)) (lf 94562295316491)) (node (node (lf 99517413499013) (lf 119852807815232) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 7969732104954111623176) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7453367412465659838520) (lf 2023651) (lf 2023651)) (lf 8412526031313100505116))) (node (node (node (lf 352267) (lf 123151745351720) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 9150548943038434689100) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 7674584201973245181964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408169)) (node (node (lf 14161191059) (lf 918828890439909420) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1103478674856214536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708973774) (lf 6272631657866327261206) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391845)) (node (node (lf 86322065875085) (lf 963869284760207412) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 5682227753418909384712) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962059) (lf 8781623046772594769956) (lf 131407411962059) (lf 131407411962059)) (lf 117656804573248)) (node (node (lf 127005875364007) (lf 963886874261880896) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 7231916385199915925512) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 936853181466984510) (lf 7986798679) (lf 7986798679)) (lf 85770363273244)))) (node (node (node (node (lf 1335431) (lf 819749693805658152) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 119855223881792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 7969876220142187741192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1040505)) (node (node (lf 7527046286980976582794) (lf 1026943867054456872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 8634103163766457532500) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 8191237151226128269324) (lf 5973401673) (lf 5973401673)) (lf 3522869)) (node (node (lf 954862087049461892) (lf 1035922480751755308) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705081) (lf 134700241305622) (lf 8120705081) (lf 8120705081)) (node (lf 15772459235) (lf 7453367393773962166294) (lf 15772459235) (lf 15772459235)) (lf 3252619)) (node (node (lf 15100797085) (lf 954863182198341686) (lf 15100797085) (lf 15100797085)) (node (lf 44535120453641) (lf 7969660047360073564168) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 7969930279830390702118) (lf 69826438291503) (lf 69826438291503)) (lf 8456306699))) (node (node (node (lf 9463472261) (lf 981883680853491752) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 963882476215304264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 1695879) (lf 8043591158634331406380) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 9150639020528540401750) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006221012) (lf 7674584206371291693076) (lf 136354006221012) (lf 136354006221012)) (lf 3244363)) (node (node (lf 3825393685) (lf 1035926877187342388) (lf 3825393685) (lf 3825393685)) (node (lf 104465551409306) (lf 1103496269055787046) (lf 104465551409306) (lf 104465551409306)) (node (lf 15906676933) (lf 7674728324857902694426) (lf 15906676933) (lf 15906676933)) (lf 98965375057960)) (node (node (lf 15235080355) (lf 981884782781349942) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 7231817306008113594376) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723101360) (lf 882802288686039088) (lf 130857723101360) (lf 130857723101360)) (lf 954848888546983964))) (node (node (node (lf 1237127) (lf 116553870213160) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 1117015860944044104) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 7231817308207136849932) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 1187977) (lf 1053936877918748716) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 8634112179761805312100) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 7969876226739257507860) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 10537361555) (lf 918833288486420532) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 1103496271069052996) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 7969849213937586257956) (lf 2040039) (lf 2040039)) (lf 1116987274648551468)) (node (node (lf 1026919682631049378) (lf 128649974579264) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082885) (lf 6789149491433807593480) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 936849882932101176) (lf 1859763) (lf 1859763)) (lf 85766739329052))) (node (node (node (lf 1400971) (lf 954875276826345512) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1008918475173527628) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 6789149493632830849036) (lf 135804653084887) (lf 135804653084887)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 8412679162496524402732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 134699301781512) (lf 3825655861) (lf 3825655861)) (node (lf 1008928926440472734) (lf 6494001593950499291158) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3539301)) (node (node (lf 2080595991) (lf 9150566944242804670516) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 7231754255613330292744) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458493610) (lf 7969786164642314584102) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 125351036977163)) (node (node (lf 1035927981531652230) (lf 1035944469373550656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 7969786148149640167432) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 936856480001867844) (lf 16712130775) (lf 16712130775)) (lf 8412670146501176623132))))) (node (node (node (node (node (lf 286731) (lf 981870489130188828) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 1008923970718318656) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 7674674271766769500168) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 1008922871206674472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189365801) (lf 1053954471447314508) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568621101266) (lf 6789194529629104635916) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457325)) (node (node (lf 46732801187861) (lf 9150566939844758159404) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 1103463281961631756) (lf 3825655849) (lf 3825655849)) (node (lf 15101321433) (lf 7969759134248457289750) (lf 15101321433) (lf 15101321433)) (lf 3441003)) (node (node (lf 6375858207) (lf 8486529193584326639668) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 5534689829625983565832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726093) (lf 7674674288259443916838) (lf 15906726093) (lf 15906726093)) (lf 136348770959424))) (node (node (node (lf 1335443) (lf 981879282806915112) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 123153758814272) (lf 15772000427) (lf 15772000427)) (node (lf 14027432081) (lf 972852292208869384) (lf 14027432081) (lf 14027432081)) (lf 794689)) (node (node (lf 81605370723245044590002182) (lf 125352782102568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 1053958869493825620) (lf 1466531) (lf 1466531)) (node (lf 66526426865737) (lf 6124994653782087483412) (lf 66526426865737) (lf 66526426865737)) (lf 3195205)) (node (node (lf 5838725143) (lf 7896026217641687826484) (lf 5838725143) (lf 5838725143)) (node (lf 136351858475188) (lf 1103483074781839396) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504007331) (lf 7674755344256643710998) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 15033680016) (lf 1053942375476887606) (lf 15033680016) (lf 15033680016)) (node (lf 48933703852041) (lf 6272568599774962565128) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 7969786166841337839658) (lf 16040943823) (lf 16040943823)) (lf 1008923973335646294))) (node (node (node (lf 11074117765) (lf 1116991671687872552) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 112158642372680) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 6272568601973985820684) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 1187857) (lf 9150395803058917769260) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 8634103167064992415834) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 7969741118750436147220) (lf 52232909840411) (lf 52232909840411)) (lf 3490125)) (node (node (lf 3825377289) (lf 954862082686779444) (lf 3825377289) (lf 3825377289)) (node (lf 12819292335) (lf 1103496269726875696) (lf 12819292335) (lf 12819292335)) (node (lf 61029808365639) (lf 6789167521225479897124) (lf 61029808365639) (lf 61029808365639)) (lf 9060286504)) (node (node (lf 55528357437477) (lf 1035927978309894198) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 6493992579054663139336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 972874282441424944) (lf 811059) (lf 811059)) (lf 8486276978811053899804))) (node (node (node (lf 79791760605864921497911300) (lf 126450682822696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 126452293746760) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 6272631652368769122316) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522845)) (node (node (lf 1204243) (lf 1026915279751938092) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1117019159881777254) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 7674755343157132083220) (lf 69825364451415) (lf 69825364451415)) (lf 3391835)) (node (node (lf 1286173) (lf 8634031088580233429044) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 134705073340486) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 8191237164420267802660) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1053941275965161483)) (node (node (lf 1368103) (lf 981896874993221696) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 6494019600652427411464) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 7969930289725995352120) (lf 2007253) (lf 2007253)) (lf 1008892084880932892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634103132980131954716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1117010363385823296) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978771065200842) (lf 7231979435594699227144) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16711884985) (lf 972891874627551302) (lf 16711884985) (lf 16711884985))) (node (node (lf 112710479126669) (lf 1008923970718318632) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 9150548947436481200212) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101206) (lf 7231952416195958210572) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3211569)) (node (node (lf 99516339626117) (lf 9150593961442522431532) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 1103483073708097556) (lf 4362543157) (lf 4362543157)) (node (lf 1859683) (lf 7231952421693516349462) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 1826975) (lf 8634112153373526245428) (lf 1826975) (lf 1826975)) (node (lf 98531217785703672605851654) (lf 6493920521460625080328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 855775193363628070) (lf 1941677) (lf 1941677)) (lf 116557292929096))) (node (node (node (lf 872488965) (lf 1116987273641295912) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 125352782102592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 7969903241739952013320) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 1433745) (lf 136347898544168) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 981902374967394390) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8120967257) (lf 7453160227091591118868) (lf 8120967257) (lf 8120967257)) (lf 3227975)) (node (node (lf 118209782210711) (lf 98960878862388) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819259563) (lf 1103492970386636836) (lf 12819259563) (lf 12819259563)) (node (lf 1876069) (lf 7453223280784909303834) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 2886000675) (lf 100064014434358) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 7231799291609604079624) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 936842186350706730) (lf 1958125) (lf 1958125)) (lf 1117019160485757030))) (node (node (node (lf 13221798021) (lf 963870381587218472) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 116556688949320) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 7453160222693544607756) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455)) (node (node (lf 3288473609) (lf 8412535047308448284716) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 1035947769519194202) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 7231952420594004721684) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244369)) (node (node (lf 1261056277933637652) (lf 98964502806580) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362543153) (lf 134702523007032) (lf 4362543153) (lf 4362543153)) (node (lf 13208400242012121219142) (lf 6789194542823244169252) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9060728872)) (node (node (lf 88255274378863047984037892) (lf 112155286896704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 738665110377365512) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 855785088968278072) (lf 2007267) (lf 2007267)) (lf 7527082315773431414812))) (node (node (node (lf 9664798852) (lf 112155286896680) (lf 9664798852) (lf 9664798852)) (node (lf 11879702699) (lf 8265096220299510841420) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 7231862344203410636812) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 10134659219) (lf 8486421102795223040044) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1103464381204840456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162959) (lf 8191327227616722354196) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 156132597465100) (lf 8412679166894570913844) (lf 156132597465100) (lf 156132597465100)) (node (lf 55531042086981) (lf 1103503968992739416) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164155175485482) (lf 7969903257133114802212) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9060286528)) (node (node (lf 88859811084653856798556166) (lf 1053954470104891456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 7969759126551875895304) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800679) (lf 882809985267433534) (lf 8523800679) (lf 8523800679)) (lf 1116978477548437532)))) (node (node (node (node (lf 1335429) (lf 9150638988642703196188) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218129416) (lf 1035947767908483136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 53331750363153) (lf 882780298453483528) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735135) (lf 1071978764487606342) (lf 8523735135) (lf 8523735135))) (node (node (lf 6346382602072256233604) (lf 1026940568519524392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 8412724220483030745172) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 882782497476739084) (lf 5973401685) (lf 5973401685)) (lf 3424565)) (node (node (lf 810733704834072708) (lf 9150611975841031946284) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 1103473178237517846) (lf 8120639541) (lf 8120639541)) (node (lf 6913024067) (lf 855766397270605846) (lf 6913024067) (lf 6913024067)) (lf 3359091)) (node (node (lf 12819095703) (lf 1116991672091082804) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 666607516339306504) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 7969876236634862157862) (lf 1957999) (lf 1957999)) (lf 126452897726536))) (node (node (node (lf 2483134469) (lf 98960878764072) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 128651317035072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8781623031379431981064) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 1695883) (lf 7527082324569524437036) (lf 1695883) (lf 1695883)) (node (lf 101716973740197) (lf 9150611998930776129622) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930391) (lf 6493992585651732906004) (lf 136904298930391) (lf 136904298930391)) (lf 3490121)) (node (node (lf 963870386419851398) (lf 981883680853590068) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12752142490) (lf 1103478676869480486) (lf 12752142490) (lf 12752142490)) (node (lf 1603336999258325028) (lf 7453250302382673575962) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94560953106443)) (node (node (lf 15235063971) (lf 8265105215404137693238) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 8781325793804024987656) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941713) (lf 7969822198936891752496) (lf 1941713) (lf 1941713)) (lf 136348771008632))) (node (node (node (lf 319495) (lf 1116992771199516712) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 1053962166686400584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 6125012663782550487052) (lf 119311307530437) (lf 119311307530437)) (lf 3522841)) (node (node (lf 1187981) (lf 981879282807078956) (lf 1187981) (lf 1187981)) (node (lf 65424633159703) (lf 1026943868799320160) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 882786895523250196) (lf 122060489244826) (lf 122060489244826)) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 8486421107193269551156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 134702925660222) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 7969786163542802956324) (lf 16040911015) (lf 16040911015)) (lf 94567060275244)) (node (node (lf 125905692565637) (lf 123151745351744) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 8191093033839028895752) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 7674728341350577111096) (lf 2023635) (lf 2023635)) (lf 8486313007608072929308))) (node (node (node (lf 614411) (lf 125351037042728) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 963882478899740748) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 7969732107153134878732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457321)) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1103483072902791176) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 6493992586751244533782) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424613)) (node (node (lf 10537312397) (lf 8412697181293080428596) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 6051162634893771505672) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 6789167522324991524902) (lf 131407411765419) (lf 131407411765419)) (lf 119856096297024)) (node (node (lf 819750800901554310) (lf 981901273039798336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 792708305905909768) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 972881979022819390) (lf 7986798647) (lf 7986798647)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1597575) (lf 94562295316520) (lf 1597575) (lf 1597575)) (node (lf 10994736874783114616842) (lf 1026943867054456896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502259728) (lf 8191237149027105013768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1040481)) (node (node (lf 7527046286980775231620) (lf 1035951066443415592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 9150611997831264501844) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 8781532961585907662860) (lf 8120901719) (lf 8120901719)) (lf 3277119)) (node (node (lf 7822230220957683957892) (lf 9150638997438796218412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 1103483074110750746) (lf 8120639529) (lf 8120639529)) (node (lf 15369789635) (lf 7674728322658879438870) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 15100780689) (lf 963870381587300406) (lf 15100780689) (lf 15100780689)) (node (lf 48933166964745) (lf 8191020976244990836744) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 8191327237512327004198) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 963882479503720524))) (node (node (node (lf 10000343173) (lf 1008905279020367912) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 981896874993221704) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698602707) (lf 7453151215494289850380) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 1433759) (lf 8264952087519248678956) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319140) (lf 1053959969005453398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354476007638) (lf 7969732111551181389844) (lf 136354476007638) (lf 136354476007638)) (lf 3342667)) (node (node (lf 5972877333) (lf 1053941275965259828) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 1103500667102363686) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 6494001601647080685604) (lf 15906676901) (lf 15906676901)) (lf 100064618266664)) (node (node (lf 12013887651) (lf 9150593966940080570422) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 693629114103578632) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 7453367408067613327408) (lf 974947) (lf 974947)) (lf 1026906483658653724))) (node (node (node (lf 1368199) (lf 117653516058664) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 123153758814280) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 693631313126834188) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326235)) (node (node (lf 11879456905) (lf 1116987273641459756) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1035953267077333092) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 8191237155624174780436) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 14698127515) (lf 7896161325630509187124) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 1103500669115629636) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 882795691616272420) (lf 2040037) (lf 2040037)) (lf 94566456066059)) (node (node (lf 1026915284114751620) (lf 136347495497792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 7231871349203642138632) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 972878680487936056) (lf 1728691) (lf 1728691)) (lf 918820090991345692))) (node (node (node (lf 1663115) (lf 1026932871938015272) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 8634103159368411021388) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 7453232280287582666764) (lf 122610110881943) (lf 122610110881943)) (lf 3309867)) (node (node (lf 1220629) (lf 8634040091381441675308) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 1103492968507588616) (lf 66524279136309) (lf 66524279136309)) (node (lf 1004422578034032798) (lf 6789149499130388987926) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359079)) (node (node (lf 4228112411) (lf 981883683269722164) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 630578719320277000) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1062978719843958954) (lf 7010591501604692099110) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 126452897726528)) (node (node (lf 26940786663461) (lf 1053958868151468096) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 7010591485112017682440) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 972885277557702724) (lf 16712130743) (lf 16712130743)) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 548875) (lf 9150593952646429409308) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 1026938369496236096) (lf 31338833174537) (lf 31338833174537)) (node (lf 14966972619) (lf 7969822176946659196936) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264353848) (lf 8191291225207982391364) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 81000834017446539126980612) (lf 1026937269984591912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1117004866230616140) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917878962176150) (lf 7453277316283856453644) (lf 999917878962176150) (lf 999917878962176150)) (lf 3506477)) (node (node (lf 99516339626131) (lf 981879285223211052) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136297) (lf 1103483073171226636) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101321425) (lf 792716002487304214) (lf 15101321425) (lf 15101321425)) (lf 3457387)) (node (node (lf 1302683) (lf 8634103146174271488052) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839556) (lf 6051198663690790535176) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726061) (lf 7969822193439333613606) (lf 15906726061) (lf 15906726061)) (lf 9060728896))) (node (node (node (lf 1597587) (lf 1008900880973791272) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1035953265466703936) (lf 11745452195) (lf 11745452195)) (node (lf 15101206673) (lf 999873890375745544) (lf 15101206673) (lf 15101206673)) (lf 3162371)) (node (node (lf 1187979) (lf 126452293746728) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 1117009264277127252) (lf 1466515) (lf 1466515)) (node (lf 5973385289) (lf 6272568606372032331796) (lf 5973385289) (lf 5973385289)) (lf 3227973)) (node (node (lf 5838921751) (lf 8043600170231632674868) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 1103486373316771876) (lf 136351858475188) (lf 136351858475188)) (node (lf 15772442819) (lf 7969903249436533407766) (lf 15772442819) (lf 15772442819)) (lf 3187075)) (node (node (lf 15033663632) (lf 1116992771199598646) (lf 15033663632) (lf 15033663632)) (node (lf 12101460469257547055112) (lf 6493929528659879837704) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040943791) (lf 7969849217236121141290) (lf 16040943791) (lf 16040943791)) (lf 1035945571099918422))) (node (node (node (lf 13221601413) (lf 98964502642728) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 963886874261880904) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 6493929530858903093260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 1140957193) (lf 810742499382820908) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 7969759133148945661972) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539277)) (node (node (lf 5972860937) (lf 1026919677798449204) (lf 5972860937) (lf 5972860937)) (node (lf 12819292319) (lf 1103503966308384816) (lf 12819292319) (lf 12819292319)) (node (lf 56631493189671) (lf 7231889378995314442276) (lf 56631493189671) (lf 56631493189671)) (lf 117656804573224)) (node (node (lf 55528894308389) (lf 9150639002936354357302) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058123378647646346) (lf 6789140484234552836104) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 7969903263730184568880) (lf 679987) (lf 679987)) (lf 9150359765465805717532))) (node (node (node (lf 79174032212100) (lf 128649974513704) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 1117021358502264904) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 6493992581253686394892) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 1543675923) (lf 94566456295468) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 1117021358905032810) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195735) (lf 7969903248337021779988) (lf 123710025195735) (lf 123710025195735)) (lf 3440987)) (node (node (lf 156132597514260) (lf 9150539922645040398388) (lf 156132597514260) (lf 156132597514260)) (node (lf 55530505183301) (lf 1103500669920936016) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 8781532974780047196196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116991672695062580)) (node (node (lf 56627600613411) (lf 1008918473160097856) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886822541) (lf 7231889363602151653384) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 8191291218610912624696) (lf 2007221) (lf 2007221)) (lf 1026906483658850332)))) (node (node (node (node (lf 1106053) (lf 9150611967044938924060) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 117656200593472) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 855758700689211400) (lf 1712209) (lf 1712209)) (node (lf 1121531563521802424) (lf 999913472794427462) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 112711552868493) (lf 1026938369496236072) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 963886876946251860) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 7453313345080875483148) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309873)) (node (node (lf 117108525670533) (lf 1008900882987483180) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 1103489670777962516) (lf 66524816023605) (lf 66524816023605)) (node (lf 6913040483) (lf 828744799506333718) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 10671579287) (lf 1035926878798266420) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 6789068426640514777096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 7969849215037097885734) (lf 15906676941) (lf 15906676941)) (lf 117656804573256))) (node (node (node (lf 1409359877) (lf 94566456066088) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1117019159478976576) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (lf 3350935)) (node (node (lf 1695889) (lf 6715425585324827770924) (lf 1695889) (lf 1695889)) (node (lf 11363446580124630417428) (lf 9150593984532266614870) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8120901705) (lf 7674521155976508391444) (lf 8120901705) (lf 8120901705)) (lf 3293511)) (node (node (lf 819742003734659206) (lf 918833285130879028) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819194011) (lf 1103496268921569316) (lf 12819194011) (lf 12819194011)) (node (lf 195719848542276) (lf 7969732114849716273178) (lf 195719848542276) (lf 195719848542276)) (lf 117656804573195)) (node (node (lf 11208532131) (lf 7896161326730020814902) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 675614715594063880) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960177) (lf 7969903260431649685546) (lf 16040960177) (lf 16040960177)) (lf 126452293746699))) (node (node (node (lf 1105927) (lf 981884780365135912) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1008923970718318664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544182333624451366932) (lf 7674521151578461880332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326223)) (node (node (lf 5435957257) (lf 819749698637578284) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680279) (lf 9150639022727563657306) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 828743699994705940) (lf 122610245066955) (lf 122610245066955)) (lf 3293521)) (node (node (lf 1261056277933621256) (lf 7822338320538517733428) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4765294659) (lf 1103496270263746616) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 7231916400593078714404) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 8456044555)) (node (node (lf 99517413499043) (lf 116553870278720) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 7453223270889304653832) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 7969849224932702535736) (lf 2007251) (lf 2007251)) (lf 7822230220953321111580))) (node (node (node (lf 106507) (lf 116553870278696) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 738667309400621068) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 10403094675) (lf 8633995055385167888428) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1103472077786349576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 8781623037976501747732) (lf 122610245099727) (lf 122610245099727)) (lf 3514795)) (node (node (lf 10537361557) (lf 8634040095779488186420) (lf 10537361557) (lf 10537361557)) (node (lf 97926090784102505085681668) (lf 5460866824533992112136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407546245291) (lf 8191264186018032074788) (lf 131407546245291) (lf 131407546245291)) (lf 4832362507)) (node (node (lf 88859811120685952352403462) (lf 1117004865827602496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027648652) (lf 8781415865796572561416) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800663) (lf 7674728344649111994430) (lf 8523800663) (lf 8523800663)) (lf 85770363207708)))) (node (node (node (node (lf 1597573) (lf 1053928083168247836) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1053962166686400576) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 7453367386077380771848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735103) (lf 8781623067663315697738) (lf 8523735103) (lf 8523735103))) (node (node (lf 7526974222789667537028) (lf 1117012562409111592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 9150593983432754987092) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 7674728317161321299980) (lf 6510288983) (lf 6510288983)) (lf 3473717)) (node (node (lf 954848892909928580) (lf 1026915281496997932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543145) (lf 1103483073842315286) (lf 4362543145) (lf 4362543145)) (node (lf 6913024035) (lf 7969849206241004863510) (lf 6913024035) (lf 6913024035)) (lf 3424627)) (node (node (lf 14966579351) (lf 100060390490166) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 7453151213295266594824) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 936839987327451174) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523976))) (node (node (node (lf 4630618117) (lf 954862082686615592) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 136347898544192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 5534689831825006821388) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 1302663) (lf 7822230229749414133804) (lf 1302663) (lf 1302663)) (node (lf 101716973740181) (lf 1026938371241181270) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930389) (lf 7231862348601457147924) (lf 136904298930389) (lf 136904298930389)) (lf 3162443)) (node (node (lf 7896026205551422750854) (lf 1008905279020466228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752076954) (lf 1103483074916057126) (lf 12752076954) (lf 12752076954)) (node (lf 195719848296484) (lf 828746998529589274) (lf 195719848296484) (lf 195719848296484)) (lf 94567328481320)) (node (node (lf 11476983971) (lf 9150548930943806783542) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 6493947543058389352456) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941681) (lf 8781478938181588418608) (lf 1941681) (lf 1941681)) (lf 774704900767809564))) (node (node (node (lf 581639) (lf 100064014286888) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 1117012562409111624) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 6272586616372495335436) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 11879456909) (lf 1008900880973955116) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1053965466563592288) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 7453367392674450538516) (lf 122060489179290) (lf 122060489179290)) (lf 3424597)) (node (node (lf 10404368998033136959498) (lf 8633995059783214399540) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6644359235) (lf 1103496270666399806) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846502) (lf 828752496087728164) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918828887084204043)) (node (node (lf 125906229436549) (lf 125351037042752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104460) (lf 8781388844198808289288) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 7969876246530466807864) (lf 2023603) (lf 2023603)) (lf 9150395794262824747036))) (node (node (node (lf 1155211) (lf 136347495497768) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 981896877409255500) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 8191093036038052151308) (lf 122610110882003) (lf 122610110882003)) (lf 3522857)) (node (node (lf 12013723795) (lf 9150539918246993887276) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1103486371437723656) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008928926708973726) (lf 738672806958759958) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457381)) (node (node (lf 86321998758028) (lf 8486484157588052852788) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 6272523563778688778248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071986469458690250) (lf 6789194543922755797030) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123151745286155)) (node (node (lf 1035923583015338118) (lf 1008922871206674496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 7453277314084833198088) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7969930293024530235454) (lf 7986667575) (lf 7986667575)) (lf 918820094346887196)))) (node (node (node (node (lf 1204363) (lf 94562832187432) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 1035951066443415616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448525) (lf 8781532959386884407304) (lf 14027448525) (lf 14027448525)) (lf 1040449)) (node (node (lf 139275) (lf 123153758814248) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 1026937271729553492) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 936825693676290060) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 954862087519248516) (lf 1053936879261270060) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 1103473179177041956) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789603) (lf 7969876227838769135638) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 10604478608) (lf 981884780365217846) (lf 10604478608) (lf 10604478608)) (node (lf 48933703852101) (lf 8781316786604770230280) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 8781623047872106397734) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1026932871938015243))) (node (node (node (lf 11074084997) (lf 1026919677798285352) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1035940071326974024) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 1695903) (lf 8412526040109193527340) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319124) (lf 1117010363788755030) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007636) (lf 6494001592850987663380) (lf 136354476007636) (lf 136354476007636)) (lf 3375437)) (node (node (lf 3825393673) (lf 1116991671687970868) (lf 3825393673) (lf 3825393673)) (node (lf 69823350956087) (lf 1103503965637296166) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 9060220968)) (node (node (lf 15235113123) (lf 1008906380545622070) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 7674539163777948139528) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 7674728336952530599984) (lf 974931) (lf 974931)) (lf 6641602571436743295004))) (node (node (node (lf 1122313) (lf 119852807749672) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1053967664244621384) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 7453178237092054122508) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3391773)) (node (node (lf 14026940553) (lf 94566456229932) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 9150639028225121796196) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 936830091722801172) (lf 69825498701915) (lf 69825498701915)) (lf 3359063)) (node (node (lf 14698143899) (lf 8043735278220454035508) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 1103503967650562116) (lf 14161633475) (lf 14161633475)) (node (lf 16644882660) (lf 7453367401470543560740) (lf 16644882660) (lf 16644882660)) (lf 98965375156276)) (node (node (lf 1026919682161262724) (lf 8456306752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 747672309632122888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 999900278654812216) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954848888547180572))) (node (node (node (lf 1155085) (lf 1117004865827602472) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415255) (lf 6789167508031340363788) (lf 135804250415255) (lf 135804250415255)) (lf 3326251)) (node (node (lf 3557007381) (lf 963864886713696300) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558569) (lf 1103496267042521096) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 747680006213517334) (lf 1843297) (lf 1843297)) (lf 3408231)) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7453115184498247565320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071985919098699946) (lf 7231952430489609371686) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 126450682822667)) (node (node (lf 31338833174565) (lf 1117009263874179136) (lf 31338833174565) (lf 31338833174565)) (node (lf 6375989319) (lf 7231952413996934955016) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 999906875724578884) (lf 16577781975) (lf 16577781975)) (lf 9150539909450900865052))))))
set_option maxRecDepth 524288 in
private def p22844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9e0bf86b68e43162c04c47198a7a184a347c68f05151c5e0218ea68e2b180c17542f1849a184a174c2e90bae0bc2317c06f0c5d078e02a81e28e27034473f462d87f618b2314c0570c511c460678ec08e1f099c75e464d80de1932386c0491d390196028806482a701c40a941eb80aa07aa043c06f010d086e039821a82ab01c40aa415780e2055a1c6c0570719020e0378082876701d41d9438b80ae0e2a1c8c05707210e3e02b838e83df01540f741ed80aa07b2094c05302510ec603a83b0810b01bc042421d80e6087237ac7210e2d1b8639086e08ddf1c8437a465f8e56197a35bc7270e190036393800c8d431c9c35b469b8d421a6a344c6a10d1119de35086768ccb1a8433246558d421952375c6ef0dd51b6e37786da8d8b1bbc36246b58dde1ad2331c6ef0cc51c1e38987068d871c4c36146f78e261bda313c72d0c4d1c0639687008dfb1cb437e469f8d3e1c42368c69f0da11bb6376870e8d4b1ca435246678e52199a2e4c7190b91189e38a85c8801b189c0064eab80ba3aaa733c5fb1ccd392e03d8e4a878301f41e0409d80ee027204cc07701310b062f382c08587179c16141f580ba07d21e1c07d07850f1e03e83c683f301740fc41f780ba07da0fdc05d03f508b603d822c88bf179422f412f80b604ba09ac05b026904de02d8136812f01dc04b409580ee025204dc077013504ce02d81328263016c09845418bc61502232c5e508c911862f2846088bb179422e44638bca118a15fc5e7057d0b162f382c4857b179c15e460f8bc2183a0b1c07902c538e62f38e38808301040d34ea782ea3a9a293c52700553b762c286128d0b1a5c38986849db7163c3094ea781aa01dc04b8e21012919f602d8ea68c83086c33e86ed0c823b140414ed98d92106a76bc5090345349e0a38d269dab063428281a095a3183425e46bd8d3e1af250bcad1142d20163f1861f10093b4e03780c9046e00d40414ed180ba0624170812e9d9f06bc354c27d00ba1aa2766c189018519e6561861f1421192e0d781dc843f19e410f40a58c96029273cc03b00b239e2034c03f00d118be31780869d770374035c05900d501b6020806c9cff0e6c20c46a98aaa07da318c6a90c6119160528e7f0c8918b602880750c5a3aea765c6ab0d731ca435c4ec980f609b406143c580fa0f12763c28f01853b160b2819e9d8702bc0d243c980fa0f22760c3a1082d3af60be80711d793afe05780c105213af607582d31d15193601680868b43029432686ed0e1e168275dc3f300a20d4c1cd838c8c9319240524e7d81aa030a324c6490c660192327c64f01490d0e30c83429c63116c25c4ad18c3e2b42386c6450149078e0f181ec8d3b012471846598e1a1a72328c6510cb118ae00680a51cfa18aa38dc6ed0cf91a9e38d86a68d631a7c358462f8c5e0292323c6470149195e052865702a53a160d78e849d7318cc31e421980e6086275bc91f0c3e236a75ac9930c3e24f2759c6d10d3e190a758c67d0dda1902757c61b13253ab602c80db00d53aae13781f48ceb1c4c33a403d815602dc01e4ea980b603b4753c189025d1b9639586e49d4b189456b4ea38c9a0292750c61f10cd1b5639586d49d3f108c2dd4ae78c462b9a736c0d51cd939be02d81951cdd3a7615d81d88cf3029473e86789d37188c46f4e99807e069a06fc05901be01aa336c71b0cd918ce38d86329d17014c0528e8b02513a5e071850903493a561ac83ee9d1328cc73bc61b1469019e33c8067051518ee394863a8d171a2c145466f8b9239dc37846698e5219e2317c6450e4e18e2316c6b1014a18bc32746298cd219bc314862d0c621abc7444e938c920292744ce8900c91ab638d86ac9d23101c27e4e8f82ea067a346c03f0919019e394868c807b00f40334e8d807a069a328c71b0ca13a2e328871b0c911a3e316868e9d13000c1c64e878b2e2302736c07702ea39b2742c27b00ba0b6c0fa465b8e1a196a741c18b01853a0613d82ee9cff18a436484188d531c9c35446578cae39f639486469cf702ac1484e7981a6019a73bc72d0e2938ce03e8e329ceb18b43374e73905e39c630f881c8e071cac3814e6f85ba04ba0f1c66f014a18b432641db83b600540f1468b814a1a2c39386449cdb010c04a4e6b80ba09ec0d781f69cd3005c01481d89ccf1794259860e837706e40dd85de8d271cac3494e658bce3992238c5f3071211c2732c297057d398e71a802a9cc301140ee4e5f8bc210d4259811108bd3976217844c8e2f1c5c2e44e5b8cc21b5e39086d69cb31b4c371c72d0dc5395e07082908dbf1cb436f4e5581fe0ab2729c335066e0a941164e4f9c9e177a34ac7210d2939462d686129c9f0094013852a9c9b17dc24b812708e5392e13a822c9c93124c723c42d0895391664c82371b81390e0d981b10671390619a83391c7f01ec0d88277045938f607681149c7702ac05784f89c730a6415e4e37816a02ec0154e35836606d42ef4e33880e0f22718c2bb022938be30684be9c5b06240cf4e2b8816030a714c18d09e913de1f9841a834f036c24641a3834e02ac0d1406980b20374034448d80b201a2243c48d0baa121a279c4f7017e13ca0ebc40509f107460eb81d10055389e2e786129c4b1c7c379c72b0de5388e2e78e218b26184a70fc3af0999387621c843b0055386e26e8431098d) (q (ReplayFast.packedGroup 6 0x86612d8218825305ec07581288cff014c0c18ea28ce303540b880948b3b10fc144c3610bbd086e02b854b00ea158c0d6821b0ce207b210dc28904361a7c33f428985121bb42ce4fd1862e0c344224fcf881215cc1b083c29f9b1c1c3744fcb82620bca392c69b0e4a181a3fdcfcb01fe040c3fd4fcb8fa604044b04fc9886a3f1e30185de855f0da422986d90dba1bdc34d85350b8a0aba7e2c3691f23144429745bf8b7e17047c84fc386ce14ba7e0c50f0a5e0f547dfc6c50df13ef630184849ecb3d942b24fbb89be131a7dcc5110de23ede38085649f6b164c04982529cb705b472d84509f6714442988f639ec61bea7d8c1011f253ebe2f28ef29f5b071429b4c4f80fa01e426b4c499f5a313c1e68c489f5b0f3c1e88d1c9f5712d46774fa986da17262e48fa78db6112a7cec58b1f393e962988fa38dee1a5a72ac2951ca93e8614a82ac9f3f12c47a846ed8dda3a8a7cec07d00ee108c1f54f9b838a39d27ccc5890c253e5e08d81769f2b12cc7a84f3180fa01e47984f93885a12542264f91889a3e3e1568f8d8d361b72798c43709b13b9e79882549d631bdc2974e83838a3dca73ac5110a6134a62f386129a0b01f403c843d09b133be2fd860e999309d40db81f6998f09bc6534cb1808e026243dc88710f60d9c43741bd837a06fc2ef4cad8bbe06fc19c4ca7835e07da628c50509f5310608f83c8986f099c0c28e92839708040d481ca97db03847414bb581c206340614bb1804e3dfc70e8116974b2a9c30f89fe972f016c2434b8b887a3d225c1c4b1086a39d25b8c5110a692dbe0268eee8e5b3e140618079067115fe1e783cd1875087610e832884b31b5c382421d831606942fd84b50c1e3e347c785fb031606940cf85e10c2612d43078467067205bc0b8815d02b619f41a480c104e209fc24584870bb210fc2bf83c91dce08745f68eb119523324665421d83160694283834904fe09ec12c819f02ca0874395c72d0e562e5c616813d17611cae3968b6f0e562e2c2b18b9e8e5704f43954b6f974a158c5da472d995a1cb409c81471a52158c682472d8e5a0504653856319611cb6663856319dd087610e8c51005a00bc6208141186d0876396872b027a2dc45d2803304391cb65c18b9516de2e2c5cf8b991712000c1fa80c90466152c1c8872d0d553b9e74c82c3064115fe2bf8585078131467738139028e314410e8d049dcf3b9c0a08c37043a329a773cc41043a331a758c139028e34225f6cba7171a04f45fd421d819208cc0418eb104392e0e5b78b8b171203240d68ee68e572e0c5f18c3517da30b406480330466158c3954f8f83163db27c6c29906413e2e01683cf0109086611982189f13012408d4f878c72020a10cc0831d6208620a9c17b01d6054a7c2c07b04ee030a7c1c58d01313e06026802a9993050c0a08cc9171a3a647ac83209eff148c30085de9efb023c1294f7b84b606ac118821a9ef3063c07a8136849717f418f860e81af092c06b80989eef07a417f8d7c9eeb361c1658d009ee7143c2984f718dfa1bc27b7c6f30a61047e21e84d48233047c00981189edb09dc1a44f6b89d20f0a7b4c43708b93d9e25b8f609ecb14bc7a5c6ef0e090e1e7a583d886fb0df400b83869ec71a6c1554f61886e117a7afc29906713d7636a86f30a5e170c2254f5b886e118a7acc29905853d5e0ae81769eab180c2474f538c060bb27a8c43508bd3d3e14b82c08d031c043404577881e1244285451b8a3615da7a6c3bd09a53d2e38086be9e93057426a451f8d4a1b2a28ec51f0a3a00aa763c28d1d8d3d1e0ce819b01853d1608882c29e87198c7a0c10502d53cfe344823a9e7b08942bc4f3b836208b279cc07500e61ebe288856a8eff1dfc30f87ae9ceb044422f46af885e1332002c0550d5e1ab473a8e93000a07b273ec0771cf93cde00981d89d2b0f1474a83c89e6b0aec02481de9e6718ec3554c89819e031c0668c888c630e3431880649e63179c2f181de9e5f14842bb4dc59e5e37141d18dba9e5f0e5c1ce8dc09e5b03d433e4f2b8b260fb2794c0dd00d93c9e29f83809e4b10f427384d29e47076c0ee829b057d1cae13181ad0e553c86065803707a6021a396c63b0cd21cb2033c23100cd3a3e0708e8e8a4f14a42934d27898213f2295c52b0bbd339e2f28612995b32b409c8d26995b32b40a08ce69e3f01dc0bb4f1d85223c6e2c68612843f01cc132821f0c9e002c358838a8caf01cc1328656843f01cc132821e9e3309c472b4f17885e131a78ac29705793c4e28381a49e23009408a4f0f8c6e1b4420e4f0d8b6e184a785c197025d3c262c2857c9e0f16043094ecd80b63b32782c0bd033d3c0e28785349e0303042144eff8a1238ba77ec3491df70a7c19c4ef98b1a0952715c1991c553bde1a7838a9deb16940614ef38b16184a778c0ed026d19c6338869f8d3e1672777c72907053bb617382e30bbd38ae13f8e2a9dd716042be4ee987a60212773c2330e553b9630683289dc700a40ef4ee1856a077a76fc0d5033d3b662da86129d8300a41c04ebd9c6a0772753c5e10c25167e376859e8c83033412d8073046600b43204e9d8c66019273fc6b71db11cb604180010435036606c83e501311cae0418eb104351a3e0bb819e8c6b1a3c31a406784b606ac033821a8e530d741ad85de849b011412683e70131) (ReplayFast.packedGroup 6 0x157a3a3c64100b2016c5d785070a12309c2358c248c830164600846700b21e3c5688c248437190410d85b5192a184a16ac43508c5086e3208b9700b2086c6008bff0726301210dc2d509b6016c3208b97192e1d1c05b821b015206843068e2f097a115c088848f0c060c9a5cac39317c12c465c0839316f51c5e5f9839317f1086e3208b970e8e0b5402d8059009e13fc5888c95043630545d78b950a12184c0c18c230e2e0fdc5be806f01960f4c2db8bf504ba39fa10dcc9500b601646718bad03061424309821b1831338e284834f07260ffc64a8059009e325c661818308de184c38b8b810b6e2fe467186b10722152c2d68c3299c701bc12e80c90c9d330e02d8059175a327e1c98bb2992f01647f88b98992b016400c800f0bce179408d8aea9637016c02c8aed175a0e4c76c8bb2962319045cb805d00b22f7c5ee839317c2016402e8af11db1190602e8c97192a0e843208b1b1b2d190664b8641193e2c443094c9f9986184a320cc950742325c00d8c9f19d219040d681a90b6a36b46718d6899d316d466f4c9f992a0e845cb85b5201d190664a83a1192e16dc2da86411b851eae11b80868c8302e405b80a9001e006c2da85810b1616342d687ab045a02647058e111b5a190464f4c95992e2e5c5ac8c950c25338e122870c992b01746c880b9016e02a4007801b0b6e16042c5858d0b5a1eac6dd822d013238046fc8da9192a06b4320c5630c81325e5cb83970736338c661805b192e3b6468e4c9780c6325c81082d4992f0e6c1cb8b97192e338e8088ed919b1325e80d8fe305aa0e6c1cb8b9700b634740c1805d1b26375466183ff0e8e013c00c800f0962045c08d82bb1ac20804309816f02ea16dc69d8c97191236fc038823704ba1a2a670c1a903d52e7e02d85d90ba6123a5cbc58f20052e4e36e869b05651e9e667839b19a11d1e16a84db0e8e142c7f147478e8e1e9c1ce8b928e8f01743a38b1b96723b623a3c05b0e8e2c6c76c474799c21e9c3a38dc51686400a3a3c7a7040a0b5426d8b970e8e2d8c76c4b93872e33ac76c474788d61d1a5c2c0591602184a3d3d01b05aa136c5cb805b00b22e545c28b9b08de0e545c9878f00b201745c48b95003a003c21185b107022e7c2ac87a699c3338c2dc902319d233841d28cde99d30e741cd8ce8a04701648118b94a04311bc3a347a78a961e9a80cc39b1bc93d861d28dda99c7330c786474996c60e8c5ac462f96c20e845ac42d58c5e1d2416a8ce29db70724676c2b31f4614da671c397073a33ac76c8ce299d7163c5ae4ce3873a0e5c1cd8b67200638123a4c2d50c5e016c3a48ce3074a05046904ce39c1a2d8c1d090031bf91d2631782d51fc6141c3a44be7850608146bc47499c262d941d28ed91c1d18be16a80590c5e1d246128c23073e305402c8afb20051d2602c8749160230bc1c9900318351d2602c8399072a306402c8aff200518be16a862f0b1e3b62317ced900b22c0457d839515f118a60fe86288b1f007400785e50bc60e0a16acfe30b1e0b54281805916063b621aac2330c5d0b562c782d500b20074007874917ce30c41c9835518392f9e2828fe284370fd402c8ce317ce098c2d687ab0b6e307c60b821b17e5338e05c801b0b1a16041164cc38032003c2f385e502352e7661583d117011d2602c858f1fc61414613458f9fc6163c1cb83a10e92140c5b28ed88e931414707458f85aa163c7f1435588b60d522c7c01d001e163c22d838306fe1c762f18eda8b1f163c1cd85051bfd163e28485051c0d0d561c1837f0b1e406216ac35505aa01645ca90210e910d5616a8059172a0d5466f83a519c61414670435585aa2c4476c42d585aa0e5c81083550e3a404476c471d872e40441cd871d19b11d2603187488e3b0074007801b0e3a32ec29f81dd1c420e0238ec05d198608043a4435585aa0e741cd835486af3d8427e435586aa33b42848cea86ab141c2828ce885ab01645ce8fe300b24092004ce930d5a0e44004835706aa3a2c16a86278c0e189c38e50258a0a141c811cb9b07322e62810c4ff1fc5406e2da901aa03f3b64602501d8bb2174c245501ba032179476c50198032003c694811aa02f134427c50158a7e3cd2809c6930565404600e800f0bca178c1c18b0ea01f376c806c3971ba9402e09c8d0e9f33178c7cc50098c26162c1c050078b26024c1f747ab817600747ff476786a60ec23adc75b0ece07243d55005839214da801c61320030074007858b0a760e027ffc58b0b020f0a7fecff718011cf61c48d5c8c630c5c39e4001801600043184ffb8a1e14ba7fcc3a11a313fde1cd83a11ba13fd602d805917fe04ec5d64ff19fe23fce1cd83a119a93fc602c8fef972a0e4c5c94f339e6602127f6c01d001e14ec1c14feb8206114a7f4cf0d17e933c62368cf09af3017402c8bdf1a8335041058d789fcf07f41008bfa9fcb3d8c7b947a5840a051c65a4791974e04f45c6466f852a071c2878f730bea19ba3c7c7910f4a12ac3c74791892e126c3c84fe3816e02a40d24fe18bfa183a7efc145027234427eec23f05213f6e10282011a993f661028db28c5309740f141ed8c5207b27ebc29f06693f561a7839507153f4e0d4826903d93b0e22e811a9d3b105c74e86cc9d4702fc76146ed86b20f0234fc26101923a4a0abc4c502ad0d0e0c2826b0685))) (q (ReplayFast.packedGroup 6 0x1ce42c686410b121cd404f80a3014201bc11681e104f209b41a18c7318de31e45ba8c6318ce0e6c2a58205000100ee39c803b0b1a1cd434083cb00e201bc01481b1078610245c28c7318de31e45ba8c7718a60e6c1978c6b0c321e6a5c2c58906861ce239ac7390e6a03542c686810b120f2c04c804501360d0c038807502e234b23d0c15d09ad1cd639c868107961e8405783c30052005c2c680d30e721a041e5809d0b12078439a47a18d020f2c2c6809b0132005400b80450786030411687348eb305743a5c4d50bba0ce239ac07100e616241a181711a550d0e39a81c703861d62069c0ad015e08b401483c280771ce42c685890f4200ec0ed85b700e601d46a4806f19021624340858d0796368c1a180d317d6082c39a434380de01cc03a8c8100e234d40b8809a80771e8439c858d0c8200ec056822d002a06c42db858900ea01bc3a58343170a31c23a5c5890d020f2c038807501a61d2c04e403b8e72163432087a10b1200ec2db81db00de01d463883430b122e1664381fd0e692c6e2058279018500ee32085890d020f2c03880750136026400a803b008a08b4136874b82e234cc6968b1b0e6b1d2c0e4873496372c6c5e782051aa52c6e0fe820117ed1e8639c86810b1a0f2c038806f00e6101c1e183c50052005c1b084d10f42315c58cc0d501311e86038806f0c8208b4056827704f2026419a8c6118ba31542eb854b0aae1dfa3cfc15d0d551a062c486810b161e7a340c58b0d011d5e79f870a8d03163403780730eae16040e487a104761a0479c4b11853e0baa568c1031f251d9625b860e8ec71bbc29847519f7a3aa239cc58d0ea216243b185810eca3ce438286ef0a2214c40e287388f7b09bc0fd47b7838a084c7b987ad8de619ca3d1c0250026077a3cec2d703f11e3e0d781f88e93033400047478bba0bba0f6c2990669000600081ec8e5f0db45b8472186da0da443641eb8352099c0f547178a7e1c3e0d881dc8d5710dc26a46a58a4a00aa32cc351079a0ec2320c1b71c95055e6a0820502ad163e20390168adf15bc2c787bf038e1f0a2c7c1c3038a1f4a2b7c7b70f7a07243dc451f81c23c7225ec01706b2167414b8ec286af03b416c812e85ab089412842d18ba617342ec81bb04de07da131c047012902961cf83d3006e032c1fa834f014a3f5435586ad0d4a1b341b784a3082d02961cf83d3006e032c24a849706de147c20b40098012029413182d1072e3b6402d858f16310b4602d805900120294576861320022c6a131c009014a098c80080a50012098c2c7861284c7016c66183970736347210dc5090bca07be2f084be8013086c09c8b9704c6086c0f782d50a12086c07e80a503de098c5cb82d5097a016c282800901cf173c2e5848e801301640528b9704c6086c0f782d50a0a002460e804f872630c2004c21b014a07bc1318b971de60b5407e84bd0c2600243018ee4801302945cb835700b216dc38b825d0c822c4403780c90b5a02945cb83570306086c07383ff01fa07bc13182d5097a119c74582d10a0a2e7c02c860d09220174027856f0aae152c00487ac8c8302a40078f82897b183402c84bb0bca118c21b85090a0a12f41c98c1d08de3bcc3d18393017602a402c801d001e1e741e08c17079e13145888bbb02e2025a25ec505017602dc02c801d003230c460c846f0f463bcc3ce83c1185613141e88bbf162205c40b142d58c1a12f407e860d05aa12fa317c42f089518a60d486288b5f07642a0456f98660e4c60f435780ba01645ca8bdc868701bc03a8c7c84c7086c09c821b027a016458080a504c6306c1c98ed9185d098e8008b8483df086c02c80a500b607bc5d48b1707363b647ef41ef843604e40f7805915ea086c0528ff50726407a0f7c059043604e457a9002814b086c02d80a5201607bc10d80a50272016c0a38d2283df0d0c10d80a504c600bc07e805b0ade07bc09c80611a0e016c02e8cff0ade33dc0d4825d0c1a163c05b80a9003a003c1ab819f058e05940f5866b0c7616bc62586130a760f9c1c045af846e020a2b7c58f003a003c29f900886af3d641924343814a086c1a1813900b63fe469043439db2179477f874884c73c342c785b90c5d07be5f38d7902af08046a840a580b2086c60080a51fc6016402d8baf01ce055c6128afb0a1214146118c2703de1cbc7f4805900b62ebc0c183f700ba2f7c05c80b704ba034474582c705a60d2460741ef80b2055c612850900b62ebc2828c270306308c1fb80e703de01745ef8afb015212c41318bbd00e20d0c7868bf501a21c3c7458c0f058e08721a1c05900ba2f7c12e826917ea16cc614426380b2308c0b2805d17be2bec027817116fa184c037803301963fb460a8ee90b6e18e45fa825d0d6d07be05b81ac82af016402d813d175d029610d805900b62ebc233874718460294612846b073e309c0ab8c14835b02a40cf415780b22bec07e80bb016e184c1ab8fec814b01643a38c230c82086c02d8baf01ce300457d8127024a1414613860d0c2616341fb805d00b22f7c0f780a504ba09a45fa85af18510296131805d00b22f7c05c804f00360294749865b0cb219b40d68be9045a15c42b78c211852055c1a18bbd065e303a131c0b900b2006c039807517d230842b8822c83df02a402c800f01961c845be41ad835a098c0f785430b12) (q (ReplayFast.packedGroup 6 0xec0df8217075a0e1c73f87cd0fea205675388148feb39fc5828ea70fe934ae2b7872e8feb1fd44078e370f8d2c1675387d68f9b39fc1c38259007606fc3e6861b102d1f3610b83ad160a1f32615c62118552c1630985cf09aa057430d87c90fee38dc40847cd842e184c2e784d502ba1f321c3c259007606fc04f8343042e059408e8d2b070e04147e08ea70c2624745828a82a0171a6c1584fc1820a0eb410b86132016173c3d784d50e1605447e0500b9d4e184c48a8a7f160b02045824387870e400e7538990870f0eb475383869feb231c30e88bc92a3256c30e89509d5f262c30e897e870f23144c4838712b134ae1a18217075a34ac0828ff50c36247c7578a849feb041410b861b1fea1ebc38586650c26173c26a900182a2059a7fac91715023abe0408b050c2534ae7578d2b0c36256c4c5838781020db41c387ae9a5722fc69588b49e9705747cb4e378a220db43d781c91e9614d23abc1c901021d5c3d745af8522338a01dc025004e00ea0dfc09f037e00a41bfc36106b216ba0dfc3c31c6e06fc0d8837f0a8109667538c6104b22b9c73f8ff49ff33e8c1584ff59c2a184c2f18ff5020a3f267e48d238c46348a7facff91f7a400430f8a2b06da3fd40e38868a0032b8c1b68ff5038e22b27fcc6230c3627c4516836d1fda3fd63978ff18df21bec34d86db1fbf3f7c1584fed838e21aa632c30f18c93fa62cb893a9fbf171c2284fdb8db6114a7ebc72f1f7e0f624dfc61f18e626fa7eac221053e3f5c1a38d489fa30be44344fc99032187c3f64fc18cca059a7dec9ef0c3e2a1a7ddc61b0c4627c46958a2c9f071bbc2974f7d903218744034ce38806338a79fc44502c2135279cc1c71ee53c9e2098bce9dd30db472347cd8f9a1f4c695c36d1a5539fe0ae8c7684b309643ac81ad84b206b430985d106723ba473f819e8e97174430941ad84b201f41db8ea70e96057c0d68a229e3b058c77e4eff86d234b2774c18703160cda70dca1b1c36283a0d6c4230c26174419981ad1d8e3ba413f85ba9dd33b1c7be80c29dcf189430e87889cff02ac73f47518ea2121a761c5ff0aad3aae03e8e1d08ba117c1ac810900553a962cb8d409d3b139426340a380fa00ac08a80a29d1302fc1a44e7f82c602bc01383c8986f03bc08a4259986e096430985e118c2341e30985e30bc2024c1d68a230846341c803850b076a0d8c2488383009605dc0a88d2d1433396430f861b1431396650d862315a5096612c8e4b9d4e31862b4861f18c115a65008623154d096610b83ad1c46392c2118ea70c26142c2f1849115ce15a430f862315a62b8c12c88188ad3396430d87ed143204142b44e598fde286c5168259820a10bc12c87ae95cf3a2430f8ae69c973a9c511ca231c5f1884311861b1449288e511861f0c4a2b62511ca370c3a288a2b4c42f089a1b6436987070dc615a430a84c69c473a9c70ace1117db188c5f64e11932a187c49f4e0b804e005c08d4e01802e077a6d1c01d1b4537e61958b249b5b062c19a4da381760f22633c4b50deb17ec24246eb8a2617b463346af8db61be22b6c42f0a2617b42b687050e121bd437582931b461aba6d4c71f055b1a4c36a82ad0b8e113212cc2590899368e0a883349a8313946a04d79861a28d26a4c5e10bbe0cd42fe83489a830e2470a4d3b86160bdc42b4d358bc217e42ab85df053e3aaa2cec35f004e17842fd848f0b3a0a7c0974d33885e3eea674c51119d23f12696c42f0d5e39642254d2b8a2233a42974d238c361fba322c0d10c89341e2118e9499c710242dd4c3799c630da67bc2771e8d33ae05e81a4943b287430f862515a92876516861d143931465fb8c510c3e260a674cf4b0ad5338e0ae8e2309a9319e633856c9987330c30f86251531330e4fb861d1401325e4f9861f151d27f6552861f13f932564b4861f126115b628985970ad9321e507861d1409320662889830c3e24da63ec3691c9130de61b8c7698df31bc63cc61f1d4931be6378a2098ef389c26a4c7385ee3e82638c04d07dd31be30e8a3498d70bf47d041d583aa150261bc15f044605841dd807d033e02a40478c3698cf1bd43824c6585fa2692631cb9308a5318630d89fe98a7186c5164c518c4a18744a04c4b8362077a61bc02b084a0fbc026828f04ad30ae30d88089853061c0614c218bc6184a5fbc93f17db186c4a04beb819e3a725f4c04d1e4d195e0be865697cf184477342198192086234fc06f0d3d2f3e1b38fc08f57015461b471387f21c4a316c0cf0c590b562c382d4806b00d43d54bbf840e3f6a5dec31b1fa12eee2f28fc8839700c40e54b9f81963ba25cbc27117d92e560c68c508f3b06e43ce465987e619622c7c1930b1d2e160c481308c9b031c326473985320cca28dc5830a350b462a982d08e6b15c41f0824706851a062c685810b160d0c34080af013602643ac8017078d1a062c685810b160d0c1e283c30eb2005c04e434381a6027c04c40018b021cd4000806f00ea16342c487390686076c63843438b1216341a140a386b2118a000c7390b1a1cd434083cb00de01cc2c48001015e034c1e18029002e028a050c3c507860d7c7a4400180021cd403780730e7216342c481db0141028e0f080a186863192000c7390b1a1a041e58611013e3b64000409f802a005c01dc22d01820f0a000c48d0076) (ReplayFast.packedGroup 6 0x14442c683ad0c4a243c4738bcf081e14bc28586f909223f6a37ac58b0b1a23b44798f4b0e0a1bbc7e288e08d83162c2c4858d11d6245c3e18911020a3d2c38286d70c36245447283651c92114c22888fb092210ac37a43d782ce16342c5803b075a1d6436083d70fb2186c2ad87d687af0eb40b3858d0b12162c01d87590d821c241eb83ad0d82162c4ad861b0ab62562384c98b0c36156c4c446c18b12163438487c70d821f643ea87d39e961c143778d2a8d830db404083d90d821afc37787010e5e07144238f4b10811f1e384858b12b625547a587050dde3f144a147098b1616244a9898b130a1f4c7a580810e121b1440647598f8e059a01dc03b0eb1203e1b6852e901b0f641b289468e17162449c894112761c2c7a5480b8b6e353a3e3c58b0b1216341d688bf116a231c1b687c70ab6186c46247c78b1a162445f851115463d923c6c6970dee3dca3b1c1c91ce91c2e38286ef1d0620ca330c0090f19059e0b38e4a85630a5415542599f460aca0dfc60105dd059e610825902ce39fc0df87e71a461f1c3308b04837f06fc0b38e7f0e16108c285849104b2188c30f82b10f8e20643ec81c9096a040c7f4470b9d4e30ac7be4661839220541d68e750de21c043f687ef0ab63d2c3f4456f81c23c1414842b1875a20343e9880f10221fec18682b10ade0aca158c6970e0e3d2c2ad880a811b02347cb4167837e0964385810502ce0ac4330901703921d8c7538a328ec731e430f84230a1629a42488d79055d0ac6311861b0c4228b448f8ad70392108c2858491062a1d8a0b3c259037e1c2c08281670cc20c2c4679011039226f4211850b092231ac229844d06c610ac2e383ef09aa0ac403f8f42937b3a9c2888105137e187481089bc937f144481089ca919f187c31288cf039226fc211850b092234ec3b149bf8c4a187c0828fd7137d233e08288cf121e31cc21186990a16239c36d849106d2114a185c511020a0c2c80881c91e8217f47d282b305620bd42e3860f092211343578530a00314447d24f419446108c285849118d6114c1b489dc98d71b6436e86f70cca3d045b84763820a0acc631869906c6198c1f7807f02d90c2e30f86250ec60724635830b0846142c24884b51fd30c3415982af0d32294c36d8ad08617072444f830b05663f5e34b86f716e20da452e4c6b8c3e288c211850b18d632ee18588ac98d712441578a6a8ec7243c211882f0a16239c18581c709220aba330c10502ca403c3308ea71455198630f8a1d0846142c53181db114a124418581c318c6046465c83931975059e08286230c3628b40b38661039214440828fa518d60acc18988568cc3233c3098c6b0b9e1a6426a86632001059e288861b0c4618141db88df03921d8c14f851100fa0eb433087050f5e159410b859514461e1c21185bb172e059c0a8833a9f7f1b7432a814e9e8305b41b1807f07dd1c2e3858f40829b1b7432a814c9cb7177419d470b8e162fb4753893e8fff3fa44a0470b875a1c2c30f8e1519021ffc211850b129a12d41b48973085a392408086d91cb61bdc3838b711d0f08d43d74aa39d0e231a4b3c9830b2e2602404c29505ee072415547cd8d2a31ca3abc36d01021b1a341c6f71f210f5e040836d06870f647df8f90837f06fc3ac834307ae200430d875687af0d0c1eb8aa50c362a8a1ebcc21068609641d684690f9a259c288880903923f5c04087630d061b04382823d07ae1594141840f0b2a16ea7ebcea714dd202675388f688d318146304343837e1d641a18469102e186c40a4469984209640df875906863f5c80184690f8d1fde08182b088d30eb43ee84690c3e1f9c28881c906da16bc39783c30de200a400b83590e0207846b286150ac911a63ee881910221fbc2d781c906da18941e1872f101200a400b835f06b21be40f08c671aba359436d8803085a11a422547dd8fee187c3ee47c79d4e1f1a801c7591a453d8e17e8f630e5d3f5e3ec861b16090d0e610825906863d041d68fd72006405c040901f1d4e2b7a80fc36d0d8d405e753891ca0073a9c541428986be0a227ebc60515cd3d064c9861b20050d0e6108342921b248430e890c868709641a190170c3e3d041d68fd7203e02047e086c706ca275a810c2951f4a0ac280fcea71f79406e1b48a44a02f3d041d6825906863f5c80b80811f823a9c57150179d4e2a1a413c1c7104d3d0612c8343075a3f5c7a0861f04b2404675388dca01f3a9c48a4f4184b23a9c49046c7820a0f6436086c70dae19942288f410856054426a4fd78c46186c7c189f1010228b47e0c1c906da3f5a7a1c1511e861a627c1c61b1d350d0e610834286ff00a400b837e8b5f030405785ae9e97144c2cb85649c6f165c2ad88c086870d0c12c83ad1d4e26244ac88c506da02041ec86c10dde1cbc0e288448fff231c30f88b08feb24e4385c61f13150e1e04083d8868709641d683430a22186c463895b01020db41ec8f830d810d0e30d898a807700ec04f83431e9506fe1c381bf0e1639fc3abcea70ffd1c2e30d8e7f100106fe1c38259007606fc10b83ad0eae1fd43858aa39d4e2a8a385c217075a259c3d7870b0d123a9c47b8a6f0392020411d49679d4e2a723fac3ad04b2085c01d81bf070e1d5c3e6cea712cd1d5e3e687570c362a923abc61b14e223e43ab8a9e8f9b186c4b4438784b2)))) (q (q (ReplayFast.packedGroup 6 0x1a0e2f08f1a8d03178414f85fd0bbd19c60e188868b5f0254630433b853e0cea201c42d065b0da47e281679f4e1be208ec42d1555026e0e481c71039025601d80950b1a1a042c4858b078a0f1c2018029004e005c1af835903c2026c2858491065a156c633811b023a059c34185af07ae19c40e4890311fa040c2728cdc8b5f2b1453e8ab315b6297c1b285ae8d0725e44c3898d12de25241eb85af89ca0e246ff4167878e005c01481e102ce264a08ec03b012a162c1e38017004e026c1e28403065a046c285835f18ce10242ad84910b1a00a42c481e106b21a0408e81670c3e1a0c36181c90b5e27944f189eb1d4a2732361c58b078a156c201850b092216341d686f506da3e4437886f90e021b6c7a5844b085e2402341c03b012a163434085890b160f1c00b802903c2026c1e284030a161244196835f18ce009c08d811d02ce187c204855b140e275c5138ea51425059e1e383c50ab60304014822d06b2009c05f83ad0d061b0c0e486eb02a205dc0b346eb8dd60db433846eb94ee3bfc52246c382061d5a341c91711e623fc48d88e706da0e240818cd4823b162c1e283c708060d7c63384090ab6142c248858d0b120eb408e861f0e16156c45d8e37117222cc6a088c0865b025401d858b013616341e38029002e16240f08359004e1a041968e150c36187c5158fbd11ba0db40e4811b0ce3040c65b432d878a100c285849101820f1c014822d002e009c05f83ad065a059c50c811b02ee0544696836d02db05b47de46159d362482196cae30c4628b208ec95b1316231c4be836d085e112c36c86f70d861c1c3978e8707b1026e637803b012a162c1e383c50812288c2ad858d018200a411680170b1207841ac8681075a026c08e861f0c3a0cb450e45af86da359c30a8d64865b287c46b89e70b2e07241b68d66823b0474378861d1d5e3fd44a8896706da1cbc6d582351939026e2c583c7078a156c2c680c1005208b400b858903c20d6420183ad013628742c5858d065a07242d78a7b06da3f046a38233101516be31289f106da35942808d60812b3a9c04a43d786da0da45204095812a2b9a1e4c2f9055502567538094823b1b8c38083d68137260c4c5895b131e3c9c4a64095984200ec04d8a23023a16bc04a409b813600ec50c8a23085e04747e4850b0922341c1e48fbd06fe1996571861f14550f2630d8623145a0dfc4f8411d8806047204acda300fa0f2474a801701aa184c33880950ba20ce467b83348adb01341c1454186da3d721bfc36d06171a0c36c844a835b3bf4729416d8c4627c204dc09b1d4e2b9a08ec4230789026e08e803b01360dfc2d783c8813705b408e809b1c4606b430f8ea7020a28ac46e81c91e8106b60b6811d0136388c01d81ad08462874196830b0392233c3e1836186d2277a0d6cea703590cb646f8625121d06b60828a1914462b8c490842f0392142c2488c6b089905b608e816500760f141e380c1017e00a4013822d02c61afa08ec09b1c46059401d83ad035a0f141e380c1017e10246718029004e005c1af836106b2058c08e8167042e08fc2a086650c3e05b46a4859d1a6a0a4c196856d19d227444ec842d0dd515b6509856d144d05b67de886902da28aa332c165078a03041e38027017e059c10b816306b20d841af8029081204141d686650b3a3f5469a87570f5e33a438289ad0f9a277a3abca81156e2b74531838906ca3352332cfbd115a2b8c0b6c36d038e1f0a04dce23007618143ab809b020a2864511842f0846142c248844d0dba19940b6807f0b5e3a5204dc6230c3604140b283ad078a0f1c0578029004e005c1bf809b03c204747c189f101023f0461c81c311491d5e0b2803b075a06b41e283c7018202fc671802706c20d640b38217047e15047dd474b81aa025235fc74b0671059e0b1816687af3d2c4bb8d331301059e78e83368077059c2c6858b00760f5c35f88010c3e1f7a35fc6bf02ce16342c5803b07ae162434087570f9e07243f58081023203fc0ed8c38901b293430f89ce8fd7162c53887dd8c3e27823e7c58d0f8b23e430f88d28eaf1624363ca9f0c3e27e235fc1670b1a162c01d83d70b121a041d688b7129e25943e7896912c20204288837d128a0d9c1ec8c9b0d7e18547db4577842e1eba1ebc1670b161a042c683ad00760f5c2bb88170c3e1faa2bbc58b0aee1f143638757150a1f1e30f89ec8d8f162c2c48a7d01021b1c1b28a5e8f8b163475b45778b1616242c68957130e230c040836d06fa04640808c3a87af0f5c2bb87c50f8e07241b6872f0df21bec36d869b02063f7a3e3c1670b1a162c01d85890f8e204430f87e68faf3e3c22947c78f8a0f5c2bb81670b120eb404086c706ca1f1c3e9c61f13ad1f1e0b383d70aee1f141d680810d8e0d942c48a628f8b059c2c6858b00761f741eb857702ce162c2c487c50f8e07243e183690f93187c2c589cc8f8f187c4f447c58b16162454081c920361f0e0828ff116e11c2608186c19fb61be22bbc1670b1a162c01d83d70aee1b0430d861f0b1a156c46e46c182ce0f5c2c6858b007615dc46f858d0c46156c49045778b1216341d686c10dea15dc3e287d30f9115de1b6858d075a0414384861d0f861bc437c87010d8a1b6c7a583d508a615dc48547c386da3e42384c58d12361c2446f4759838e20ba384c10506da) (q (ReplayFast.packedGroup 6 0x2654553815b1c8206b400a811b02062c2a562c15d1cfe0cd419c819d09d213ac7c24a8b8d721b2a4d8ca8b136213942188472956307144454aaf815e13f254cc94901a605740d6819d0036030c1db84e90f412a06216837e94f7132437386d70c5e0da423989aa80d30a1c0344a3d86da0da451e4a4f885e10c4546496580121db20dec1b11cc102360ae843d12ca02340d683390c06179c0de47c38f860aaa352c1c91ff22dc22ffc5ff0bbe148e29186a48c4f17ac3134a41901600aa046c08d12c90dce1b9846289e3118c277c04d070200a40ee408d82b6057421e8b8b066a06b426c84f109de0d1400a801b00520f0c046872c92cb05744b28b8a8d2b32ec51b45f18dde1a5415982ab01fa17142f8846291fb23f44f3cbbd127d2596278896689972dc41d786f10dc6132a069c0d314451bd62c583ee887f10fc29186f4929f0db4360872e928f10fc7bf481786da1cbc357862e8c4f0a5417e86268eb317dc2e444738bee11ca39ec3291c711ba65278b7088e7049c23946b383921d62266c6af0e5d034e7cc8a1d1f321acc2ce84cd01a625946378679190220544a78a4118de330c1be842f06da0ebc5b886f10dc6131c26d803b06da0ebc0ed8d5e81a713342ce86b30bc23e6430980d318de290433c84f319020ebc01d81db102e187c487873d0dd2227a40bca05144a026c2728d6e8f873e8c5b846e9850e16dc6a944cd8b3a1acc14c86e90c3e13344b28e5f15ae330c54c84a714b901a61b380631abe36f40348c16899b1ba463c8299102e044416181c10b3a251c0ae81510dd2187c3598a7b15622b0c1d78431099a1b9c37787c316e1205e3748c790dd2187c14c859d0d662abc5588cc3092a2a62239c47309911ba614c859d0d6628844f386e912ca397c50889f70aee129c4ea46e98d6616744f38a21140a2a044a3815102ba284421883af1c3e1ba451287070ab6205a540c6b3140a16744f38a2113ee2466216836d092a0c2a370c6af16e11ace7cc861d0c4a1acc2ce80d3143627c463788df075e1b844a081c91232253e73382f5129d246630e862511be25040e48a1b190e13cc26e803b03b635ba370ca1b1cbe1b82359caaf1986167431286b30c4a14442518a81085e2462540ca8113c9296e4f28a0314b60db4216816782ce1cba557c59d01a52466312891906fe2732551c31f1545034e4b280d295332b0c53d85771531056e012815a928f0a64088894692cb2e2c2f0843d02ba17ec45f829f09e234144b280ad034920360e3880c8eb31d644634aa382220afa370c29913e2283c51a8aa3075e10c426e81111c360afc373831f0dc239344d44a819502274a551c9f1143628d450084a30aed253e25988c11ea20d8c07e82588be30d8c29a45ef8bde17c44924901861a24022b3c5110acd1a160e4823b0d0a0aca412c1c904761a2473a40d3904a177421b80d2917f32b40d6482582ba3d2426c88bf129d034e0ae83391c8220940698e39117e0c7c4b346898d121bea542c1c91f6527b60f487b692a307a42a7482592a206b2239c82508e515967e6856492870ebc1ea486786d2250a359c3d70946276c4f688670826018c7ae86b307552a06209836714b6217c255853500c629f637c86b5075515de1d7836d0c5e34b436c81510e0e15dc19c4a5f82221194161804d0e520e0248cc49f065914be802852f0a1e246252dc8d5038a217a527c6e30de1261600a8025130929064f3861f14f527ae021811a8faf040c3eb44978956125c52349d7894e125452740d389ae028406980bf034926fe2558a4a937b02fc214498d880e0f124c3c3c3002e261608d895687930a540e183c89307255c0238176930319044bcc2db066525be0c5896786723db419a4951802a00944a849658692394a472c40707851a8e0d888e4801b0034351837092af2c640bb4955861220c418c892292a7128c2538a5a895b12b454c49518236251a45fc0b1117d253e20384fa929301e401081ac91fb0c5418688fc928f36b4475490b92820c644234337866a0cdc03d890a928b01e403d83369223029c05881a482b7056c0d644f5815e13d2485c2a5054e00aa481c0791e3d240617d8311109123f67e889a691d705dc06a81a491cb09b411648d78642183a467c359078516262c48ea6918310d4259845c917f02f40cc8e52916b0544266488788623a72417c5fd053e0ccc19a864102b2056c7e5482795c20db454248258dc21b9a40ece071c1e0e5c61848178c3e3d2c50f48158392209a408c027002e0452405c6010a4a177a3f5c4e509be2aba392c5d90baa202a0d6c339066a09dc11640a38bd61c94155403b81461fac1e3835906be00a41e280bf018200ec2f2807d0dd6118c0b786130b1a08b40d6480d83922092405c1f10aad1bae05f86ea8fd73ebc01d47cf8bb60cca3e6ce250c0d1f0e1b38a5c8eaf012c1c0473d921e070c44f470b93e2020446f46f58bfe177a12cc25916e1028e01d85e51de600ec21b879f1e7e13540af86eb078600a400e801701451bae057819e8d873e941594095853e0d14199403b812a00ec4fe45af8f5a08422cec58b1d4d00ee01d858b1d4e16ba01dc5af0aba00ec1e285af017e0f1c204855b06b2005c01480950d0607842ce8c95101a1b0c30f8a9f14e223e45508a8f06ce072439e46c393ea28044fd8ea513e5) (ReplayFast.packedGroup 6 0x2a1c1b386278dd2387a1a3c56b011a01a40b783468be31a541feca190c3e0ff21a3c457053e252406985e51de612dc19a81ad06720d1c1a2801b0052085c1bf857715ce0f1c2828f470be210342ca85670e0a1bbc4f380a31ce917c625b85051e8e10342ca85670e0a385405185f08aef1e7c7b584d88ad701a4069808d096e38440518ae711fa3ecc14a89a70c3e272a051c0a303921b82297c3ad0ad513c605680ab0691132e0e481c7105911360d6801512ad086661a8d9f1b9636c46518031035208620d5cc2d1b8e36bc650803103560862225cd4b1ada158c6b9442791e207244ac437f8842109c39640a3813624fa034c299011a04442f28ef306fe0a6404681110586179477980691d3213c414c81110c0a0b0c720815d087211541e3861b0c462b9c50c886b13be27c403183af06ce305a034c08d0bca3bcc14c811106fe0a6404681110146179477982c309e2034c5c1811105320b0c720815d0bca3bcc5518151038210e422a83c715ce28641fe861f12422a1c53588ad075e01a21feca0d13de28dc4ee84e50995028e06985e51de60a6408882bf0bca028c1bfc45f0baa297a1b0c3af14e5028e25b8328811b02341b08299053e028c1b0829f05321744149808d0a2211343118ef307fa112c297842f06fe23244cc81c9102d14be46a899f13ca07247b1444b926a248c497842f0bd63ea21fec5d11de6112a1e2c1271a250d86046860515ce0234311808d06c2186c46f4361811a11341e283fd0c0a186c50c8e1503920d8436943c58c46179c77983c50c0a186c50c857713e10f1606983c50c36283c54089f0889b11a404643fd958a11321ebc2710691028e311893d11b626940e48c65052a028a1bfc5110c4d059e14a8a8481431c7c303408d811a059c2e88ef3053e0a642258ba51c2a028450c872f03921b4c16fc36d1f79028648e8a83159e271c519836d0141059e14f829901a6059c1908faa82cf0ff416f844b0cc2059c50b83d70c5e1b6437b830b8ab614ba0b3c2df07fa112c14c81670cc210bc14f829306fe0c2c4808369150a2382330c9fd053e0a4c4808fb3150a17be0e3882087fb0a6475a82df08960a6414f82930a220ff40b3842f0cc217bc2e4836d10cd19864ad897312560db43ac444b85320a9c2ee80d302ba3d2426c84e9130d0ff614c8c9485bf174477942af8c3e239a10ec103055d02864048f8d0c5d0236050808d043a2b9c050808d043a0ff406983c505be28642bb861f13dd0ff6050808d043a31821e2c4e71715087606984ff02ca178475384b50b6e16b476c837d0a1613b42738ad7078a05bc0b8821d13fa0f5c7048dc11932336c7028e0307fa034401983cf010a3acc20d421d81a612d475385e11db22b5c0b8816f02a2142c27384ed078a136c1be85b7043a112c0ed8661085e15dc264830b0dce0da439086ef1f362382330ca3d193238142758e03079e23a2225c0d3096a17842fd8ed90a16139c26d815b04960b0c33e81c11cea1bc437c86e30db6122c215844b099228f210ec0d3096a3a9c2f08ed915ae05c428584ed033a01ac0cd85b71f560bd44a48661018608740ed8321068a0ccc32087c506fa13ac43d81c51aaa2f4c1028d42843b034c25a85e10bf63b640ce850b1f562b5c0b7815109ce056c12582c3043a19f40e083331cea085c37887010f5e122c2158763075e1f74538476393ea187c549408d81421674573808d0e5f2374370c61f124102360468c610b1634a450c8e1503921b4c1b486d794d6187c4ee46d38dc218ba275ce451ac511ce2f38ef28143209423980a085bf2b4c2bb8a86814331840508a1915ce15dc7de40a195ce05740508967089a0b7c630444d82ba26140d642df82ba0cd419c8277035a006c00a8e411292179c15e82df117e10ac069815d12ae03f410b844d0db21c1c3d783ad0f4213a47a340a181a602fc27580a10f41132e1b384ca88e72b5c0a8815d08e61b4c50b89fd0e5e26c421784e509921b9c36b862f06da1f1a397c827123e264c31781c90db21b7437b869b0a6a17143fb46d388e62b5c0ae815902a2056c098837d15b6285c39783d70c5e1b4c3718763157a26c630f8a0a8ec710c426484e5146a272409383011a1a183468f472f93622a92239cad702ba11cc0b3872f192e15dc4f18a748e5f2b5c0a8843115621394397857709921b9c36b862f06d2187c4e6472f89ca10c426486e70c3e1bbc46987631261059e0b38ae11559059e52d8a77120e2a4c4be836d085a07240b3447395ae05740ac815102b604c456d872f14b611cc53d857713c7187c4f14a7b8c3e27ca239c4e5086211cc2bb8a7a88e7139430f843108e6266a570c61f1405296e570861f14b52b8630f89f48e5f2b5c0ae872f15622a3c2bb8a7495632b5c0a8843114e215dc5584adb8bfa20bc1a2831f057a0bbc2ad8ca6956310c41968a4494e323e45388ab115c2387a397ca77155a241c549836d085a112c36c86f70e5e071444c4ad79c820cd40d6896f130a0c7c15e48258b3a2b9c0698ad70b1634a45628adb00fe28645278e150c3e237450681c909ca20940a884c915c31b9c3778e74904b0ce410b8824847b1a2411e4ac58b16034c0ae8ac5003606b256bc0d312421ec42c58d29132a07245628adb0b1634a4779817115ad2b6e2c5842307d600ec2038e9495af))) (q (ReplayFast.packedGroup 6 0xb2e0098027070109d613a8d8105a6373213ac2cd059636320ebc19703ad078e0db827503e900f6076803d025d002e07a8824800f001c00581e2942f0d644724a0b877a13624fec0ed026527d613e81fa93cf065409a4635819a18d403249e587e610620f0c04d03c1278e0888e6493bb3efc22949cb8caa1b721e0c407078124162f3890493930a5c551498d9c3a1172220c44109151c1e28886f70e0e263429849c7809a18b23a4c25d0e9108a6114822101a526fe06884188c9301443244737837607e2348c07b00ee093c39b428b81a20a2c20c86d10d2126f603d827501850e2e1fd8353071526c61698dce934b15d41e1499980ba016c2ed85d305dd264e5ed854b180126467b88550931b159c0e0821704a1261e4c282250f9d26162c38f3c91c71604471497b81263caa01ac0c9006925be0768b8492b700a45d844bd86be12f210fc17d043d1e9610087a492b312ec5a8427384e62ed21f6c07700fa0fb24aac07900fa13624a9c12b0915252609582ee927b27642cb89da8f0b187c3c2478b8c36188c3c54921815a33aa3f5c04b023513863f584e11581247e18e8309109124760b7890b92de07b2482c2971efd0c96192850a91fb186c31184af13bd210e2d388430b7523c6273811e91d30dd421c846291c7168c2bc48e180f201ec19c48db9b42351411b8c7e8c5b01f431648c983320cd2461c8c31b4a322c11a8d549187230c11882371905230e63a82331a9521563528854917f101427d4867814e02cc1484855887a3f1a421c26d04e615e2417c0ab1379209e6ac8c93046e36d2412c18f026120861438214902f02f473d4809806e2e7a18ac61b06291ffe14c82be8fef018c60d4429815a030421485ba8fbb009479b436195560d8455d462d86b200aa18ac3151215127e24f861b0c591f361af83c08f8f0bbc175819502611f166038db5040a361a3d7c0ab155d1e8613d81f68f3f0a5c7e3451b877e146a3adc3190606215a3accbf91b7e0e5c6e1475591ca136208eca4f023a2a42251c4a319a51cb630086a50bbd12b62568bc7177e34fa395c2ef0e0b03e42ef447788ee11ec71a46e9820e00aa370c29b053a00aa352c2a10d49036602380d88a5f11fc23c85de89ef0c3c30d84f6895b12b429746a5854600aa34ac0090e8919f613e81f689c313845554661858a0b0c14b83288c5b254c4df8a96895b082c0fe8bda89430444162449f893e128425645f181260faa187c5f1061e1a544ca45f1946e0c544a0430f861e242a24fca6b154e127c56c44a1894a128452e44a38946345a2bbc30d108d128e09c8c12892f128c24b452f9aee2efc5f844f793ce2ef4188886889d713ac180831710a913ae4d3830510d113264808831060220ca226c0f101e6177a225c31512a9109e2c3861287fb129c52c43b587fa129c1da43fd951e126c52643c787fa129c1e343fd93e6126c4e743c7892a27421dac49514a50d1e034849101a60d1c14f8949076a162c211850b033a0c940b88339035a0cd4113801b1c56395c2dd43b5853e2b120b3c167094e1254528434780d21244069858b08463bcc28585d103362b144b38171064b0fac74a83b51c6506ae25484af11c5059e546849b1495028e68e8bad07363462034c0a300d20a7c0b38346811b122c785848480d3028c3028069011a17947798577068e0f1c30d862315ce286446f89f107fa07241d78d6d1c82109c0d58325062a378a213c1510bca3bcc4f88a0f02de10c42328e1f06c61ba21fec98d00750f1e1a3808d0bca034c77980a30c0a12c430d862315ce283c4f889df0a220c542f487cd1f85059e30283150c36188c57389a902ce237a1a3c0a30c0a01a470a41ab8bca034c7cf843503550c2e00487548527085c29740a380d202342f283471de6028c2ee82930bae0a9414f845f08ba03f4087836311ae078419288fd1ab21d6c2138eab1bc6056c185891d03922642185c3af12f61a94482415b82ba1362051c08d0bca034c0518f9f086a056c0d5c60302de22fa0adc08d01a6028c2f88f9e814702342f280d31de615dc0ad834700d2066c09881ab15ce3854051830b078e117c226842b02a20ff21e3c0d3033613fc0b2817502de390419a81ad1a5e31d467c8345003600a40a9837f078e19746b88d6d0da2032c1e784f68617034c2f28ef30be20c9447e845f08ca356410cc439009a0e020d5c0d3068e02342f28ef30aee056c0cd8131033a184c03481650ab613ac22f8465089a10ac2ea843906c632c40a8860f11ae0f1c76c85ad0b6e01b4417850b03b60cbc16d84db03563ad418586f10dc61b7c2648aa914aa11c456541ab889606ac10c85630e563692275c55b0bca034c779857702b6184c2f8817502de2e142fe882f1c8206b4746860f117e0b6c0148ed90b5a16dc22c83c70c5a19842758843038a230a330c09b0c3e1aca316cd431ae635b46b88d2f19f22f4c6aa8d6b04ba152c0bd862c89d713ac30f89350ffe24bc1d78e1689d7231c4a6895b06ce13aa2bbc0d3086e05740d680290aed17c60cd856b82de259a1a3c069011a179406984b1096e3bcc2b583471c2a028c330829f089a057457381510be11986069856b053e02342f28ef3068e113425b8069096205745738e1501460544330846306c61f0c2e383fc8cc32b9c70a80a308560ff650c83fd14d6) (q (ReplayFast.packedGroup 6 0x199c15945298a5217c235ec0250026077211ec23d0a611ae62d38ef48cd70de423146679f4614ca32ec65d0ff203fc4af465d8202040c3e8413b827632bc6888145176504ee09d8b99027e334209dc13b0272301232dc5d50bba0bb2328c0bd03ed190e18783a1184906be02e81ae8c7f1274303457d8b0e08942be45f1877a3c222bfc1d302260b0a2b1c5930be105561fb81850d6d000e1fb80cb079e13140aa865d0cb61af431f83b1000602120d7c1af0709131e14b831f057d10c6026853f1dc20e12136c26d1fb910861cd806487233c3c03241bb837607da003c40712fd00160028007072110362058b9487e30a84392880a87670e4c77b435187e60d441d9438f81ee1c121c2c7291f01054e0cb813080cb033c0324129825219440a9430f861e306c1cd8e04861f0e4c1cb8c2e851f0af4732828d8092045a124c90d0c3618844874241848208d41188c468483310c1198cf4839b27fc3f68105127d072e3528f52836f06dc3e081030f7d06de07f8101116d06a621884c6818f15fc66c4083810633941e88c3e81070f4c1e68c3c803300647568b78803317842f3832b0106090400c85e10bca179c147828d13d62c3427b8249168201dc0288ecd03120fc4751819f084205940b88b4f163a3bf406780e9176102ee5558b66810706a406780c70b1a02ec01885e10bca179c147822f065613dc2b181b7010618f4356863300ca080459b85b317162d4c2a18b4d07f2252c1c78467093a25620dbc5e70bc213dc19585e502ca067c08c8b0d0272062458b41a98bc2179c19584f70b722d3a063c58d0176070412a80190bc617842f2822f0b7216cc2af8543070a2c245b580c7167601740db8b61072e2d6c1be83eb0c5a012c58985e10bce0c3a063c0c70062178c2f285e7040206a47e9866b0c76199c3268083039607341e5816501fe0d9c1be8119161d0e162f085e707360cac27b8b4c849304e458b40bb8b1a02ec12486b9081e0e141d087fc870b02ec2b186b90176092411f8b770bc6179c2b28019051e0a3411783850c860f4c2f085e70819190e06785e10bca179c3268643065613dc7c48908870b033c2f185e10bca179c026838507961934321832b09ee1fac484cb0d0da204e420c8b1707e23b3235cc249003217842f285e7065613dc7c48b0d169e051c09c8b51175a2c5a2b1c5e10bce0cac27b8b06881b0cac27b8b4a861f05141958b4e849317842f3832b09ee2c9205dc5b312120924595839b07ea27941208b21166602ec0fa8b2d0ac60d4c18783cb07bf103420c430f8bc617941be41f5808e178c2f283de817709241208b21166616342e6857912122cac1cd83f5081e279403b828f051a2ca41a781f5165a0c3c00e80b701760f0c803819e861f0c3c2038bb483eb0f340fa8563081b1b2c35c83b2861f2ccc2f38b31061e2c9c5cb803b08190c3e2f085e70c320c3c6fc490984920a0c48449e584920a0c06789088ffb1ff45ad839b16b10f7e1ac83de83eb0f344f241eb80ee159412a40198bc2179c19585e70bc213dc5de8ba50026006400f828f03d63b1c0fa80cf018e2d3c583841f02ea025a0fac019003e07ac7638bbd174a179c2f187a3164a00c4147822f004e004c1f885e30bca179c08c8e8f034a059458384ff0842020c5a786430da210741d08383169507ae5d285e70bc61e8c5928031177a03b458b8019003e00942e585d10bca0a3411780bf023205945cb817505da2d2458381f5018e020c59b863d04020b4c33681ea977b2e942f385e109ee0cac58685b9169e033c02880e5003e0a3c1468139162e03d47668189163a0fc40cf816502ee09045a08efd1763195c5a44bad83123a5a4a5c5e30bc2179c5308877038e252a586c5e10bce0cac27b8b0c974b004c147848d16f12e7e759841897173324663825496f317842f3832b09ee2bd25bbc029002e2f9a3fec5e30bca0df402683eb06b20e0a0c8c33903220cca3eac7fd02061f523ecc10302021f625bac8a70c3e21921e3c6250c3a21aa1dac3b50c3e0f1a597c8330136218a58cc94d0c3e24b252ecb1913be189452e4b198c3e18744ea4b0b802a00a41c14b058222240a571c07700f63be22b2c0110042077a263c3af0aca131a570c07b00f23bea562cac515c22dd41188b7895c308cc11a8bc495b701f403d8eea95af116c1c14acf838e2f22565c07b00f23d7a562cb77178608dc5f24ac18056058419b41d58b220dec0ea4ab79c721ffc0248a8c85a3332416885789563186c55b4aaf8c36283a555c39b16c52aa60b28a9692ff134471440cd819e03345a24909965e16e459148bd907a25fc0e288bc913701347718382902b205448481c311352a962e282aa82933ab40a44aa3838a22da0a4c147029217842f3832b15e90f7e1ef8384952f032c1c583cf1e652a4630f8abe951b089411581dc92a317d44a8408b8116095a542cbd1073a35a2541c0151d810276021809c94f70a6c15e4273881609ca464c193119129ce21e87cc8cc319841954a7180a2014c02b8bae94bf3e7c2588a5b80961172471c52111c526262d18f2e9253031c032484581c6142a416c8a3108a072441648cd838607144c448af915e24a40e188cc915f071c0e288ae94ab08146804a5180460e02527c4070dd928f62608162946f186c4494a3584ce1ada412c0f9026d) (ReplayFast.packedGroup 6 0x72a482c0091219148e00485228bff00242ff472580121c9235cc0090d710e1600483848863002421848b58012271a396c0090e5921f60048ac08a3b002428e485580122632139c00904e518b6004862c9087002442a46e180121b821bfc00906fd1a9600486a4866f002419b481580123b22407c00910851f3e0048bb48f6300247c2479980122e5a3cbc0091d8d1e560048e7c8f2700247a34787801238aa0e8c00903a1030e00480c2805700240154781801238723becf1b1e0e01a23bccad1061a2e4a3b9ce211dba0d1a3b8c5e71e0d150616e89e6814315040504593812625ec0bb83ad116909562c9809304a91db607e8e648ed702040b547698012282c0b08f4d077a1604197890d0af638ac212808981120faa3a6c2250f9e15f216fca4b05be2982293c0090a4d1c361b689ce8dd3061c0b7819e8d2b002408686e88c8703b4098438f871e04c2318c87d16f516461cb8d9286df0d3c1b745839bba361c2a58dea861704443b48f44803b044400e8f44852307f4578412997c22f440fe8bf881733c1c06940b7803a0b0a054c4a902020fa202eccbf171a080465a405b8202329202cc4951c8d00762ee845e801318c4004860d0c85006e5d181fd1741002605c80090036006428f401b80b2006c5bc8f1b0011006e00486950c62006c054805b027201743b5801d19950176004869500ba081459e8f1a80b7017402d8a551a1102a6004869500ba016c0a080a9040a2c5478d40a98282051c318805b00361dac654801d85763cd42c8832a8013002434a801d0c620bd41858287015202e414880b700b6016400d819f02ca1d34386816f02ea1dac5fd8ac5174e2fd45db822d08da160c0948ea7058e0ca23b5c69500ba1dac0a08d55040235ea3b5c05d00b633d4007c20119f5002634a801d0c620bd41858287015202e4148800900b60164007801b03ba1e4c0e28bc519ea05046aa407f958a230c0a0807e8e9b1d3431885890cc11d3600e863105ea002429e8ea70e991da62ee84628e9b188c3cb46958c620bd434a47458dee203a2c8c5911d4d1a0608884630bba0afa318c6310c871ec400e463180ba016c318864313321a02318c01d017202dc1a486310ab61d1419f874c8e8b1d1418080088e8b01743ca8f770e891d363cc874d05fe0022318c76b0012007418086308e7f080c5e245158bf2183a13ac58d1a51007600e861b0f0d007640a80b9016e017402d878112ca1db47f18fab0ee600742fc85fd06921df43b4838904ea34541648cfe803b20543c08fe31f561dcc3b68059003a003c30784b70aba156c3b883830ef21df439f806306d20e2460a400d8a2a003245ec20b17c5205617a896486630cc42ef47cd809a3c8a267c3cf0c99111640a88bc80f301e46144231846231a203ac06f00ea317a203c4cf080e1f32221c3f3079e105c759808686331114221802a86070c0c4e088510632268a181c30311460bfc5154303860e0c0c431435f86be24123fecc490ffa31341e98d2496530fe420e496392c612224d2c18d0a15102620489a4963701ec58d472780e21c9a3a4c39b0e912c9e3598847038a071c463464587f21912590ce9905892c76039825b1d250fee1fd8ecb071508f614381c504790fa61b686c1101d098e1f5826307d12c5e2878fc296270c847334a51802229423d8c61f0c461ec2400cb91028232aa3ecc7d9100203fc4b448e3842e238a4b1c18912c52c3e25789ce839702cc35286031d02072a586c43508b9258e422819e907f176c4b142d985b2122a133c83f12720c44431426584ce09946ba483f862e0c3441f4b0989c22b4a2fbcedd0bed26fe0c68f128ecf0fe44df43478a5a0d1a034c52d00d10fee1fd876687670fd41d94a5f8b2634a20dec243037924a60168928937b01744de404382ea010a4c4c5811311256e21a8a5e9087008c4ad44bd8c0612f210fc057043d1cae151872a8d670aa4359479f8bce1e7a24ec5811085059e24e8166960f01247314ad989a238ca3a3c2790aea3cea321c5d50e8d16860c286190b410c3e321830f073a0e641ca8c188c87190c56c83a3073e308a56ccdfb074a3052321c6431bf92b5e7fe8dda955712dc2854aa584f607ea544c4b306ae399a53ec58d19cd17de71080d28a2f17dc1c4850f03d21542006c50f0a2e0032524c413104b3f0c1b38a7c8c572094778845e824b164c6734123824a048c3154a478aba0df24ebc36d1dd23ac436c46438c8638323f7ca01020a1fba24ec4af093a12a45234497892e275c524849b1511290622d89088483012c56b407f80fe09046224751886e3e7c25884e70ea1279607081a492ff122c076808c8f1b1e34159496385da0bbc13d81ba92b30c7c78a48d18a1e203a157c2af11a10d5e21a8f5108ba012c1c0802706ba12142458197025e0d5c5dd494b8ce6084a20cc3f5083124fe0e486f30d262a9429845f18be21764505490d8a4e3baa3efc0ff02061f7a43ecc19079e305a3fecc491a351c8639087fd10f924260258e0b070501fe03f824119e608dc68148b780fe08cc46d487b862e0c144cb4875802a009408b480b815a3c123fec87b0e420d9443a47d580963bba390c72110f51f063ea810101fe258a3dfc049008a05da392c297120a290204bc0ef02c5010e06a8043012d1b0e0e386c28e0b138456c4667838e))))) (q (q (q (ReplayFast.packedGroup 6 0xc7443540a9815212a42de80a08d23187c456407780ee1f34348431986321c922a9c55316811a46461869092ab179c75e491f852e0b0a27ac0ab09e91ebe18d891e8eb3055c5ef81fd17e919ce53f8ac7075e2b7a2b3c5671ce914ae71a852a8c631efc4ab408b8b1a022a2fac5f503d22644741457f83f21e3c53d42bf8afe0af40e782be80b707a4093805a8a9b1d64318867288430e242a643ed8f5e142a16fc14b05bd00c601884208047008c1c183ec920b255456d43bf80560efc48248558216044c2f3802b0e5221523d7c7af145d2b96287854e92ab17644aa4ae38b0a339a56bcac118c1259e05e822d032106567968967032a0cd255fcf3b152b0ccc0c8834894df116c3b5c76b0d2528be4d2819e90ab044c42a470581823a222a6c50f0a9a14c67b88530845328bc30f8ae48297052c54e836506d229fa0a5c36706d229ba0a1c14b028608a20a5cd17182604fc6e741438286052c5d544e189c21c1458484dd157d1d6e16281cf03a61d6a53cca9506ca29e2536c36706d229b2544c36917fd282e29f855e93eb0e5c6b446e193ea1b841cb83a11be527d66f78c0d073637b24f4cff319b20e5c66f47fd87fe0fdc611408381061ff2318c3a1073636ea063cfef1731020e31881390106031c66b48f7970e07f45c441ab8356129c47b49b1804e0e0a4a8c11106f922f60348a0b14c11f9e7d783808427018c10946e1981e0e4c608462f8c5e22f232fc7e717b5028e051865f193e2eba15fc6e1057d23f647e8d87028233f247ec14b027e340245ecddd2032301a3f3cd81073636122a0c5411679013e60e804f184d1f363e68fe717a608146aa47cd9af622f46a147c597a635c41cd8d6a8d27012c1c142cd8bce3b62107cd3f18f608d46ba42078f8a083c101820717f5083e5f1820f1af50b2634982c91362344a164c2cd0592345a349cf751b1d16462c886928ed7009c00b81168eab37141028d95072e3662351c23f0d451cb6107820d040e34f2386cbcd17a20e4c5e546938d262f82147c44d051d1c0e7dc8e748d272f741c98bde8b2316441d0839b1b2116462c88d968d032dec5c0839316f919ce5f9839317e9197e1d083971a41170656b85c1201a3012317c62f180a0e64600462f873a3d822e1ce8d1641118616185dd08c10afe58a82be8b833fdc1c98bfe8b2719cc10a451d8a3a1a945dd4563934a3b7a192c42306490c2621b830906b21362291cf7f0a461cb2289c5c308a1128672e862f01fa164a24cc5130b2e25420f5c58d00f607aa214c4a50141100e1b3870c81172b8c3cb808b0185025e19c8191012d0f2624c8402832713440c98e90861310dc3aa86aa8563188c587425591fa188c12a8e768557071c158425584aa2e2a087c2ab0b82181a084c10f02121472181c7bd03f627d421442559f32095217dc1e912750956302832904aa0bec18183c9061217ac303871f0cbe0a6471c87ff08e6390407e81510c461f9c46c876b13d10f2631183c88897401c3168562879317ac30282fb0606181c38f86d504aa0ca418483c913f21cf414c87ff1c8203f40ae8e5d14250f2625081110f9a1a02184c27504a90bee12a85eb0c0a0ca418486070e3e1bcc73a81c11c71095631185eb0896181c38f86930de6095417d83c90e0624c47e2892c879317ac303871f0de61a4c53e83c88e071f7c7d0425588962ddc2f586070e3e1bcc34983c90b1a1c0c2888e751f2207041b1825519ce1c840e38a551f8a24c21e4ca8910c623641e48938951339d404dc09b165e071445846c182021b024f8c61b13e10bee49c82fb0fcd26fe0688b2883a32c140e842fb85f639524bdc4230de910e607189be80eb01c403a437388720dca091c053024512f601384bc916f17ec54447258bce1c92147c297051d1916130864490fb0a0c45b400382fe000a149c94510f9095612a829312f51c2e30d870a848b09143094b0f89522c3a2ffc5e7086a3e7c4ad810b0bfd164e1b18592887704cc4fe843b08bd08a6685814117f905660f6873902b208a40614b9182be2e3426b85dd11912e360af84d892cb1e5c11f8190858b0af4162810d0dc11d6e34a86e1057d06660cc8195090d16863ad886b060e26a2200c4010b410a3615e82bf0d7a0a3214dc29b12c92e2e31188e98c3626a20e8c11111d2007422f843b03a12d0622681168a330dd428c837b16811c2e311870b1a4519f6664867d0af1254e301895296ff109420f80c296ef188c6294b6b863a0c6c4314b538052005c0ee4b51901a20ea5a5c5e5086e177a5a0c5e50f021cb2407c017101d2cf600581ec9667186c311886a962b044c58a44fb89f6064c26c4b2d8032205a52dca5b08bd2c364ad84b107022c3258dc19901852c56085802a85e7002c1794b0781da0bba395c72b0f8d2b460778116958b295436b4ac189622c3252ac61b0c46277a505c61b14c51c061298e35008a077a335c2951fc902e653e85e50171159e37887010acd03ee07d866b0055279e15a8384938f062409a49c1898a0fea1e8c3d113820f3c1e68c8c9383374c1e98c8e8c6318c45ce83cd07a62dfa1e8cc911bc20f446ea481f903e20d210cc111003a119410c845e933304443ff481f8392207a4c6c237103d259643a82c2847b020411e400980122c6a03cc00900f10c660048318921b002458341cb8012) (q (ReplayFast.packedGroup 6 0x4ac08e81cb03ed013e027839b074237fa091c5d903aa1e0208ec6030ed10436086855d09ed043604b8266821317f43b2410796fe0faa054c5390211025e04b816b02461e143da4097861a0a5c2f3852d05ea0d0c04b80a9020e251c3ad41079cca043478a8601052e179c38781dd0c9606fc175812d07e209fc0b78efc81530c3417a80a914fa3c540e98e65052e2b442f38245067102a604b834307b20c3414b852d05ea0a3414b85fe812f0d0c30083d9061a048c0b5852d05ea025c0f989e31e2a3994083810d036a07040e780fd063204740a284110152108c22540a98152114a0a2c8911152222444b8495028a1b4a0f9c34303e60d7c17a830d052e18047328f1503a60a3c1e3435f861a07cc17a8297068639942f3880f057d07ce18682970a5a0bd40f9828c815302a4210428f8bce154a0f9c343061a0a5c29682f51cca3c541e381130c95025e1a1860107b20c3414b85e70a5a0bd4290872b03e607c404b8e65036a1a541af85ab0f25025e1a182f5061a179c14b86010a4214b404b828f1cc9025e29082f51696025a229c31713fd0d0e0918342889f1a444344421862e27ba208c31714650f660918a22878f1804385430d824613da0a2c36910ed048e0918acb024602c400f85fd0bc20bd40a283c71f5604c43078491096e0c347ce855b107e2b6c1ec43c79222048a186c3110ec10516091873b061a1d0a091c5fd0a5a0bd40918fab0c1e12dc0a2855b04d10516341814502460bd42fe860f096e140436f83690ab612447d5883d1f5a1be435a83170622018c1e3845307120e9a1ecc3170622114c75a8a81125d051617a852d0bfa048c7d5860f096e156c13484910aee10441ec83691ff61be435a86db084210b41c4844f028a0e9a36fc3170fdd19460e381c5116509a614b82691cca19440e78f148a030c4428046c1838e2a8a2bbc577106d048e341812287b30f644324577861a216a2a8c7091ff5140618b89308843108441c4453862e24ca210c30d10b9105620a8311062e250220ac57710d5104642c830d10690f661868840878f0c4449d43a990b60da442c42099d6a071c104436b96a220340e288ba84d30a5c0da873f05821af40f3c7c71cd6329c17680bd026106d614b8f151cca0434083864b0f8d048e39685fd05ea20ac307855b078e048c0f383170972124429689d513ee287c0da83691ee61b043f241e7878e0bd418b8e670ab6275450f8a05144a17cc210859714421604753412390560bd409182970a5a17f430784b9051a06d614b85fd0bc23c547328b53021a1a5432581b50a5e0bba091c62514ba1cb441583c705ea399c2fe860f0922156c30e80631dce0f645188a0f0de21be428785f307121b7c37e86b508420e9c1d4855106d61054208850104d2079c09143c785ea17f430784910ab614b41e38873113a143c7b986f10df21bf436d876d110a0da4229476d8ab6227414b85fd1cce22342f983890aa207943e3810b0d7a0b02229c76d08a520ae4158311190120ae1e3882a907b0c5c18888b0905720ac18b8311126d20ae41e830d10c11fbe188892c8e5b0bd40e08f150a5a1cb239fc8750ca319443d08b070f8d194617682eb0ca2190a396c09b0c4a1112106c59d06f9082675a81c9105507fe0ff872d0e7e2f020ffc20903fe08345ec477988f23bb23b4c2a31291031e4f480c68cb704b40c6865b1ea91d362ec85dd0e5513363798f728927129c7f540a9899a02a2196c42d09260cb23a4ca9114190db6543836d154d13f66ae8d6107361c32061c4fd108a030a385c1bf01da1f1a2c3c29f0a45026e296809a86bf161c1af8f2e8bd739ac177444b820e112a2d0c36906ce27821dcc3b90c0a15f62118a228773181412a831b1c5e3e741a18521131212741dc87928123024463844a5863a2432214c94d16c50c760148e008637186c2d0831d0bce0c6c12a43d9946221ac74188de863b0c7412a8ae314aa181463084a513210d0e296855e86373b7418e4309877a15f43a685d90ed1098e06a8262812f1ffc55b8299012d078654181e0813b3e6404e8b76835313940d4416b8c360c6a04ec61b06360272054c36d08a1027604e862313e1027630284290bce02a4311861b1a4617ac59983d915ce3e4437c86631eb23c6c07e809d0e16237c1a1816b038a0ebc0a88c6d0612286211dc1c504750f663028b331f3217ac30d862304ea1c2c46f8fad0df21b141ec83ad1312157a054c6051a4602a463044298c3610a42f28bed0c46348c78d88df0bd603fc76d44298c3618145f6862318c21fbc1b6886b038e33b218ecb33063a188c4f88623085117ae1b38a548853186c47485eb13be09542c08ce7085228022fac1030ef1100628785f485570be41554373840a1d2207dc37301f50866135840083a3074410c451f84e2147a3a4c3f50e9129b60b2865c88e31884238494d872e2d72359c10304b119ae1b68367149911d60e3866a88e329b453c44438d662532179c29f05e60cd2219c0cb0885048e1c4847108ea10cc0914a7b8c3628024c8c6051c2a31844618d2292a7055c3ac8bcc821317640848462907f176441f451d886a254c1bd83750a39260e7cf895b086a12c44a9811492f305444c148c3820a16fc6d4860681bb037412b48ad9ab2301c1058db48e4b33244bc44a9895e12a4526431b8636) (ReplayFast.packedGroup 6 0x2e7c326425b81c636140708d77015602b4057879518f6036c5ed83f707820d4c1e7825b099e18f431c86ad0d420e2c26e83b084b7038c6c283cf07820314056822f046e08cc69f8d751e7615841ef408781c636146c483f70782360406a8c7b01b603845ed8d77005a021c6c183cf07a210cc1428bea810f036c5ed802d01c235dc04380e31b0a0fdc1e080c501ea105c5f586cb02a218ec326822f04660ed207ac0e11aee036c037805701c636141fb80c5015e02ac0538b3707960f4c1e68fcf1afe35d41ac86ed04b60f0c2b083d90cf619a438d86330c8e19fc018817f19fa013469880f503fd0f661ac8f7b17d234fa1e6c3cb07a610241ac8d7e810f362c04383cc85cf1304376408780de015c0718d8507ee0f0406280af01562cdc1418261137e1b3436586c90c6618ec35b81550e4e036c01881831afa34c45ed83d119fa00b46c180f5010e0f2c1e9812f001635fc1738a731c6a22d2018cbdb02a200c469f43d197b600b40288d7700de038c6c283f7078203141e78433082e08cc3648d750e4e0554698832f1af90f360708d76878f035463d43c181c6361432f8d8107260efe0208d7e876b1d1c6ba4087810e08cc1978d74875316bc74143858f7603fc41b435f8d4a1c520b0c161077d0d0e36d85128627366c6e48205185d003e00787cc860f0c4c49242f985f20c1c4b842fd91220bf441c432989a20f0218cc40516350c3622d87ea85e711541c142f1802a3c4216fc82d05be233426588c485bf228c46689148587397c4e482b580ee266214ec31f00ed0a6e14f872505e50a3e529861f13a10a363e28a85074a0e645e64289864217f41954269812e24020ffc131108604ba0f9c61d1125066604b87af09d5056604d8b2f1272070c46c415183fe12b204fc8f50ce22582048cae10b0d022e328881e80f317947834045980630242628bb8803b00740698f9900f1007600e858b084602447cc870e803b3e643878049008a01ec0ce819b003a09e435c8f3a808b0cbc318401d8e1e00fc02680450a0e14140458199061e00742c088bc81171c3c0268049008a141423285070336067401f801d0382059c27384ed102a16ec2c087bf02a20c3c045861b02b1011603c870f008a0124026801d0c82027c7ab87bf02a207cc248850900d20a24231895b0baa0bcc12a84eb04d10a262488b7705be19cc5638d2d153909a612a8ee507a229fa0f9c50b0b6a066669481da82b3295c52582df14c2290c533842f0c4d022e53584a9011501e63b881da803b15740ed870f008a012400984c704d201e40ac80ad01563cec55b855b1eae007409781f282b3012403d826d098e034c3ff85810ab600742dd860d0b4a1ae40cc815880f309a43878049098e011401f804d002625ec3b8819b025e027c71f87ff0c1a0c3c03c42698bc23b620f9ce3b0c1a121a0eac5d1067106f60e48f028187030c545865882af29441658a83086104ce02282f103b9030e1f983cd0e2102e61c98418816f0bc4318400f801e02dc05c81fd0eb211b45d140b9979a11b45d040b782ae082c1028cf0816b051c3d28141194902ce374890a801f07542368cf5001e2e9a045ca6314d2293413486d314b1020e312886a80f304cc0418a4513560cfc4e640778652156c00e405b83c62a5413d8738803b0ca4306801d00b6240c15d8b05016202cc00881a7004207e405a807b0116219c03b828f092d016e00e80b1014e067a00ec32903e6007415d805b0b3a01e453e84ef08ca12dc05c4079803a0ca402d81f305760ad4305859d0bce3a9c78d85810c621af45a9815d088e14aa02dc3290c1a007415a832903e6179c2ce80b7003a0aec232801d056a07cc19485e700b601343058eee80b7007474c85e704ea1bac405801d056a07cc485807901c62a540de85e71de6150415d8e990f1e0ca4305805b1de60a2478383c2816f0b2c541860b07090076194828d016e183400e40b7851a0ca405b8e8d0082183423040b783460b34194828d096e02dc0f9830f134a28bc05680af0c160a6c7b380c28537179c15b81130e524022146c1f3065216741be8ead016e183475385b5061d09d676c830e81bb163406e41338536128a05bc275026607cc05b847306f902de14683290c1a02da14dc801028e04f45d5428d826607cc194828d0b3a2542146c133056e07cc1948a6f0ed61674541860b10a904ce194860d026509a6531866b148904ce0f9832904d21674185829b05860a743ce8133061a3ab475385b705190a6e134830b1d5a0ca42ce81f313fa0c3414d84970632078c55287388633179c78687cc861b21bc42588710e42049c24a8d1e853709a4147c3291d4e0adc2da89a50ad509a67ac8269053607e4746827f1016395c146c3b50f9909a62f38f6904d2068a13fc8590c3e21e2134ced907d9093e0f187bd049d099e00989b0848b0ea443140dd9cf2037403541f38aba0ca20f3c0ad1e0107563ac8d5080b7020c4d5886d0fe228e451f805b1475074e2f389e683970a8c727416b8baa1d320a2cd8107fe3622086ccd1199a0e4c6674097821a025c17a85e30e323c5204bc16b012e0bd40a28fab143905ae0b58559012e05ac2ad814482d704347cc816a836b229430d88a282d7025c17a812d028b2dac4518317145504b614b85fd04d2399408581e71e29013e027881c823b))) (q (ReplayFast.packedGroup 6 0x1722032c00d077d00de1e789c0800700b40068d7f000e000c47e806d17b5000e0068d7f006a00b467e8c7b000e2cdc0208bdb02723304025851f033e279437481650a0a34c46c480eb0006360c1ac8336805b001c0c4802d12de002c347402d805a00d40c48f2d025e009c0098337031204bc00f87050f3100b663d800d1afe00d4016803702ca33040198467019601bc2078007166e01b45ed8051028e361c23e8d810cbe36240a28a971b0601f41ac80650a3e35f41af818504ca013435b820f1f0d01963018177065e2c4201bc189000e067a016c467031200d40068d7f18f6001c59b806d005a00dc03e8d831d8a2f6c065840f1f1618f43568d810cbe0e2a016cbdb005a012c233840f06b60d741ac879f1b06360432f8aa91c7900de025851f06bd00d60068d7f18f6001c0368bdb005a00dc0b280351b0e23f41d28147198225bc754806508ce2cdc25e8d83152e3602032c037000e00346bf806d17b600d46c38147198223f44b78ea90c0603b41d28c7b0196012c0b28c7b17b600b459b80a70d260e0408884590796021431e8633125205442b284a4806b001c0068d7f00da103c32f803702ca31ec003800d1afe01b45ed802d1aee00d469f81511da63ae40324035815e00dc0068d7f006a360c03e8359009a14fc79183810eb6312c7da4035806e059463d8007001a35fc0368bdb005a0f3c1f98034815f02bc67e803702ca31ec003800d1afe01b45ed802d081e2cdc4b780ed1d52012c052846708fe11e478a8e351b02197c3168a971b0502be01b8165000e00346bf806d17b604e4660845b18f62f6c016840f1b02197c1fa80a706fa0f2c01a40a79aee31ec29f853b1a7e054412b898c814b03b41864037800e00346bf806d17b600dc71688fc806f001c0068d7f00da2f6c01b81510a7e29bc66081391c5a33f201bc0071daa36241fb800d1afe01b45ed8c7b081e197c01680cb00ca18dc368841d09fe068a01ac0cb173e0212006c007001a0e840358bda801b31ec59b800d006a147c4a24035810e0f4c0658035045e2e7c7904035810e0f4c065856f02ca2e7c404400d814a2f6c63d8d77006a1a9c0528bdb1aee31ec006803587a618f435d86cd0c9a00d43b3822f046634fc6c58d7503621d1c13c822d1b0615841a8400d9aee2f6c02883d3006e01bc35686331252054410580a7198201240068d8119820d3c1fa838d06de0ecc1b885f30892119c287811712de3dbc0b78cfd0dfe34c40bd864515c90036660805101ca03b40778cfd1a6205ec3228d81069e0fd41c683b306e217cc006853115c9029e07e813919fa36040c4834f07660dc4233852d170a04d473287a2814b001c035408d8ca6053a043c3f907ee362c1398d88800f021c04680f50bb6175c0558b3701b62f6c0038d7f071e33f447e81390a0a38c46604007800e34c405580ad015e1e5463d80e31b0a0f4c03780db17b6014405387cf1aee023407a85db0bae0f0459b838f19fa23f40bd8645081a362a003c0ab015a02bc3ca8c7b01c636141e980a70f9e35dc06d8bdb011a03d405c864d0c720314350850509ea001c26080a4818b06cc47e40b981ea176c2eb85dd166e08cc06240a58cb2360a046c08d1afe038c6c28d81017211f46c380a5078d02e60468d7f01c636146c080f50bae177405780ab015a122c3ca8c7b07a602e2046c0e31b0a02341fa8d80818b0cc46ba408d811a361c23e8cfd008203d45ed8139198203c4025845b0532046a046c0c5092203d42eb85dd091603d42eb85dd05c603dc04640c581ea02bc05680a71afa035463d80db0f9e35dc12f80fb1b0e03140be81811a6233f40d9c29f1e5903165ed802d00de03d41e080c50c9205440d9804d0a7e051c0ef82b9198103ee6be80a7015e02b43e78d7704be035463d80db17b600b4028806f08ce03d41e080c508fa360467e81810c9e192409c86b102a233041c581b301e222d46c140f5878e03d46c380e31b0a03ec6bf80a51b0103ee07d80a7015e021c05687cf01b62f6c07a8d8701c636140558b3711fa051c660864301da120c2408729121a096c6c040fb810e038c6c283cb079e0f4c6c18d7f06b2285c52780db17b603d46c380a7166e23f40a38cc1009603ec076852681f702ac053804b01da07fa07ac0db01aa31ec0718d851b02021c1e080af015602b40538b370a0a1f3c07a825b017235fc07d8d83172a13e423384c107f502e605780e31b0a031405c86cd0d5a2e5423383b284b735dc69f80311d7200d207dc3590a0a013429f856d04820bcc1c08b950b1e11f423b80fa81eb029c0578087015a360406a87cf18f6038c6c283cb079e0f4c6c18d7f06b203d43198be9006103d61e5808701aa31ec0718d85079e360c1e98d7f06b20ca46988a17080e029c05780ad1b021f3c6bb83f500ae2e5459b847b08fa177c67e857302f61a7c6c54087810e360405580ad015e038c6c28d890f2a31ec06d8bdb005a03846bb83c104b6360c14283cb07a603d46bf8d8b06b209841a9863517d205421a9cd8507a635fc6bb822f046e08cc69f8d75009a1c5a142c25b1b0602ac05680af01c636143ca8c7b00de036c5ed805101c235dc1fb83c1050a08bc11b82331a7e35d43a38f3b1b16158413086450e26138c2cf86ce850b02ac05680af01c636143ca8c7b01b62f6c1fb83c1018a) (q (ReplayFast.packedGroup 6 0x60378073050e08e400086870cc601c4037816880030004398861f0e6501d6341802c80030004016c7830c3e1eca000c0010059010e2fe829a805b3b9c3bb861f0f5100063418ea70b16010c000802d096a0a743ff402d80023a9c0e88075005a178475682748087010c0008111015d010e7538ead008605cc03a80ab0e9e187c3a040ab80c601bc2da868080eb1dbc30f879a80873ab4753807100de01cc0218c5700ea316c5b9819d0ae219040558c5518ba31641cb820504fd010e2ce8042831f187c3ae400180023a9a0c5c06f00e608ea00fc01f004e0afc35e417b825a17f41258f1503160a5c2f3817b0ef217aa0c5cf151cca01242fe85d90d062552087c0970c0e043c2de8fa4830f162c74f40a7812e029a0bfc70104a105f607e845e825713f438683a113e9045608a812b004e180c7cc8241088105ee2978f5281ef1fec0db81c501ed05de031849b173505c60f9888c82cb0d94249405580aa28d20a2c53d0289058629f8b6e829f0104746846480cb129c0a7405d80ba01944b6405d838e017209ece0d1c32152c6cd40ef9f32157a05ac61f141101760e188fa8037017405a80ef027a006a02ec05d11ee082c1028cb281df02d43c8403181de05bc018415f9d323a347a7412f83d204ba0adc43512fd05162c681da828717ec2f382b70e5216743ab40c9991203440648b80827f025c18389b68023008400881d8826b143c15581c71f4904be14381c50751047e2bf8002800f001c232411b8c3e1f6208bc105020f071c159866706861a6207dc4a7198503de1c2810102061ee2006c04b10220454006875681eb175421a829d0c1d03ce3c7824e81e3062c32d40eb8ba603aa019c09710f500be017803281d7173441f40e985ae1c92072c58b0649037672f82b481af187c4cb40d58fa6298a067ce9901b9032e7418f710931031656582cb03a5030e0e38287127e164a05ec31f0bfa0a5c2f387d516de0b0201cc1c7099900ce019803916f502e63ef87ca816f03fc403409598fa1abc58b408f95ce3ef41d78a1880fb23bc2cb88ec801301f42c58d2900123e640ed40099f320022044c8af1062206c0e488508077187c011cb27114a245c0e1898a8013002404480230b1634a401d83bb15b21afa011c0090046023c04a8425017a057c05b831909ad008e2c58022812b023c5bf80090112162c694807d0b3a184c04a84f70646095416f8b24811f162c1f5800900fa023c13140898b160ef448285f10a5215ec0b0815f0b4e1ae45bf8088804700447988022816f057c72d8b8c811f057435f407b86560baa004cfaf0b1600241de807d011e184c2e881ad044e31dc4648a990776174446485d1035a0054113807b16fe0e0c3a586f4811f134430985e7007500262c586130b16173c5c684d3011e0fac211841f084a26f400488bf0b9a1784761855e811f173c0ad8b8d011e108c21281a0811f173c0ad807d0b16098a03ec58b016e01f45c88f9914be184c0f580190172095c128808f044200245bf85ba817301f42c586131f32297c0f58b91016e167405c82210486041a05cc0190ba207ac2c582530666023c3c3857d0b7502ce17281ba80fb02dc2c584d1076e01f430985d10032232419a83390f62023c21280b280fb02dc1dd83b709a201f42c5802500260a9c14988c906721ec43cb808f04ae3e6452f87a2816f313c05b858b1c4e134a05bc30914be00ea059c58b04a6095c37a8223116902c604b89a9062e215a057c59d148d02ae75f88171029026621784a0807b02bc17a87391c721ffc0f68acb03620124077802b007a09b4351823f01562a3400e81630b66146a01ec2f50ffe00f47468ea917f604fc684403d85ea02bc04c803d016602c406d820681670bd43ff834b1d1a3aa40a1403d807a080c1a680b185ea1ffc05781ed013221ac42482c9031e3bc430d8cef10d100f617a87ff1c72012405781ed0132363c1a5803d016202bc04c82f505922124246820681630bd40c78cef1de100f63d78869134e081c01e82c8815f0bd427880a70ffe0a6405940a79202132418283171245026604c827b03160d2204cc09903c606e4199409985ea066428a81f8810f1f9c2b64085981608146db406d9326302a032c839038a22e201bc4fb09e500d60e485ee8063046408b80491c7100b629d837c801b14e4226400782320454079845c8007000c6c28b371db1000e0068007005a067c0018e791b02062467e818d1b1211bc0068003081e2f6c32f88fd027233040218e6d14be0464258828e805b068c006c003000e05d4660800d17b604e467e8189034a000c0ba8cc1001a2f6c0a38d87019e05c46988d8107ea015c0038b370a0a3624309817f005a35fc023824d07ce035c04c80311aee091c3198b1d1ae900b600181711a6205d4660800d17b6051c6c385051b1213fc017840f0cbe360401680351b061314061403580062cdc309800d17b6033c0ba8cc102e234c407481651b020fd402b83e10e6a02dc6ba81510cae147c6be402d819e0fd41c8400d9cf2000e0068d7f005a01945ed88fd19fa04e4660845b0282000c0c38d3101d6062c6be818d1b1200d4058808702f202fc63d80cb00de103c6c0865f08de00dc6c183590d260a3c29c811f1882158410f8d750aea362c761826b0c3229947458a59149a15242a282cf0986) (ReplayFast.packedGroup 6 0x2cb42f385e1064613dc2f181db164a056404483d700460cfc5a4407b8b9617442f085e701de09c4137807a81df006472b40bd817a0b7a06bcb4f07362d3206ac5e3019717842af408b81163a9c562408b8b1a035404580cb055d022e045801d01ae26b206ac0ef14ca187c4ec40cb84fe00cc562855d01aa160409789db011609fc562801d01de157406a89df132e032c4ec40ef8ab62b12045cb19158a03bc04589df01ea025c17b89ac81eb03d404589df158a16742c08a4511ce29a4562827f0a220aa422185e1047a39d406187f30df61df434d81470565022e3e482a901ea14b456285e104fe076c04580330b02297430f89db0216096407f87db0efa3ab42ad85ad028e24f45eb410b8b02276c28883cb0a5a2b141b18403116e12dc147855b1ed224f40d489d281eb1a0c56240ef8b120352075cf991f5e2eec560835d1619031e23e838e816f02dc640406f91b601bc1188c848107020c44f40c58c3e222a05ac0c5106502be05a8ab880b7330c42d8f9913f203ac4ff805b038e0324498405b81d627fc02d899b00aa1c7c3798f9913f2031c7b989fa80b702bc02d858d1f3227e406389fb1a5211d449840eb8d06016a057c03310b5016e7cc89f911a6016c49881c908d227fc42d81db139e018c2ce80af1d5a16845e5405b9f3211a44ff88d313f2031c4fd885b0066071474186f10df61bf433b89cf003a266c0f4851708021edc10889f3073a0a0c14c847300b612d41be8754819300743b88254818f156c53d89fe818b0bec49140bd8c36008a02ac61b0c4618845128097017a188c30d8054817b188c30d80bd05623e64516809714fa3e7c56088df01fa0d8c76d801d128102f6311861b1f3228b430280bc80ab015450740bd803a38547f6810e8147040c2df40558bd218fa000c00100a90276000815481230004314408780021eaa027c0011d2500be000868a803f256c08a401d803e0c7c00e401f803a15742ad817a803b007436b8a55003b0b342f38613010e0c7c00f801d05763e642af85e71de6031414b85ad07e200bc04e830b097610fc3c58694805f007c0758087063e007415d85b70a9a16042c685ad1f32157c30085e71de604ac07e80c509220a5c01789810aae164428681fd114622241f4887e805f179c22b81130216024200ec5e70c2603bc2a1808701ea03ac06280bd003e179c29e85ad1db2163478385b707e2031c2a68133019200741708e850c8229c405186e10a0a000412f8181005e013c10c81390259007607a801f017a03bc2f38087063e16b42db858d1e0e031409285570bb2118c25d8505091e007416e8f3b0e7104b634087fd183e30cc5f783d306a90076247880b05ba007414040ef810e0c7c07741258baa180c23184ba81eb03d404340eb810e0c7c07540c5810e0c7c06280eb9d323a3433040c5803e0b3418740bd810e0c7c5114087803e025c0af82cd0b81013613782e8803f007c2ac8086803f021c300801f052e179c02680bd1e9e012c07687d508b22b2c29140bd810e013418f82970c02179c3948d290b161d5c330404d8c020a5c2f387290099021e7cc80bc809b013404340bd8abe0c7c05e8e670259007e00f831f01de03ac0628125052e3d1430085e70ab21f52092c1250ab21daa092c04b0bce042c22c809081d7247c062c01f063e03143008a0a818b007c18f8a0b009a0a5c2f3853f1dde14fc062804d0bce192c0ee85251ca2155a062c01f0a7e073c09280c4803f0a5c07581bf15960af40f88601052e179c0d78161052e146400f40eb852e03ac17685fd14160af2075cacb01d6282c71c40eb81d60a5c2f385fd05de1ca43d08e6b058a0054160824b08b62d0207ac9590cc100f6599844e80670c1401980a7007a0662058c4b701ea117201ec2f50ffe0a6404b80b11f56063c24d803d096e247417a8e390ffe012414c809715a2242a058c0b10c3a062a0c7c097062e26720c5c097062e26820b9c4df09ca26d20b4c61f00e104fe038861d0cf104463068c24819f129c3eb4075814e0872039c6f71e7101c652c8e590ab622640318111120e15745648899159a178403a807313760c140f480ab12fa286c08f80cf00e201dc54985fb0c1a10d439b8be2815707a401c81c7129501ce09f897d015615745648a1b00e6339c549413f812e0444483855d159229f418f80bd02be2a2454941118aba2b2444c8acd038a3a0c37d8677022226ec04b8215050e286a088c30513d902ae2c68907159a1574564850f113201d474186f90d6a162c53b8367149220941d38ac3081e0e2455688b7096a0df4756830e812b040c1564075913212441fe8063095e12ac24d8a9315a62b0c55680751f322b2203acfab05ea286c7cf889900ea0c7c53e897d0186241a03ac5fb02b501c644c8a190156071403a890700e229641b484490a5a11cc53b837d02222ab42ad80951599044652c84b5019e0ff43fb40ab94322264224852d00ea29641b480ab14b20c5c031860d0b8608345ff40ab8ab6092c56689bb0a1e07a417f85330df619dc109407592fa01ce44c807314b20da4081810680e7025c17b89ba80e31894561406f91b621f411a8d4c805b00b417c82fc805b025c09f884c8003000431180010c361e22000c02d00021d0403a87531f32156c3bd877f03161a24741400180ea063c000861f0e9d)))) (q (q (ReplayFast.packedGroup 6 0x18340a78c2480ef05a442f808b00c6021c50a8a19011212dc0a780771406126c1c48c2480ef000450c808902d2007449a8775012e001c460843514fa3e7c1b188d501fa3b6c50980a900ee3f1a044ca1902d2217c045801d126a016c253802e80af05a442f808b00c6021c50a801d126a025c50c8089142204247d5805b1406040c1c480571d1a3002044c4ff027d021e2ad8a1880ef0dd41bd86a480eb00043b9407186ce022a032c0011e0d006600e8076801b00047794007811628644028169027e01d400c8087000e126c501801f1625001e00c82f10eea01c403280a7029e217c0318c070512003422e800700922f4c0e381c31426048c46a400d80020064178800d202a0ddc5e981c71425021e09f807500ca03fc0388f9f1406053c0bb885e80eb006408c806501fe01c403a806300f6129c3b140758aba006408c806501fe01c44418895094e0da403a8cdb06d602241be407b9d5a2e6a017c02f0aba284a038c019014e04fc25b811900ca01c43068ed70f4e2e3c020810c80cb006409f87d1012225ac03d84b712be3ec436e8655010e019203dc019012225ac3e8883b00c601ec4af806513963ec203dc01900f63f8441d8063012225ac24d814f02220e242ad897680f70064048896b09361f4409f8927024e024c25b807a8127029c4af8a6d029a3ec203dc019012225ac24d80a710760c84031807b029e301a048c019012602444934093827e00643e880a71076018c7cc89751306257c5368369094e277200fc01f11810196053895f14da0192048c13f096a17ec00c82c711ad02260008e20810f018c41d407b80320464031865d00ad01c607f81030ff1015e5c7804101be0432029c369011500be0e380748033006450c402d8066071441040199f3201c40168019005e014c045806302d21f8c02d8369094e04044ee40198032014e00e803310be0c0442740199f32014c0d1801d00ee2b0400c8f9e80a7022c2e181a3096e0b34317402f80e2187c42f402d8c3e284a00cc1430539000675680008013330c0818c80800b0e7c0454001800a00040458b79073a0e8c1d2800908462d82002c1150003001458080010bca178457d808b00322be41c9802d15fd006606a85e30bca00142f3802f113600642f185e10c22179c07a8aee805f150c2f185e506fa006457980010c22179c1f2804703ea16ec57f838315fa102c2d4855501a20fcc18e8af115de02440bc8794800b022c00085e30bc21794002837d00ae00241d0839702962d8428184708013022c2f185e506fa002402b4005811600042f085e5000a015c01783a1072e00b45b0402f8116015c2f2800980021784016802e800b00140048b62805b140c25f40098bca178425f85050001001604580010736001428285e501160e6c0f780058002172c2e78b67080a108c1ed8037091600240eb40018bc6172c2f285cf00020014045802d00a6121402b837d07b6108c269808880af10a41d1839d16b100b604580050002178c2f085e500ae2db425f802d16c9015e04580050002178c2f283a316be0df421180fa80a7086c000402d872e108c1be8b5e800b172c2e7802d00a62c04244800480a717842f284bb01ce00b600085e10bca00b45808509097d00b600c8af30bc2179430885e702922bac07689eb1f122ba412b8aef046e06ac04540058bc217940b34001800a000403d8af480030014029802d15da2bec02b8aff16060fdc06884670bc2179c0008af907661ab419382dd05c2021c57b4001824a0014580802d15da2bfc58183f701a2178c2f085e5097e0df413384ff079639bc20d8ed115ee1b2457881850001001602980190bc6172c2f085e50b9e014406680e700f60014045839b074200bc1be82670796121406b8b65168612fc73783f709fe2d54049841a810f00640c28087009e097c59a400588ce2d840458b6907fe01ec5a78019168a03342f185e10bca0e5c5ad82671da239bc59d8b57040a09740c280050a86157a049c6c904be0272029c1250bc21794077808b0bc2179425d80ba805f2d645ad839b15f100b609080e7024a006430885bb0b2a178c2f085e7019607040ed87a3005e00b402985a30abd014e2f085e3156a00642e886110b9e2aec3818567075a085c0ea819109a6094c0b1809306c100b62f085e7005a178c558859500a6186c2f285e7151e25cc05180a080a717942f3861b12e629d41dc8055151e230c40180190c22173c38f87230daa1b943838abd1e9a0264038402f803218442dd85e70bc6032c0ed822f1d9e04942f085e5005e2da45818b4716ca2cfc12e839b07ea08141b9828b00a6151c09789d71111014e2f185e50bce0c542f486070e3e1bcc30d888b11a22292017c053030611bc00c8b6116862bec59c80d107ee0974102802e8197006430885bb0bc617842f3812b0196042c2aa8cc904a202f4598846f1655032e2f1812d019504be2f185e1036904b600c86110b76178c2f085a3011606d42f085e5025a222419688a8825b179430d888b079222aa095c0190c2216ec2f080d50aaa042c51b889081a3006406680d115e50496248850b022b17842f2849e82270e94045410f8c3e016a085c10b021e2bbc1028b1e821f082c148410b80322bcc5918201166903d612b80bc81df12ec58040898bc238bc270407b8bce029a00cc07b0032) (q (ReplayFast.packedGroup 6 0x5c00e8031058602c40d1406988b6035a032ce8d1d323d6202ac55b002f3e64511806901ca028400b8055003a0a6439e81991a5201942778b530d7a01d455f80f502160304746869d08ba3ffc05e8503011d015670a80550286005c0728fc9024a020403881c9033203fc342818b04b2034a072ca2301ca29f403440e588e604ac0758ae70332005c02a80e5023a03ec5fb40e58c3e03ac5738199002e015408f8615022a0392075c12b1c2a03ac02a8199002e04bc28781a101fe3f2207ec18d0dd6349a07dc0ff01c903ae21185a30a42127472b818681bb301c6eb81811bb902f608580c880d302f402d80a100d2006c216812101ba2fdc0758f9900aa005c0e481231fe2052c22840eb817a016c7cc805300a902f663080a101ba385406e8f99017a01a42fa812681bb31840328ae71f320154239812500d2246409340d3825e238c573408f811e00f205bc19d008b01140bf8ddf1a6e13146ec408f811e2ffc0bf8dd0811f06140bc8c0080eb0a64720807512ce28f200fc01f00d33e6403440879a2237940a08e8d180901d601282a51c8606c40c88a3c803f12cc00f85fb02b63e5201ecdd5180a06046ed401f9f32007401e801f143900f601e85db01d500f603484b31f5610d4043401f886a007c28680fa803f01a44608363007a03f453e8097003e053476d8e72803f320403484b30c063eac1ab8069007a01d400f4069811e015201ec097086a3e7c7ca846300aa0d8c01e806901f6143462881c90a6a1bec34d80dd016e187408a40699f2a005a01ecf951f3e29f41244017802e028403280d2802f0224086803d00ca005a01ec089021a0154050803d00ca01a424881a9092a07442b4403d8112043402a811f04d2050c0e4816d0142019402b8ae7092200f42b4812d0d6500f60328ae700e209643e180fd02fa171c23289790c4d005e02a80a100d2124401e815d034a05842ee8299000e058c47280171c16255a0b0c15d11c20cd419c827703361e4c1bf81610a1500f6092803d035301540478126807b2b9c1d780550286221c37386ef007a01c45b841a5821601dc0b1845d02c2233a086c0a10b0a04320cec19d1bc106860e48fa501b9067e5d48d1302f6343a08ac11f01fe04520cecde7098a34e20cbc61f102505f6085817c831f187c00d418b81ba3e8c0de40fb8c0603ea045c3ab011506161c9808a83070e640454181872e022a0bfc39b011505ee1ce808a82f30e84045406180c2022a0bbc3a3011505ae253808a82d30e5404541678936022a0b2c3890115001e26a800682c71364003416189d2001a0afc4e7000d05760ae800682af10f400340d18a7e0342000c197000102ce0598aa4806700cc3db415580660852073c35b01cd0536188866681870c4406140b384f602ca0a4c033115904fe30f815881cb072480080dc811f0524511808b0a5a05340328ae716e21be43628155000e055c0728125011e250c207813f18c22b0453e8f9f02563a341c3828d1f922e0c0f0413f829a05245b886f90d8a250c20781570de21b8c511813f1e2d03960328ae702aa001c0ab814d0292288c04580e502be318425386d282bf29f47368f9e82af05340a48a23092212c43698c6082ab01940068a230ea2318479283ad09ce23c40a6814915ce2dc437c86c5024a0f54207850b0922253c080815d1f910536511808b06c60da456b414b8a6a1b742e2900a829300f40a1c0a1025504fe26d850a807b071401e41338826022a02ac0550cc902de02a80b6811f0154047412f80aa08a2096c05506d904ae02a872e824f01543a4412580aa3ef2091c0550399048602a88dc823f01544ca411d80aa1fb208ac0551031043602a83470e3a1992085c437000d03ee14f8092804f00940098027023901567cc805516ed03d67ad800680ab028402a40c989a6001a03bc6ab000d01567c180c900aa01dc04b893f17d901de02a860504aa16040cc8d2917da24fc7c140558e3e015403b40ef8c3e2b72076c3650115039e22c869280c7018c04540cf8116059406786d90b8a1d12018c2990ffe00c448540dd83920aca01cc30f0115006e01c8c8701ba006c499801d133a21742ad80af03d20a7408f401b81ce006c2ad80dc81cf157406ecaaf1419006e00d885c807300cc42e401b940e071c01980af003628347f28295133a015401c871e803702bc50382a901ba016c25b80e701fa119422f842b0baa19bc307899d008203fc3f08ea7008603a416e80ab00ae051400d40e7940e071c019878d015d037605780c78a1e00cc08186c28003000406340d78002058206ac00102fd02ce00080b281a300040ab40cd800205aa065c001039502ee00081ba8157000428f40a980021f52051c001089902860008f1a813b000476c409980021ca2049c0010bbd024600085f6811300043094035806a027a043c0010c060b642ef40779f322ddc045831b095e015e000877c805f000421340079432157400081691426022c003802f00b6129c3be402f82d2284c0b4885f005e286400380dd02d2022c0318033005e267c50c89350156156c50a402f82d2007449a808b1432217c03b8a110956015c017805a80af022c0b48077142212ac02b8087003a24d43ba8097143202244608a7d1f2a12cc1b188d501fa3b6c28e8a12811305a442f808b00c6285450c8a030712) (ReplayFast.packedGroup 6 0x1c04b805f003e023c1be80910345000604e8007002a000c25c80e7012e2484000802505421f1c0478455017500060fb8029000e07dc00080cd000612e400a800d0a5a039c0048079019500260058007012e054c03b808f0c5a02da000c00309720024003801501ce025c00987c70bb6023c1bc8029001604c40008077008a02fc1734029800e039c0864015800e039c03581a7015a005400981f700230a7c3e3400d9f322872003c055000e042c7cc80190102001c75680a5001a3e6400881510142205c4f2401183f607e40f38a83011d003e05c810100b5001e75680050112000c067853b001a0df2002c019014e00c2001c00501da02940018036800b16e400840038022141c05080110b72029407280ff0032001c00181651f32037c21181db000a0df4541811303f2003c5ba4003800603b40c74007814200442dc80d30baa029407280ed01fe00646ee8049000e3e6406f81db00de028c6ab4007814a03b46ef8ddd01a6175407f800308d613946878f79000d004600c80a71f320024046801901420044032813f0005004634680111cd21f7401f8029005501966ac81831aad012673c8005015e0362002c11101b9000e00c8415000a02f40014005800600142dc8008800b000c00c8415000a060c0468f291ba1000e0728f99000628c402c8049050e028448d404981a6000c56e80590032263c07389c505561a5c33a81c7082a36d404181548007016400c8415000601240568019082a016413e8f9901da034c01b80e7030e07e43c78a83002a123408881488093012402c8019082a000e00181e900ca006420a80591f3203b406980e7137224ac4e18165038e3a646ab40658032105403285b10229019602c8019082a000c042806d0a963f62024c0ff03f500de01b807d01be00240248183000a3742024c041006f01f400c8f9900aa034c04685d501ce00242d885b5022200dc18181e7009220bc54182cb00060d2452d88bf026e077c31680650192067c034815105a605ec02c81731bbd00de03e808d0012044406985d5083e0f6c01b80c9016602a4604817b1bbd02ce02a808d001201f408880d30baa0f940738f99003205c4040806f8036054466480b301e601bc03288cb067e23fa08ac08d001101f603e80e581ca034a03ec0bd00fa16c40048ddd011a06140208dd6817b16e4004808d1e52375c0c28ddc80fb034c07385d500fa023408a800900b2037408e841f07b600dc6f480bd0191047603e808d001203742da80d301ce045418181e7009220bc2c1862b06920b24429407d9bd63e6400c8e7901be00242dd858d0b1605144138d59088a04cc2c0807c822b081c3c78148811b04540468ddc822b060c0bf8c0681b303640044113803e10ea088c111180205dc6e8411182d205ec5ff410d853e0bba071c10d01c6044c0c18c0e821b30446f9817b1bed038e609817f1be9036e06d8df51bee06146f840db81b637cc0b48dee81b700140c18dec8043009401080150a4e08ac2bc40af8226060c600402981c6036c01c80291f322c2a014cf9901c6036c01c8029002a1f9a054c4dd09ca02ba04ac0a9012a1f32054c31312a605ec094403d815200f43f5407f80fe39c2054c909056e02a2085c0590c3e187443040178222005a021c043002d0426084801681ff3f8400b40fb9556005a07cc8d7002d03d67d5801681db33bc00b40eb8c16005a073c5fd002d03962fc801681af183400b40d38c1e005a067c4b7002d031630f8058817b139426f888c811705ac029808a814b006405340a39072021e44781c9104500f629c80a28013006405380091d5a04ec0438089011e14ec5204009802e006405380bd003e3eac0048de502d6330a004c0170032029c05e8fab003e3ab401e80a50012334205ec0170032029c0c48ead180a002c4b78131138e334407c81471bca02f425b88eb034502f600b85fd0032029c15180931d5a00f429c8266810705ec6d940718d2e19d4031815480b3020c7cc88a5001a0064423841500b202f4445801f1126059c03880c4817b00647cc88a5001a220442384150179016600b800d110212d425b8893111603b402c86d90dee033c2ae88a4819f005c46880ce81a30fbc73c8038819f156c45340c59126029c4e3885706420f12038c86b110202f4445801f1126059c03880c18c4a02ba038c0170bfa0aa40848017096e007c449888100e2156c45381651bfa03446b58a7d164d02f603880ce815f005c2ae8ad500323204512889f00c6030c050890e811b044c6004073821e222c00b8073021e26cc00c89690aba156c0578a9e80e7016c06280170aba007404b807300b61b1c08d810f12d2071c809816700c6023204ac18312a501ce039801700b6187c2ae8a9e80e7006400b8cc3012a043c4b4888b0fb2071c159855b0d2e01cc55040b1802e12d42fd815702be258a04ac01700b60bd404b80191f560252057c135154102564d782f712b9020605081da80fb01f4479407582060254046406997523004036846d015d01965fe8dcf02f63732024ca47002d0066032801700320a6430682bd0ffe18240348049006302740474019853200740ca80170062182c00c801f0aba122c03a8065013a00e203ac29901ce035c7ac404985ea00c63ff801d05320af40248031121601d4374853f14fa13c4387873880eb))) (q (q (ReplayFast.packedGroup 5 0x740ed8581007a00ec00982d1179216ec30c843917a9005e00e80170086021c00f8034802f017400f86c1013d00560178033003616542c0803d003a3e640ed800700c62f4c2a18021006e005c02e854b17c6005480e867c803716540198581007a001c2a1801b002e152c0128be280370184017801d1f32076c2ca80330b0200f400880070b2e006c0228013001a01242a581811a02365409c803f198901260ed813f1ad5006e02880330b021654010802f003a3e640ed8007003616642cd8543067a18640248d6b1c2605641a0804f0cda33846cc8cc9002a19f42bd833b203a064a024c0070a8616542a5817f004a367421c813c808b001c2a180e31bea356c2dc854b1b72363c0338cc91b4d010e00e8839003e20da01fc00b000100be0178032807b037c75d85ba806f05940b38c24806700cc2cb80a10c2e00f47cc8ea1003a076c75a8063159e018c00e81db1d6a001c48980370386007c0a78ab302ce2f4a01ec0070082037c06d40338142001c2cb80131d4200cc0a78f99003a3ad40ed8063007608240e1891280772f042a58bcc806f018c0038a9b122605ac08181c3197a3a345e940339f32007475a861f1452031c02d401b8032187c01d85971d6a16547cc89390ebe0b1c2a18833016a006c01b88b080373e641638543045e00cc20081c503b605940c0817b0036001c00f8d431ac62c2c0fc403b855200e61638008806f16044c38985044a00dc38285d90bb6174c4b280d4806f0b544c38985044a0f5c2ed8190800300f40004031814a01d200bc017000100ae0218000805302940834027814a045a012c0e900010056170800080270b6c000401181d60002007c0a50565003616e80008017012c00c800d1f32002a006c16f186d002e0058459001a003c0b1400d80160034007c3dd19cd0036006800b0b16003c0ba83ea801f007c0d180fd01f5003600583e30111002e00080eb08b200643ab835d01260a7c07c400986420002003c0d70001001600380c5045e3e640ed8007000a04641438063007632d475d8b86800f068c0528119000a016c003822f001205ac7cc8159048a318a004c119000a016c00381c3014a0acc34c86db00b605ac72e80b11f26006a003c0011066018c0b580d700f5001608d800e8007000406b80388003001c00080f51f320424050800304ce001440b8131001100160008f99000e0424001826701ea039c00280108013001c78c804d1cad00167cc8b0b06fa1aa40c3400180aa0004001cead000900060008007004e3e640048003003e025c00c8041061a0df444d8b8f178e028404880f680133e6400080090006001c0788e968013) (ReplayFast.packedGroup 4 0x2282002c0050002003c02a80ee800b003c00880090002015403980530b160034211800701a2226c3e08a2f0ac6001401480e104ae20a2008c61f0181003e004805b02d6003c02b800f00aa002402d80530002003443280270fd1003e0008055144d002e0038cda80030284000400382d6018c018400180120044006800100b23e6448b8a9f145a008c081828700e2003a000c61f1f320024008800d02b2002c01c89a30206039c0ed801302d6005400385b1197a3a340008002802b001c6b940118012004402d861f00120034008801500b6028447c806301850056004888a80230034029816b0aa10036006861f00b23e643fa80a1001200444b48053001a231c0318fad0f5a00b2008c61f001b00347cc8938801b015449d89410012143c419805b00a6028404d85370df619dc37c86b50de21bf429681db0bda004c2a781e500c605ac0458155081e0a0c0038d6300820252005c10f0013339c00f801900120a7c00a80070022015401580250b16051400683450156002c23280990a762a0c1c080a1013a16040238095045a01fc02c400b99ce001c2da800a802b001c0a7400b9d1a002c0014013803200240178015003a3e640ed800702d6059c00b8013028e05dc0bd8cb91aba002c4844013805e00cc00a8f9902d6059c00b85950a86)) (q (ReplayFast.packedGroup 1 0x187c007400580122a82001c009000600141be800d0232001c0398053001201cc082816b0015001e007800100aa065a001c00900e60004006800300aa) (ReplayFast.packedGroup 0 0x647cc8055001e0004001861f0009000e0b5800700ae000a003c00115ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22844 : (runProg 6 (evenMask 217) (s22844,get4 s22844 0) p22844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h96 h99 h100 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s22844 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5020 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5616 u96 96) u127 127),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z6841 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7802 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z267,(R (R Z5147 u84 84) u127 127),Z267,Z267⟩,⟨Z1177,(R Z5742 u127 127),Z1177,Z1177⟩,⟨Z2228,Z6976,Z2228,Z2228⟩,Z3527⟩,⟨⟨(R u12 Z453 12),Z5287,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1400 12),Z6014,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u64 Z2462 64),Z7223,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),Z5398,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),Z6726,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7590 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5063 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1051 93),(R Z5634 u96 96),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u120 Z2064 120),(R Z6863 u99 99),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z309 7),(R Z5178 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5782 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z7023,Z2254,Z2254⟩,Z3620⟩,⟨⟨Z493,(R Z5312 u127 127),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6354,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2544 121),(R Z7273 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3861⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5436 u96 96),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1831,Z6750,Z1831,Z1831⟩,⟨(R Z2850 u56 56),Z7633,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5083 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5659 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6897,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R u71 Z332 71),Z5203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1338,Z5821,Z1338,Z1338⟩,⟨Z2295,Z7097,Z2295,Z2295⟩,Z3674⟩,⟨⟨(R u12 Z555 12),(R (R Z5351 u96 96) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1563,Z6454,Z1563,Z1563⟩,⟨Z2611,(R Z7494 u99 99),Z2611,Z2611⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z864,Z5497,Z864,Z864⟩,⟨Z1919,Z6793,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z7708,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4927⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5120 u84 84) u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),(R Z5696 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z6931,Z2186,Z2186⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5247 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1375,(R Z5859 u127 127),Z1375,Z1375⟩,⟨Z2407,(R Z7154 u99 99),Z2407,Z2407⟩,Z3719⟩,⟨⟨(R u93 Z644 93),Z5376,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),(R Z6634 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z7541,Z2719,Z2719⟩,Z4276⟩,⟨⟨Z915,(R Z5598 u96 96),Z915,Z915⟩,⟨Z1960,Z6813,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7754,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4982 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5041 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,(R Z5620 u96 96),Z981,Z981⟩,⟨(R u71 Z2019 71),Z6845,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3105 116),Z7814,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z286,(R Z5155 u84 84),Z286,Z286⟩,⟨Z1194,Z5754,Z1194,Z1194⟩,⟨Z2238,Z6987,Z2238,Z2238⟩,Z3534⟩,⟨⟨Z473,Z5292,Z473,Z473⟩,⟨(R u12 Z1404 12),Z6082,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u80 Z2498 80),Z7244,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3808⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5406,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7594,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5068 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1064 93),(R Z5639 u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2078 u100 100),(R Z6868 u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3318⟩,⟨⟨(R u71 Z319 71),(R Z5188 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,Z5792,Z1288,Z1288⟩,⟨(R u12 Z2258 12),Z7042,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3642⟩,⟨⟨Z519,Z5321,Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6370,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2551 121),Z7289,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩,⟨⟨(R u1 Z814 1),(R (R Z5442 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1843 u52 52),Z6754,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 Z2858 120),(R Z7660 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5089 u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5665 u100 100),Z1114,Z1114⟩,⟨Z2136,Z6909,Z2136,Z2136⟩,Z3385⟩,⟨⟨(R u7 Z337 7),(R Z5209 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1346,(R Z5827 u127 127),Z1346,Z1346⟩,⟨(R (R Z2318 u46 46) u61 61),Z7118,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u12 Z562 12),(R Z5359 u100 100),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6534,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2630,Z7506,Z2630,Z2630⟩,(R Z4162 u84 84)⟩,⟨⟨Z882,(R Z5505 u127 127),Z882,Z882⟩,⟨Z1923,Z6797,Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5125 u84 84) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5704 u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6949,Z2194,Z2194⟩,Z3498⟩,⟨⟨(R u1 Z392 1),Z5260,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨Z2429,Z7163,Z2429,Z2429⟩,Z3738⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5381 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1726,Z6678,Z1726,Z1726⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7547 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4318 u96 96)⟩,⟨⟨Z926,(R Z5602 u96 96),Z926,Z926⟩,⟨(R Z1971 u110 110),(R Z6822 u99 99),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3021 57),Z7763,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4986 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5046 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z992 u52 52),(R Z5625 u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2035,Z6851,Z2035,Z2035⟩,⟨(R u126 Z3204 126),(R Z7826 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,(R Z5163 u84 84),Z291,Z291⟩,⟨(R (R Z1229 u84 84) u96 96),Z5766,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2242,Z6996,Z2242,Z2242⟩,Z3551⟩,⟨⟨Z485,Z5298,Z485,Z485⟩,⟨(R u12 Z1408 12),(R Z6142 u99 99),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u57 Z2512 57),Z7252,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3825⟩,⟨⟨(R u71 Z745 71),Z5413,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z6739,Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z7605 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5073 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5646 u96 96) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u71 Z324 71),(R Z5195 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5801 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z7052,Z2269,Z2269⟩,Z3651⟩,⟨⟨(R Z541 u76 76),(R Z5342 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u93 Z1490 93),Z6390,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7322,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u65 Z843 65),Z5469,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6758,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7684,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5096 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5678 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6913,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z344 7),(R (R Z5235 u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R Z5834 u127 127),Z1355,Z1355⟩,⟨Z2336,Z7132,Z2336,Z2336⟩,Z3696⟩,⟨⟨Z599,Z5366,Z599,Z599⟩,⟨(R u1 Z1666 1),Z6554,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),(R Z7515 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4191⟩,⟨⟨Z899,(R (R Z5589 u96 96) u100 100),Z899,Z899⟩,⟨Z1931,Z6801,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z7741 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5129 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5716 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z6953,Z2210,Z2210⟩,Z3506⟩,⟨⟨(R u65 Z421 65),Z5266,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨Z2440,Z7202,Z2440,Z2440⟩,Z3775⟩,⟨⟨(R u80 Z680 80),Z5388,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1735,Z6714,Z1735,Z1735⟩,⟨Z2755,Z7557,Z2755,Z2755⟩,(R Z4430 u96 96)⟩,⟨⟨Z958,(R (R Z5607 u96 96) u127 127),Z958,Z958⟩,⟨Z1977,Z6829,Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z7772,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5056 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u29 29),(R Z5630 u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2053 u56 56),Z6858,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3231,Z7845,Z3231,Z3231⟩⟩,⟨⟨Z296,(R (R Z5171 u84 84) u127 127),Z296,Z296⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5773 u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2250,Z7012,Z2250,Z2250⟩,Z3569⟩,⟨⟨(R Z489 u76 76),Z5303,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1412,Z6202,Z1412,Z1412⟩,⟨(R u121 Z2535 121),(R Z7265 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3840⟩,⟨⟨(R u71 Z751 71),(R Z5432 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6743,Z1823,Z1823⟩,⟨Z2842,(R Z7614 u99 99),Z2842,Z2842⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5079 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5653 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6887,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨(R u71 Z328 71),Z5199,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,(R Z5810 u127 127),Z1322,Z1322⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7088 u99 99),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3663⟩,⟨⟨(R u12 Z548 12),(R Z5346 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6422 u99 99),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 Z2589 116),Z7357,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4127 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5480 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z6769,Z1900,Z1900⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7701,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5115 u84 84) u96 96) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R Z5686 u100 100) u127 127),Z1129,Z1129⟩,⟨Z2171,Z6921,Z2171,Z2171⟩,Z3445⟩,⟨⟨(R u71 Z364 71),(R Z5241 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R Z5852 u127 127),Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),Z7147,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3712⟩,⟨⟨(R u93 Z628 93),Z5371,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1692 65),(R Z6602 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7527,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4231⟩,⟨⟨(R Z911 u84 84),(R (R Z5593 u96 96) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6807,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7748 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5732,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z6958,Z2219,Z2219⟩,Z3519⟩,⟨⟨(R u65 Z428 65),(R Z5276 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,Z5998,Z1396,Z1396⟩,⟨(R Z2451 u127 127),Z7211,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3782⟩,⟨⟨Z705,Z5393,Z705,Z705⟩,⟨Z1756,Z6720,Z1756,Z1756⟩,⟨(R Z2767 u125 125),(R Z7581 u99 99),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4446 u96 96)⟩,⟨⟨(R Z967 u84 84),(R Z5611 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z6834,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7797 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5028 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,(R Z5617 u96 96),Z975,Z975⟩,⟨(R u71 Z2007 71),Z6842,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),Z7804,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z268,(R Z5149 u84 84),Z268,Z268⟩,⟨Z1182,Z5748,Z1182,Z1182⟩,⟨Z2234,Z6978,Z2234,Z2234⟩,Z3530⟩,⟨⟨(R u12 Z456 12),Z5288,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1401,Z6018,Z1401,Z1401⟩,⟨Z2485,Z7227,Z2485,Z2485⟩,Z3803⟩,⟨⟨(R u7 Z723 7),(R Z5402 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),Z6727,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2803 126),Z7591,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5064 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1054 93),(R Z5636 u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2070 120),(R Z6864 u99 99),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z310 7),(R Z5181 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),Z5784,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2255 12),Z7033,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3632⟩,⟨⟨(R u12 Z497 12),(R Z5314 u96 96),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6358,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u121 Z2547 121),(R Z7274 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R Z5437 u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1833,Z6751,Z1833,Z1833⟩,⟨(R u120 Z2852 120),Z7637,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5084 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5661 u100 100),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6903,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R u71 Z333 71),Z5204,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1339 u94 94),(R Z5822 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2308,Z7102,Z2308,Z2308⟩,Z3675⟩,⟨⟨(R u12 Z556 12),(R Z5352 u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1579 u29 29),(R Z6506 u99 99),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2613,Z7497,Z2613,Z2613⟩,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨Z875,(R Z5498 u127 127),Z875,Z875⟩,⟨Z1920,Z6794,Z1920,Z1920⟩,⟨(R u57 Z2945 57),(R Z7713 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5121 u84 84) u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),Z6946,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5248 u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,(R Z5862 u127 127),Z1379,Z1379⟩,⟨Z2411,(R Z7155 u99 99),Z2411,Z2411⟩,Z3733⟩,⟨⟨Z647,Z5377,Z647,Z647⟩,⟨Z1712,(R Z6638 u99 99),Z1712,Z1712⟩,⟨Z2735,Z7542,Z2735,Z2735⟩,Z4291⟩,⟨⟨(R Z916 u84 84),(R Z5599 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1962,Z6814,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7755,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4983 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5621 u96 96),Z982,Z982⟩,⟨(R u71 Z2023 71),Z6847,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3106 116),(R Z7818 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z287,(R (R Z5156 u84 84) u127 127),Z287,Z287⟩,⟨(R Z1205 u56 56),Z5757,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2239 u99 99),Z6988,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3545⟩,⟨⟨Z476,Z5293,Z476,Z476⟩,⟨Z1405,Z6114,Z1405,Z1405⟩,⟨(R (R Z2501 u110 110) u128 128),Z7248,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3809⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5407 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1787,Z6736,Z1787,Z1787⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7596,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5069 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1067 93),(R Z5641 u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,Z3319⟩,⟨⟨(R u71 Z320 71),(R (R Z5189 u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5794,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z7044,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3644⟩,⟨⟨Z535,(R Z5326 u127 127),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6374 u99 99),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2556,Z7308,Z2556,Z2556⟩,Z3875⟩,⟨⟨(R u1 Z817 1),(R Z5443 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),Z6755,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2863,Z7666,Z2863,Z2863⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5090 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5670 u100 100),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6910 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u7 Z338 7),Z5213,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1347,Z5828,Z1347,Z1347⟩,⟨(R (R Z2319 u46 46) u61 61),Z7124,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u12 Z566 12),(R Z5361 u100 100),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1611,Z6538,Z1611,Z1611⟩,⟨Z2632,Z7508,Z2632,Z2632⟩,(R Z4167 u84 84)⟩,⟨⟨Z885,(R Z5508 u127 127),Z885,Z885⟩,⟨Z1924,Z6798,Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z7729,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5707 u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6950,Z2196,Z2196⟩,Z3500⟩,⟨⟨(R u1 Z398 1),Z5262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨Z2431,Z7164,Z2431,Z2431⟩,Z3739⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5382,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1728,Z6686,Z1728,Z1728⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7548 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4322 u100 100)⟩,⟨⟨Z938,(R Z5603 u96 96),Z938,Z938⟩,⟨(R Z1974 u110 110),Z6823,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),Z7765,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5050 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u52 52),(R Z5626 u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2041,Z6852,Z2041,Z2041⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7827 u99 99),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z293,(R (R Z5164 u84 84) u127 127),Z293,Z293⟩,⟨Z1235,(R Z5767 u127 127),Z1235,Z1235⟩,⟨Z2244,Z6997,Z2244,Z2244⟩,Z3564⟩,⟨⟨Z486,Z5299,Z486,Z486⟩,⟨Z1409,Z6150,Z1409,Z1409⟩,⟨(R u57 Z2518 57),Z7253,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u71 Z746 71),(R Z5414 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6740,Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z7607,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5075 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5648 u96 96),Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z6877,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3353⟩,⟨⟨(R u71 Z325 71),(R Z5196 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5803,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2271,Z7082,Z2271,Z2271⟩,Z3653⟩,⟨⟨(R Z543 u76 76),(R Z5343 u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6398,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7326,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5472 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6759,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7690 u99 99),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5679 u100 100) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6918,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3433⟩,⟨⟨(R u71 Z361 71),(R Z5237 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5837 u127 127),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z7141,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3707⟩,⟨⟨(R Z620 u29 29),Z5367,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1672 1),Z6566,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),Z7516,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4203 u96 96)⟩,⟨⟨Z907,(R (R Z5590 u96 96) u100 100),Z907,Z907⟩,⟨Z1937,Z6802,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z7742,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5131 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5723,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6954,Z2212,Z2212⟩,Z3509⟩,⟨⟨(R u65 Z422 65),(R Z5267 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5986,Z1393,Z1393⟩,⟨(R Z2448 u127 127),Z7203,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3776⟩,⟨⟨Z683,(R Z5389 u127 127),Z683,Z683⟩,⟨Z1743,Z6715,Z1743,Z1743⟩,⟨Z2757,Z7563,Z2757,Z2757⟩,(R Z4434 u96 96)⟩,⟨⟨Z961,(R Z5608 u96 96),Z961,Z961⟩,⟨(R u7 Z1981 7),Z6831,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7777 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z5001 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5058 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z5631 u96 96) u127 127),Z1046,Z1046⟩,⟨(R Z2054 u56 56),Z6859,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z297,(R Z5172 u84 84),Z297,Z297⟩,⟨(R u121 Z1270 121),Z5775,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2251 12),Z7013,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3570⟩,⟨⟨(R Z490 u76 76),(R Z5306 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1413 12),(R Z6206 u99 99),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u121 Z2538 121),Z7266,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3854⟩,⟨⟨(R u80 Z788 80),(R Z5433 u96 96),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1825,Z6744,Z1825,Z1825⟩,⟨Z2843,Z7623,Z2843,Z2843⟩,(R (R Z4511 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5080 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5654 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6893,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨(R u71 Z329 71),Z5200,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z5812,Z1328,Z1328⟩,⟨(R (R Z2292 u76 76) u100 100),Z7090,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3665⟩,⟨⟨(R u12 Z549 12),(R Z5347 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6430,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u116 Z2598 116),Z7372,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4128 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5487 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6771,Z1902,Z1902⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7705 u99 99),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5117 u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5691 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6924,Z2177,Z2177⟩,Z3446⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5243 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,Z5853,Z1372,Z1372⟩,⟨Z2401,Z7148,Z2401,Z2401⟩,Z3713⟩,⟨⟨(R u93 Z631 93),(R Z5372 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1694 65),Z6610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7535,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4246⟩,⟨⟨(R Z912 u84 84),(R (R Z5594 u96 96) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1951,Z6808,Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z7749 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4979 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5138 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5737 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z6961,Z2221,Z2221⟩,Z3521⟩,⟨⟨Z436,Z5279,Z436,Z436⟩,⟨(R u12 Z1397 12),(R Z6002 u99 99),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2452 u127 127),Z7216,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3783⟩,⟨⟨(R u7 Z716 7),Z5395,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6723,Z1758,Z1758⟩,⟨(R Z2769 u125 125),Z7584,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z968 u84 84),(R Z5612 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z6835,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R Z7798 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z5015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5035 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,(R Z5618 u96 96),Z976,Z976⟩,⟨(R u71 Z2012 71),Z6843,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7808,Z3071,Z3071⟩⟩,⟨⟨Z269,(R Z5150 u84 84),Z269,Z269⟩,⟨Z1183,(R Z5749 u127 127),Z1183,Z1183⟩,⟨(R Z2236 u99 99),Z6982,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3531⟩,⟨⟨Z459,Z5290,Z459,Z459⟩,⟨(R u12 Z1402 12),Z6030,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u80 Z2487 80),Z7234,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),Z5403,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6731,Z1763,Z1763⟩,⟨(R u126 Z2806 126),Z7592,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5065 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),(R (R Z5637 u96 96) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u120 Z2072 120),(R Z6865 u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5182 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5785 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2256,Z7040,Z2256,Z2256⟩,Z3633⟩,⟨⟨(R u12 Z500 12),Z5318,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6362,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2548 121),Z7278,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R Z5439 u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨Z1836,Z6752,Z1836,Z1836⟩,⟨(R u120 Z2854 120),Z7639,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5086 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5662 u100 100) u127 127),Z1109,Z1109⟩,⟨(R u121 Z2128 121),Z6905,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z334,Z5206,Z334,Z334⟩,⟨(R Z1340 u94 94),Z5824,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,Z7103,Z2310,Z2310⟩,Z3677⟩,⟨⟨(R u12 Z560 12),(R Z5353 u100 100),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u93 Z1590 93),Z6514,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2625,Z7502,Z2625,Z2625⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z877,(R Z5502 u127 127),Z877,Z877⟩,⟨Z1921,Z6795,Z1921,Z1921⟩,⟨(R u57 Z2946 57),(R Z7714 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4932⟩⟩,⟨⟨⟨Z164,(R (R Z5122 u84 84) u96 96),Z164,Z164⟩,⟨(R u7 Z1143 7),(R (R Z5701 u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),Z6947,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3458⟩,⟨⟨Z387,(R Z5252 u100 100),Z387,Z387⟩,⟨Z1385,(R Z5868 u127 127),Z1385,Z1385⟩,⟨Z2413,Z7158,Z2413,Z2413⟩,Z3735⟩,⟨⟨Z652,Z5378,Z652,Z652⟩,⟨Z1723,(R Z6642 u99 99),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),Z7543,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4299⟩,⟨⟨Z917,(R Z5600 u96 96),Z917,Z917⟩,⟨Z1963,Z6818,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7759,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4984 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5043,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z5623 u96 96),Z984,Z984⟩,⟨(R Z2024 u99 99),Z6848,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u116 Z3117 116),(R Z7823 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z288,(R Z5158 u84 84),Z288,Z288⟩,⟨(R u120 Z1212 120),Z5759,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2240 u99 99),Z6993,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3546⟩,⟨⟨Z483,Z5296,Z483,Z483⟩,⟨(R u12 Z1406 12),Z6130,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2507,Z7249,Z2507,Z2507⟩,Z3823⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5408,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7598 u99 99),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5071 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R Z5642 u96 96) u127 127),Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z6870,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨(R u71 Z321 71),(R (R Z5192 u84 84) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5795 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z7047,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3645⟩,⟨⟨Z538,(R (R Z5340 u96 96) u100 100),Z538,Z538⟩,⟨(R u93 Z1484 93),Z6378,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R (R Z5453 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6756,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7668 u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5093 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5671 u100 100) u127 127),Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),Z6911,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u7 Z340 7),Z5216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1349,(R Z5831 u127 127),Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z7129,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R Z5362 u100 100) u127 127),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u64 Z1624 64),(R Z6542 u99 99),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2634 u52 52),Z7512,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z887,(R (R Z5587 u96 96) u100 100),Z887,Z887⟩,⟨Z1925,(R Z6799 u99 99),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z7734 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4941⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z5127 u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),Z5710,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6951,Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u65 Z415 65),Z5263,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5962,Z1390,Z1390⟩,⟨Z2432,Z7167,Z2432,Z2432⟩,Z3756⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5384,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1729,Z6690,Z1729,Z1729⟩,⟨(R Z2745 u61 61),Z7553,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z940,(R Z5604 u96 96),Z940,Z940⟩,⟨(R Z1975 u110 110),Z6825,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3029 57),(R Z7769 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4989 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z996 u52 52),(R Z5627 u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2048,(R Z6856 u99 99),Z2048,Z2048⟩,⟨(R u64 Z3219 64),(R Z7831 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z294,(R Z5166 u84 84),Z294,Z294⟩,⟨(R u57 Z1239 57),Z5768,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2246 12),(R Z7009 u99 99),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3566⟩,⟨⟨(R Z487 u76 76),Z5301,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1410 12),Z6182,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u57 Z2521 57),(R Z7258 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3833⟩,⟨⟨(R u71 Z748 71),(R Z5417 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z6741 u99 99),Z1820,Z1820⟩,⟨Z2825,Z7608,Z2825,Z2825⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5076 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R (R Z5649 u96 96) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6880,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨(R u71 Z326 71),Z5197,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1316,Z5805,Z1316,Z1316⟩,⟨Z2274,Z7084,Z2274,Z2274⟩,Z3658⟩,⟨⟨(R Z544 u76 76),(R Z5344 u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6406,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7337,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5474,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z6763,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7693,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5683 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,Z6919,Z2164,Z2164⟩,Z3439⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5239 u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1361,(R Z5842 u127 127),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7145 u99 99),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3708⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R u1 Z1674 1),(R Z6574 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),Z7518,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4206 u100 100)⟩,⟨⟨Z909,(R (R Z5591 u96 96) u100 100),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),Z6803,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z7743,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5132 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5724 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2214,Z6955,Z2214,Z2214⟩,Z3512⟩,⟨⟨(R u65 Z424 65),Z5271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨Z2449,Z7204,Z2449,Z2449⟩,Z3778⟩,⟨⟨(R u80 Z689 80),Z5391,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1746,Z6717,Z1746,Z1746⟩,⟨Z2761,Z7568,Z2761,Z2761⟩,(R Z4440 u96 96)⟩,⟨⟨(R Z964 u84 84),(R Z5609 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6832 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z7778 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5060 u84 84) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1047 u29 29),(R Z5632 u96 96),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2055 u56 56),Z6860,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z298,(R Z5173 u84 84),Z298,Z298⟩,⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2252 12),Z7015,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3610⟩,⟨⟨Z491,Z5308,Z491,Z491⟩,⟨(R u12 Z1414 12),Z6254,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u121 Z2541 121),Z7267,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R u80 Z799 80),(R Z5434 u96 96),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1827,Z6745,Z1827,Z1827⟩,⟨(R Z2848 u56 56),Z7627,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5081 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5655 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z6895,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R u71 Z330 71),Z5201,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1336 u94 94),(R Z5813 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7091,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3670⟩,⟨⟨(R u12 Z550 12),(R Z5348 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,Z6434,Z1553,Z1553⟩,⟨(R u116 Z2599 116),Z7490,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5492,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z6772 u99 99),Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z7706,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5118 u84 84) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),(R Z6925 u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3449⟩,⟨⟨(R u71 Z366 71),(R Z5245 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5856 u127 127),Z1373,Z1373⟩,⟨Z2402,Z7149,Z2402,Z2402⟩,Z3715⟩,⟨⟨(R u93 Z635 93),Z5373,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1695 65),Z6614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7539 u99 99),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z913 u84 84),(R (R Z5596 u96 96) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,Z6810,Z1956,Z1956⟩,⟨(R u121 Z2963 121),(R Z7750 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5142 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5739,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z6965,Z2222,Z2222⟩,Z3524⟩,⟨⟨Z440,Z5281,Z440,Z440⟩,⟨Z1398,Z6006,Z1398,Z1398⟩,⟨(R Z2453 u127 127),Z7217,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3784⟩,⟨⟨(R u7 Z719 7),(R Z5396 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),(R Z6724 u99 99),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2770 u125 125),Z7588,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4450 u96 96)⟩,⟨⟨Z971,(R Z5613 u96 96),Z971,Z971⟩,⟨(R u7 Z1993 7),Z6839,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7799 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5040,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z978,(R Z5619 u96 96),Z978,Z978⟩,⟨(R u71 Z2018 71),Z6844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7809,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z270,(R Z5151 u84 84),Z270,Z270⟩,⟨Z1193,(R Z5752 u127 127),Z1193,Z1193⟩,⟨(R Z2237 u99 99),Z6986,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3533⟩,⟨⟨Z472,(R Z5291 u127 127),Z472,Z472⟩,⟨Z1403,Z6062,Z1403,Z1403⟩,⟨(R u80 Z2489 80),(R Z7241 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3806⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5404,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1764 u100 100),Z6734,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2807 126),Z7593,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5066 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1060 93),(R Z5638 u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u120 Z2076 120),(R Z6866 u99 99),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3317⟩,⟨⟨(R u71 Z318 71),(R (R Z5186 u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5788 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u12 Z2257 12),Z7041,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3635⟩,⟨⟨(R u12 Z503 12),Z5319,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6366,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 Z2550 121),Z7279,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),(R Z5441 u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨(R Z1842 u52 52),Z6753,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 Z2855 120),Z7656,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5087 u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z5663 u100 100),Z1112,Z1112⟩,⟨Z2131,Z6906,Z2131,Z2131⟩,Z3384⟩,⟨⟨(R u7 Z335 7),(R Z5207 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z7114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3679⟩,⟨⟨(R u12 Z561 12),(R Z5357 u100 100),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1591 93),Z6522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2629,Z7504,Z2629,Z2629⟩,(R Z4154 u84 84)⟩,⟨⟨Z879,Z5504,Z879,Z879⟩,⟨Z1922,Z6796,Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z7719,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4935⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5123 u84 84) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5703 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6948,Z2189,Z2189⟩,Z3489⟩,⟨⟨(R u1 Z389 1),(R (R Z5257 u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z5871 u127 127),Z1386,Z1386⟩,⟨Z2428,Z7159,Z2428,Z2428⟩,Z3737⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5380,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1724,Z6674,Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),Z7545,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4306⟩,⟨⟨Z921,(R Z5601 u96 96),Z921,Z921⟩,⟨Z1969,Z6821,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7760,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4985 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5045,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z987,(R (R Z5624 u96 96) u127 127),Z987,Z987⟩,⟨Z2030,(R Z6849 u99 99),Z2030,Z2030⟩,⟨(R Z3120 u128 128),(R Z7824 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z289,(R Z5159 u84 84),Z289,Z289⟩,⟨(R u120 Z1224 120),(R Z5760 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2241 u99 99),Z6995,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3550⟩,⟨⟨Z484,(R Z5297 u127 127),Z484,Z484⟩,⟨Z1407,Z6138,Z1407,Z1407⟩,⟨(R u57 Z2509 57),(R Z7250 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨(R u71 Z742 71),(R Z5411 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z6738,Z1790,Z1790⟩,⟨(R u126 Z2815 126),Z7601,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5072 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5645 u96 96),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328⟩,⟨⟨(R u71 Z322 71),Z5193,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1312 u58 58),Z5800,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2262 12),Z7048,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3649⟩,⟨⟨(R Z540 u76 76),(R Z5341 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1487 93),Z6382,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7316,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3939⟩,⟨⟨(R u65 Z840 65),Z5464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z6757 u99 99),Z1879,Z1879⟩,⟨(R u120 Z2908 120),Z7674,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5094 u84 84),Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5673 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2160 u58 58),Z6912,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3390⟩,⟨⟨(R u7 Z341 7),(R Z5221 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1353,Z5833,Z1353,Z1353⟩,⟨Z2332,(R Z7130 u99 99),Z2332,Z2332⟩,Z3694⟩,⟨⟨(R (R u12 Z572 12) u16 16),Z5363,(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨(R u1 Z1663 1),Z6550,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z7514,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z895,(R (R Z5588 u96 96) u100 100),Z895,Z895⟩,⟨Z1928,Z6800,Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z7737,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5128 u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z6952 u99 99),Z2207,Z2207⟩,Z3505⟩,⟨⟨(R u65 Z418 65),Z5264,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨Z2438,Z7169,Z2438,Z2438⟩,Z3763⟩,⟨⟨(R u80 Z679 80),Z5386,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1734,Z6713,Z1734,Z1734⟩,⟨Z2749,Z7554,Z2749,Z2749⟩,(R (R Z4423 u96 96) u100 100)⟩,⟨⟨Z943,(R Z5606 u96 96),Z943,Z943⟩,⟨(R Z1976 u110 110),Z6828,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3030 57),Z7771,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4990 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5053 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5628 u96 96),Z1023,Z1023⟩,⟨Z2052,Z6857,Z2052,Z2052⟩,⟨(R u64 Z3220 64),Z7839,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z295,(R Z5170 u84 84),Z295,Z295⟩,⟨(R u121 Z1265 121),Z5772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2249 12),Z7011,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3568⟩,⟨⟨(R Z488 u76 76),(R Z5302 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1411 12),Z6194,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u57 Z2522 57),Z7261,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3837⟩,⟨⟨(R u71 Z749 71),(R (R Z5431 u96 96) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6742,Z1822,Z1822⟩,⟨Z2836,(R Z7613 u99 99),Z2836,Z2836⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5078 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5652 u96 96) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6884,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨(R u71 Z327 71),Z5198,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1317,(R Z5806 u127 127),Z1317,Z1317⟩,⟨Z2280,Z7087,Z2280,Z2280⟩,Z3661⟩,⟨⟨Z545,(R Z5345 u96 96),Z545,Z545⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6410,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7355 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6768,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7696,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5101 u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5685 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,Z6920,Z2166,Z2166⟩,Z3443⟩,⟨⟨(R u71 Z363 71),(R Z5240 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5849 u127 127),Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),Z7146,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3710⟩,⟨⟨(R Z625 u29 29),Z5369,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1675 1),Z6582,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2665 u99 99),(R Z7524 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4211⟩,⟨⟨Z910,(R (R Z5592 u96 96) u100 100),Z910,Z910⟩,⟨(R (R Z1948 u46 46) u54 54),Z6805,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7744,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5136 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5731 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,Z6956,Z2216,Z2216⟩,Z3515⟩,⟨⟨(R u65 Z427 65),Z5275,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1395,Z5994,Z1395,Z1395⟩,⟨(R Z2450 u127 127),(R Z7208 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3780⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5392,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,Z6719,Z1755,Z1755⟩,⟨(R Z2766 u125 125),Z7578,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4443 u96 96)⟩,⟨⟨(R Z966 u84 84),(R Z5610 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z6833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z7787,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z5011 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5061 u84 84) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u29 29),(R Z5633 u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u120 Z2059 120),Z6862,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u7 Z302 7),(R (R Z5177 u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5778 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2253,(R Z7017 u99 99),Z2253,Z2253⟩,Z3613⟩,⟨⟨(R Z492 u76 76),(R Z5309 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,Z6350,Z1424,Z1424⟩,⟨(R u121 Z2542 121),Z7268,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z5435 u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1829,Z6747,Z1829,Z1829⟩,⟨(R Z2849 u56 56),Z7629,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5082 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5658 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6896,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨(R u71 Z331 71),Z5202,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1337 u94 94),(R Z5816 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7096,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3671⟩,⟨⟨(R u12 Z554 12),(R Z5350 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1560,Z6438,Z1560,Z1560⟩,⟨(R u116 Z2602 116),Z7491,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5493 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z6774,Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z7707,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4921⟩⟩,⟨⟨⟨Z141,(R (R Z5119 u84 84) u96 96),Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5694 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),Z6926,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3452⟩,⟨⟨(R u71 Z367 71),(R (R Z5246 u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,Z5858,Z1374,Z1374⟩,⟨Z2404,(R Z7153 u99 99),Z2404,Z2404⟩,Z3716⟩,⟨⟨(R u93 Z641 93),Z5374,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),Z6618,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7540,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4264 u96 96)⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5597 u96 96) u100 100) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1957,(R Z6811 u99 99),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7751 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4981 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5146 u84 84),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2225,Z6972,Z2225,Z2225⟩,Z3525⟩,⟨⟨(R u12 Z452 12),(R Z5284 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1399,Z6010,Z1399,Z1399⟩,⟨Z2454,(R Z7220 u99 99),Z2454,Z2454⟩,Z3786⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6725,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2771 u125 125),Z7589,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4451 u96 96)⟩,⟨⟨Z972,(R Z5615 u96 96),Z972,Z972⟩,⟨(R u7 Z1995 7),Z6840,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R Z7800 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z5019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22844 ok22844)
