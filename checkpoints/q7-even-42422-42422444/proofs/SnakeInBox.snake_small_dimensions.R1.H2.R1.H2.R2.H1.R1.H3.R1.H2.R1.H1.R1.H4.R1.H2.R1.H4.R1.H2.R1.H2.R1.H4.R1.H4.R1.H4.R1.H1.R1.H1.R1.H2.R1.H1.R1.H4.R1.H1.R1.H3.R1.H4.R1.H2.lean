import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s32883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 6715389547731715719196) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013001) (lf 8486457146985404858440) (lf 119311039013001) (lf 119311039013001)) (node (lf 1859747) (lf 909831587460890632) (lf 1859747) (lf 1859747))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192781) (lf 9150621005030519259220) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 972881983049498644) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1080958477897957420) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1116992771199549494) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 138001058545686) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 855780697364103206) (lf 2056419) (lf 2056419))) (node (node (lf 711654513434574986) (lf 1117002668079775816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 1035945568885194810) (lf 14161600707) (lf 14161600707)) (node (lf 6510321755) (lf 138003609010270) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 1080949679992553500) (lf 3288653861) (lf 3288653861)) (node (lf 129207314768067) (lf 8855446071655795523656) (lf 129207314768067) (lf 129207314768067)) (node (lf 6912794663) (lf 6124985642184786214924) (lf 6912794663) (lf 6912794663))) (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8855301941074556616748) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898621072) (lf 9150666042126304673878) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192090855) (lf 1071957876451164182) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295474325) (lf 1035927976698888203) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 1080963973643862070) (lf 1581241) (lf 1581241)) (node (lf 66526963769429) (lf 138001461313572) (lf 66526963769429) (lf 66526963769429)) (node (lf 974903) (lf 7453376409769309945894) (lf 974903) (lf 974903))) (node (node (lf 10537312397) (lf 981901276059746388) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 1008927827197329564) (lf 1130534363252768862) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211535) (lf 7969930299621600002122) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 9150485866255372320796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1035945568885194828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121016393) (lf 828755799320117260) (lf 8121016393) (lf 8121016393))) (node (node (lf 1695919) (lf 819740903416971292) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1080958476085723180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076869) (lf 9150666053121420951658) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856716849) (lf 104465953931290) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237141) (lf 128652189450298) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 9150593966940080570422) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 138001058709546) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 1071961176328224810) (lf 2056411) (lf 2056411))) (node (node (lf 14966841503) (lf 1008923973604081750) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 8634031095177303195712) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122610245099679) (lf 855766401699463176) (lf 122610245099679) (lf 122610245099679)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8043744303011894837332) (lf 7449731143) (lf 7449731143)) (node (lf 13355929156955920744490) (lf 7674755338759085572108) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1450129) (lf 1116978478555529244) (lf 1450129) (lf 1450129)) (node (lf 12349489316) (lf 8855419034664868462636) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573102740) (lf 747674511809495052) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011597390000) (lf 828755800930730020) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1777801) (lf 1035933474257109003) (lf 1777801) (lf 1777801)) (node (lf 17248559295) (lf 1008916274136809530) (lf 17248559295) (lf 17248559295)) (node (lf 12765570287955625000986) (lf 1130525564072607792) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 25636487262) (lf 108864403341382) (lf 25636487262) (lf 25636487262))) (node (node (lf 1008911880251736208) (lf 1035951068926492768) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5973286981) (lf 9150593972437638709312) (lf 5973286981) (lf 5973286981)) (node (lf 15101321433) (lf 8781397851398063046664) (lf 15101321433) (lf 15101321433)) (lf 3522861)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 1417381) (lf 8043555121041219354652) (lf 1417381) (lf 1417381)) (node (lf 972888033719779464) (lf 8043744296414825070664) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772442819) (lf 7305793433487435923464) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1008900880973905964) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 8486484176279750525014) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974509) (lf 7969885233938512265236) (lf 1974509) (lf 1974509))) (node (node (lf 1243039678521843716) (lf 864791193341919286) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 7010591510958326464662) (lf 8633941017687197483062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130494776270176282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763))) (node (node (lf 981871590588432522) (lf 117657073008716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 1035951066443415610) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321749) (lf 1130525565414785092) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 1071967774740168778) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 401447) (lf 7896071240443822080028) (lf 401447) (lf 401447)) (node (lf 1053962173398212746) (lf 9150620998433449492552) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 7896107278036934131756) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 6272640667264605274138) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777031044682629126) (lf 1080963975456096310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33539064422427) (lf 8855392018564662329398) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691900403601495457864) (lf 1130500274633703462) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781975) (lf 8781541983078813581350) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 1008922874092453972) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 8633977051981774651456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338135) (lf 855760904141242376) (lf 6510338135) (lf 6510338135)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 1080949679992700956) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947084) (lf 1080983764853276748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 991345) (lf 828759097855049740) (lf 991345) (lf 991345))) (node (node (lf 3288473613) (lf 85771235721244) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 8486457131592242069548) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726246480931749908) (lf 1130494775062216712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 909831588668850202) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1515671) (lf 900825487650652224) (lf 1515671) (lf 1515671)) (node (lf 105565935550622) (lf 9150639002936354357302) (lf 105565935550622) (lf 105565935550622)) (node (lf 136903762026697) (lf 1130514568553513002) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711431637323710524) (lf 104465954111536) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1581215) (lf 1080981567373705302) (lf 1581215) (lf 1581215)) (node (lf 48933166964805) (lf 8265105220901695832128) (lf 48933166964805) (lf 48933166964805)) (node (lf 1008928926708908190) (lf 7305604282303086018568) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490077))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 8855473069064303984668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 8855401042256591503444) (lf 14966989007) (lf 14966989007)) (node (lf 129207851638955) (lf 8191029990041315360788) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 864785695783780396) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 8855446056262632734764) (lf 12349374612) (lf 12349374612)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 7969786163542802956324) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 1080969473014235200) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231119024) (lf 116553870311482) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610379350219) (lf 138001998348358) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248952545) (lf 122058542874718) (lf 17248952545) (lf 17248952545))) (node (node (lf 3422904355) (lf 1117015862219309152) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 9150666030031676768320) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709890961617) (lf 7305676339897124077576) (lf 123709890961617) (lf 123709890961617)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 8855401035659521736776) (lf 50032947060803) (lf 50032947060803)) (node (lf 15839543492) (lf 7674737322161552801800) (lf 15839543492) (lf 15839543492))) (node (node (lf 81000834017453136196747268) (lf 3408249) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 8486511197877514797142) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929895) (lf 8191327227616722354196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670547) (lf 954863185889493046) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 138001461231642) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 972878685722574886) (lf 958549) (lf 958549))) (node (node (lf 33537050976269) (lf 126450682920971) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953868501719538221060) (lf 1053968763756265530) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6241820701) (lf 1130534361642156102) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 7674755369545411149892) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 303113) (lf 9150449837458353291292) (lf 303113) (lf 303113)) (node (lf 51132727140427) (lf 963886874261880908) (lf 51132727140427) (lf 51132727140427)) (node (lf 1108016365720846534) (lf 7969732107153134878732) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302667) (lf 3408255) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 8855337969871575646252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 7231871359099246788634) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282159251) (lf 109960491499578) (lf 12282159251) (lf 12282159251)) (node (lf 1414163272302936090) (lf 8634040096878999814198) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 119311441764553) (lf 1130511269750145062) (lf 119311441764553) (lf 119311441764553)) (node (lf 2039929) (lf 8781623047872106397734) (lf 2039929) (lf 2039929))) (node (node (lf 1302679) (lf 1053958870366240852) (lf 1302679) (lf 1302679)) (node (lf 127007486189767) (lf 963875879145537600) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 6124985639985762959368) (lf 6376087631) (lf 6376087631)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1080987063388209228) (lf 5436465227) (lf 5436465227)) (node (lf 61030211084331) (lf 882806691430170636) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 8043744281021662281772) (lf 1499315) (lf 1499315)) (node (lf 117112149942421) (lf 138001461084168) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 8191264180520473935898) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139159) (lf 954868683179196480) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 981890277923356730) (lf 1581121) (lf 1581121)) (node (lf 15101272265) (lf 101166881873968) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 1071957878195994672) (lf 2105581) (lf 2105581))) (node (node (lf 1581213) (lf 1008926172627337306) (lf 1581213) (lf 1581213)) (node (lf 5436416071) (lf 9150548936441364922432) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018385) (lf 828752500516749320) (lf 53332690018385) (lf 53332690018385)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 819749694074175532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8855419056655101018196) (lf 16040714443) (lf 16040714443)) (node (lf 9224435015574619766954) (lf 7305658332095684329492) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 954857688062918700) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 9150620983040286703660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1130512367516958732) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 7674737337554715590692) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 954873081225707592) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 131948912148538) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 138004682702958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 972885284000301124) (lf 3162371) (lf 3162371))) (node (node (lf 15235063971) (lf 1080990363735162982) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 1008916274136842312) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101272273) (lf 8781442887394336833544) (lf 15101272273) (lf 15101272273)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 85767007715356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 8855419050058031251528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15839297700) (lf 7674755336560062316552) (lf 15839297700) (lf 15839297700))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 8043645201829859950636) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 8855473100950141190230) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584210991) (lf 855775198732140566) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220741) (lf 981884783653765174) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 1130517866014703642) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 909831589474156582) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038557708) (lf 136348502523980) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14295834821) (lf 1117021358502264890) (lf 14295834821) (lf 14295834821)) (node (lf 14832853149) (lf 1130525565817438282) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7969930297422576746566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 8043681221830785957916) (lf 58826892337187) (lf 58826892337187)) (node (lf 51132458688525) (lf 1053958868151468108) (lf 51132458688525) (lf 51132458688525)) (node (lf 1108016365720617126) (lf 855775198061051916) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 981879282807177260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 1076488969238724782) (lf 8781397861293667696666) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171532435) (lf 119856096297018) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 8855419040162426601526) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 1130522264866586662) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 104465954062378) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095707) (lf 1117009265149542484) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 1116998268757835840) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025195735) (lf 7674512142180183867400) (lf 123710025195735) (lf 123710025195735)) (lf 3277079))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1117019159478976588) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 972881982512627724) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217476) (lf 1130522262853320712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731837104) (lf 7305658340891777351716) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416360585) (lf 981890281211904064) (lf 12416360585) (lf 12416360585)) (node (lf 175926223011888) (lf 1116998268757737530) (lf 175926223011888) (lf 175926223011888)) (node (lf 1794139) (lf 1130511270421233712) (lf 1794139) (lf 1794139)) (node (lf 7986864223) (lf 7674737344151785357360) (lf 7986864223) (lf 7986864223))) (node (node (lf 1581201) (lf 1080983766665396314) (lf 1581201) (lf 1581201)) (node (lf 4899528713) (lf 8855419045659984740416) (lf 4899528713) (lf 4899528713)) (node (lf 1585320401323098192) (lf 6494001586253917896712) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375405))) (node (node (node (lf 614411) (lf 3506539) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 8043600165833586163756) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 8855446078252865290324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742797) (lf 104465953882132) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130488178931875862) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 855777398829170726) (lf 2056439) (lf 2056439))) (node (node (lf 87421711769747) (lf 1008916276754251848) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 1053958868151468090) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029609626) (lf 138002669486160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 1071965575314260038) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 1080992562758418538) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 1117002666804346952) (lf 119310502125705) (lf 119310502125705)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 774704901707366428) (lf 11611185315) (lf 11611185315)) (node (lf 972891882211819716) (lf 8634031099575349706824) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15772475619) (lf 936853185225162760) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 864785690750566444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 8855491114249139077204) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177963) (lf 7305793440084505690132) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243008891726479364) (lf 1116987274648551468) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 138001461198870) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 7305703377987562766374) (lf 2056403) (lf 2056403))) (node (node (lf 8043492070650799079562) (lf 116557292929100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1080981565829988410) (lf 15235342531) (lf 15235342531)) (node (lf 6241869909) (lf 130854635348078) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1071978769453793374) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 1116978477548388380) (lf 2617548809) (lf 2617548809)) (node (lf 1053962173398212802) (lf 9150593976835685220424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 65428391780423) (lf 828743704692031500) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 891817189890899990) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295408773) (lf 1035927979182309430) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1116992771199696950) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 7674737338654227218470) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345229) (lf 981901276328181844) (lf 14832345229) (lf 14832345229)) (node (lf 98530627489893313900199942) (lf 8043681241621995257920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191291228506517274698) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 954848888547278876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 1117010363385823308) (lf 59928551661581) (lf 59928551661581)) (node (lf 991335) (lf 855777397084340236) (lf 991335) (lf 991335))) (node (node (lf 7600842271574581133446) (lf 85771235573788) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1116987273641558060) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972254741) (lf 16845881461) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 909828290133966874) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659209) (lf 131950724382778) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 8855473083357955145782) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622493385) (lf 104465014104106) (lf 123709622493385) (lf 123709622493385)) (node (lf 893021) (lf 7969876238833885413418) (lf 893021) (lf 893021))) (node (node (lf 1302685) (lf 1035945571099918422) (lf 1302685) (lf 1302685)) (node (lf 8486466157489704943750) (lf 8855392024062220468288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1008928926708973774) (lf 7305586267904576503816) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 9150566931048665137180) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 130307900334283) (lf 7969903243938975268876) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1712273) (lf 1116978478823964700) (lf 1712273) (lf 1712273)) (node (lf 12349489300) (lf 9150566939844758159404) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7969759141945038684196) (lf 974965) (lf 974965))) (node (node (lf 1777849) (lf 1035933476740448320) (lf 1777849) (lf 1777849)) (node (lf 12953526449) (lf 1035937872303685690) (lf 12953526449) (lf 12953526449)) (node (lf 12765570287955624935450) (lf 1130534360165761072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018097) (lf 111063426596938) (lf 17249018097) (lf 17249018097))) (node (node (lf 1335331) (lf 1053965467436007520) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 8855473088855513284672) (lf 48933166948361) (lf 48933166948361)) (node (lf 141302345490641) (lf 6494019600652427411464) (lf 141302345490641) (lf 141302345490641)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8486276978811053899804) (lf 11611185285) (lf 11611185285)) (node (lf 972891882211819656) (lf 8265105225299742343240) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1053936877918699564) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 8634058128869695373398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220755) (lf 900819990092513334) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1130496975293464602) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 119856096297036) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1053965465221333050) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 1130514570432561222) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1071978769856446558) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 319497) (lf 8043645193033766928412) (lf 319497) (lf 319497)) (node (lf 1053962173196812426) (lf 8855491107652069310536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 135805726941383) (lf 828747003226963980) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 8265042159511796252716) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 8855491117547673960538) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994831) (lf 6494001596149522546714) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777044238822162438) (lf 1116992772206690358) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449987498056) (lf 101166210785318) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781943) (lf 8781559997477323096102) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 8855337980866691924032) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338127) (lf 7305541231908302716936) (lf 6510338127) (lf 6510338127)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 1116978477548535836) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939107644646129676) (lf 1117012562409111628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 925769) (lf 855780695619272716) (lf 925769) (lf 925769))) (node (node (lf 5435957261) (lf 954848891969896476) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863632) (lf 8634031084182186917932) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726248130400518164) (lf 1130496974085505032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107185) (lf 972881983452151834) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1777815) (lf 900825487919087680) (lf 1777815) (lf 1777815)) (node (lf 105565935485086) (lf 9150666024534118629430) (lf 105565935485086) (lf 105565935485086)) (node (lf 14564368585) (lf 1130517867088445482) (lf 14564368585) (lf 14564368585)) (node (lf 2105595) (lf 882806693846089776) (lf 2105595) (lf 2105595))) (node (node (lf 1843359) (lf 1080981567642140758) (lf 1843359) (lf 1843359)) (node (lf 4899528773) (lf 8486466149786613104704) (lf 4899528773) (lf 4899528773)) (node (lf 1008928926440472734) (lf 7969687068957837836296) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522845))) (node (node (node (lf 13490004101) (lf 3408225) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238057828838834188) (lf 9150620974244193681436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040730831) (lf 9150548947436481200212) (lf 16040730831) (lf 16040730831)) (node (lf 9224444023324234498250) (lf 855768601528057876) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 900814492534374444) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 101164465954828) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 8781442902787499622436) (lf 974947) (lf 974947))) (node (node (lf 32437539397651) (lf 1116998269764829248) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 123151745384506) (lf 1597507) (lf 1597507)) (node (lf 121510733439179) (lf 138002266783818) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952513) (lf 130854635896942) (lf 17248952513) (lf 17248952513))) (node (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 954873077803089992) (lf 5436416009) (lf 5436416009)) (node (lf 15101305049) (lf 828759097586614280) (lf 15101305049) (lf 15101305049)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 7379517370382741323804) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 9150548940839411433544) (lf 58829979623499) (lf 58829979623499)) (node (lf 15839543460) (lf 7969885227341442498568) (lf 15839543460) (lf 15839543460))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 864785691555921964) (lf 11879702699) (lf 11879702699)) (node (lf 132505178546321) (lf 8634085150467459645526) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211051) (lf 828747003898052630) (lf 7584211051) (lf 7584211051))) (node (node (lf 14295408787) (lf 963870384875814966) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1130511268944838682) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606868) (lf 126453166161996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953868503918762827780) (lf 1080990361923141690) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241755165) (lf 1130517869235929162) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8191264203610218119236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 401417) (lf 900805692481929244) (lf 401417) (lf 401417)) (node (lf 59928820162635) (lf 981901273039798348) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108016365720846502) (lf 6272640659568023879692) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433739) (lf 3441023) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 9150485875051465343020) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 9150621011627589025888) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 7305658335394219212826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 9328754746) (lf 14429642899) (lf 14429642899)) (node (lf 11584825526706189451290) (lf 8855401025763917086774) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762043093) (lf 1130512369261789222) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583256) (lf 828759099868315690) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1564831) (lf 1080980467862077524) (lf 1564831) (lf 1564831)) (node (lf 127008023060679) (lf 1008911876090331200) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376087583) (lf 828743704423596040) (lf 6376087583) (lf 6376087583)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 8855392004271011168284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465223) (lf 1117015860944044108) (lf 5436465223) (lf 5436465223)) (node (lf 59930565173291) (lf 909828289194442764) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 9731940489) (lf 981870490002604060) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 121510599237829) (lf 1130512367248523272) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057660081) (lf 6272640672762163413028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220745) (lf 954868683447631936) (lf 1220745) (lf 1220745)) (node (lf 175926223011888) (lf 1008911876090232890) (lf 175926223011888) (lf 175926223011888)) (node (lf 16711950553) (lf 138001058758704) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 882809992380973104) (lf 2105565) (lf 2105565))) (node (node (lf 1843357) (lf 1035947767908483083) (lf 1843357) (lf 1843357)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 7305649318299359805448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 7084369473998944649260) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 9224444022773874507946) (lf 7453232284685629177876) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013707411) (lf 954857688331354156) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855491092258906521644) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1130517865075179532) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 7969885242734605287460) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 963880280480464968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 136347495530554) (lf 5570650179) (lf 5570650179)) (node (lf 120410684874907) (lf 138001864179780) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1035937872303718472) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248821457) (lf 104465953783816) (lf 17248821457) (lf 17248821457)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 963856087936090140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9150566955237920948296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 7969930263337716285448) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523466) (lf 3187075) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745452199) (lf 8265006130714777223212) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360086160) (lf 9150621006130030886998) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7449960551) (lf 104465953898518) (lf 7449960551) (lf 7449960551))) (node (node (lf 14295408773) (lf 1008906381149601846) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 954863182198439990) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 1130525562596212762) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 972881984257458214) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361557) (lf 136348770959436) (lf 10537361557) (lf 10537361557)) (node (lf 13490495621) (lf 1117024657037197370) (lf 13490495621) (lf 13490495621)) (node (lf 15101305045) (lf 1130534361910591562) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 8191327255104513048646) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 8265042150715703230492) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710733) (lf 1080980466318344268) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870067985174806694) (lf 7305658327697637818380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 105562444922887) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1008900880974053420) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 8855491124144743727206) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 6494019610548032061466) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 123154631229498) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 9150566945342316298294) (lf 4094124061) (lf 4094124061)) (node (lf 15101272279) (lf 1130525563401519142) (lf 15101272279) (lf 15101272279)) (node (lf 136905708208312) (lf 909828291207708714) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14966579355) (lf 981902375571374166) (lf 14966579355) (lf 14966579355)) (node (lf 7896134315035445444742) (lf 7896161332227578953792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025195679) (lf 7969660047360073564168) (lf 123710025195679) (lf 123710025195679)) (lf 3326231))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8486466129995403804700) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1080992560946430028) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475786) (lf 1071961174314958860) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187977) (lf 1053928084040663068) (lf 1187977) (lf 1187977)) (node (lf 12416606373) (lf 8265123224305089069100) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573217428) (lf 1130525561388253192) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1085498367919390896) (lf 7453232293481722200100) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563844233) (lf 1008911878707740736) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389105) (lf 109956263641146) (lf 106115691389105) (lf 106115691389105)) (node (lf 51133398212635) (lf 1130512369932877872) (lf 51133398212635) (lf 51133398212635)) (node (lf 210014640652382) (lf 7969885249331675054128) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1843345) (lf 1117012563684425818) (lf 1843345) (lf 1843345)) (node (lf 48933703852101) (lf 9150566950839874437184) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025212113) (lf 828753600028393480) (lf 123710025212113) (lf 123710025212113)) (lf 3391789))) (node (node (node (lf 1155211) (lf 3539307) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 891813891221798932) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 7305676356389798494246) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 1080980466318344250) (lf 14161584323) (lf 14161584323)) (node (lf 9224362949183415074970) (lf 118760007442520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 972888582535184458) (lf 3260675) (lf 3260675))) (node (node (lf 8338730055520019054755) (lf 1117021359777448042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013061) (lf 7896161336625625464904) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892579) (lf 972878683709308936) (lf 1892579) (lf 1892579)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 8855392028460266979400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15504007363) (lf 972881982244192264) (lf 15504007363) (lf 15504007363))) (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693858444) (lf 900814488306401324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750363153) (lf 9150639019429028773972) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941739) (lf 7969876226739257507860) (lf 1941739) (lf 1941739))) (node (node (lf 10182981046450943836164) (lf 1116987274916986924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1130514567211335702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 7969786164642314584102) (lf 2056371) (lf 2056371))) (node (node (lf 981871590655615114) (lf 116557561364556) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 6241869901) (lf 138004682752110) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 999907981678854214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 319525) (lf 7379562406379015110684) (lf 319525) (lf 319525)) (node (lf 981897982089117834) (lf 8634112164368642523208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61029808136231) (lf 855765302456254476) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 900814488574951468) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8855446081551400173658) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 7969930271034297679894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 1053942377691824182) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 8043735279319965663286) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 1130514568150859812) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 7969885243834116915238) (lf 16712130775) (lf 16712130775))) (node (node (lf 990878240020267148) (lf 1008922873824018516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690034775) (lf 6124949611188743929864) (lf 53332690034775) (lf 53332690034775)) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 981870486714155036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939109294114947140) (lf 1008926169741606988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 843849) (lf 7453250294686092181516) (lf 843849) (lf 843849))) (node (node (lf 1187857) (lf 864776899422322716) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 7896161321232462676012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 972878684917268506) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563860629) (lf 136348502523962) (lf 14563860629) (lf 14563860629)) (node (lf 864796144030826654) (lf 9150620988537844842550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904298930389) (lf 138001461362730) (lf 136904298930389) (lf 136904298930389)) (node (lf 892989) (lf 8781541985277836836906) (lf 892989) (lf 892989))) (node (node (lf 12953313437) (lf 1035945568885194763) (lf 12953313437) (lf 12953313437)) (node (lf 1646665) (lf 9150539929242110165056) (lf 1646665) (lf 1646665)) (node (lf 8265145767599913156766) (lf 7969669054559328321544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8855446047466539712540) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8486466160781729382484) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 8191264172823892541452) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027202705) (lf 819749699509993516) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 8486511174787770613804) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232775721031) (lf 1130496974353940492) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 828759099465662500) (lf 958563) (lf 958563))) (node (node (lf 972878684649324680) (lf 1053947875249963072) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17248559289) (lf 1080973869248479290) (lf 17248559289) (lf 17248559289)) (node (lf 12765561280206010400794) (lf 12752191605) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018081) (lf 114361961480272) (lf 17249018081) (lf 17249018081))) (node (node (lf 2885984291) (lf 1080987064931844192) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 9150620994035402981440) (lf 4899512329) (lf 4899512329)) (node (lf 15101321425) (lf 828755799051681800) (lf 15101321425) (lf 15101321425)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3195205) (lf 548899) (lf 548899)) (node (lf 1351813) (lf 8855211860285916020764) (lf 1351813) (lf 1351813)) (node (lf 972891882211803272) (lf 8486466154184659615816) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15235326117) (lf 7969876220142187741192) (lf 15235326117) (lf 15235326117))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1080958476085575724) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 8855419057754612645974) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941677) (lf 7674755343157132083220) (lf 1941677) (lf 1941677))) (node (node (lf 14295408787) (lf 100064886882358) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 900819986133090358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130500273828397082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1126035161941164210) (lf 909828290939273254) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 15944730714125) (lf 123154362794060) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1080987063388209210) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 1130517868967493702) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 3288637449) (lf 8486367050803601473564) (lf 3288637449) (lf 3288637449)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143297191) (lf 855768600991186956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 8486403088396713525292) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 9150639022727563657306) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 828753601236353050) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 1116992772475125814) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414163272303001642) (lf 8265105215404137693238) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12691900407449987481672) (lf 138001058676774) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577650871) (lf 7969930279830390702118) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596055) (lf 1035944469373550603) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 9150485886046581620800) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510338079) (lf 7969624018563054534664) (lf 6510338079) (lf 6510338079)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715875) (lf 7896161312436369653788) (lf 129204361715875) (lf 129204361715875)) (node (lf 100344827939109294114897932) (lf 1035951066443415628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 991305) (lf 7969786150348663422988) (lf 991305) (lf 991305))) (node (node (lf 3288473609) (lf 954848892238331932) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 8855392013067104190508) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1130500272620437512) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363537) (lf 1071961175254482970) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416376969) (lf 105562176585792) (lf 12416376969) (lf 12416376969)) (node (lf 864796144030826654) (lf 900825483422728250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885013) (lf 1130525563669954602) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 909828291610361904) (lf 2056429) (lf 2056429))) (node (node (lf 15101075615) (lf 1117010364392734806) (lf 15101075615) (lf 15101075615)) (node (lf 40136939708425) (lf 8634040102376557953088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1004422578034032798) (lf 6125057697579801018376) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227943))) (node (node (node (lf 13490069641) (lf 3440993) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 9150638988642703196188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 8265123246295321624660) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023324234498218) (lf 6272640663966070390804) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 94567060308012) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289702) (lf 8634112148975479734316) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 103367511432038939215151174) (lf 138001058463756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 104465954013220) (lf 974931) (lf 974931))) (node (node (lf 50029725442067) (lf 1116998270033264704) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 126450682921018) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 138002669437008) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 891820490707484740) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 5973286921) (lf 963880277192048712) (lf 5973286921) (lf 5973286921)) (node (lf 15101305041) (lf 855780695350837256) (lf 15101305041) (lf 15101305041)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 864776894657544220) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15168209060) (lf 8191246156226359771144) (lf 15168209060) (lf 15168209060))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 7822284272944942678060) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 8855446079352376918102) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 6494001593950499291158) (lf 7584211047) (lf 7584211047))) (node (node (lf 1286293) (lf 963870385144250422) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 8486403093894271664182) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1130512368456482842) (lf 48934106603593) (lf 48934106603593)) (node (lf 991351) (lf 1071957877524906022) (lf 991351) (lf 991351))) (node (node (lf 10478164998020038606860) (lf 128652189450316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490495683) (lf 1117019159478976570) (lf 13490495683) (lf 13490495683)) (node (lf 15101305051) (lf 1130522267282505802) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7969930296323065118788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1008922871206674508) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071983720075411622) (lf 6494001588452941152268) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695883) (lf 3473791) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 954857684640301100) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 8855491120846208843872) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317913600174) (lf 7453232287984164061210) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429708439) (lf 116557561364538) (lf 14429708439) (lf 14429708439)) (node (lf 1414162721943142426) (lf 9150548930943806783542) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384981) (lf 1130514568285077542) (lf 14564384981) (lf 14564384981)) (node (lf 140754200477912) (lf 855780697632538666) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1826975) (lf 1080980468130512980) (lf 1826975) (lf 1826975)) (node (lf 118211393151171) (lf 1035933474257207360) (lf 118211393151171) (lf 118211393151171)) (node (lf 6376054815) (lf 7231790284410349322248) (lf 6376054815) (lf 6376054815)) (lf 3211543))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 9150539909450900865052) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6376005711) (lf 1053968763756265548) (lf 6376005711) (lf 6376005711)) (node (lf 59930564976683) (lf 972878683977744396) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187981) (lf 1008892087766876188) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 8486466138791496826924) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 1130514566271811592) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419117745) (lf 6494001601647080685604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1515669) (lf 963875882433953856) (lf 1515669) (lf 1515669)) (node (lf 21475369020) (lf 1053947873035026490) (lf 21475369020) (lf 21475369020)) (node (lf 16711885001) (lf 104465416757296) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 972881984928546864) (lf 1941725) (lf 1941725))) (node (node (lf 15100780689) (lf 1035947770391609434) (lf 15100780689) (lf 15100780689)) (node (lf 5973286983) (lf 8486484164185122619456) (lf 5973286983) (lf 5973286983)) (node (lf 1585320401457348696) (lf 8781388844198808289288) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309867))) (node (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8486511196778003169364) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 6494019607249497178132) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 963864887586111532) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 9150638997438796218412) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1130522263121756172) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 7969903257133114802212) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 963880280748900424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1008922871206674490) (lf 6644392003) (lf 6644392003)) (node (lf 9224371956933029675210) (lf 138001998397510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1117019159478976523) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 1053952271081635912) (lf 119311039013063) (lf 119311039013063)) (node (lf 9445746397716005191888) (lf 882806691161735176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 981870486714007580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439491) (lf 8486511190180933402696) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927751) (lf 8191327221019652587528) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226795) (lf 8486367059599694495788) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 8855491115348650704982) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960527) (lf 891813891356016662) (lf 7449960527) (lf 7449960527))) (node (node (lf 1745045) (lf 1008906381418037302) (lf 1745045) (lf 1745045)) (node (lf 136902151184567) (lf 1008906378532192310) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 1130534358689366042) (lf 66526426882121) (lf 66526426882121)) (node (lf 974951) (lf 999903582021730342) (lf 974951) (lf 974951))) (node (node (lf 10537361549) (lf 963886877550231636) (lf 10537361549) (lf 10537361549)) (node (lf 14295801989) (lf 900825483691229248) (lf 14295801989) (lf 14295801989)) (node (lf 15101304989) (lf 999913474338046032) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 8781623065464292442182) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 8486403079600620503068) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132727140421) (lf 1117009263874179148) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121098343) (lf 7453232280287582666764) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 136348770959367) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1035922479140929580) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 9150639029324633423974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211025) (lf 828755800259641370) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 126450682773515) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 8486511180285328752694) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 1130500274902138922) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200232120) (lf 936849888971980842) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12819095703) (lf 981902375839809622) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (lf 3162395))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 9150548916650155622428) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1117021358502264908) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475754) (lf 7674728317161321299980) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879456905) (lf 1080949681536499740) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 8486484153190006341676) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 1130488178260787212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107209818288) (lf 8781397866791225835556) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139157) (lf 1008911878976176192) (lf 14564139157) (lf 14564139157)) (node (lf 12953575609) (lf 954873077803057210) (lf 12953575609) (lf 12953575609)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 25636552814) (lf 8781650074967428808752) (lf 25636552814) (lf 25636552814))) (node (node (lf 1843393) (lf 1035951068658057312) (lf 1843393) (lf 1843393)) (node (lf 5436416069) (lf 8486511185782886891584) (lf 5436416069) (lf 5436416069)) (node (lf 15101321437) (lf 855775197792616456) (lf 15101321437) (lf 15101321437)) (lf 3440941))) (node (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 8486322023603420708908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 8634112170965712289876) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194637) (lf 972878684514615316) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1008906378532044854) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1130496975025029142) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 8781415882289246978086) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 1035937872303685643) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1117009263874179130) (lf 15235326147) (lf 15235326147)) (node (lf 9224371956382669815962) (lf 138003206357080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 972891881070067792) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1117024658043895920) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8043735289215570313288) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925347) (lf 999900281473581064) (lf 1925347) (lf 1925347)) (lf 3375425))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 7379472334386467536924) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 9150539933640156676168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15504007331) (lf 1071961174046523400) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 981879282807029804) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 9150666041026793046100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906726061) (lf 7674737328758622568468) (lf 15906726061) (lf 15906726061))) (node (node (lf 1243039678052057092) (lf 100064886734902) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322647) (lf 8043645207327418089526) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 104465954029606) (lf 1859795) (lf 1859795))) (node (node (lf 981870491076804746) (lf 117656804573260) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 1117012562409111610) (lf 15235375299) (lf 15235375299)) (node (lf 6241869853) (lf 1130522266879852612) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 972888582937837642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3293515) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 7822284264148849655836) (lf 3288653833) (lf 3288653833)) (node (lf 1053955576127045770) (lf 8855473093253559795784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3473789) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 6125057707475405668378) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256632915856606773254) (lf 1080963975187660854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33539064487979) (lf 8265096208204882935862) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691792317210438565960) (lf 1130496976098770982) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130743) (lf 8191246172719034187814) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 1008922871206674443) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 8486403099391829803072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338139) (lf 6493884492663606050824) (lf 6510338139) (lf 6510338139)) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1008892084881031196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344237589254090412032012) (lf 1035947767908483148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121098313) (lf 7969759128750899150860) (lf 8121098313) (lf 8121098313))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 8265096202707324796972) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400632852) (lf 1130485978969063432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 999900282681540634) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237129) (lf 136348770959418) (lf 1237129) (lf 1237129)) (node (lf 105565935550638) (lf 8855491097756464660534) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101272277) (lf 1130512369530224682) (lf 15101272277) (lf 15101272277)) (node (lf 761917) (lf 8191264189316566958122) (lf 761917) (lf 761917))) (node (node (lf 15100797085) (lf 1053959969877868630) (lf 15100797085) (lf 15100797085)) (node (lf 44535120453701) (lf 8043744292016778559552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1008928926708973726) (lf 855768600722751496) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391773))) (node (node (node (lf 4899086345) (lf 3318163) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238059478307651620) (lf 9150593952646429409308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 8634040113371674230868) (lf 14027448519) (lf 14027448519)) (node (lf 131407411765419) (lf 7969930265536739541004) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 94567328596012) (lf 1204243) (lf 1204243)) (node (lf 11946721428) (lf 8634085127377715462188) (lf 11946721428) (lf 11946721428)) (node (lf 52232775720983) (lf 792710508083281932) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 855780697229885476) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1080969472745799744) (lf 1269787) (lf 1269787)) (node (lf 17248559281) (lf 1117002666804314170) (lf 17248559281) (lf 17248559281)) (node (lf 12765570287405265141786) (lf 16845881528) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018049) (lf 118760007991384) (lf 17249018049) (lf 17249018049))) (node (node (lf 2886000675) (lf 1117015861950873696) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 9150639008433912496192) (lf 5973352521) (lf 5973352521)) (node (lf 17248821471) (lf 855777396815904776) (lf 17248821471) (lf 17248821471)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 9150359765465805717532) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 8634040106774604464200) (lf 1663051) (lf 1663051)) (node (lf 15906414757) (lf 7453376393276635529224) (lf 15906414757) (lf 15906414757))) (node (node (lf 81000834017453136398098442) (lf 3375481) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1116987273641410604) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9150566962934502342742) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 7969930269934786052116) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 954863185621057590) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 138001058578458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 936849888703545382) (lf 991349) (lf 991349))) (node (node (lf 33537051025421) (lf 123154631229516) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926090784102505085681668) (lf 1117015860944044090) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 1130525565549002822) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 7969885260326791331908) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401445) (lf 8855301932278463594524) (lf 401445) (lf 401445)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 855774098549407756) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 7583834161) (lf 8633977040986658373676) (lf 7583834161) (lf 7583834161)) (node (lf 14295916739) (lf 9150666044325327929434) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913796814) (lf 855775199000576026) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671546515) (lf 105562444922938) (lf 10671546515) (lf 10671546515)) (node (lf 1414163272303001626) (lf 8486466144289054965814) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123709622509781) (lf 138001461329958) (lf 123709622509781) (lf 123709622509781)) (node (lf 1117028512710705334) (lf 8191327237512327004198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302683) (lf 1035944471856726100) (lf 1302683) (lf 1302683)) (node (lf 118211393167559) (lf 954868679756578880) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 5534689829625983565832) (lf 6376087639) (lf 6376087639)) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 8043735265026314502172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1053965465221333068) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 104465953816588) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 963856091224653852) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 138001058430984) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363505) (lf 7674755346455666966554) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563860617) (lf 105562445021248) (lf 14563860617) (lf 14563860617)) (node (lf 105015575691422) (lf 963875879145439290) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904298930377) (lf 1130534359763107882) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056413) (lf 999900284157935664) (lf 2056413) (lf 2056413))) (node (node (lf 1286289) (lf 1117010364661170262) (lf 1286289) (lf 1286289)) (node (lf 48933703852103) (lf 8855401031261475225664) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 900799099506311300) (lf 3490145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8486484175180238897236) (lf 14966972619) (lf 14966972619)) (node (lf 9224444023324234301610) (lf 828753600833699860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 94567328743468) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 8855473077860397006892) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 119311441748167) (lf 138001461116940) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 7969876235535350530084) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 109960491532360) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 128649974612026) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 138003608961118) (lf 122610245066955) (lf 122610245066955)) (node (lf 1157561459784024256) (lf 936856486981271620) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12013838499) (lf 1080990361923141643) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 981894675969966152) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345441489) (lf 7674638242969750470664) (lf 141302345441489) (lf 141302345441489)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 900805692213379100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 8486484168583169130568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129757540286628) (lf 8781541966586139164680) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 702640716170477700) (lf 3506553) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 7896071249239915102252) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670280) (lf 9150593984532266614870) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856897071) (lf 828753600967917590) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295474325) (lf 981884783385329718) (lf 14295474325) (lf 14295474325)) (node (lf 1515703) (lf 8855337975369133785142) (lf 1515703) (lf 1515703)) (node (lf 66526426882133) (lf 1130514567479771162) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 891817190964641830) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663780156267462668) (lf 131950724382796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295802051) (lf 1080992560946430010) (lf 14295802051) (lf 14295802051)) (node (lf 14832853205) (lf 999910175803162698) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 8781560015069509140550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 32438613270563) (lf 7896107269240841109532) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336231399437) (lf 1035944469373550668) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108012517094375590) (lf 828753600296828940) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 963864884029259820) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317645164718) (lf 7674593216869081333786) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14429905047) (lf 117657073008698) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 8634058111277509328950) (lf 4362575931) (lf 4362575931)) (node (lf 123709622509769) (lf 1130517866820010022) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200477880) (lf 7969786166841337839658) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 1053947873035124800) (lf 127008023044291) (lf 127008023044291)) (node (lf 105784551419033653416149022) (lf 7305577260705321746440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 1053937981793255562) (lf 8043744272225569259548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449747535) (lf 1080990361923141708) (lf 7449747535) (lf 7449747535)) (node (lf 61030076801067) (lf 909831587729326092) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456909) (lf 1035913685262712860) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8855401020266358947884) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1130517864806744072) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 828753601907441700) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1777813) (lf 963875882702389312) (lf 1777813) (lf 1777813)) (node (lf 21475369008) (lf 1080969471201902650) (lf 21475369008) (lf 21475369008)) (node (lf 9150593986187843240136) (lf 138001461411888) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140754267504860) (lf 999903582692818992) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 15101075613) (lf 1053962168901124186) (lf 15101075613) (lf 15101075613)) (node (lf 48933166964745) (lf 8634058116775067467840) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457348688) (lf 6272640657369000624136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326251))) (node (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 819749695282135084) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8634085149367948017748) (lf 16040845519) (lf 16040845519)) (node (lf 7584194667) (lf 855780696156143636) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403111059) (lf 981879286095626284) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9150666019036560490540) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 138001461182484) (lf 135804250415303) (lf 135804250415303)) (node (lf 13651122103079349665842) (lf 828755801064947750) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1035944469373550650) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675162) (lf 138002266832970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 999907981276201030) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1080973869248512072) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1008892084880883740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 8634085142770878251080) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927719) (lf 6051198665889813790732) (lf 7449927719) (lf 7449927719))) (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8633941012189639344172) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 9150639020528540401750) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 110620845065368920025317422) (lf 999900282413105174) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 1035927978913873974) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 1035927976699068470) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 974935) (lf 7969876236634862157862) (lf 974935) (lf 974935))) (node (node (lf 86322065875085) (lf 963886877818667092) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 7822320312737077985344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832803997) (lf 1130525566756962392) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 8781650087062056714310) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 8855337961075482624028) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928820162629) (lf 1008923970718318668) (lf 59928820162629) (lf 59928820162629)) (node (lf 925799) (lf 6494019602851450667020) (lf 925799) (lf 925799))) (node (node (lf 1695903) (lf 774704907143184412) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1053936877918847020) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 9150666050922397696102) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 855777398023864346) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551422750854) (lf 126453166161978) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 8855446061760190873654) (lf 4362575901) (lf 4362575901)) (node (lf 14564384969) (lf 101166479220778) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 909831589742592042) (lf 2056427) (lf 2056427))) (node (node (lf 14966579351) (lf 1008923973335646294) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 8486457142587358347328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122610245099727) (lf 6493929528659879837704) (lf 122610245099727) (lf 122610245099727)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 8486484144393913319452) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 1117024657037197388) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535279146) (lf 7969876222341210996748) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14026940553) (lf 1080949681804935196) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 8634058105779951190060) (lf 12416491669) (lf 12416491669)) (node (lf 990909030104334484) (lf 1130493675819008012) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731607728) (lf 6494019616045590200356) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1515657) (lf 1035933476472012864) (lf 1515657) (lf 1515657)) (node (lf 12953575601) (lf 963880277192015930) (lf 12953575601) (lf 12953575601)) (node (lf 12765570287955625001034) (lf 1130517867491098672) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636552798) (lf 107764891713604) (lf 25636552798) (lf 25636552798))) (node (node (lf 15101075601) (lf 1035951066443415563) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 8634085138372831739968) (lf 44535120437257) (lf 44535120437257)) (node (lf 123710025179345) (lf 7305658325498614562824) (lf 123710025179345) (lf 123710025179345)) (lf 3457325))) (node (node (node (lf 1400971) (lf 3309935) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 8855256905078282829868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 8855473099850629562452) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194605) (lf 909831588266197012) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1080963973643714614) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1130500273559961622) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1008923970718318650) (lf 13624729795) (lf 13624729795)) (node (lf 1810525) (lf 122058542325854) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 3020201989) (lf 1117024658312331376) (lf 3020201989) (lf 3020201989)) (node (lf 119310502109321) (lf 8265096218100487585864) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859779) (lf 891817188951375880) (lf 1859779) (lf 1859779)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p32883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ec86380591ae2433414580a50f461de43db835d068e0bac09350cd8e821cfc22e84611a6a405c69950cb80b2029468d812c999303340af8cc8a18f039c07690c6a19322bc3f750c7a0fa3422862c0bf069d430e3a0873f2183020421450bf89ce322a85ec7050df206cc83f830f069d42ee69a86251b153f3e44e879691131bdc3a48fcf111142e685a875ea16f1c3c82690b58e923f3c45650b3809a0252858c89d0fa12ba62398ae8a15f1cfc3498b90a15b010c02281a4a10b119484250ab88ba11846c550a98ef2429e3d180a4a147223440c508580f61d0439f8428a0df0dc427583a895d31d045745061a0aa0a74676c02904ad1f9617587e5068d2ba627f85cc8fcb0d746a947e38cb20dc42ae841a8eff01f483741df8fca423483c906103be35023b9c0e701da41f468541dfa14635c43f29061211a0a840d9834b069e0bac18281df19d90ac63bf80a483bf34040309085035203b402c80c904ba0d441478077214e077c061844f014a1e7c3d187730ef21f8c3db82b1025a1b046b6846908ce35bc2758d6883bf1d343a58741015e038c0ef86dd1ada17243608d6f15c2169c57450a78e7e020447f86591ad542163828d0f210a066c17150a3a0c2354a84dc081212f11940615061854241fa3f2c2a100c241840f5909b03661f923bec77d014941ae44687b69a371edc44687a28efb1df43d24cd78466333a3f2c2a101aa41840f5804d00f6425c0308d7106960d3c0618351060a42448358259214a086468d8d53089e018438086f90c62119c1d8806f1a020164119828b2146335c05286c10eff1e9c158877f0fc9346e68081a91a1d33e68538d1b035a33e2853c1a90356341a852c07500ee342a851c0d1019a335a835c70520d60b8a84ccd0d035233fa835c07b034241aa3d9c89b0f65418683082a100c21c1484c8216a1430294836d06d0f15427e275812ca13b0a84030909b85ea085a3e1c87d0f854186382906121330bd41705061802e1d34150807b212e09fc8308098a12f1cfc0f982568f730d6c17a83468efb1df43dc8126a12b06a4093509385420c3a848c19d2109423e44e87bea11b1d3439f8281050a01fc14e81ed04ad422e44d8814a11322743d0508783660a5c1af834aa10b1d04841c07d0309419638286f900be01841879064a10302ac160507f83660d741a5507d8372415283dc89d0f5935c683d83211ae141ee1a383171ae141e639f807f20f121d64518874a0df1d048375079853a094a83bc2f720eb0d741a350738f321de43d78102a0e301f4837c0f7031141b644d879ea0d7012c04a50698e821cfc22f845b20cf364480b8d9aa0cb02dc05c834ea0c714ec2845061815602b41a7505f80c20a8482ec1eb042d416e18c8736910b018415081eb04311e0e3c18884a0b301247f050578e9e1c0c1cc84d8a0ab1d041a4c07d03110d1e1a480bd068d414e39f82a50d721fb605f834a8f0f1e1c3f645338a661ce2828c1f503ee1c323c2c785112d413e09b830e832705bc0c9504d8e2a1d7a81ac2d105c5175e3a485d7206a2282825c72706321ce2824c86f0f0a20164028354a08f1d8c39a5045826e142a821c1f1005d1e263c487fca0831c843af503f86aa0bbc81ec7fd0fcf22bc3f3503b8182172a81cc32505c540de2e9883f206b228c4355033895614d4818c59f022e136a817c321023a0b8a816c70f0e6540ae39285410ece40a61918738908322544204853915e214a813c0e105811e063c087eb05dd21164578844a04b0afc15b80c2a0470a74127486d8ba61286449889510d9125e24b80af09414086308901f8eaa136280ec72105d9406e3888515094a131280cc01500560e7a7f2c37f1fc9405e040846d06fe10b2809d0131c360f4470950158eca1cf2809c3e707aa3842808c473037e13fc2e2400380c60ef439483ba8003001c001800108a60f3c27483a30252403e40d900d90fa1ee2805c1b50b91402605a80bb005d07c60f781f10e19141e394850700c611b41de500780c611b41dd50058e4a170a801c6d70dc20a64800c47701853ffe07a84bc9d231bec38385089cd33a4473484e91d153ff60da85c49ff71d9c39e4ff98e461cea7fbc37b06fa3fd616e870c90bf226c42f4ff3815202dc0f04ff188d2127a7f7c0bd03c13fb602e80dd00dd3fae40a889b106d3fa60858201005d3f9e14c86b69fcb020423684248a1b143437e85068be717cc2f687569fc7142428387290b8d3f6604083791fb1171e233806307de0ddc1de45c38b8e02fc2e14fe180ba037c1fe806e9fbf06d42f28fdd88d217227edc05d08ce0fdc1de4fd988ca10927ebc74906a6228445187fe9fab0834102802e9fa7161420986791fa3157c3a488531f9f22bc44f4fcd853e094a7e5c1f3049d3f261338fc78e921f7c44388a69f8b1c2c37e81b703720c322d8c5b10ace11743ad4fc38b0a104c2b24fc18b0215827dfc75d1f7b223c7ddc8af11593ee63b2831f1f6f154c39c4c6998d231e428b8c9498d3146c2908c689f6b1c3c38d87329f670cfc1a08aa0945f28bc19e8a0c9f6312bc258802e9f170b3c7c2c33706593c767c58f850c4a3c727d7c1f30536087a7d6c5810b4a12a42af44458cfa162c2224fab9f56146c28e8ba49f572e842928bc89f532f445f0851917593e9e156867f04cd3e9623f848318a5) (ReplayFast.packedGroup 6 0x340c076817706760cac6618d811aee196420d8419001a0dcc1ba85930eb2442412150f782ea03b46814d9fa02e367a833c7b91a8136863d480a49a0f1f8c0d981b51a153416683855d1a0936666c7828f1aea439c6c24d8fa1aa351268ec0bf017a1d0439f8d1d08c6363c6d08d989a3b1cfc35a90e70da2363c22a8d8c9a271d0439f90669a171d0439f8d751b02405c2ae8d768fc706bc44590d5214a069c02b90f7220a1f8c68e8d0b1a260a3c05250698cb235da3f1c7e321ee0e8444590d50e821be439f8703036606d487f8d451b0a41a4681850f09d635dc32c855d191543d66a2828f1b091f8e88290f7035e222c86a90a5034e015c09281bd21ea35146c2828f014a1e8444e882320d21f8c6bb5069835e222c86a90a5220a069c02b90f71b0a351414780a5017e02f405b80b10e821cfc216906906f235ca689d10521ee222c0d780bf017a02dc05887410e7e335c216906906f2344a884c6811111335e44590d5035e061466b8d1c8837196420d50698f46223440c836b005a015c1e690690749441e1758216a20b43dc23091039ae2361287bd0f9017e02f405887410e7e1ad436890f708b2114c2148d92a203138c0768128a1ef43e444581af21ee34443dc8d0ea1ef02fc39f80bd0d72186c0d3805707b243fc0d981b11a0603b487b50ff836a06cc6c050fd8f7235ba87dc779107543e644581af034e02fc05e80570e7e08cc6868d57037a07040ef8cff1ac21ae487380ed0c36356c1ec845f21ef13ac094900f074d439e39f90e6a157430c6c54d99a02e36626c8d0ab1b2211646cd50f59b0206fc68150f38f3e0292878d0851aed0a261448d44a1df08ac697488b8456222c0de8d2ea1db36141488d2ea1c31894870488b911608ac67d488b845643b237bc8a311161bda876c125017a42f469750eb89c6173c2e142898512355a874c3170619368605f80bd0e7e116422e8d8f1b42439e31686b8a1cb015c01b83e500d1438e32c8d44a1c30f341d250698c360862231c46320d11f0683587c0a113003c05290890ee91f5643387d4a1bf0a6435c50cf83da433a407c88d101d207e3fd881ea1bb01ec39f827104a5436e3d080a4a1b30a6436b50d78f5a040a86ac07f1715434e5eb8358a1a3035c16050cf8e7e01fc1378254a13b07ac84e50cd80ae031c0448069218f1de43cc50b381da049a3f7c0610fdd41f614b834a848301dc120506d8d4e1c0437c874b0e9a41b268bc33d0e670aa41ac41859a2e01f439987410e0a06bc0c2819b062e0b8a836c63108ce1b5a831c33706a52e2e39f8b8a8fe3228c3f8505d907a1fec3ce4d178e660c5c6874cc980f6035c13a90b297af41dc4004b8b83e60a6c12b4b79852a085a5aac7491122228c4504b098a1e052c2824a8b814a41b403448938da21ad23c2c78510851fbe14a905c894312842ea47338fde1cfc39989410e82224c5458d1116120c945cc8b55035e06125aac74f0e7e1c0c0b181d31afa136c5c5852116f12c2639f89410e823322545c35b068d224e44982df0f1e1ccc3a6873f1a22431c6ab8d1716aa0a141548a8a91271cfc399870505ce1e3c6ab832116aa0aa41048a8a8e671cfc3998bd711262c225ebc73320fa224c1a38d6720ea049439f832517ce2f5c2d1904d1162228c3f88d010672082454f4bd78e821cfc5eb86f90e0636042d785a7179a418c5ef4cf98e0a33e21aec35d1a5141f6399870505c20b9c190907ca18f1c1484fc32105c141f63a0873f068e25946888cc9821604540c34b3191622156451885491270c843f7c7051992359a399c351066e0d1c83a81251ace1ccc167832f0fde1fcc3fc88af112a20243fe87eb1172224c1928b30966f0abc1a94b31a0821cfc3a08cad0df21c0c2d185af0b4e327c8318cb691271c6c176822906a51cce39f8741166e0d441a39075024a330c19b86f90e0641f45a4871506aa200440388951012224c45c8733209a14442d185af0a122cc283ec351068e0c946b35077912a224a3d3c7a7014941d6688877f1a0520fe451883e9fc304541714cc985c63324687478986a61e243f74e698e3e16a43af4d9f9aee11746c24d8983720d3a3bfc1b70efd345e03e87411a2d33de03e8741006200cc6778cf71a2f03c40cf81869a030b3c19748ad915e22b482647ad8f5a22743c64cf999920b8a66bcd0b0cb2345a158c2a70562077c3c782291a590ac63c787050df20a940d9834f05620c3c6968227028e333a158c2a503660d3c3c7906520f21cfc1828cd70d621ae410c86bb089e11ac23b802920fa429467c834f060a0d2c1a88d0100b235046b6828901a20ac266bc62d1a020a9c8308d6f19ae1c0c37c850f0e961cdc3a08d890d4e367c57185af15b1367e6b786491ad213ac56b4d8981b61c0c37c90610a1e1d3c3a0874b0e9a1cfc35a80c30dc2004c47b88f502c23f842d7815309b6367c7348d89098623ca830c7410e961d3439f8fdf08ee415637086b49a8f11ac061477380b235346a38773035a427a17bc1bd05ee0d3a664c0f120f91f3e44d87ce8f1f0c5c83a4779911a1e3a1aed07703be1de46648d710e9a1d2c3a0873f19f60d740d381a9035a342469d907f00fa41548488fdf01820a74015908d19c61b7469b8d27085a09743608d350cb22bca3bcc73f00e201d403b8d091a4e06e4830435d83be)) (q (ReplayFast.packedGroup 6 0x1cfc32c8b910c4a1efa0f3c1a708ee440c01a828f08de113c060807502ee015c0b880a50f46223440c87cd210a079c3128d4d042241a46bb4035834e11dc01a87d121aa077c6a247d1834e11dc234874b0e9a00d436e910308de11cc22787010df218ec12987d102e22dbc5c9c62508c634a25b7d0af17251f463cb87d119b92db61138d348f2f0a2c1488d2884a734f41138d26806b00d486a90671a8900d60d38477220611bc23980c1016a05dc38086f90c7600d4129879716da0bdc8438d4496db421c6774797886a1e5a129c73f1a9242ec6bb8253215e0d2c15d8b928f2f1cfc5b7869b16d900d60d3844f018201d40bb817102de342c3cb803505ee35141a5835b1a8100d60d38477220611bc2278ce5006a338a685c1a708ee440c237844f1a9234d401ac29100691e5e0188371086a022c3cc8797111a227440c88391a1535ce0308295018535863a08fdf1abd347e38086f90e7e347a6a7c2a320a934ee1ef84869a730a8c8734d3187ae0f4c6ca85df1b2534962e7848a9a4722c43ad4d1f85321f8a685c0570e820f4c1d190eb090d33c66a683a309c6170c2e7869509152e2e0bb80570e8234cc574847319f644042e647d180ea015c05287a3111a20640bb874106e21f446948b8b018217342e484e307460f5c1e98cdf9a72177c69b4b8b80fe1cfc12b81ed045a347a3e8c37100ae02943d1888d103205dc3a086251a9a0ea427185cd08d205b61138d5e806b01fc03a8057014a069c0bb873f0526433c17b825304ae096400f81e302da1dcc01a8d8a8ee711cc1aec0e1018500d63d0889d0eea1e7c44d879500ea015c6918cf1006a0d720b6c07500ae02943d0889d0eea1e7c44d87950ee600d41118d3519c60dc40b647738f4222743ba879f11361e5403a80571a4a337c1b8803102db05b404444638e961d3439f847b0d821b7434d8b96882318745c842f7852643720d3c1a705ee36042088d3b21fa077a208c2f70822089c6b0441182ee0a5c698834a86bb3614044841102db05b400742f7834e0d7417b80c7019e1dcc3e842f785ee069c5c5835d22060a3c0408463035601d402b87410e7e02943d1888d103235cc0ef8d0b1a9e10a46bc4d73834e118c03a81ab05ee2e2c1ae9103051e015c05287a3111a20640bb829519ae42a46bc87b91ad9347605782c886bb2e2c6c6835d019a031c06787d1052e363a1aec1a71716363488180810e821cfc060842d06f20dac143901708c606ac03a8057014a1e8c44688191ae60a5c8598d1d0c4a0d726b9c1a72206015c6858d2f21c235ca6c6cb8b1b1a033406380cf0fa2421c6c74d8d85ee069c881828f0e7e1d045c5901708c606ac03a8057014a1e8c4468d8d1b3642ca1aec35d1a59366e3e6881901021d0439f8d4f1b3610a62328428a16734cc1138d5a9b1b069c231807503560bdc881828f00ae02943d1888d0f9a206439f87411716405c0bb8cd71b1a42a639f8741202e05dc6a790a59aea0d2c6b4c35b1ad136366cd8d8ca10b05dc3dfcd2f0f7e0d2a834c2eb069d335e04087410e7e335a6cdc28f02ee015c69b8d7903ce18941a782eb0421335e23280e519ae10b26a7c05707a602043a0873f0b5e0e8c1b5842a85ef069c17b90d51a8a1dce84381de85ef0bdc3b9829d052634166978cfd844e355a3b9c2f70ee62e2a3dfc35b1a591dce3a0873f0102341217bc73f0e822e2c80b81a708c606ac03a80571a9e349c6a282910ee61efc85482f68ee72e2c04087410e7e366a17bc7b702ee0d3c175877319fa0bdc6a04d9b818210a26c7cce9210a357a3dfc08102ee1cfc06280cd018e033c3df8257003e030c2328d5f21ba33ca6c2c0310119341612b802d08552e2e2ae8b8b1aee0a8414b8cdc9717069c2ae8d9b171635241478463035601d402b8d05014a03346ae8d6fa10e35da682c55d035605dc02b87a3111a1edc6bb834f06960bac6b78d051a692e2e2ae8b8a99bb337469a4b8b8e7e01fc5c54d6f844e35ac1ad8d5c9ab311c48614d4d88a2015c1b883d3074934c61ad8d6e9a0b0c148598d049a3b015c22f90a91a3933a606680c719d1347602b8819074a0f3469882271ab133761138d5c97172e2c12b8d3503da088c69241a7834e33741528d8099bb360483f8d6e99af008406141a78e821cfc0d3855d1aee0a9483f8d6a911711ac38086f90e7e0a941a786b9060a18da3f1c6370d71069e0408471085105de39f80bd017e06bc0bb80cd018e033c0d38d0d19ba3464842889319ad069e0d981b51b02353405e80bf111605dc06680cf034e352c3f190c3036a06cc0d887410df21cfc3818d031b0a35dc32c8d1d0a1242fc6be4d1d836602fc0bb80cf034e35e468e8d749a9b222c0d98d8e9a971cfc35a90e71ab61b446c64d1d81560fd468ac5f10931069e0da81b3036205dc06780c7111643540d387e31a8a341e38186f90742143c3a0873f1b02340c6c28d7919de13ac842906919151f8e0da81b302ee033c06387d19b0235e4677855d21e11efe6a68ce51a9615748428d48834f06cc0bb80cf019a02fc05e873f0d6a35e43688d5682ef222c0d780bf017a1d0439f87e302ee345480b90e719ad05de3f190f9035e222c86a90a5034e02fc05e80571a0e06c40d981b51b32347405287a1113a1efc3e888231aea439c87b873f0e8235d480b8d451b0a) (ReplayFast.packedGroup 6 0x113c1b584311a96440c22e837501ca030c34e89d688630dac2278295074211641ba8cd7057a36421bad0c31b250dae227845308ae11446898d392155079e0f38375210e0dac31d4375a10e0dd40f38463052a0184153803502ee106c6a582f79af2440c0728cd705ee030a20dcd7908ce35d21bad08703ce118c14a90d5006a01d40bb805706ea106c15e8d7886eb079c231829521aa00d403a817700ae0dd420dd0f5014a1e8444e88231a8a35e48818cd7065635da1bac46b1af1079e84381e685ef0bdc6bb43739a7235d20f3c1e708c60a54030803502ee1d0407080c300f602046778d77086a262a0f3d08703cd0cae1b8841a83cf1a640f3863b08e635d20f3c69908c643542ad90f5006a01d402b87410e7e02943d0889d1046330c6a28d752206405c2398d771b0219640f38b8508320dcc1ba832b06521d64218843311111a662ad8463006a01d40bb805707a61dcc0d4863b2206340c2378d7706e2079c412888d10321a623b9c46321aa156c87a803500ea015c05287730f4222744118d81220611bc6bb837103cd1dce1e9855b08c600d403a817700ae02943d1888d1032440c3b986998d32359a3b9c5a307421d0437c873f0e06143c68184eb19161a6c1d34699852a018417c8b79043a00a430d813f09c60e9a31dc1ab1b01156e6b380af08c60a54030836305921a9c10c81eb04623482231d08721dd0bde3a0873f00fe438c4eb42bd8e7e0a644494291913a208a108c2bd0185079e20d84151a8a10d417b8cee834f33bc17b8d4482db015c2314035834e00d406680cf0846421c6b04035834e00d40b6855b054241840ef416d84220dac0d3403584221d040d380351fbe05b469b403583ce1d040d38177006a173438286f9052e0d2c1a7835b209d079e148868f03ce1d0439f8d751b3e18ea148c211034e00d4881836b0ab60a443a08fde8ab7069c211821183ce00d410886992206115c3b981df1aae0a2c2ad477384220a54843803503ce084434c910308ae36642ad469988f605dc3a5874d0e7e0a8c69c86b51aea0d2c6b486e08423079c3a081a702ee00d42e684e30422440c22b863b210e1e5c8598ae90d321dcc0d4822719f51dce22b807500ae02943d1888d0f6e089c5c5469980ea059c84c8cff01da1f94865463ba1da156e0f381a70e8205dc01a85cd09c601d402b8d7515d2340c07681a90823029468d81288423069c01a821108f63414148c74b0e9a1cfc152905484231d040bb85cd0e7e347c14c8063202e1dcc35c807b0766421c6778d77086a0fac4b741e7834e00d40f38211052210440ef842288c701a400383a288230e843a081a702ee17242e686f90e961d3439f870305461ad437085df0a16222c1198d56852308440f38035034e01d402b87410822440c23082910f2e206444687a3014a05c47ef86f907421c0431d874b0e9a34dc36e862516dd108e3a08422882308441d08035034e1d0420882a508473f7c6bc44118e021be439f87e28423079c3a081a702ee00d42e485cf0b9a138c03a805708a60f4c10890d50822440c0ef8d451aae0a3c360848b107620f444687fb10321ea41d380a502e2118a208c2a3084508461e9845303ce1d040d38177006a17242e785cd09c601d402b869922061e5c2ad8171014a0844208455b8df20e84380863b1726156a34cc3d300ae108c1528d0483cf069c1b58035218635bc02b8035034e1d040bb85cd09c617242e781e7052a0f4c211910308a601d439f83710746205440c889b111a20dc3d1848b090e104c34c80a502e225043cfc0e11ae5108e229873f0d6a1ae435d861b0845079e0d381e706d71d047ef90871af10a4623083a10e8205dc2e684e30b92015c148836b06e21e7c85d8d31074d1e7e3a0873f010210b2311d06501850a46230874102ee173427185c900ae0e8c1d483d70c4a337a0f3c3a1006a347c88181e70c4a421c69741e780ae00d40d3874102ee173427185c90b9e0e8468f910307a6079c20884610df21c0431d80750522156e23090af08470e9c7f5848a882311841d087410e7e1e8c446881907460e9c1b584232175079e1e983a1006a347c88184610df21c0431d8741034e05dc2e485cf0b9a138c03a805706e20e8c40a88191136223441b87a30916079c148c171014a0a1c148908483cf1aec34a8b6e806b069c2398477006a35d40f38d5b03be089c69941e782ee03040d38473214a00d60d3847708d200d46bc81e71abe077c1138d3683cf05dc06081a708d200d46bc834b06b635b201ac1a708ee440c2378469089e168c03a80570e961d3439f83d3006a0a3c0f386dd0822077c6bb8cc31aae156c32c86c1172e05c419480a50f3e1e8c44d888d106e20642448d4d0866188c85c4411834e11dc234874b0e9a079c36e9103006a0a3c2378473089e01d402b87010df21cfc31d8cdd0cb20844052817116de1a545cb42118f46223440c879f113620dc1e980570e820dc46a683a30c4a138c69485c30d8234920f3c1a708de079c1088d770f7235aa108c211034e11dc881803508e61cfc32c84110e021be43184211834e11bc6b7844f00ea069c23b9103006a0a3c02b8171014a1e8c44688190f3e226c41b83d30e820dc467841e7834e00d423780c102ee079c1088d7706960d6c6b54211834e11dc37c84730e0218ec88180c102ee))) (q (q (ReplayFast.packedGroup 6 0x1272679c467077933c613c809899df0a5c070835f0581330e06b8cc299db0b441704ce980620f7c2208ce580d2338e863808a99bf40f41a94cdd8ce2236a66dc68319b317f43084cd785320b02129c05f04a53356021809699a71b54369875699a30a3c8534ccf8582030424c4ccd81c2126424d86d30be5332e2f281e0998701346614cc788ae2082662c04b012d330e13a809896df07045b74b978d6e1ad45c9c6030ce12e461b683a297171a8c0614b8580aa0e7a5bcc58f0e910c1e23b889c86030c1c180870c96df0a948004b6d8bfa19c2574c47307752a2e15e8174945f03ac081496f8882022a457c467077522ae3ff8352801f04a4806800e9153119c24c48a7815a02ac1a548a5a1921efa451c377073d228609487b30f55227e2618104913b0a9435b47c182521f040ba489b83660d1244ac47506ee0ef2449c1a101aa025a446c8070e91222e23a80c29113035404c488781b20262440c749100e0d521bec37d06f61c3213dc04d04f6026243fc1ab104121f63b1873c8623038c24c430986121bfc18845078a0e142243bc1191fd121ce0678d3a90e3116c837486f80e64332434cfab1f51219e0398d8480d3015c034417380ea05ca046c073011902460398090848701dc121417580ea05d21d2c05b074902260398088882f01e420b43a380b60e8a1d4c05b07510e9e02d83a6825b0164096412980b204a2095c0590255105603c8414883301e420c408b80e6022a047c073011d1116240844489971c4426544c98e221322263c711098d091e03b8246898b1c44262424580ee0912432cfb3145d216e19e8fa6908f225442347eb912a1faa3e6c8a30f9920b6451882c8fb7228c3ed47c791461f1a3bbc88d0eed1ebe44687ae9043226c879477191361dc2404c89b1041201e40488068ff320243fc47e190121f823e5c8090f952146438886e909f21c442d484990e22122421c871108520ce43888328f9321c43e4483d910e21da418c887106120a645788728ff71fec44048238ff621a240cc7fb10a120563fd883c90271fec409480d90ce21fa3f2c87d10c91f8e43e884e8eeb22743ba47df913a20323a4c8ab0e911f4645487488f9b22843a447bf913e1d223dec8a70e911dee4528748801f1dec00747778eee003a3bac775001d1dc63b8800e8f7303b402c90948f6f01845bc45338e4a14ca3d4c07f204510960408424813b01ec04e409980f6026210bc061042d109e040842688570204215466d8e7e19b210fc061043d086e030821a8433018410c421d80c2087212bc07f04ad093e03f824e84a301fc12847a580fe3f2a12ac07f04a915de3a085768ce31cfc33845798e8215e22bdc7410af515d63a08574877b018c1de413f80be04fa04bc07b012d025603d8094813701ec04d466f8e7e19ba339c73f0ce519ae39f866a80df0174037418380fa060a0c0c07d0301061e03e81868afb1d042be43bf80c60efa1e0c06307810eee03183ba8f471c8c82347a186fe401a3cbc0471fd91e3e0308fae8eff00d466d4773806a33623acc03519a91a7601a8cd28d3300d4666463b806a332a311c035198d156e01a8cc488c718240174433910e1f7a218c53d085b1c9439a442985be39ca1e1c0630785108e0da85cc883717242e584b30af50dd6071849a86e71d4c1b4435da10e05da195c5a915a10bde0a182e285eb1fec41442bd91361ef20bbcd67006a05da144c035199d094e0d880c283bf04c407f41898766142a0c2c07f1f9905de0af8cd0829b0a7c35c412780ba011c03740a58f4a0292062c14d0625019e0728469018500d60339087006a03140c28066806b019c062817705420d3c17a8cf90069031603381770e821cfc0938081018a1dfc0c4802b085a030485e41859ab2077a01ac067024e05dc150834f05ea00d46874127806a06142318067018a049c14e82a5057a35c4129865916d9049e3bf90bd00cd031623180351a1a089c6844067806a05dc3a0873f1a2201f40c4802b00ce10ac6bb4067806a41d4688874100fa05dc0c480e7003a00a403380c5030a01e417b8d2f21aa3514144865922060a8c1958127035a360423b8fdf06e9049e02b812701490cae227845906e5049e02b87a3111a1edc883812685ef019c67e42bd9aba34f432c8d6283cf124437040c582ee42446744067806a06140bb80570e821cfc0628d1120ea440c03e818919ee00ac0338077051e19646bb9017085a35d4227846508de0af46bc8d8107a606b4545406780ce0a4c6a240c5806a05dc3a08299018a0af46888d7900fa062400e835d006a41d46888cf700ae113c238847708ea35dc6c08d7506e2079a15ec03502ee031c0678cf3212234620f3c3d309d601a41d181a7a1161e2a062c46b0579019e01a81770e821cfc6888d4500fa33b40c4403582ee079c06280cd019e00d40338ce91abe01ec21882a508d641fc3114067a10e00d60f380cd1aae01d401a81e70142069c2149103019e05dc877829500c20bdc20d80c71af2335c6bb832b104a223440c84231a0e0dc46c0805700ce0e8c0a584e51af9069e0f380cd1aae079c06381a68853079c066842908d60af46ab442983ce033c6bc436b810210a20f3c23303ce0dac3c78d528863077c1158d2886eb1d2c3a6873f1a9d0dae6ab81e7806a05dc3a0873f054e118c030829503ce) (ReplayFast.packedGroup 6 0x35cc4d6837513be147c03c807313220e7c23e83791cc6221c7d04ef580f201cc7188ef50c3241be027906986f20e7a6b0c43f13ea01e403b81fd0c2635842fe876713d6258419e865f0ec61a4c4f74d618e6a1bec309437592fa35cc4d68d57087e27d403a80790eca35845eb89d30e820dd43ab50678e12185a832c8430fa10dd64be8d73135a355c03c80751ac22f5c4e98e73087e27d43b280730cea26441c6844b105e210480d8689138a16e468385f508ca0dd2814c7650ead358621f89f50eca35cc4d68d570e2235644e98e730e82216441e884f087e27d43b2807900ee41944f78d5f205227ac33a86871ac21f42832c43f13ea1d946ad4d5990b220f421f89f51ab20e2c2b29064a053216441e807900ee357c72b89ea9ab3160c42b8841087e40a44fa4d57887e27d43a9857f1ab2277c6ab8857132221041c69029a03610b44e24d598afe1d4c21f89f500f201cc8338d5911b2264423e838d088e20bc41a88410f96406c69e89c512c21c9481450678afe01e403988591062264423e838d088d419630886fb0e6935ce03a807900e640f44e990610eaa15fc2cd899113be11f42b18859106211242238679071635ca830d03d13a6136c2558d6f138a213c38f85af116e1d7a82ac5810ba940f62cb84ad09b5395e39f87569b3f0e2c22289909af335044c84d6f80ea01e425184ad0956274c4e285af0acd10fe21f89909abf19dc6cf482d8aca1d5a21fcd5f112221d42b287f1087e1d1c6b7456580f201dc33a86890d0a395c4f7443f9abe224442a843f13be355c41690770aca1c3c03c80731fd61dec225838b1af21d5c3b68961066e24f2810c20905cd35e603a80790e061d0426f89d317ae26b221fcd5f112221d442a882d0aca35e44d68589200e40841c58991087e19e46b9443f87161624803807900e6112430885f7087d408e19082e8a04326442b28d5f112220b442a8d79135a1624803807900e6112c33c868113d623ec2fe8fcb8412184a6bcc07500f201cc6a28d790ac6274c2cb84df07160e644be899108fa111a6afcd5f12fa1c547e589df0a4a40b232fc67b0f7e20a432f5017826e1cb42874fed8e5a0c326afc7151abe3fb2803c07900ee19d43448685132227bc4f58d411b1a367a7f6cfcb13be159438a902d0a42146c4d689c51fd30e647efc4ab09b93f2e2b289911f963fa47f69001135a163c7ef81d311b140061cc84e09fdb1c546af4fdf9fd2264438781dd1fbe25843e4833f0fa219d47f5c6790cfa27ac4f7873f1b313fa62bf859d1aae236442e87cb1fbf01d403981dd032a0cfc4b04fcb8e2a25f47e5902c9f9b1c1c309861100aa0dec1cf4fcb8aca1444291851d135a27142cd8fb38956136a7d7c2d105c935c641487d88acb15946b88fab935a39ce2c789909ae3159409087c591b2164c4c84565820201d40398e730e8a15940cb8fae8de31cb409b830c8acb1f148648e730e8a01d403b86f113a601e44298d710ac939ce73981151cff35dc46c4e738de2274c080870f00ea01e403987bf0fa2214c3e48bd7032e39fa6cdc3411f5d1bc63788e730d1227ba378cd9b0de2277c2ca87411f561d5c3b68961067e3ebe08a88d89f571c3c3df90c91adf35bc49e4fa98b4615da739cd9b0e1e01e403b8fa70f7e20a47394fa78d1a35866b088fa9cff236409089ac9ce7367c34289ea9caf27ac6cfc6930cbd366e33a86f113be16543a08d9313de36663b487569b2719f44c84d918bfa19aa6b7c07500ee0cc2378c1010de204744d6852100f201cc6b788910fe220b441f84c70dea36443a284491321364603a8077066535be08e8d6f1359363e2ff86109b1b20a44154d759aea274c25184b3098e271441f85a91b1721ac2e94d898e5a04dc29a85089b0b0e6481046f18de204744d64d7d822e23622b1c5a70ac535e603a8079094612b42b289d29aef0cec49e4d7580ea01e45eb84a710ae35a642084c68de3040429087151ad220fc43a84c709961bc44c8843f871601e403b8481087e27bc33086891ae733644f54d718dea0cce199893c9adf14846b6c715205935ae14e834a9ad322448164d678ed61d5a6b1c6010bfe00ba69ec58d1a7934d641487be84230ad41084bd78b0634d20eacbd706a9071e0ea81c70185358619c893c9abf14448164d5d82420b9a6adc6890ead355e03a80790afe16542cd8d569ab301d403c859f0b32355e4e98d351359353e2bf87569a9b0aec3704d4b8bfa184a6a4c1ed04a1350603c80731a8135162c589909a8312042244d3d80ea01cc19f81949a7741dc8164d3988d212540614d378eda1d5a69ac4a70ac934ce14e8d889a6301e422e88209a5f01ec06a80c29a530ddc1f883ba9a4f013c04b4ccb81c6332a692cfcf102d04b602c84eb10e2403c0964d218c0619aa68fc037079a0e940d380689a373b2473f818d1cad346614c86d108d61aca689c5bf096615d2687c1b701ee0602686c6030d69342e07d81809a133fec80a81e09a0f12cc2ca85b90ae9341607881af03360602574c37709fe2ba25b6c68516d918ae0c0908301fa15d22f7c5ef0ead182e0e085ca88c7182c2314627805603cc07a83c30c4e18ac3864d0380f6069267fc59f0ead33f61c183810e19224e025889299f70df41cf46d583461b5467cc3670ead1b560d187570be61b541648cf78182)) (q (ReplayFast.packedGroup 6 0x3e9e05980a7058935a66b4877a9e8741942624ec58162008c09f81491cfe3bd44a3807b00fa07740a0893b1d8a398a77ac7250a821d9c39c4ec58a4a14844988fe912693ac62d389389cff02c405983451ce701ec03e81411ccf3b04727818d1cf1398e73e8ec5031a395272fc29b03e6086272bc0e11b3e07ac3db872b052a0b041af82d105c605041864d9f852a36326cdc04f0131365633d869b0f9a22c46b74d938cf608ec3df90c9065936360f582189b0f17842e54d7d81ca12726bcc0e106c60b026bbc0ed082135d675a84371d6135ce08c82e89adf1c743ae4d6181c2357e0d980c29ab303846abc1b50185351623a83c09a830a4c1378d3d83da093a456c8ad111d27be02f89ee9a633ed419e8b5499eb0cf41568fd693eb2cc42b049ef80c614323fdc0310faf10d404542478aba10520b8c7fb0fad003614b82c08013117432c828f019610d404587950f9e202420b8419001200346988171048d27ae14b834c913f010444f49df80fe0a7406149d38542085a4e2c59903491eb61f184c300d21eb4082441180b210424d6c055005d2646302897d8e561c324b0c0af015a1ad249ec4610c3a0e92490c1b701ee04fa265c46d099523ee2978537073d09e613c82cb81ae0262161c2cb015a0b0a46cc23b0d263d0243ccfb51f7a1d7a42cc7470f89215e2a990148f8b12943e2482f8baa20ae42888b68f8b144c73484c7108222ca2b3c3251fc115963b383230e79158e2cd8d36887f1d8c39b4431896615da1bac0f10301065e1ba88d91aee065a199c6930eb9065e0cb833310f1065e2b1819706671f242b3837511b201d40398194832f159c19989ad0e22065c2b187d0832f22dc21f89f50f8a20ac4ef81970ec6364c4f74197832e10fc4fa84310ac920b637f9038905722dc3e287450fee10fc4fa80750eca0c9439c893d0e4e340449047c5887e27d4417843f13ea15042b2ce6913890cce21f89f50a9a0ccc2b28197132219e44f585fd07321842199c5670ac61f443fb83328acf0dd43e243338ac601d403b86e90665158e73f83758ac6277c2ce843f13ea1d94415819706ea274c03a807908621cd44e286f9095216bc2b3882d10b1158e415837513a610fc4fa807500f201dc2c0856310ae21644208831107a23ec4d684a712c225f43b189ef1abe27ac2fe8d9f0c2125f621f89f5032e10c439a89c50df6144c308838b0989258633a86891af227ba47dc82b0b3e0484830487b89b2211e383861090570dd44e9843f13ea20ac417c55313bd20ae288843f13ea01d403c85810b4e158c42b88551082211c43585d30a9a15542a089ad12fa2714253901b0e3e0f1c2764375822a10fc4fa83751056277c2c489ad0a9a40f2415c375087e27d44158faa86eb16643a0843f13ea0dd44f784498ec6356a1bac5990e8211241ba8756889319d4224882f1af2277a417c675087e27d403c80770d0a27ac6af883d105626b43888fa70f7920ae2a2903c889320ac414856486eb10fc4fa807500ee1d943b389df12c2264433e8d411056432449e8331866e0cc2139c6830ead065e21f89f500f201dc4be827302020dd40cb87510e961d943b189df13de120c22489ad0b12147c6ba882f10d620fc43a84c71abe12944f589c50bfa1c947fa8616905f10fc4fa81970eca277c22489ad0b1225f428f876313de120c2ec44cb86fe0ef2224c97d087e27d40cb876513be1d8c4f784830ea60dd426c84ad095635bc4e989c510aa16042d385191b15065e139810112fa01d403c807310f6277c265857f1aae26b42cf8597132223644e9847d0ac6216442e88310f9611243a2819689970dd421f89f5099626b426c86fd0e69132e26588fb12fa20bc4e987410d1a1d5a265c87b13be0dd426589ad09b21c0c3ab8d45200d132e67a887b13be25f4388882f099616244e987bd0e8220b641e882c99eb366c139487b90f623ec67a8341067a23640eb896090f725f469e83750d1a1d5c43d870309b226b267ac43f13ea1cd44be8d3d06ea1bf437c8cf50eae13642b289ad107a1c4473987bc9a7b166c6ab89ac99eb1a044c8487b9aae10fc4fa8765105e274c41ac7410ead20be03a80791ab22f5a265cd57087e27d433a867b0cfe132a223c7630ead0dd61398991088e0dd42c98d7c8cc31a243704375871601cc03c899104e6111c330844b106a1f2c26b8375087e27d441787570df21cd2417c43f13ea1d943b389df12c234f46be466189ae10fc4fa86750cfa19e4265c9ef13d61d8c72b4447932209cc029838b020225f403c8073135a0e7c6ab858f06f20dd42658447089611f47f589de899701d403c882f10562104429901b09962f5c4e2851f13a6341c4ef437580f201cc33a85651b1a112a139c97d1ae626b41ba89df0b12401c139897d1ae626b41ba89df0a3e355c21f89f500e619848378cf50eae1d8c4f78483092e399a330c97d1ae626b41ba89df0a3e355c21f89f500f236543ab89910ec611f424b8fa084e725f46b989ad04e60e344c8427392fa35cc4d6837513be198428f8d57087e27d403980771b0e397c7a182730eae1d8c4f78483092e3e52330c97d1ae626b41ba89df11f6147c2c48d570e22401c6b086611dea398c3084661887e27d403c80770bee1c042fe875713d61d9c3b1867b0cc225844f7887b0fc2216a731c05512fa) (q (ReplayFast.packedGroup 6 0x39d23c0c1d10fee1e0445d890d0b66234c2c0870f059e399e040807f1ccd24360e888bb119a1624290871b06721c3c75f88c89177074446047818fee0ce4387858d0f0222ec83289110e9216cc3e5891902de16340cac90d010e065245dc7f7064222ea762c6710ce61a0c35b4995859e346a45dc71b0b1a173c19c870f010201fc46a87cd112240b44ca8b6d11752656167858d1a3522ee0c5807b00fa40fc2d988bb132a38aa46ac68111a91e063fb83211cfe1e02492c6a10db11e06040807f16da14842c6818b06721c3c03d807d124a3ed444887cd0cea19ec3c0876b0eae3b1475e82631c552496040807f16da0ce43879065124a1d2411d87e10c92190c49489230d1217ec30981fd04d624c6043890c91cb0ce438788970fa23ed483247f78642239449887f69ca714fc28447f791e6394c45f871b11e60cec2c890a50e1e23bc84887cd1122164419d871b213240b40b785170fee23d2852c70f0a4240b444887cd212b42444774e538e36075c47c8e53094e42542cc88f69ca714842c4808100f640b44488897107e214426285d911de11042178e5292632394190807b00fa16cc47b90a5215224c405980b100fa05bc1a78ec0a15316cc47b82cf0e1e167c45f88ef067605bc8489075a0ea1d22852c5870b0222fc0eb88f8926324c445f50998e1e398a84ac08100fa128c253857b11ed398e7318748a123020403f867916da23fa843c5930b0e262a2b0c07b00fe1a342b050858a861362716c07b00fe0aec716507f8eaa0a02803c07b00fa3fd62cf8931824206920c4cfb50c9a144428d85211262190c49b8935127e12ac39481889fd7020403f867b16da2502765c59b0a5e3eca4cac08713293b162bf83390e1e249445d871b0b2e165481f89951d7f1a0473acd3b0ef538fe03d807f1c7e063473a4e4b84c2096c7254e81816a02c4040807d1fea172c2bc4e2f9c5e09747734e7f816602c41a78176917722ec46d48d5810201fc33d88d48b67020403e85970b6539ce11d8e6b88263cfa2d9c4ad0af5097e2d980b301623b1412f834f004602c409f81491dea39cc47145b384be3b1473f8023016204fc05983451d02052473588e306760b3c05880a701023afc3fc832f02de16cc4ed4ebf80fa22e475f89db02de3b0275fc08100fa12cc2be85a3208139ae05880a70a8239aa740c023016204fc053892d0a820524735cf7b0eca0782716c68b05011fd641e87f49a6b02cc05382c88ca708ec146cd350cb9097e1468ec51cfe097c32988c1059e1c3c716864911bd38b62bf808100fe38b445f8e679a362db446d4e59a16a1d72716c75500f601fc15d82809a370ce46c94653816202cc1a7865299bb1ef43c186c691ab2db44ca48bb82de275a3fbc08111ee341c47c47f38e120b9a3c0c78113f219fc47f47818cee19ec48046538282052403d807d1ccd097e1468ec51cfe097c4608909067615fc38788810eaa01ec03f906511ca1586104828284bf0a342bf87550e1e3b1473f812500f601fc167871b0ac2231c19b82ef0fd21fac3f887cd10023e2c1a982a704be0a0445f456181623b1473f8023027e029c04087810ac216ce68381e0851b052c0588023027e3fd476280b302820a344698561069e02c4011813f1fea3ecc03d85b303ba268c740818d1cb116ce03e8ecb03ba268a2b0ce7f123204947f5895885e31fc43f4428d8162008c09f81411f663b1473f80b300fa23541a2828d118205bc0a48ec0851b401c092865302de161c19d871b059e020403d807100fe01f468d832f1cd63afc71687f30fee00e43f5884f1fd60bc44a988bb028e0a3425385231b8e1584063806908b616cc85046538e360b3c387808100fe233446384a70b060cdc17787e90fe21bdc3e68f8b0bee19d43298cdca00f1c6c1678125210d23560ee88d49cc71fe468048d58162008c09f81411f663b1473f812500f601f40a488d520fe401c73147818e360b3c0b7833b024a1e0246ac8c111aa2334290871b059e421a83fc0b1004604fc7d981250e360b3c842907f11a9421616790850e362334290908785de40b43c38898a10b1c6c167907f867605bc3c0c32f0f021fca83ac7f9065d4196040807f0cf62db449250618b4642da80dc5a70ac13fd6040807d096615ea7c3c03110cf01a486388669d8b39fc01180b1027e049403d807d02960524762901b20c23e1c3a98ff4a0c302c405981d10689268e4d1852113a140fe4d8852113c53e1e0e88f86a03701ec03e87551feb05040d24f87810205dc819807f022a0b8c3ab81d30e121664338901b1fd63fd44a789591f0e25927f5c3371fd5406e0408911123a243448c89250a423e1e2098f86a00f2444290891c9feb254c290895c9fd71c6c167903e9d8b008c058814b027e40cc73f80b3010201ec03e81d1028205241a281a50ea615fc7bd899b137225b438883371c9e3d8c1aa843b111939fe73f88c3022a008c0588e7f1186052c09f9033126a05240e9893b00f601f40d287550ea6166449989391d8a0b8a7bdc7250e713b16040807f0dfe1c2439c8671128e250429084131ef539fe4838023016204fc09281491cfe3bd44a3871b1d8a14440a2902d111e1f9c166c2ef059a0b8a7d5c0b5016602c4040807f00fa1d443a587530ed61db44a1841b172e24ec2bc866f127225042d386931f05) (ReplayFast.packedGroup 6 0x37e2889c0bb016e018c7cd85cb0e52433231cc639222644241ec815d07da0f1405d80a900c612647cc463987b244241e280bb0152018c88c46358c721bec31a511989323a1a88bcf73222b0f347b75113a2120f141ec9110a1970f14865511180c6432c7b9510980c601741e89109221f0fac6fb510d8e5241d2885c7150eb544261f5847d218644242928998a2130f4402e8063220f058c709510589c6172a881c5710b91440629a839ea1ff02ec01090f4a1fb0dc420a4d77835235da87cc02100220e7a87bc5970ead43d63418426a1e7439c6fb50f180c601741e88db6a1df16242ea50ed8d121842875c5812171439e1e983df1ed93496692808a863b1c9c18e8262a1c7129426250e18e4e0c6484c4d1f86da347a86ec06300c201741e783e91bbd433605d80b700c6017c2e590cd0b914356031805f0956142a867c9ab041e243a48dc91b041e2772686c6371a1a18e2861c3252186433c02f80630a1a01847bf8f771d3e3c4c274873b0e461c9c4e1820f1225433e05d80b700c6017c2e585c90e4a4336259850aa19702ec05484989f3f188430f8f9ea18f3ddc3128f82a1870c9486180b7017615042e580b9218e0d347b450c784c61bfc0ab9038a18702e405b806100be0c243938263069542fe82090bb86a642ce40388b8a15f167c1cf50ab8b321d5a772c22704463b92854c68d0412429683382e0a133018402f82d1061d42463468618a0eb018c03090698bf618da0b6c79110360f4c0b646698cce19a4318506586da0f241d1480f88a210bc20a838f101e209281fd0090779401623a83bc9feb02bc05686b89f570de42124f3da0a2085a3d3c059035a1e9a36fc5711fc91b6e36d87510dbd380e175834f1c053ce6069806e8ccb11c43328387084d3bd6396870c9d8b0c5c81a49df8366277a3e2c5890f8911361a0844c9ccf17ec3084e5d8c26184402a9068889b1a0404387bd10621132728c72d0a09393e16a811305cd157e2c085a70abd38ae1ca839b005d35c62a3903c9727013c04e4989810201fc5c9490d9bb63c241e68f0a920f3bdc78686591e29236e31f89f690931c8c131c7670e6d06562b08189832a098c4a381890fef19244a14533873210220c4c321032a098c4a3870f120e3eac4738feb1cfe097c05980b1010201fc3fb893b031214cc44887cd0682230c1a78b6d0d123d8c49989410eae104c2cc89388fef0654059832111ce02c403d81d7118624cc043834f1c9d14ce2c48581126a16cc49c4263832a0c843b381dd0e6e02d405987250e461e046839005126e24fc48689410d721a6c7c14195864214cc3b6819504c6154c39c8d0711fe193c05a80b301621c8c47e86b9069e1a6c7b5426386421db40eb80b3016201fc1318d7111b608ec3fb426386421db413180b5016201f4424855902de154c39c8d070b9a3b1c4c4823b0b5e271a4c4c07f00fa3af2424c3210eda212411d89891ae33edc683c0b50166020403f86fb0e463b124c4c08100fa275c2ca857b0dfa3eda424c0b3016201fc3fbc34f1e71065629981d7032a0c8448288e3010201fc4cd80870fee08ec42447f780f601fc7204533832a14cc19087f70b66276c482807b00fa26247fa88e29313266c03d807d010e05bc71549318b121c444ca47f7832a14cc48287f7016a029c24e8ebf13f608ec46a89e91372162438883391262262468382a71f91341e3b589bd8d121b624c4c76b064202cc05886d11a0d24c6190868903fa244630988e58e120b82468c2651c811fde19081950a66241446a89b9067227a4040807f11ca1fdc4ff876b16da1a244fd86e104760a9c4688267044a3bda468c5890e223f1a2fbc6110c3217dc0fe865d1ae2099a3fbc99b010201fc24087f710932db44fd47f784763cf2299c1d11262212419087670fee16cc299891111a11fde42483210fee3bd446847f79262212419087f71dea244605a80b100fa26f42e289108fef0c8403d8027002640ac3c088f5133e1fdc4ba8989010e0e341cf8e509263212419080b5014e01ec01380130b4624c42d9902b0f02248c47a89c111a2267c3fb839f093226244ba8087071a11f472e493190920c847338ef51261399e77a89bc9a0f0d3c1b449318b4e2702491c08100fa16642bc491d8e461cda424c4e3064202d405980b1109217141a7890d1ed124561b89088922305bc763490d8b5216bc4e848e58166230601282169093138c3b383210f021cda3fbc7670aaa1ce23c0c0b50162020403e86fd0b9615f22b1c70b05c5098e29c8f7a832b0c84040807d0e1e1fdc19c878103a2098c83288c1123a158c4888591032a24642ca8d070af215ec48a85a309461bf438387190a2e23943df88491f7613b43ad83a10c3a1a3c3188922832b24442c8906506721c3c0b787490f9606522b1c5b3123205bc03d807d126238aa131ce7f06421fdc3c081d11cce16cc486903f04c6158c4e842638e1e01ec03f807d0b0e05bc16783391d7a38ac1319074a07f1fdc0e88e67121a0b3c19c870f0cea40fc2c3816f20e940fe3c08e670b6607744e8490d8b66234c190808100fe23245b6890d11b5399e3fb81d11cce1c3c81f9091132a26162c98984a1230b3c2c8870f1a3540fe3c081dd010201fc5b689e29ccf233446482cf0e1e163c7334ebf810201fc5b6490d8476104c79d48bb8b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a405b80a900ba007400885cf0bca27bc70e81ad08be13ac11187bb03a6208c46785b70ab2060c6e5818d012e36b268acdab00ba057468a83d11bf136ae1ec815c9a2b0f1405d80a91a2a017401a8101044f017c0b24223835a13ac094415d844e05740318223078a02ec05483eb1a2a3dca113c03500be088c02e810102c9088e0ae80630446058c7ac816302ba0fb40318061044e3c92666cfd9114340f41cf45e987ca0fac7c6422380c6017434e83c50176058c6668e0282bb018c02e80351bee0574031805d220e017403183c50042004411184bf09860e7c704422380ba018c08080b7003a088c2f48dab114237246d9c19d0305228602e80630202088c2f48dab0152004404b805d00c6017c6e180e9035204a43da907b211e17a46d580bb031604140ba8041007e38246e98fab1c1e157470a80a904f60174031869d017602dc0d187570bce17222f4c05d00c6017c6e180e90bd237240d488a11b6517a605b801d0691088e288806300be40f44ce850d0b4616e486189a50a4a26da0aec03500ba018c02f8dc3078a138c1118e1102ba384c27383db1c2a17a47044db38072063408245e9820202ec05b8dbd21f105760ae854704460f140108011073e36e2111c15d00ba018c02f8dc30bca17c470a84e71c25057602e80631bee017c6e1910709ce146428e90c313cd00d6031805d044600d42f48db31b6a05746db4db38bd200d4031805d1b6536e6031805d1b5f36bc70483dd1c2136d602e83cb02ba36d26d9d1131bed36c603180610e5218da6d7c3d1223917a61f285e88edb099404645e987b200d411180631eda057474145458b6e208c3dd4035844600d42f483d900ba0f140108011073e135405d80a900be36bc87884eb1b72126447d85450c9a27322f4c0630bd21db4743806300ba0fac6db476d8eda0574111478584763e2a2f7c06300be1c1c37d850e8bd3088c1e290cb0bd2018c02e869d0bdd1db61e2802100221db41cf45ef9e5a17ba3b6c05d0446018c26a8db307b239ea320c70b0dfe143a111c3c5017602a401080110eda190411187851b620e7c2cd84989b63018c02e89a1934237dc1f18f6c93430f5c1e48df48f0b088c3b683c500c6017473e8dfb1eea3ddc1e68f7084471db42bf80350b4627bc6dd85950b363a1419283170f0a088c2d789a0844700d42d189ef0eda15fc6dd85950b360f140108011073e3a146d88325062e1e1416f806100ba12942638843112e261c4cc838d1c1a3c7c1118eee930f1c648164785933a26ec4e68913130e129c7da838d0f0a1312742c3251e4e267429189cc9b77432c3204db180c601746dd8e89079a3a12320c64102aa36c23b6ce8b07b23a2c03180610eda0fb4792476d8eda3a2c0318e8f1eb30fb47ad4e8f844e3a2e031805d1d1637dc1ea8dfa9d170554031805d1d1d1db6031805d0eda3a2c747cdb707aa36ea745c76d07b2018c1f68e889b63018c6d88e8b1d120fa47434e8b87ae0f4c7474db180c601748848db68edb0d741e280bb015205543208cd3093e3cb42f9464180c6437432083d707a63df2320cf7507d23dca31cc3e507da3e3a2f1c3d900c6017480940359d160f646d886411d16018c01a85e307d205547b945e380c605547ba40358c721904745876d0bc600d41e285db0eae3cb605d80a90d12126a793c51d0a2a26da778c2351f151db60318f2c8bc7018c3b687691de20f6479385e31e5b0fb47cd4f2780c63bcc7ac83e91eb53bc60308ef107a60f5c1138f2f0bc63cb2778c06300c2089c79385e31de13a2e320806300ba3a2c80950dd80c601746fb8dfb079e37e2745c6390c823a2c05483c50176126c86e85db0bc6356a888c68b0ead437605d80b700c6017c38186f90e82142c2e64f778042004426b839e9d1701740318e1507aa3872320c6391b6201743208e8b0bbe05746fe4ef3817202a41644e8b9b6218e43208e8b078a017477983c702ba151c87c8df49de7190402e91191b613a2e32090dd1b61190631c8db11d160f341ef838b00c63bcc2ef86409de7018c8884e8b8c7236c41e280631d16177c0ae854721f2439c7b74e8b80c60f64320c15d1eed18e67798e8b0c7236c41ec90c300ba19040ae9113879637d2320c9e7078a13543208556a223057488b4ef39de63a2c31c90c313ce01744d285232222444c1e58e0ca2270f1487c511187b23a2a86ec06300ba05746fb46418c824482745c6391b624374779847b2186279c031805d134a148c8888e8b1de14446031805d02ba443a86ec6392186279c6d883c51de6269429190dd02ba444286ed0c313ce444c32089dc9de704746d84e8b9c263dd416f82231d153bc603180611e4a43747914e8b9de60fa47784e0387d60fb47cc4db180c601746d88db71c060fac7434e038c7236c402e80631b6e3a2c05d80b707da3a242ef90c313ce19044ee910d0b9536c61ec8db09b7b40f42e64db19c0601740308db11b7a18e488f8621224344344ee511f80ba17842f291099b760f3c6dc4e0380ba36f402f8daf1b6618e40b18dbb079e13a46dc85e5137d18e61e280bb015201742e791090c72380c24c8db89c07173c701511d8796382a88dc5fb0c25435638386fb0a15380e31c90cb2212430c05c80b700ba446c70d85250a3e14644db89cd21aa1cb4701892aa2370174884911982ba) (ReplayFast.packedGroup 6 0x3cf28edc0af0b95476608a82e69f7f3efc81651d7896a3f528eac4770b89474e1578a9097bf47445ef4cdd82020b9a435c2ad067a33722e9c86b1162174a8e8c3211fc1473e25a870ca39b41ec40b51cb863240d28e4c11f041a0b9a8e3cbc7067a2b4281bc38d08fa147c81b8db88ba71c7c2d485d2a38b15542b251c39112013c0d251c189021b1a8dfce2b0c2146f6349912aa3770c7c39d51b9873618528dbc58f18a146d615490be9a471f3469151b388de109a8d6c5fb235946c61518216a35f17ec30a51ad87664502890c719224146ae21a86c6a3531a2488d51a78d1218628d1cc45234545ae1c6916a90db21b48164acba34e1a0433c8acaa34f30e433d8ab4911322240d24fc3894e3f0a8d2c017005a0e7a8d1d1a30b16160461951a3986a1614636497d8bf625f28d0cbeb0b162ffa80dc4a720352b9e57386790cf62aea573cc4f0d022b9a8cfc643233d2b7e56f87cca33f1934600519d8556099a5a0cb410a3e2c628cdcbbd0a4a2e7a842cb270a462c4a5fdc46f0b9514662528f428a2b14548428bfb0a3114568ce919b0a2946766318c7b0a3a2ffa8cdc5170a46302a64bc3bb0c6914566118515192d14666358519180d46663878e74a32f02dc2e485eea32b017403180a9017612742035193815200ba681c07d1a05464606080af0589463e1498250a31b1efc4298fc299570de42134abf957e19e433d867715812b7e56f8cab0cf62b8256fc6770cfe2b7a8c5d18b0cf219ec561518b95ea1a0462e51898b3e045c2a584e0a30f16a45e350bba1761d728c2c6370c66460e23a83baa3031a4c32d86eb0eb9316e2aa8ff895e70e1c3084abf957e316c3408af2a2ff0de42154abf8cfa19fc55f517d852a1b628bdd17b0b0a1604629517b994e162c62551798e56181c38651778b5e169c64b5175a2ea329c2c38a66a2eb16042c68a629f1b0f9c1f083d51f191286250902c900b1a2473347c98f9220128b9d1731496162c53351738b261634629517186aa42cc820516f85523f5a707c68b1c1d455e6e486da903b129c2528c8e8eb7203440e45d38eb6455c2e9516d8d361c743ad516b894e3d0a622c5830b1e1624622516988e21b5a8b3c5550e7945962d4875aa2c7163c3de516185821b6a8afc68f22a5436686c86e0a2bb42ec89550dfa1be1b828adc72b061d10b62a0842c9e871c447a151598e5a04dc284515788f61a3c36b5155809a02728a9c2a70db5454688d86350db63a0c3f7514f81ca0b02523c4910dad20ce7e3826a8897021c3e888330895290e523914f1486162c528514f8b1a164c61a4a478b1e16242c88a46a29b013404b514b94aa164c61e5149854e09fa8a3c019012d451623284710db9450e2328426a2831ca4318513f86fe11b4213513d880601242054a598a2e296289dc71f217144e605f834ca26f1c5469d5135806a25fa4a4c035129144ce1498256a26312d4017512fa1a640b2896c1371eb544ae390875ca253070c0615127870e0de430841f983f207b430951258a42148c60f51238a42148c61051218a2e39d288fc8510bb1445e2fd91169087210c264511d808e0a1288cc0e50591445e3918630a227169c2d48c6097f7146c2928bfaa213129c2af5107896e1c32881c1330a1d43e62d78c90a1df32dc2d38cac9e3b169c78e401f803e02e412b48ad915a40b2415c5a90a2639a441590ee83ab07547da50f1835e030a707c2bb1c1d437614f86da92e300d44b850cb87ea18d2842c51f0a42144c6094f2d835e0782725c7151ce911362c9844c90f31c8443c4e2f80823cb20b6c0cf02d9203e1b7880e8edb392c717412d835a04b2313c4750c4d0d8e070836283270cec0c9403b80761db231cc3d90c7125be065896e9ac30a5c6b04d87836a361a0f3c76903cd33a60658ce890e3016c438486f806221ba765c59b210938262288e089bef06ec6fb4dad837636b22f1cecb0bc51e063928780999706d46654d4b8d12352a678c0d919e106e63a09083037205da85ec0b900be018485e81769b231a146c85013822a3b1279cc0431e711e9614d87a49f37005c00c82510182109a694c47309e234a27bbc1eb042d3db67e3826889b314c426c4f5b8a7e14327acc29504393cb6261810686c70d8c0f04f2783d6086a792c7090c6d3c7e2fe86850c253bbe385830e9d4b036404d4e8f83821722745c337067628a2744c5830b22163c5224e878b36136a742c72d0e560efa741c72b0bf618c2614c6490c7e30a2701ce03202539f606e82c89c070f647014cd581a6335273dc4ad0aed064e2c381929c3b1c341be8e158c0e00ba708c377115d383e3b586dc9c130dbc21784149bef11bc8814dd38ec6372e19287369b930b0434582c89b8b16746e1c76922211ac60de834c8d5f1abc06086b09a2b01d407681a9211126760ae89a50a3626720aec5210a2e26fa01ac0bb0152017c1e2815d006a34546e183d707a63a9424c8d15006a05741e28dc307ae017c1e98ea51e5a017431185f29b87017c02e83d51b8936f60ce80969b7704a43da907b020d36e62c184a7098936de3ad8fbd205900d601a8d1582c634526dac6a10c6936b62b881829b5720fc26240359b5600d22f1c05f00c6143405d80b7207a172201ac03507aa057201ac15d006a178a411c0b9016e0d3201ac3c5017602a401a815d0932)) (q (ReplayFast.packedGroup 6 0x475e8eb9144a2d7468c6298c2318f6329c340916aa3af495c8eb5037a06e2aca909c8eb1a2e25228ffc75f2082484a41cc48b020641ec41c51ef8d1e19b28c9c71f23fd434609b904f1fda363e150821897f72fec2bd401f9b1e434400f868923de499c927804d040a01ec8379193013149ae15286b8a4d311cc1de5267803e336a932cf55046638120bcc179036203fa931c8b9100e1cca92ac4eb1aed47be92a804d23de434400f8805110e026406b8ff50db5496e288850d0a29495600f8689249f185c889c70923b1440e37d87072206444a8f7cd8f21a2007c34485fd0c2e01348f79196a4170cdc1aa51ef813202bc21251978bfa1a246c8867103da493a6c7c01f0d12363a8b0c3371a0145161688ef4a2530ce468050d1a1a21c2410491d89c270f2c7095113a012465c017506f8b3241ba868c689003e482a837c4bb02fa3b947dfd1b30af53b962cc92170aee109c0be90089ceb451486044cd961e2c4c2908b1883df1b8488986d8803f1a2400f911b03de1da4104923521a107be0f7825901aa366a0f7c01f0d12446c027807b03de495426683971b3602a4102923285973f5485782ca899b41bc0f79255003e17ec344911b040a3b945b69235009e3ce41cf83771c062aac5488aa7155e2a945598a850e2214842c486790e2a0cdc73a41ef803e17ec344911b009e01ec28891610b3e0e5c26a84cd24aa48d46cd80a9015602bc06b86db0dc21a3c350874b195622240b381ef005e42bc0be870d12fa1c4c7df8aa3151e2bac8c58ae322f62a0419b86e683df00a40f7834923de44a492d5255a4aa007a930c72b05ae1c3292ac68924a3082488d5161803e17ec344911b0aae1ca48b0827501ae0b0435482950c65458600f85570e5217ec6d886892236013c03d8209040a404c91a83470db605dc35482170c6e0ddc27790af0e19434637090d921a10b2e08782e2803f007c12c804f0596007c12c807b009e48d48b0860d040a49548379250a4ab48d4027807b0b3e0e5c0908d9b111202a405780d7005e1b6c0be8ff5084a4952928cee516da494436d525da4ba2f128b0c6890c26492c2fe80a9017202ec35c9160a30f00cc0344f9f8d0209b2797d187174e3e7c797525f86ee42ba92ecb0b17c22d644988be69dcb1a2412a924f1b2108b61168dd11dca3b5a92dc4ad242d49662928b5ca4a70c3c07c870c803f013c00f82cb24a5443e1e8910ea4af1cb48835253803e48d4027807b0d121b6c370875324a641bc1bc84711b3619947d580a90c2604847ea817d1111495634485fd0ce207e492752538d12007c91a86db009e01ec475924b040a183492792519fea0262927c671249b1a94127524b8c261c242ff860105ce4926087802ea4832aac2908aa6a15f0b4c16a802e9c971c3c72542d785ae42ba908c0610172484291ac04f110d147e5598aeb0a3e2b3a6f5caeb0b4e2b8a116c22d1bd544a62e184ad02f5444e2358498a15f0b640174db788d2126200fc209003d318e151821888f3414c0bb43bf8e2a3efa0bdc5c30b3215ec0bd85cb08ee11a436d41178e2a36da00fc04f00f6352c00f906f06f232ac05d81168127444c631401f809e42bc049807b0d12007c13f82b52482167c1cb903306ba334c30987070c0236641df8479006a48d223cc02f225211e42e1924782fa15ea00fcd4b003e013c03d9241248b0e5c08bc1172487393c17382d3005d49060278689247f0e7c91ec5ff0c2548ee5cc869b172908b611682211bb542be3448fcb247609fc36786130e0217fc8578756a4771a2414f81f904ad48e639684b705b21c3291bc2091a9548d64bd864312fd48ce2cf8fb1005e044426d4d998b3a3662636d1a318da2f82918c1a503860d22917c2090509413e396904ea45b0454174522ba02e155a5a0cb411655466e8cd8bad178a147c5f0519ba336148c2908ba4a4271c745a24c6da44e484a631cc630b5e31b26f5ceff1dca37aa914c1a30ead489e5ed85a717c148963f588b2a447167481440f381e603d43864b358e2a2cd2910c7230c6d487e0da85caa43b073c894521b83660d2a906d20d1dfe08ac6f552199852309c3218c2ea42f16642ba4fcb8bfa1a1c7e552158c86277280ec2cf041e4072909cbb917b62f1481b8bac871b11f41c6521180be02dc1a58308a41f12ec2bb520d845208cc6ed48bb8e1e145c45d438d871a147c7ca520b8412185a904c59d1a6d481e19e90b898cf319c2918517181d319e601851d18cd48165cf851d1775480e7dd912aa4031ca431948eb806a23aa8ffc71d193547f61bb83bea3f712442054b358e3e1c8459a51f9a1661d728fbc7230eca153c39a51f5a3ea160c2c28c3ca3eb31cc2c78c4aa3e717e432e46e78b4e1c8482088b1217221543738fc0a31b16148c651f18e521c3470ac6051c2945e68bc802ea3df1ca470e48ad8e2a22b289bce69226e22ca8f6c51b0a422b128dac33d236947ae1d98402a3d31f6c3ff515d896a2642598c5890b4e406c598904093eb1a4c8ae47e5814a1f942db44a98e3e12a42d789f50ebd20be417875ea3cf1d8c82dc72720b5479619e916ea08f1c9429e9046a3c714f439d4c8d8b4e16a4646432b8b4e0caa8f0c1170a9a136a8c3c5a7230d3d7634982ad1eb9222e031888a908b21143df51df99fa0f0a8eec5090a1611cc2e44f3d8546) (q (ReplayFast.packedGroup 6 0x48524d2c68b0ed60aec36c498d8b1e438a0aec9dd006a25e490289a5221a17ec876815d137e0e2c4c68d6d0b1e4266448883f21c52796395909893bb277490389e513cd481e2fd806300c248824f2c64913c927764f2863f13b9481632489e523df1a248f0c3991ccd473e271899d136e144c4f3416d88a605b229cc7250a7109963418264a343167c8f0403b819200ea08bc595022d464e2cc920e84071a34101516b8e4e3ee22fbc67b0bed1df602c877c8dab036436a403787be00dc0344d7780ea35da15cc3b30a7e102a159c2b90566030a29cc5390e6945061578fd6a24b014c1cf5113827e0b541714d4781c6351a743c5471d0d356614c8d58a20f16342ea50dfa1be1b5a842d1251806149463b5075a0ea330433e8c5ca0eb19dc33c8c5e9c2702f405f86b48c7318e47098e0c9fc304ec1874f9b85ae495a79bc13722b21c2c7f64f2f8dfa1bfc07f40d381a60262774c5ff072e1842726d23f0c3138c6396850a9bd71c548c94b4183820d2a266d1a10b12163c5f842b58e5618da00fc4cd1681003600f800d04120ad26c5c39d2489080e30082030c250ad634482830c2607e42fe82b49af712d41c442cd8e5a473a15ac283050a0ad412b42cb841a0b2a0e3c1eb209d00369408689001a14441668805223601540e382050242136c68186fd20ea3ec20e3c2cd001a14440e881c71af614520e3c8050d12446c02a8d99073e42f48368177004e0ddc0e38347054a3a0a6bdc7290d12446c102880500aa17ec1cf8fcd076e14148a086370a161a9c35481bf0b92085c3a08bb785a22642166c00d0a224a0434482cd02423ecc26d87031b322edc89a803512f2146c4b94ccf92e200d42908978859b003494081d1003e333c0e9919b0a3e0cf408a9013034a2d040b387211a2e1ffc40087fd0fe21fac7dd8d0123fe44ac2d1868f059a496c2658d9124750b3609281490599333e0e9919f001931b611d82668d33190c5d34359a40a145c2918ba0822f16e4218400d8d12045c0e8801f1b320d640bb88a7001a049c158c6990562156a1acc6891b321c043094117822e07441ac8bb78d124a040908d03176e12bc6364bb789be1c1c5db4c6d873a491410282cb02c648ca5dbc4af09be185c2588fd4895f0e5c25784de86b325244759135006a0cf40ea901312150996350866c82f71bbc3af41798d0219ec5db4117822e0744940801f0d12352c0bc880502f6446a12dc729220d05ee10685fb226a462c77090191f9a39741cf802702f638c43a092170b463cdc12d82d105b60d1c7b3425b92fa38741a3925d0e2635ec903417b9dc22a3c5678aeb15462acc5618deb0e220cdc23e92170f9a168c6c5417982f6352c08b91352502074400f86890c2218647e687090df617fc300820d1c9a05e4946857b00fa00ba0bcc2651dd231b4718833d210a043c0d28179055203dc1ac91dd0ffa464c7dd916a82f7007c0e881171a963ba489a92810d12462c770901904b63f34797820d0c1a0e7c1bb8e310e82485c2bd85a303763cdc7cd833d199e05ec8a2926323fd333e2d182a720f2333c3cb90bf0b96380c8a28b189f372f9c5e28be516b245b4388833921693cde2ab8265228a0b6c1a3925d1aca4792797d23d2521096e80c808106f2109c1cf8fd520f2014c7cd82e902c6096a774ca8f159e2bac5518af515e21c442c483370e3a1a6c3ae88b123161f32771c23523dd3b867708c7b0b1630f2770c5890b1e314a468cf3311a23b8208bc01f25023cbc6a58ee9040a08340e88d6d1132201c9098f371dc61c2c16a82dd1a06045c0d24ee3822a099479781d105c6057c809834724c9045e0d783491dc6168c0bd81170b7e1a3c18886da9e6f1a2472e85ff1c993ba634491130c253b8e1a48fd50972485a726c42b084e4a348044e47810249ca718c115246109960b18fe084c31d04949425b84b63cdc72682611dd1096e718825b04ca391a718ce3104ba3b8a949c2d71de94a2e23485caa50716242c58bae9e5f4a040e8801f0d124a0c0069079251e4a2c0bb875719a6440c79786cf100a446c8a8901906ee3f52797d27b21024a4c8818fcd251e41e46b68715111e22647dd88071e5e00ac1a492170b461d7a949c11503493cbe1de9291041a08147ea839f20de18442e48f2ea207029c05982c09e5f08146cf8797041a0a9c88185571c060d5c7978ba4a523184c30c870923920e7a945c68925154a3e05480b905814a36087817d03494a2e21385ff1cb9480631a92010f41483e0be920e9deb12cc77a4c97a402325a83cc0c120f139469158e50a5074a04941528985260a6433652878bfa1a2488d86a1250b350433652838bfa1cfc34487570d9e39746c852818b3a1d4c344928103de038c37052818b3a07443a98689199e49fe86c9026a4fb3fd40f749258d1224928cfd19f0a42148c93ac6431839420605e90809a9749d46a5400d914e0032667c0e5199d49ee7fa8cd6a4f31a243095079815e0b02158d0790562097431d496f807a25ba12ac1ed04a949de11d8fc8a4eb1a242fe8e5d232d49ce1bc802ea4e30c849165259a4b22d842918b74a4b3148492c526f841e31d2936c0e90251007e0e8801ea4cf1c148e850378db2123c9354deb95862b8c5678deb206d493e1c28424a2d71d7c7349177191d4216575833d22d5133684285250999) (ReplayFast.packedGroup 6 0x3d5c4f185a713ad390e6a18e7f1d7e02d405980b1010201ec03f807d12821cf43a887530eca1d8c140841b12761ad44a188e70af23ac47ae4d43a5de24bc9778ebf12ca2424167856111d219ec11d8339129e020403d807f1a86390c79f832d0872229239ec0a700261cf2977c07b00fe06243468280925b251c496801b016202d405380b311823afc4fd807f25de27dc1078ef90476158448252ef814e006c05880b50166230475f86350d1e4bbc35a4f258dfe3c92977c92d0e42251c96991f912d91cf60378555064a1cf23c0c08100fa1bf43c085950af54bb639380a7002601bc2aa91ba9e831a6c7a052e3a5c626e2975c0b301620d441a552e99d8a0c5c16881430619485e0598025043e02c41a78ddc9a1b02d40598d0c90e306a407684eb242e21c2973c75105014b9648089f90476250a971c5b313b54b864e792df896615f26efce170c3e377a96ec6ff05c1111e3458446a5b70434099853502c9256e33c85930f9923164ad858d11894b6652a858914cd287e2c58593143d4b5e14180d7012d47e68fc920aa5ab0d042c687cc913b11c444e52d39c5a0622968c1dd0aad4b3e07481ad02514b361d7850aa59715c47fe412b81d204aa964d08b10951d6e3ad83a6834f069c91f52c781b24b16232849aa587173c24e52c1a116202a692c0cb247e10d46924037819e00da4cec99d13994afe23a840aa57b124c37052bb8d521b6295cc7210676396295bc6030cd93fe67fc8f590db1452619b8f8b06a608d48a452b5866e3f5a959c40f1a4107d60fa82e0a56313c43d04c6d867231b27c8c64f082610ac7c852af80960272956c2d305c14aae16192518d1a4942954c68d0c253e6e7cd802e9ab311dc6ac4f298966493a791d2290d1a366a002cf231e523c0c0028e3aa08b1cb482250f78e8243da953c5a72215034e02180d29b1312ac6c452a5859e0cb2132c60304c94a8e2cf84de89b312ac26c52a18d4234826a3c07f053e351a94fcf610c423c1a85ac29f04ad196e33b929f107a196c8c086e521694a7e45a87bd0dc61d7294ec46707811e263c48f8aa53744ac7cbd0b31a2d3cae38885910f993c867cb8f210c3a3caa7cbc6210c3e3e5a460c8c101854a6615286b485f7087410c82fb20a14a5e0188088a52b03b409452918bfa1a14948529381da05d2948d28900cd4a362378faaa50315640c14e1187de38421d2c37108b20e9293fc03100d132ae2328caaa443204c3ce4fdd8d1a18420dfc1bf1fb9478e0f9829b042d459e236837f078544de168831500a20b8a68ec2991a3a3f9a3adc75b0d3d415634292209ff30a8c10e4ac18b4a415255bd26505ae413a549c451091114e63b2853894ef1c948f148ef8a3644da476d0af152600ba29ec8ed11de459c53b853d158619243268ac1154a46a44028205041a0e5471590af1527042c171453d94ee459c29e872310923fe439b8a930ea21d8c56082c30c960abc5528f490bf6399c488905f07e218da53bca77158219241928ac294ef459c53b86f90e461ca45618ab70c9a2a94402868907320e2c55a808f0afe16243ab8769157529de8b3853d11da23bc1928ac30c9a2a948d488050d120e64102838b1c562ad41908ac314ee49fc55d85210b123ed4448883f21c6131455b84a3076614fc099850aa4ff12440f3876924fd459e55e86430c8a18fc5618aa5158242c619288358ec6459a29ec83515860c643939273158233b429e863f157920d63218649157a2b048d4853d8e5614f455b90b1158249cc561864d154a2014344838b07322ad4047857f0b12160c55d8ab90ed220d2939c319087d42c639582d111da23bc324864b15862a9418c82050e6e1d443a58e6712fa40d407a8e2a8a7b1cac8588ac306321cec39b853d0ec62a943258ac0a4cb18141db8636a16349943218649157a42c45605265826e0c5c168904f0e5a23b447782f50f9e07ac0858119005e12d40e3864d076e2a9429f850a838f0c5c16881c7048142c618b872b05a223b4477864d154a20148d483951faa04c4187830d042a486a84cc11d0a9613721c3c7070aee15ec1c391b2a12f1d042cc84469c8f11bc2124da1867e0d52430c70b0dfe1422413c5b702ea423c43047d58c0618ca3e7c3152069117619d87cc85eb0c54676424580aa391a120c31721a1023e28b90991ad90236032920c801306bc03e80e3212d001e1b8845900b601e40d48da121b60bd48588fcf082a09040b7808e800b1964145845d086a002412e8007000a105c12187d5104d002621a825d0cb20a2c068845d001202343ca87cf101209140b78418a4c706b4273926ca4bb117c832525b88a613a4832524580fe0a6c061523f88b20dc41d14ce587c610dc672523d81ee36b23d6c0330f5948ee1b08756a4670364232809700321092910c5fd0cd939ee2cb8e7aa42f206c8068128a42b42cc905521382ba25ac8618725241f16a44aa44058b12438c20285d8a40f018c02f89131eb6242a902cf6b0c4a3d82870c40f0cd5279e01a8972880b0e2c23d8404937705742d485a71375277601a89bf8b5225ca4bcc39921d912862c485210941246e78584eb1e2505760ae89e721c227740ae89e71ba648144ee815d13ce00d44bc9047137e430c05c80b700c6018402f8723069a246c78b84eb1d3148160ae89e7006a47144bc415d82ba)))) (q (q (ReplayFast.packedGroup 6 0x4b82193c23f13f6001405283291d02266c33c859911c627a44dc85890e22020403e8327094612942be89cf09e20e341d989f722da22c43e692d5067e241439e896c864f27a44dc85890e220e8405a80b1133619e427685cb09e20e341d989f70e3a17e434d916d116221d437b87cd0cba0c9c4a3438d933626e44f480a7004e004c4c0839f11520e32276c5890e22020403e857d124612cc47189cf128e144c38f833b108a13b2194c9fb13d226e438880b50162020403e89db0b92169c253899b08263b444a3808100fe3f4c20983291e8d08fe00280b5004e008c0098025047e40fc1e185f7864a29da11fc005016a009c39185e90776150411f45e98aaa1c8c11fc3250e75029600280b5004e029429c83bb23ee0f0a052c0a5047e158448281dd12da0cf44cd85e900fe09944fd8679128e08ec2fb89db082602cc058808100fe0d2c79f45f7810201f42d98595022e15e44dc89cf0b461c4489d45e98b1e161497145cd8e82133e2ca875688731a1c4c4423f83ba02cc058834b1d7e25b44a3833713f627fc04680b50166020403d807d0d6a1a4c6c18f891cb63b3411f88b10f9a10e44cd423f8d2601f419987610e3e15744e7811713b508f60b78ec2814b001405a802700260094011903f014a3afc3b484910d12437a0b5c6ff0e1218c2046c6771d7e27ea042c67f19e9006e11d8788800f0f642f44005800a001c042801b011a1c9c05980a700f601fc939831905924b9c39b408d80361c9c04280b50166029c040807f004a0b0493983190e6e02343a88219172e3a0a00dc325003602c405a80a7016623040428081004601f40b5823d0e6e1c946838781027e173435c822b1e263a5c7868ead1e163c5430e8870847b02cc0538763059202320b5c723087e3432042c31d032901c6115823304623b52003c9470ac20094059823d043200141158ebf13f601c40b5800703ae27a4118823300fe241433d823b06720c543e78d3f02423a0c4dc8589010908f6002822b1d7e27ec038816b00fe08f4716890504760c5477b423d814a1cac834416b80ae02d405980b10036029c040807b00fe01f4460825f06423c3471b8ead1e163bdc74b80c7006211641b8823f047a3452038cebf13f600141158057016a02cc058801b014e020403d807100fe01f40b588c1128e097c1a28ef91d5e38e478c8e991e2e08fc11e80c7006206a40768459122910a611d894682d7404c0034169816602c41a54007928e238c75f89fb000a08c4119822b0166009419d80070432085c741868f02d205ac482867b047631b43ec90c910521974379832c82d702d40598e2d0d6905a62b080b3014e01fc03e82c1120a08ec76f8f331d760b7c71f40858d1e3afc4fd808513fe1ef43c191c11335021671692771209001e471800500ae02cc058807b00e201f4003816b085211641b884cf047a08fc0b48321068a38e475780c700620212267c07b00fe01f47548e331da6063416f8e6c8853020403d807d1db638f475a818d085105ae03d807d1c763acc76c818d05be39c20b4c655000a001c03d807d07b205a471a8e2719c205bc71c89db06b616cc4b689b90b224ad20b4c37108b2196411f823b047a015c038807d018e00c40428eb91d563a9c433864f010201f421a8d751d6e183415a8d18810b05a40b59088800f015c040807b00e201fc03e8f0d1c6e3ab47858ef7018e00c40b4816b08b20dc411e823f2111001605a80b300fe009475f8007099e086400291e713f627dc4a38561120a08ec35c87c2800b133c0428007014a1c9c7dc92ed063a02d40598ebf0d6600940598219016a029c24e800513e2258c4f08993055e12046f74005800a17dc6f047dd927208ec4eb400580fe1f0c0408f2100f601f430f861d000a3aca3e1c7c30c3e187477d47c39e8a188477e45f78c42385a042c4cf000e1f748f380a701660a9c00384cf0fba021426789f71d7e27ec34480250166086405a807f0ed638b44a38905067208ec3e190df0d3641642fb47dd8166029c164831d0149133e00380b3014e17ec74182b511b622f40038e830bf60ad446d82a711b23afc05980a700fe1a2440291a90d9e0e2c0fe856105820c7418a82d113f624144a382e30cf608ec63681010c761f743ab897d108215fc26784a3099226e246dc8d911b6158475f807f23ce27ec4a389050476378c154896d062a379246dcebf016a02cc35a48d99d7e02d405988d90d6a4bb4395880520b219843b5896d25d64ba246cc8d9235202cc053856105820c6c72b48d98166029c45ec561058902162b082c0800f001c2b080848f8737a43108dd68e7b38b48e280a591b627fa042c0b3014e06541604007800e02cc058834e800f3afc040807b00e201fc03e873d11b222f44fd825f128e37fc6e38de71b5238046f68dc1047a08ec11f80c908b20dc40d480ed000e029484484130f8602140ba48d98e7a3afc05a80b311b21ae447c88fd0ec626f247cc0b31d7e02d435c8025043e23e46ef48fd816602d435c89f113da1a4c70348d99d7e02d4059911711b21a2435a48f98c42485a46cc5fb0e4618dc7bb911a8e7b24b46a18e430e7a39fc75f80b5016602c4040807b00fe009403e87510ea61d943b1828108361ad42bc9117043e278c46c88f911fa3c7447b49e380fe4b944f88f4113f1236603f82ad11b2) (ReplayFast.packedGroup 6 0x11dc35a48c981a21b142454171851e090c0b8869e918f0fcc26c48c382be388a27bce231c42387c84e8e2489df13dc277870c91830b5c7f64135826a059209ec13d0e5a142245fc36d127922f60638f86917710bc5494871819e0fa42458867a1f601a2422d05d09111f5639186a10fa9210e00583a2844b210c11582251ba1210e76b82311bb51fde7ac91e304c91f763ee8da7045236923eec22b046638d23ecc225045637523e8c71d23f11f0e2e48e81018501c63e880710f861f440388dce8fa308bc11882251bb11f0e1148dcc8cab1a0c94486a50db1171619f8337142d157e19e833f140d13b606e84d9809201ba135c3dd1f3108fe2b4928c814b081478f40058abe1364135892f067a0014052870f1fd60aa411f8fd684d7029c05984d90abe0964160800504d61f643448ebf014a156405883390b8a25944b1867b100a19341c5834b047e252c3ee84ed03ce0e642538f43062e1f0a2e2c55f04b20014052870f055208fc04692b48abf17142af86550cf2158429e46559d7e1f422afc4d90caa3afc2af87d18ac223fa32ac3370ac223a22afc4d9016602c41a580a504d60014326823f0e1e1efc86488530f9a22c426c87d90e2a19540b787d1094e1fdc4a788c70826074c2af895c8fef0014052823f0e1e1f343ff920a8fa31c3c3e687ff24161f7232ac6550fa21f764b1894b23de254a3e8c08100fa0cc43ae86591d9119567e18bd7129e0cc432c875c89b309ac75f80a5000a1c3c71681890f02404c08e865509b223fc45f88e711e614f40b784a70cf2463226cc26b1c5a06248098781023a136432a87d9014a001438787d10cf61f7449f88c3100a24cc1c5841308951f461358e2d0312404c3c0811d09b2195408087d91d7e0294002870f0fee27b42538805011a1f441c588428fbb08ec1358e2d0312404c18d80a5010201fc03e8f3b1d7a104c0b788c88fb3190c00247c38a2202d405885c91e6e20a239ec3ef0c2113b6497870f132a242211fc559047e401c27643278e1e3f5a135c0a5000a3afc135856111761f0c46f870f20260744460426b9d7e02942ac80b30162029c040807d0ac204743c088bd058e0d1419387d90fba1cf4135853d117e104c0b78ec88e7b1cf447447dd8b3e340a193cebf000a19244fc426b810201fc11d88cd1cd6265a052c0a50b660c9c05285b3000a1934321897723de2752052c561014908fe2bf84d9022a340a052c0a7016608fc002808d014a1954160826a814b1c3c08a901303a6211448c80a511ee268c698895884d708fc0468005010201f426c886710e2234413587dd11a52346040807d0fba23da438c07d12b2254c4a78117108e255a135c86709b20234002808100fa09ac3eec59520c215e2135c98b010e09aa1d0c3171f5d09ae49c84d9000a1c3c3de84330f7e432403d807f1d7e1f747c5826b123207f41d04867847e02c405381e087430c5c468423f811a08fc00281950ed6404c32a83a109b21c3c3e688b10e2a1d7434789bc87430654809865509b20bd40fe87810202023400282a711aa236443388f711e621c41d088f491b3404c49a893910e20e8449b48d59d7e404c4eb89b110e20e844e34867800a1c3c93b423f800a08fc002870f1d7e158443388bd0c922302466c23b00fe0ab479a48c1936a265c4b48943125227e4480858f066e0b3c6c948bd8ac23afc03d807f062e404c45d899711be4b9448080871c8122ee324800490cf158475f8abf000a06543c082f52026040443888670caa0e8432489b487431c3c25285171ad216441d046558caa230c19c88be90e30b443a084b312fa071a433c0050c92272a423c7191175211603d807d138920a641485170a422702414c99f0a3626a23fbc07f136209944d747d98fee00123e1c90125ca1bcc4cb47818f9e065239ec8c712ca25644a7892f04761bce040807b00fe01f40438e451c52104c0b789408cab0d0419d85c58ac2239a276d08711a6161446444d989b216444c244d9919a0e862c788c8871b0e644238eca864f001411fc64913b1063e1cc84d8814b02944c78581131502962c2858b13a1023646a9094800b029411f89e9016a02c4040807b00fa0c9c2d989db0b02266c046859f11c613b44fd8679082600144e785c50b4a3eb46cb8e651da2213c0c787d0800b00141c6823f09da27ec1d083ef064e12ac84c44ed864e0e342a5808d0eaa16cc0528005016a02c4040802700fe262433885c90786362412f8e9087430c9c1c6854b047e266c05285b313b6104c1d083990b66276c4f480b50162020403d8fdf139e17142d28f931f46110473243a1823a0c9a1c6c23f064e02342cf88e30eaa266c2d989db014a27a400280b5014e020403d802700fa26041de83bb093211f44c4853513f6104c7678fa11cc20f840c68f9109ae3a32046c23f13360c9c2d989db014a27a400280b50102009c1c6808d13020eec23e85351f663afc4fd84131f420fb40a98e18811b029411f83270b66276c4f485a7047e0c9c00280a5071a266c1d089e90b66276c2c080b50162172427689ff011a12046ce85d689db02d40138399100a13641e143a18b6601ec011811d128e48c419d88e2871b029c45483ef07ea047427043279d7e0c9a194c08100fe01f4740857d0eaa1c1c3384327847e02944f4808100fa0ca419385a30b52)) (q (ReplayFast.packedGroup 6 0x38663848707027603fa70bc23504c9381e93490d49a431ab4690420b9ac6082c30c4e01840646fa6ffc063081625226f7c93f0542357a460c0b305ae1cb484988c09bd31634440417b82f636a250ccb6b0b1a2862532c58b0b262992283c4b30a0d343e5df869b1781141e28385748f1f168c4564507896610c46878506843f1e3c10f82a320a9061e1fd85c721a9046e0c3857a821b043408d802e9a07038c6814de78e3e4592636c67b18d936f60148dbc9b43116487e49ad87ea368246ac42f11a90c7e18f89ac93c301744f048e788a6239a4c7c729131d037604080dc856342341584de5818e49fa6f1c72924c93786272925c9bbf01849224dd98a623fa24e3c19b138d33663428cd89baf1a0c95041b7836e41c26e8c0e3217a001468140d981b2349a6e7c35d0db11b9e2c086e69b9b41348ff4dc785b2494a6e0c677230121ae33f886a9b7b00548374da9866e0cba6d3c7411de936962c1901a9b471a248a84da188ce2e5a604cc090b5230522a2c54524d936762e88f649b2f03546934d9387de22a26c3c0d51b79360e02890429aeb06a494a4d4984ba4a5a333c29f0cce35226b4c3f51fca0dfc1dd8117115122fe1e588be9abf1bf47774d57891a1a2435383b122a135368798f729a870a8410e4d3f823a24ca176c7eb05d934c62d48cf49a331dac15f868925793456391911720d2446c686c2a31eed23362fd90690c620a8c4664d078e2235a2670cce12255340e235892899eb4104670d0b31b4124e63b58938994b19fc8ce4ca3994632fc34d8cc099471a4c34a8cbc99271ca42854c89862e23b408c9034988b0d0404385931f8e09b25efc68125a92f5e338866b053e1ada5cbc5f1062123f6186830f054223f25c5c76314092dfe18c8cec96270b448eb4a93868e3d2253dc1c705e928e601e838f2442022a50ac69b23e528162a08f7a930f146c4c34a038b1e42e2139c76b04e51b2e36786cb0ead27e64fc8a05066e280a4fcc33d067228524f8c06324bd061e0c08187037615d24f6ccfd0775278e06a809a93c3036c4ef40a1902e1e341d180a100d10426261810893b303ac3d6424788b6091a07ac0f522611fd632e87f50659275e1688bb722f127566b18fdc93a3082492149cb81e2060a4e3c0f1030d135e104875509ae419c17349c5897612e47ea49c18ed209ca4ded0af02ee1c324dacc4b0d022b8a4d8c4711f5526be19d91988fb31f646f082311db919a634192a104ca3f9433442738e7e09ca4d6c5550e4e1cea4d4c76b0d1635324d1c6a51715267e85782e68fe71fcc30a49978bf646e24cad13705e90b96168831702320b924c9c2d1062e1bc24c2c1370a7625dc109898b130a12d41db850a93170c5c6764985862e262c4c2498f8c0a0edc318498b80a2011c0b24985805e042c762497785a20c5c827496985e6084c84e817724ae23424b2c3b320d1258e1c590a892bb0b4417a831506d2395c1854959867e0cdc50e49578b2228e24a9c08108de355a4a7c75106d1252e64485a91945251e6468ca4927f1bf4385830c927b318c336493985760da249ac68b093524560308914926714d47d944d7872e0e7426b9242821f0b54087902088970d04340844a90670d0434080870b2620ca37bc39909ba1c1c87646178d1a185a32bc6fb0dfa3612262c68f20a9006e00d86ff0dfa167c09082e302c6136a19ac7af0209006e26286ff0dfa006c4998599066a2dd437b8657208222e44039251126a2b1a32bc2cf0e261bf42d184e70aee0bbc0b387e90fe244a432b46f79ada22443f8893d0caf49445634335898a006c28b8d6d111e3eec82085a31266166437e857702ce006c28b8d6d1132201c37f84c5066a494454491d11a2e2d4a19ac517077e1a3c6b688910fe2129438787130dfe0b3c68086f7066a0cdc11a865720aa2f7a499d2510036131449f893315b616bc43c49338e52131449f89330036311438786fb011e0e2c30886751a62448419c8938927f006c26287290a2e24ce49f8ac680371ca44a38c9312662f24262925115a60cf4154801b16fd251e39486851e3e33644a3925115a5251e3948685098a24cc5e489c102ba1c8c389833d236a1ccc2d188010ffa41dc7dd8205205a19243ae851518d21a3c71592a123263f647f2915092870bbc27390408f8303b43e0494184760b3c19c832c927f1bfc04991d1236a2ef249ed12902ce3ea445649398dfe47445a949378d1e454c1a94935a3a2345c5de44c58e561c8c37d84c5126a0e648768649167d13163958729165a1bec59385171ada224441f84c5163924d6589800d0c8e2cfa262c4a50a2e1c3c2c784c50716184433a868d224229ec19c8afc92671bfc8e8492f802a043c4444123840e048c173492da5b216442c68c7a92530a946af4923852a1fbc3e782c09233178447b491583d62342484c51b0a422eea480c377077523fe2348d8691870bd47ac488b8532222a27bc8c31b4608ac11884f691fb414410c40dd88e20a6406e48f987b224f247bc46f259523d62378571084918be22f925481fb03ec07e86298c5218bc38648f38e56084c31948e9902a121a473c3c71721237e31e852a8f130cdc3c448db8eaa1b8246cc7bb103e0e9a25ec06106061c341be80f91f6212f246ac45106de105a06ec05d01ba030a469c18b030123461be89ac919b) (q (ReplayFast.packedGroup 6 0x18f619b89448a33155429f89cc860f1014031805f0e2e0c1c28c86bf122e2374467853f21aa36c431e88d6922f017403189170a22102c02f8ccb1eb619244e4491f859201c248bc537067e434c7da46bf860e1c5c20286bf0a2e3ed4448883f02ba1624871838b23291afe18385170a321c5c2a88ef3017202dc1a68f548a33101418385370e2e146419f806300be245c28b83550ffa3eec89590410d7e168c7ad89c8922f14dc19f81d48a330abc46e43078e2e10144118307064a1462489c09f00d11466411853711c20cfc48981630a32273405c80a900c6018402f82c9041e3a5478184e91e09244e4fe82af0a6d0c1e38b85370bc627f41578717080a02e405482c9060e178c29b88e1067e018402f805d0a3227344898dbf04563a52489c53709ce45c228cc53700c6017c7ad85a322e10c1e4118307064a27ca183c53700c60174489840907163fcc8fb8999060e23844fe867d0bf60cfc6d885191399244e38884bf0a6e15542a888e113fa24b44cc867d1c49243e34789e08e2f3fcc2a88716918b018c02e840a880b10142a885e312561c5c32489268e2f018c02e91fa8bc70c94411440582ba208c01a806300be058c0aa84051226481c86a85e30b46243c861892b09421c5c6d8891e880b208c0aa816302ba1014192892a880b018c02e89870a36224444b883f10a22b0448b903d080a243a436c06300be14fc71842278a9604741134823a422018402e88230f033c1c1158df28bdf082447845638242158c95145398b3617d229bc9490bde14dc29c8b710a7e255229cc15d0a721e044aa453980c6017c4f790d5219a21b490945378bde252446289550a6e14e2462c9490aa223142f7895f12d61c548168891107e2524031805d08120e2c1cc894d131a25424afc6bb129202ec05c806300c247dc2a7895f0d6e1a547ce86211e6123164b388c512d5259e2f785110a7225544a4806300ba145c299895091df04746b848c58bde25248fb863f12bd14e6031805f21aa21b429c896a90db36c431e895e8bdf17bc0e988c48bdf23144b3894902ba21b44b585ef11de37fc4aa48ef91de0572436c15d208e483c86145ef929225342c5847b0e2a3a644a8852110da168c2d4895513de17bc1fd90ec9d331c544a48e9910da168c2d489550a6227ba74cc51b20662552462c96712923a644aa904712d61c5474e815d118a3a8c23d8ea713de168c436852112a23aa608e85e29d4f14fc4a44ea3929237fe29f805d1bfd3a764a4805d092214dc6ff4e9992ce2dc44a4849100ba15446ff4b7182ba1e062d490c311de25aa269c781205e0b543858e99023a408c26984df00aa12bc01744d396b640bc384875509a618420b5c7090dfe1c1438586371e7a05aa3c0c11d0f012d6e08e8321206a089c0ca8b5a844f01741134b5b823a408c817870b09ba015416a8e991d39281e19c833b140d120e2418b5b09022d92241c47d09062dc274ec397005d3a66169902e90f71e846c845498732152439a87510ea621ea746c6fb0dfa15246c246f78a961bda740c60103d6184a569d1ed15a6145c5634045808a01ba73fc07d21e139c6172806e9cdb11b479487a09cd732e48918c789ccb01241f983cb81b601ba135c3cb04d50f467ca83d11f1d12f6721885c86070c0c09b8e35097915be2b7846f249d272e03e8fc51c6a272a46cc8d9025139860b784a89c87054c721465b8d26196a72dc461074d391628b8c988e071cb428590d50e061c2c1664e439c8639122a1c2a9055e2bda270c5430b361382721c15f1c850b361668f9a8c5f01d43174e4383d6011c02e82e305a2085c05982a31c8539167628f269c8705ac1d690ae9c831cac71e4e3f821a137271ec2d121d10e462618041072138ee2728e9c870b02041c28c889c6b1d0438684b9897612e40174385870a2eda07ec3ad01fa00ba712c33f11011f5e01c818d0fad0b1e070835f058d381e88c80c11c4931462fe8d2117ad13462688ffe94cb2994524858d18a103fe25d80fe90ff01d443f4ac589ce35d2555c0ab017e127a1b9c37303b224a24f0cfb51f7a44aa444ce071d211e962918521155519ce0bf85c1086119ae28e85231589142625985088cc71a0c36c4329a2960c1e2c8858f149507ce0b3866303e60a74152905483e705840a3815302be036c0d9805d0ce607841b0835f03e62784061802701023a0419487550b962624338866f21aa0c1c7ed86e083e7107c1a787a50af615f43aa84770cde19ac38486fb0c1203fc0f9830e8f4b107c02e8707097612e46af81f31c761d5433841f383e61e94804868700864472339c1b303ba0d2a331c1671c6a017406d85991c7619cc04088890e121bec331815f0b321d0491d81b300ba036c06182a1028e0c3c1a3488982ce017406d8e350ce6166471d80811252222433646738b3238ec0d9857b0e0e19cc15289291d02075c1a54e3b816a107c2bc857b16de1c1c3394e358b32036c02e807f13c2107c2bc857b16de1c1c33588898d0e42b40a988889c6703548a64e29a06a0d1a713c3d91ee53896072849e84171a3410582031c55388e27284e71d45337e66f901c85e33404178901c9c431fc442a832f0dea3f023e4c7c90325387e235849e90bb036c093484f8c8628f22dec471084905ee42e884f0ff222dc0bd413d8b7a04f2105c20b0c21) (ReplayFast.packedGroup 6 0x144ab49e792e2137a4f2c1c10185277e23b829901851c0e09d870293bb1a0462249d78552418a15ac213056903fe0be80fe93ab1a3c1df49d1826205924e6c67f055a4ad2312c2d11d8a0c5c31282e0938b0cfc795492d896a24b2263c4c7138a28d24e5ca3d06822ab24e4c7410b2a34da4e2c4c70b1a2ffa4e1cc090b4e16bc60549bf9f76432482085a3137e34024e0c5a721d526fe0b38e7a937b478c9004307860e26f451a4985930a28d24dec5910b0e2ff24ddc6ab0d5a030a4dbc0ad093126ce2c28bf093570aa4622499f862e267a4d1c5e309b5267e08e90348b8b17142c9858d17e1171651d858b146514662e28519169926760568fee9333151c0f0498d84761e2206bc0d70591261e60e851b1819089e1138b4d067a2a124c2ca410a2e28da181c0d70135004600883029307004473f470380221c0a4bfc011139525ee0088e3481fb004407e44b9802212e2166c01105990e16008838492e7004471f437380220dca269c01109a525c60088d82821b0044086420b8022082a460c011118125ae0088e0092d300446814967802232224afc01113a1135e00884d692af00444c249558022267a4a9c0111389254600889d4929b00444a94949802225a207ac01101e925160088e14925b00448f8492b80222ada494c0111379249e00889d6923f00444d149178022426a468c01111a10916008824492170044494490380224982478c0111ac51f0e00887c291db004494848eb8022351a159c01105650026008800891c3004447648dd8022356246bc0112439233e008924a84c3004413042cb80220b2a465c0111625231600890ae90ef00446c542d780220b5a436c0111c39208e0088e2a8f1f00444ef471780223582108c01104211bde0088d2e8d7f004469c464180222dba033c01100cd18f600890248c6f00448014625802221da2f7c0111fa9030e00880c2805f004401745e380223ec22b4c7190a2e34ea2afc55f144a0d0454845378672466228cc33706762892263c5910b1228ea250cf430dda4662231c2d113d910ee92c8b66860f160c4ab422786720cdc548415d8022118a08dc535207902ee11a84c48173047481e40b7a0921762054c1dd174d018e008811f249101863b48a4680230c1c0088323002214dc0308555060e40ac00890c313ba0572030c0111ff60c1a02fc36d071d0176104868d122100d63b58660803b3dd478886251f01004600891350a6e0074008830700be01740ae803509c6473c2ab898712e222442c484a5107e131c080832102c900d600889e7003a0044183806300c2017c01a8ccf0152242c18d8d5f0f1e405a054c15d199e0c1c1908fb5112220fc38d89710b1202a426384a30f1e00d4031805f0a1e1ca4321897a815325c408084a10b461904171401d802200744f385351d51007629b84e30022057428d8035137e22b2008c53702ba0c1c1908227002214fc00e87cf13ca040437b80a90f8a190c4d540a98c86270a00ec0b7060e0c84008853f003a14dc0ae80bb0b96055c17186ff0e1202e42d480a88173018c03086430c6e270a054c3070642018402e8f13045637f200ec0110a7e0c1c19085370a32057405d80b9016e172c2d4834f1ed100461838321044e178c00e857f0a6e02ec05b80a900c6017c008863d0d7e3d6c08d85a30bde24ac4db88e10e2243342e487130e5215a44f980971332083c05c80b700c20d3c4a28f63067638e421d90b88bdf14dc1838321044e18f435f811b00c6017c7ad815d0a420c1c19085e3119602a40308011219a1bfc394909f219e025c4c18e37010e17ba37bc9b70f8a273231ec3070642018402e8f11045637ea00ec63d044e00721b3c1211aba1c2c95140218242357438584da803b14dc05b80610bc6008435f801d046608ac1b3836302c63c121b3c06100ba08941b3920c803b008429b86f70bc602ec05b805d003a055c0b182e303021c2c2e58577137637f21b3c307217a02e40548cf906ce09dc6ad82c48def14dc01086bf00ba0c1c1908dfa8d7f473c4ce402180c6017c0108f5a8c83018c02f86408043008408dc30700c2017c18d8d5f10d9008629b80bb016e172425985e3017200741a7811b00421afc18390bd19f11afe183806100ba0c849064021860e02e4054875121fe0084162832106d1008605d80210d0e109a31ec321060d178e0e883068a6f077418345338b2a2702270c7691ab510162ac842486af1a1c3ab430790460c5c4118035060e0d5c192897e86af0c1c1ab928f006a190c928897a86af00d4183890b0a6e02e405b806300c2017c31e88eb0c8625ec8868635069a25cc34783bf1c4646d2183c823060e0d5c299870f05be08242f18405073213822f1c0a901720b0429b86890dee260c0f388f10d02057419e82a90b163f5a299c307104614cc2f144e1a31213847f9453380c601742a5853286af0d5c05c80a900c2017448f45e3864a26da1abc71706ae178c183806300c226dc08a82e70c863c944d544058c9226ca1abc54b20621c2c6ae4307860e074c411840506ae1c6c0ae85890a4240b444b885102c6176423d88c486af178c1ab82a70a6e0aa4481863d80c20174104807086af0c1c1ab81d3105605721abc5e3080a0c1c1ab853700c6017c4e68f5b0b4618f485f43578a6e1c6c0e9815d0a4240b444c880706ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2743988005002219d43a686851316183c1308095015e049c1688205041a404c3ac8bb719fa25ec76285e31486128c74181010a2a155c3478639057e281c5b08715138620ba15fc7310a2a1c3c3e68d07116227f2158c64917550256395846301290986008898b0e9a0c1204ace8320d2085435a40118bf61cac04e80052236184402a8011018202bc162812705a2404c3ac837d012a0ac40bb4011a23617ec308809d0e620984809801084c301540028261005612d44c7892713261cfc94c426180aa0b5c1cf8261057e3a3c6c446258a4a39aa1d0c4df0bf60274002849707421a1424e89611d0623cc1d6896689bf119c2358e8281c7038c24e43a1892e17ec002911b0c2204f61ca8758825b258470f409d800a0274096820b00561892096c689013a137c096806103ce1da424890d9027a0b047fa8f1f0742336226fc68914b202721d0c39514a104f6344809d132a1f3c17a82050216332a04ec12d0d12001404e859b1dd2070409e8203021a257a1a1c10d1d0d04f609687690d1204f486c86e1000a02747748343204d070600a839d074228d209ec12d0e620034752847b0d120274774859b000a04f40e0838b0c221c1c300810d09bd070638781c08fbb190c5f9452f984a19ec55643a19dd2001430887070e021bec4f3413d891e12543448ee9000a1cac40291a90bf6015482c8987018604f41dd91851d06084c36885e3156e0ac4494413d895614bc09e435b8f9a256c33d853c813b0274104809d0d12060630c86131c9a1c240299020813b352c0c085ff21da00b400c86890e62003404e812d0ed22b04604835b0cc2416432686430fba2ab45f9808714790d6e0c085ff21da0e2c344812d0ed21cc40068ac10e1e077483c90df08f607063268643155a2fcc2268a3c830306040e091250c1a0e820e0c12d0e62003456081810382001444491a683831a243b48601181217f437d870903820c4c1ad90370cc10d6e3b4835b052e0b0483c849521bd2b06002872b100a46a402a8ccf00560dec1bb8b9320d2249c25e8ac102ed333e2fd8180822304449514c3f830e1b6a5a0c73f0bfa48e2589c5210a2e30fa096cb13168204b249ece5f12790946128829321b9332e0028cca96831a240028317199e08341028b4121da0e544704ccf862e184c1728b409997208c478861099270e648c44c898d463eaa622c6431711302e60586431505302e5fe858f0c863132573cd6d1c96225c88f8ae698130864631917c8c470e642a58622970b30245c2851b17f9302629085170c8632425ffc53f25992ff63218c74970b190c6324b41800a0c6c09888f0962704b43448a599cce0e548d48a51800a1d624c3c72b0d520854319497387e612f4834490992122f2428b8bbc929303cc0b2492395ce1484565469d94b22942180cd6d1c9622446d58aca83031a248768b850c2504b60968731001a1a240c08ee91246252418087150d392526255915924d24112491c7150a2214d434ed02d0c9a225c4288643183a303434e8a3c86031934321898683030c5c0c042f3a29a0a020c0c005030204c417988f1041a0b92179d0350d121cc40968fcd05e606048cf81430ee60c047b341818e6204b40c08689001a0c6c8768613234a071c1048949061225cc3cb90590db61a3c491497399de48324a4c99d04310bce344855705a20bca1a1c2f50f9e044c2f74181825a1cc400683430301188e77480050c221c1c3008972868705043e7418189a6060218dc70912910606344831b14f61dac0028fcd132a0bd43e782d1021608140e088f10c461be472e83090eae0d0c2d081810afa2dc46db8636946b001430c8613073a23c24b4c0ef05cd252637d81c0927317bc2ff88ca9257193451a49238e6214541df4889826217ba3bfc10b0bdd00d682c879700691d6610289668de300144d289a912d224e20e0c30f03820c3234ec5a9220d188e6c78c631b3e2ff21dcc60102190bee2ff888885e74344740904e83bf0a5417d41c19d02363a096c731001a1a2440291a9025a004602a85fb0e5600140088ee9230a0b5c1098ab7005e178c08681b903bd004602a85fb0e5600148d2839f1f9a155c28a837720d212f43b9897d1fee00441798164825b1cac2fd8805235201543448005026e04b477484ab0a6a362413082d723ba070415f412d826e1cc4096880523520154344839f1f9a378c1db8215192648ac5a08992860b17ec00288ca857f04dc39586f112920c4a096c805235201542fd872b0c361a241758005057e0ee4774918505ae084c25e8b13156e00bc33485c322fe41b40bb875901ce1dfc1dd83050d3a04b431143b9900a46a402a872b0d1200141cf8fcd2032155c28a837720d212f43b98926857f20148d480550e561a24002831b1256084c25e82bf1dd24b6c01742bfa3520c6c3958005100a015449584bd0bf60ee43b5839f062219844d482bf12460a247fb4a838b12162c61b49f9800a1a2c10886e093df27e44f7833b06822a0a5fec76b129e1b621dcc6a7077218c25f8c2bf0dc12dc605591da96df1a0c35086d694370cfc50d4b138e8212b43864ac186ba0ac255bc5e312052a160ed80c2948f390c2034a37891a124c0614a338b1216a438790b8818b031418549fd8126442a4d7d19913f20cfc1a089af150527ce19e8a8893df0cfc4fc49578e56) (ReplayFast.packedGroup 6 0xd6c52b40ff840a001447040c59f6a2264403893713c102a63948964803f007c0628731001a190c326801f01fe12c4353884f0fba12c455689cb0b261c3c3e687ff099a0d4405440ff8c86007c326927501fe1c6c17d87dd109e171425880110e1e2ab44e584c717be1ffc16d851116b6133668b8698898f131c58a852f13963074600871b0a424662258c0050412080c95491a70e1217fc8108053021600ba1a1c6810cf22bb2182c02b11c10bee00f864318490bce347865285b71c3c816835b11210ac609982fa844f0bcc13f40ff8022190c58a401fa4a2007a01ac0d50501007e326801f000a0d0c29180350562167c09080210b0212bc28882cb05b617bc28e815101fe1c6c2a384b1044e4662158c64d068613343268343006a1c3c291855f0a3a1efc86482b1060a45047c58b649157166c69f4733840a178a2c0c00510ee46ba258c58113663052010c59f024212bc01084db096217ba266c64909432fdc2c98a3e8687193400f80110e621c3c0028689001a20148d48ee9073a07f435382050bc600d42af88d109421ccc1a183bb0e62003438785c5099a1efc34792028e6729d45818a1313562c32353c6a7154a19e455746a78cf61a045fa466b8cd629242c28a608cd7164c2c38c48800f001c6d74537a21e389c6fc44cd8bf6325c6d189b7042d128606086a720f2085c36d84670c6900d6269801fa4a200d400f864d0c92301200fc0350c9a14dc45584a103fa074c1588011060a133400f9122899b089c291870f099a1f343a4919911221f8438d873310b629d2250c8ab006a193429b8011235e0e2c0e98523099a089c335801f094122ae01a864d0a6e148c2af82b10c922ac451f8f2b055222aa399cb1722463ed229bc649002200d43268b170e362ac4291873303ae2ac429191231842162429b8b648e67004458b871b147e0d641a0919903ba448a335cab10a46448c250833916c910ee21d8337067a2a3221dcaa106722d5a00fc731003e42148cd9241055a263421d45238a4630ac33d8ab08a3b004428e45238cee19fc557451d8c922c5a1acc5910b1e292201ad251006a46a40fe880507161cc400680110e1e148c39988d112560d64565851d154e26ac5f5451d8e1e147433583e7149a11346184733806a148c398800d0e2a40b444c880712be19345cf8733154d148e01a801111a2255c63383590a46145c49c4957806a1cc4006895712bf19342af4957802200d446891a9100a1a244ab876913aa18ea4abc011006a234438a880507161cc4006902d0c9a22442638957107e438c554867b181d23468d48205100a015400285fb0e5223cc1a381770e1a12dc4684939955219ec49c463b8db21fbc4b54035a352201434480110e1e1dac326925112be2c3c01a8aa718062d7412a82cf0476346c31d8d4e92bf19343b591a9100a1cc4006868900221c3c102896112be145c4c3898518ce25ac5888aa916be1644347867b2571261e008868923521dac1028961100a01540028de3064223824afc0110d1246a43b5820512c220144af89d512d71b5c708863492c31fbc95d821692bf1ca48d4880500aa00444798cfb073e05dc82f8de292731c3c28b8aa912722fb24abc4c7233124e619e858f110123ce002816b076e2312466c1c90c790a5672f82949113190c63f486584260c2a29ec2a9064d05e60bc853d0cf22a7a323c6490c862f8a183c643060e32ec33c8c568b03162c2c08bef0c8e3122423c67f0cfa2af2183c6770cfa3152089ca83189a163c63a409d813a31e42c58c3a813b16248db4011933e027408980111316404c10481c7060e19d40ee86490c8631fc4328c99108e315a183c11313160834102809d018a0014665802b12cd0c16324864d18562d9411d8ab082271cac1688011013a001418b898b040a0834089874d0ea21d54342897d05c623841c08e8320d2233415186b509be055c2fa41138bf6262c1068205062e1cac008861102261544665897302162742089c649013a00444ab85fb0c220e2c395898b040a0b44002820d12f6404c3268307180a023c6084011813a001400880c50c720c5c4c5820900220274324864315de31fc6588113097a03141828c990e2a404c534834114661a0462b46578d1a48ba09ec64315dd044e04e8011018a001409e8511105e0e6432b9057081a1024233888905a2044c8ef48898c2a1864383901e905f19243218cb10a4231fa09ec09d00220314002813d0c730e641dc8205041a178c84c41138a62376482b811312710ee600286150fe617fc1dc45698d1a25aa25ac0bd01560b1209ec011013a04f44c586490c8632c463f83170e2a190c32480c5060a32642b485a911661d7a182c20d040a0b44002872d061e04ec49c874d199504f618b8011131602740628005027a004472f898b03d6318c82a82190182363c6cf8305013a0314203820d04120b4404e801108c6031412090130e2a0f0c0158ccb157e253c4d7429584320a5413f430580220274182898a88c719243218c7f0b1232c2182c1eb06090e8600285ee860b08640568cf6818b19343988c290c86309a008c011018a0e5415fc00504c31d644c540c58022027413085fb0c2a3364395800500d612f4834863307620eb494c82d7018909862fd8615074200440028407075a1d6204aca470c29004692885fb0e56)) (q (ReplayFast.packedGroup 6 0x3fc19b89f28247047409145e3986a146c61845d98b1e2aea2e2c0cf00d112be2c58b6886cf08242b090a905c20e541cd88c482470d9c2b0820902464084257839d118903fe07f8a9a8b032d3c19c8a968ac712b47df8e7a873308241cc81228abf1d042ca8dc28a9708d49524547918a0b8229ec2a915ad14c61558a968a5f158c80383970595147e14191330509147661c858b18ed145e2b0868d0c261c2426ed1c9119d0d6619f833d1401048e72783590c2e1c2409144c7818e131a268c0cb0fad05560638d488243055480381208043401c010437b86f61342163c297058d135e38f89428897164c22544c7807a3392231c1ab104d10ee2338d688213010408440d581aa3c8a120c2d104810c16182851e86cf158426b43598ac22542183cebf11d90b2e165811e860b49043d28525158d0bce34e85210a36293210bce8b1436085a16dca11068229ca10bce8b169d05568038876803f1cc4312401b803e006c087c32100b9006e00f8155003619240e88216803f055400d801f05b61a3400292510412191c30c833f0736043c1ba413d8c9204f216dc1550036192421d4217842e288419c8a0c842f0cec1a08a8c82ab19240aa41d7815246c48d641938c46152c08e87552001043e101810f104625420aac011003605540eb801f05b6064c6498359167e2c842c582f28327055410b819283af0c1438d81550036007c008800503ae0d9c18384cd013a128c17991d918d20ee60548d0d23590c1e0aa801b060d0d9e2a58020860f118c4179198860b055410b81930e1e075c00d837502aa0c1c2c687cd11221c6c417902c82ab0c1445581d303ba055400d81d71112191c1ba859106b71c3c71243058e2a074c00d870f03ae085c0aa835b06ea2224816859116a9048609083672546083439942f383ae49448cc801b003e004438786eb0e360c145a38a7f15fe0bcc8d643078c8632c210bc01b003e0e641dc8205041a00142f18ecb14ca004410b8531060a14440eb9198842f0e6426e8d850bfe04320ebc01b060e494455f41558c92004400f801b032605540ee92510e2a075c55f870f0e9246643fc84c682ab133425191ad01520a8c10b81eb05c2055417344c7898e145c6418b2917862b343c28b7a898f2ccc64e8bcf15ae1e145c141938c92064a251c0050961064e00f9251099a006c55f8a4300221c3c00284c70e5246b405488f30546085c01482051d0246bc3a6838b10da0b9c25184b302021d243bd87cb108213245bd8a53032631c2266c20d132d131e008801b060a31a49288abf14864662258c16b075a23121bac64906e90d6659f85211651075e1ac81d6877f46b405482a303810dd63218a6885b7004416d435b8c86391463f43058e321c6c59942db8c862d0a0ebcc3b0b26294a0e0c46b0d69006e00d801f02230014088417986421bc2088c20b04120d0c08582e6818b124c5f8401b803e031400d8689000a167c4bc839903821c1c08888f080370314344801b003e05e403081e703ae49ea0bcc0c50d12004400d801f000a0454605834323924744173834704aa0814665802b1b7a10ac1ad8923170a12dc09981790c860b6c2908bdd066e2e2216dcc3716ee31bc5648e7318f905e65c285110e1e1f3485b88b10b46190c18282db02f10d6e062801f000a0d0c8e48689022a0b9c1028ccb005636f4008801b1e4e47441a3864306b622b429f81330b463c6c7488f5b045643b41f98e0486b722b41a6c94b0b4e43e21a1c70905a60b54193c82321d9031600f801b018a1da424886610d1201840ee927a818b031400f897907321c1c84c417982f22f749538bd486030c04505833d14590c0619f8341153903160628301003627bc38a870f1486248c3e688b10eba190c440817997ba148468740c5860227bc1938a43003600447258179018a190c1a18b1e864f0c0423d8a4313de2b9a182ce911fc643b2180c01f06421a240028911041a08141828cca85f70dd417140ff86722d4a00dc01b23de007a00dc0ff03a646a400f8805072a03fc00d8005234636f42f741cf839e2c742c78b26839f162c2c48b1a803703fc0e9801a823f0b84174811f1189018e03182e68387018c46282e280370c9c008801b124623444848ad3067a14f200dc01101fe0c9c00f8005038620148d488d107160e6c1ca82050e2a00bc6de902d112e2144180801105f646a446885fb039e006c249890f0db5006e6ab86890bf6001406186a90db611ec39e86310bb2006a0e7c1cf0fde0b043548633003617542d385a9238d0c0638a902d1132201c448883f0e1e1f341808acb02f236e468b8ad08387070c07f432783a203fa17dc2fb067a0cdc53842fb95f20ce453942db8e1e1efc7dd8715064e457c3ae40ff803e47bc16d80ff0afe007c0088689148612443b481e721b242041a681771ab50b6e26980ff03ba290a07fc0ff13de03fc17d8011000a234400f8d5723de1a2416d868f0d520efc06180e103cd0b6e07f82fb0022234400f8d57100a0e5421391a9071647bc34480610c76172c3a9862b0af20d6c16d42fb8022234400f8689235208148f780bd2102085c0f382fb0d1e0efe1df835b95a62424491853c860320fc3e690e315950bee34485fb0c6a1cf436d40ff803e46a4402839b072a0c8407f42db8e1e392c1808d6d1596129c25288911916) (ReplayFast.packedGroup 6 0x25ea0fbc1f711e202cc10c48ed8ea60e1a0f3c68903cd234629a8fde919f0cfc6f448a58a862fa42a188a484cf0cf413391e91a2d23360858119005d21d62cc817d125d19762c585891569172e43a87cd0e221b9464285cb0cb922b680e8a8091571c4404248a585562a8a44bc2a9225d225644a8a630b0a292a44ac5930b0e312a258c4cd09610dce19083728caf0aec34580070412346432b8d270c31222610d8f27255921864308c5290ef28dc7074327840a0c9a072c0e509310c9e478832690db0aac4ee48618a26310a353ca6714aa144c52e44098806102423286a690b3336400d482990522b0c33e8af6903b2f1419f8a548cdf19bc518833b16b1132640e84c8909f29ac2c98c58905f2b3c61e808714a919be19f833714451826336866f0c121092414c6810cfe317a413c39702191f7648f866c883f163c5ba43d1883e2a8c20f83d08faf30b45fc841318351f1690591f90ffe1a3c3f88ef120a91ede5f3833717311e962c980871ed91c667a984c31ced18c638c86308ee7351494e86d68e7b05fc2bb47338c06348469e86708e3712e42bb471986720cf45ac46eb818244e2318ca8f066e2a8a2e5cc850b962df230ec61f0c3a3c5a1c4c605071218c235ac74121551a9e06f849c85db1c843ae82ed11650f4619f8a0e84d73e3413583d08d3b1a4c6434583a5ae09fa29bc58318e6161c52a442988522412285c54d09b613be3a98738887315dc2be8755228645a4213441f86820cf4518441d996616a464d43cd996e16a464f43b7905226e44f48513139d0b760d68ec685ab0eac20442d397f615da162c41f1a25001e190800710ba1bac003411f823e080410381c2800f074400342b3912a380a13ec339114a44a2003c1dd06420a24003406793121882003c00705ea019c0e38067000e0b444ca87cf05ea45744bb810b03d60014017400780ce40ac16a8321058a001c171819504fa1a7420e921884fb142c90c400784fa0b1416a84d3092e0c8403382d300a20b7400384cb02160acc7d3919111e213bc7f381d91b220f32159c067040240fc01383b503920aca003c10b041246447f380070d4e364428583cc800f125c66c800685a70c8416942c584fa0b5419080670e520edc17482e30fde1c24319816b08ea0a6407081c9058a030c21c86b4876f09f416a80670bf60edc02882dd040a08247d3825a876f134c190806705c246bc1b4912485a70b8411282d30f6d09f6190827d05d214dc190827d05c60ba4033820d11e509f613e832102320edc29bcf272419142e24b8536876f0c8403382e1032a1c2c37f8709118a18541bb83b684fb0c84033810b023209f416e850b04120622285c94504b607ac906427d82320b84169850b11c201fc03d827d0311142e170836900cd0ede0ab81410a150da61db816a85ab1dac033836905760b54396835f12b90b561b482bb0642019c0c4871b0e3211cc1da873305d20b8c16a85ee8e6705040ab811902162184804820505c11c6638d876b0642134c03387330b7e1c62399c73305c61c2c37f8b088e6705040ab850c8e370da415d818911991c662d08d5a8d3b1a744f8436980ce134c1b4899505a21cb467d880514f50da63b5832106d206cc1a78647054a0c4434486dc8de34084104870925510b9e89282e68da70d0431ec0871f3d076670188a303b20fb41f083e71c15188639f860304b7096c496802e87bb03a46dd406783a2019a0ecc1d907ba0f9470d406789a6019a28ac6a11bae26f4132441d892e15ea14fc29f1bb5001e00383cd80361c621c4c6fd07110bee4d083cc84c7098c30f86211ef1098e785861d1e29019e03383210e65019e1318f1f00cd0a7e78583d31e1d098e190863b25a2019c0e4871b021601741028cd90d4e2db46c881ef853e093a0aec66d0cde02040ae41d99f2a0fac706412d86464b74131406786421ccc096806706420b84384927880cf04b4033832105c61bfc6e981c903ba155c38d4067864204b43b5810b039207640ee81570282342428a87730de207bc1b48e5706120bec969863d00ce1a246ad85ef1f9a18dc2d0841d0af9019e096832106124b4c3b58369056e0bec369891700ce334c2d08fcd0af907be09681d903ba0d7c3b5868903dd1cce42e86ea8e3740d438d4617818202bc32382c5129d04b60968617003633043258c2c8e37444c0b246178c2e04b600d812c8e3330a461746eb82a60ba2359ccfd201227b2353c205048913de019803109ed1a76029805505d115ee2bd83eb07ba37d2329cd4d0ca644546fc4699991a1a621e6c3cd1ee104b60ee812c8b9708ec56745838b22160c531412d864218ec28a85570d3a04b46098c230d2616a47c08f7f1c2611dc2e5412d8d3a155c28a86931f0204b47d28f7c8d3b155c28a8c2f197232842d48f7f16e23fc47be847d18bd18ee190863b1ff51a6664a85af128d194e87383c71be9191e06090c48c771d9c190815705c61bfc39b462b85321aca312cf790c423c5230bc6170a9a2d6a30bd02b06423fec13185530dfe0b8c08086170c96303c60187c5183d0f366fd83cd1ee9129625288591a0d185e65a8c9d0f8a320a2bdcdf907ca3dba00fd123003e30122b1c4ad0ac60de42bd43599322251448142db86b20b6a28ec51d0b1e162462741d58a42075217dcd0b05f5145e104851681ff))) (q (q (ReplayFast.packedGroup 6 0x303c6e98c111f2e46f2183c2fd060e0f4e609801b0c06192428a8c1085fb0bf4188c01118250bf617e830790f6445a17ecc0f05fa006c60942fd800e2e8418c91e718220abc34992ab1ea10b060038ba084df1c2c81c41f987a60a6a097c2a915c101b60408689014a449c036842b084a336478f80c1015e02fc2388951130a1b6c137876b058101b63449127014a07e436d84710cca109c30986a1127a1a2405281f90db6199430990ed00aa449c23884270d4219843b1808105fa0c1c03684ad1cf6081449485ef021a1cbc2808f2e80db0c1c17e8689224e02940fc86db0cca11c421386a50d4204bc04086890c2643b402a839f0cc21d8c3a98953125217bc2bb872f0ce613cc27e87c300da102a183c689014a07e436d86650c260204893875885fb02940fc86db0d12449c332861305fa02043ac42fd825e02940fc86610ea61d8c17e800d0db61a248938471084e1a843a086650c2643b42b980fb0e5e39746fb85350a0d0bf605281f90db61a248938471084e199404082fd02fe247c036822a85fb1a242f7861285cf2a3c3408b72853713dc03441f98d12449c14d8d410e8207e42b686cb20aa109c3ab876b041241e214dc689010249e430c829b073a24e214dc0a50d1249e433286d70ed6449c78f84270c021c2430c81f90ae604bc6fb82e71e3e02bc30c839b1dca349c28f907883f31a2414d8613053607e2179c2f30d4d0a6e34491270e0e17f48d988ed087107e605281f90d9e1a248938471084e2dbc87b8e5d0e821b2c2b590ed00aa020414d802912520d0c17e88cd1e5d0bf607782e305fa0c944a2429b810217ba0fcc689224e43b46a080a501021b5c0fc90550ea61dac06080af08de158c2bb8e5d097615a416041f9884e17f4942412f814a1a243b486d708e2199487685cd1f550296040868908ca0a6c2fe8cd91e3e07e47d58379014a12443b484951cba195473d891702fe17ba052c689053633641bc8081025e02944b3421f90c230f2052c689014a0a6a097c08108ca1a2414d85fd1e3e33647d5837900aa04bc4a98928825f0c1c2498689053617f466c8f1f08ca3eac0fc86fd043e08141f78db50dfa0fec2328fab0102091418885770ea6195451b812f0a1a3cbc39782df10f90c460bf80f7146e143432a87630e5d087e3f781eb043e091449282650ea61cf46ef430788ca0c4207dc70d03e203ec122429ba28632ac57941f999b23c7c02a808106f217f446b829b251615bc0fc84f312510a6e3b486550d7d07e62328cd91f561a242fe829b1cba40f466c86890bfa0a6c72e873f047e243c66c80810bfa1a2433681f9104d0a6e46b830719b217f4040868907fa124c51b87dd053608aa46bccd9047e1cfc46b890f8d9a356a115c90f046608ac780490f9bda08a46ee48d7817a3c7c2fe86890cda082469e46698cd243b42ff85fd2286101a334ccdb227d198e02d807908b2429a128c6690e56243a0f6c48d130906160c2825100fe07b412a8cd91046465c43a8fd8830b07b46a081850db5094612887690cc51a8e8028cf30dad09460f689b704a21a8c35282930db51a8e0f689b704a2198c3b5807f204e1b6c35188d6936f0c440608d3c8cc707b41278d4104aa1a9433149b38e22280a4afcb6d12be34f24d7c9e319cd15363889162898305bc688443d8a9a468437e873a872710f426083929357114421788729343202470448438f66422c275845f1086088a164c0bd059114f629e82af05562a5229ecacd05522f0a164c0ab059109de13b82c28a6314f42988bce84cf0aa413345338a66109a4b6c0e1059114f6157853c927f030c12981b3127d11ae23586b692073c2c22f8f128853440c03f896d120a240c012c42913f5004e09b872d1ca6009c0118013004a40fc7284281a06a014410288c1119507066b5907d050102560e08094932f2fe45208ab313230aa44ee48fd841233b210cc39b072a086441148c18e0e1c042ff872d05ae23f4017421982761c0c4608218806b00d4113498d9bde2632381c72d13210ece0548213076647ac89e8703104517e639f868524110a362fc828c830b49340c2493d83d624f24cac6110c26015416649858d06247c36b417b8b4e26140b7817a910b0b444428e3c932716a489d499185b23f8232eccb30b1631622ecc65d0bb22b1a2f1cb130bc5017e960805e86af1cfc1ab4885910a0c3a43bc91f10ed263e05e80bf0d7126361a5893e9313163c5de49878c06145216ec98705ba3a4a4c3c1a903563a7a4c2c16f1b4925fe35082650ed61a0c4b5cd410db11f9e20782350ce1135e7dd87e709ad012e025851e92cb08d47c245638b2e158a4afc68512bd0e36344838c8a933a342a449618e1625fa07ec07d01f91f2619d87c8856317ec158495f81823142251c0072046427c08c84a292bb01f4040857891fb04ec47e49578d1e438212bc6811891012e025825692a317f43428671191241523f6c0c10fd90c6e18d8612929740cc608494786f23642110ceed1e0e08847a4494582661cba4a1c165036204fa12bc583198a02b412b40638e1217fc30080628b9b1da42e649399c9e23c249bcebf003524b661e8087159d15160d6854492573c7c00d4923943e2862487c6a104ca375c8f18fe50c69242682a8d91049e03047d5490385523cd2479c30f028a3b120fdc8f103f6) (ReplayFast.packedGroup 6 0x2daa0f3c589095d06e6382856683031c8c39a417184124aa20b7c95119b1018e0318b948293104c32d406388562f944fb816f03fa0524535817115e204840318c8124f21c4465f84f7010905c60a4851714d505260b88af10292079a0b8c1710ffa3eec3ff87db0316213c62c842b17ca0cdc1548681010e117413486e3046a08ec3ae84c5197905260b887fd1f7605bc0fe81490b46262c6e641718856482c5f2416f88562f9419b81b914d605bc57889d705521ffc3ed863d18b105be0dc8a6b08562f9419b89f704161a2c0c08cb324160dec3ff87fd19361fc47dd816f195205242d185bf0b8237343af82110dde0cb411a81c704fd05262158be504b21aec0c08cb302e2059c19b920b0ffe05bc654837b193610c473d875318b232040a48711068e256c1688da70bfa32f20b8d20b0ffa3eec3ff87f11b520cc437486ef03d2233c8fc875f0ca216ac0b8416f8b4e05bc710420b837229ac0f3c42b17ca0cdc65f8b370ffe048c640850b1e5506e628b842b17ca2bc44eb82a90ffe1f6c6368cbd03721cfc3418d9908562f944eb8807066e13f462c865d19021a04388874883732bc42158be50552275c3ff87db18da32f439f87fd1f760cdc4fb8cbf0586216c33f823504da020c2fe905516da1a3c44e90bb22561db46f588cb168905262158be502920cdc5ca41498d1606e487b8c810e82060462c8149083a12cc0f38a6b0b3244420f3c711085632cc5f28de90cf232f42fe9145168a1c843e28b94829343dc6408cb308562f947b486b514d633d44158b450292058c64d872d0a1106e60c08cb30d1610ac5f28ca90b4e2e5419b8d811afe1d5c0dc8a6b02de482c71087fe837310ac5f28337030232cc65485a718b2167c64084a71fa648dc65e41818ed21a2c247842b0302414c6e28b950d1610ac0c082a50372320435d825917ca29ac2c8855f068e229c1a58ca918b210e44c7816f054e12a41138c9b049609020dcc1810d161da42cd842b2222414c24741818ed211e453581811902166c5ca855f222206e46544181897e079c3458209030106e60dc84c083cf11e4535838d1902164438889f70416079c153842b17ca0cfc280868f18b210ac5f290bb1fae1c846f58679168a2d0465e44798a0210ac23c8dc48a031da4345848f891e1b62250cd552569123e3b4868b0942123c36b44a18ed21a2c2808a6b0b3a12842794501972a10ac5f282a70abe32a435d825908723162279c1770ead12864fb81b3042110e683187fd1f761ffc42a87f1066e05bc1988da90dd21bd437781e912b642ec2d8817088572e5421c85010856195c65f442b88721aec283868d0a0229ac215833b09422d14390850b09e639643a4868f0ff2152c82a450b8cfa3162283c71102463202280c517087113f6649800c89ef163c62c444d8e42270221cc4d303ba32cc640871103a229ac2c68af1068212845a284f718b210e434087210e220d04261844d0ba226ca27bc32103ba32cc0038c810e220744535858d15e20d0462c8681010e264c64d853f13c63952279c7211946396226bc5a72212255c69144a1a0260bd410487cf02020c544278c59172a29ac19d8af1255e021c6758439810e1a043a487cb033110ae2c68587196627246544185830a0992178cf691ec213947b341d98d1e1da42fa81d9087210ac3d1904b000e167428c859509422e8c5128ba7169a2c0c0b782f0894316742508a3d0fa2285a250c33f06aa1ff47dd912b1ade2c52215c439000e076421587690bea16743478bad148212846708b1889431da4215843903b2001c5d685f50b3a29042ca8c1b062e40d408087c916cd10e621c84a1053204446bc44a18ed2236c2fa44398ed217d43aa86e101c2077402e8cd6856721740a9815f05d107661e287690bea1d540ec91a908720acc8d3443981b613640af90a483b30f143b4853910ba08340ec442b8ed217d446d80e103ba0c4466b4405880a05d21b4c46913c901de03b8cd086b71af424442c58ab2170a137c18524f108860038346811f0474137850a80cf1d947db401f86b628fc0e9835b147e08846178c21003e12845b28221185e35b4447801f1842004458b842b10f226fc21c401f98420884617801100363c7c66c805507161a142fe835b147e301400f85891ada023c44882c1107e36e460c8599058a46941cf8e5d17ae0da403344a18a36252a1adc221185e001c5d5818b09ae12841ad44d7844230bc1888ab10d022fda24ad1e320a910e62d38c1888570cdc0038baa8443001c5d58b6504421ff49054221844245ac61083251f7639a41e982c084430c9458b8b65059e001c1a3842b058208843fe8fbb09ae39a47b38553184108860038bab068e2d94192906313ae0a9c110442b864a0f4e39285410e75088655882090d1a446c4448220854717ec39191851eee030415183bb222d0dee90a8e688623082449542c186f6001c1608c0d062223f44448b11041e0d1c7834311800e2e841608c0d15520cf415483111622337c5af43118582303431f8c1123ce0c421bdc2c1181a0c94188c64318250c1e3918dd2858325d416080071742494455482a906220bf6168872b0bf6479c18c82c319da354c39b8205041a25f43a8897b0c220dec8e542c1a4a20b045548b1105fa1a3c94d42fd800e2e8417e8b1124a22aa41e98723060e)) (q (ReplayFast.packedGroup 6 0x34b409483c507e60fbc6ed8f0f018e37943c587b3158a35d478984e3036a11cc31380c31e2a0a1c663412981de3a5c0788ead0352039c0cf8f11098204a4806879102a6376c1f68de4833f1104211824b008a067c211844102b6376c0d0845508a23c4c9588f0c8497092c78444c784ca00f4662444182b6376c785842308823c3c14f845303423c2426a81a11e12033c01e80450b9e099469391251c6e0de46f28f0d0f2610d4474444188463c2c022815b1bb6177c78981450a76141c74b44238aa201120d0c03d008a173c08c803721f621ca01ec03d03410cb682c8dda8337231c6ed41559dee055477f403d82a600f4784818b008a066c756832d04d910767878ddb07d20a7c27c8f10865b06a419685e50be23c4c7888ac50f6a423c94985590aba3f64786432d9bb6173c1968f0e868b06a43d988210f720a1c17583451e0d0cb60d48031018e0fac0328de5086a1e2c3c98f0d057a205494985591f5626c42278f150d7a122a01ec03d018e12ba01ec045007a3c440ad818b1bb633a40cfc5f11e1d00f6136819f09c613a42738f0b1e26066c75680ed035211cc022803d03160cb40458795057a05d42ac8422865b11042f28f0e833f011401e818b065a206c3cd819f01163c2c21b8f0d1fca15640cd8ead03521f02196d00d1aea13d20cfd25b1bc23c3c052c5e51e2501966f280c719c501162578065065a067c2328265093a067c05286690089067e0a08e971e1a067c20e8f10833f0cb402283c502b60fd46ed8f0b098e09ec91f8e3710364834112900d033e3322263c32d008a0fd478584e309d6131a20ece97065a107427184e7098f142c789441d82a63a5c7868045078a376c20e84b90f161ecc6ba851a8973376c6f2920d044a332471b441d814a3c240c584c70343068471b40a5865a01141e283fb07fa0fbc7888ddb1e16050474b84e9014a3c3413d923f1c6e206c06c900d033f067c20e40a59e163c4474b84e904ca32ac232849d014a06cc22e446988d24412196c32d1e123c3c02281411d2e12e422984511e163c341f9808106a6483225cc4b91e26055c788851909c613a47858473243d146628e8f0b0a3206a428d4539886a38da28ec4b91e2606d41968f091e1e011413283f308e6376c00280cf01860a1c6bb851b9a0a3ab228cc1571e223c3c02283c5000214543c581530b8a376a28ad08b0f660e8c00581288a13330c90644b99e1e11540ab8f110ba201140a08e970a1212bc27383c50971142627381ad0f66217c56285b71d5a15644e344b9819e11542e888371096122c324852a865b3c3c1968f1308aa055c78885d102823a5c27384b9035a3ab44e385590b6e054c4318ddb0ef200da25cc32d1e26055c7888f0f02823a5c562900d0f2200dc257c1531bb50cb60a981411d2e3c3c6ed80370f161ecc404832d1d5a35d42718514885738dc1328cc4860b330c112411984ca1104042ccc51c6d01160ab811d0856011425c8f091e22376c1f1809d1a56046408580072152466c1828f07010a05a400f88f121d901162158f0904ca12bc284850b1e1e011428ac5c30ab2376c01b878b10123824786846f243d1426257842b1e1209942718f7b0ec61d9c7f88f0f0972376c01b878b21161ecc4738f0b09fe3a5c0da8d7503c213d60cd8eac895f1cc41328f1309ea3dec3928763095e13de0228dda895f3c4c78884af0ba2125c78744af9e22138c2158f0907c614ac0a0884b1d2e14243d984ae89eb3c442158f0902a605046ed8e9707c6139c16044a791523c3a215c26500a613d478584f702ae3c442538f1309ca10aa253c15709ee3c4427a8f0b0a163c3c1e784a70581142e234921e8a0f13ac1ec82c089ef055c27b450187b209ea27bc4e31e2213dc6ed84f51e16047489283791e1a107c4498e3689ef014c132806e88570b041eb842a89eb014c08e88a28983138c27383bb08e63c4a23cc0370f2620543c887e30a4e26ac27184788973099402244af9aea271c75644a98ba23c4c2398ffc891f123c253c4e904d9123e0b6841f201a1f8c78685270ba23c4c47a8ead028235d474b405f91ce00f4220805e88f31e84786445d8d76193c0028f0b04ca030c48f82871e2a098c230875a88734b24294442b80de376a20fc3d704f510766ba8eac88270f5c274827b834e379213ccd771d2d08b6696822d24763c1a116c04f04ca09ec13c822c871b032c422808a86b7052c74b435388ae115478a88dd1e250cc62208a38865b271c2ac85711c123c320a1c4e902863a5a152c45706b5099607082651dfd09b60a08e9684d315647d542658466036c6ed414f829e3a5a125c4d506ee4492105cddb07b23c2a01dc8bd0076096412e8ed70cce3bda0dbc571036d07a627a8e9683cf3a048d841cf858606961928f4882271d8c48e409d834a3b8410582591486006c3248643013a044c0c291a8834b082c12581e905521d1c0d281fd16fe073c1a987ff0fe23c7c13441a58416092c0f482a9034a14740f38c6d0866200c83141a58416092c0f482a904b2290c2bf87430e8e404c0e7835304ce1ffc11a87db0fe209b404181e719be4584089816704ca069416183471dce0b7c7a44269849607a4105851d0f0a079a125c1d11485090619188488417082c2ec42118972491c017420b8a2e290a0f4d28313122eca0f3c1e7083e) (q (ReplayFast.packedGroup 6 0x3c4435d8f0f006239bc01c80491e1a10d422883e7071901260e6837702da3c4435d8f0f006239bc01c819b1e26174422a88711bb63f9402483f31141066e0e6800306ee09940cd81cb810237947f288f5039507360b68f110d763c3c06580311cde00e40418f0b079e114c1c684351e1a02041bc81cd11ea4a348d98ead0ab208dc6ed814103f108de0f9806c839b3c3c78584531e220f3c35d8f130ba221c42458ddb106e210c0d0c1471d2d05b60b086bb1e1e032c0188e6f0072376c6748f0902da3794032878b0f2610d440a8f0d0102045c0b98f0b08a6122c2e781a11e2623dc94681cb9d5a15640a041a190860d6a0b9c3f10f4105b678783eb1bb5054e0188e6f09c613e49678e96823f0994693808106f2047c6cd411789c602041328117078a0fc41ff83fb1e16376c7878de508a61e2c84583a704c611c40cf411786f2138c0188e6f02a6000c95884f91e263a5c0d6926d201a1e446f281171bb5054e0a98f0f08ca2e5a0a9c1531bb614d40b9415389c60de47858153019600c4737803900d2114c3c5908b0746002c0b6835a833f242c783416d82da40346ba82231d5a23d4789417386f205ca0a9c37908f63c2c1e283cf053e3c4408bc0492201000e1e282650006045c0d04003878a0994789800309b2054a001c3c506f211b400184cb0f4209946968fe5227e39b42ac856d0c0603ec0cf8f0f23524b120cfc4e3006239bc132847b08aa067c74b8545090a055471b819d1a4d067e1e2803109f210747d9817380920e7a0aac073006239bc13280e9035a1044143898282a7376c08b83c509960de423687a1084e180c7f28e7b08621d5472e4117878a1e8413292b11e220fa47878fd90ae2045c6db4141806239bc0c680eb0f161e3415e8fcf028205d20a1c0311cde3ab40c68ddb018e00cc02b80eb00ea09947848ce913b23c3c7888465087617c424e8f0b121a0db44378de50f161e3484582bd0ee23f3c47c81e302823c540ba81730cca1b2436886cd0ab208dc73a8655049e3bda0a0c0311cde063413281ab1e263c1c237878f0e2e0552094c265115236dc48d4119852e3c1a078cfe51e1503be1bc804907fa3332076c5591fb1022623285cf010200c47378265007217c40d78983050e03b404f81ad1e0e3a5c14e890b0e2e03dc77b8eff04ba03bc469808881df3c443cc90a31bc23c2482a8caa81db3c440398465010203b40648eff0e2e3c1a076c4e508be016c85387e5214615646f08fd91e1102960188e6f0b9e063404285f11e2102160188e6f01d6117c27284630ab23f64784803d9bc2473444f403b84ca00ec463803b06ee173c78780311cde376c01980cf007a0eec05f844f07d6219c037403d9e1e376c06780311cde00cc2e78265078a0fc4034878b0f2600143d98815007a01bc227845701863c5414c920c80df0014132848b11921af477f888b1e2900f678880311cde06d4789926303623a5a01dcf0f1e1200ec01e816100de11542f08f1280df3c3c6ed80370f2620542e780cf07be122c46486bb039a3bfa01ec03b1e12173c78785e11e26115401e805382c2376a01ec26507be00dc06780450f263c3440a808122ce122c01e913e808b00dc87d89aa8077072c0188e6f00763a5c0748f091e1e3c440228ddb006e1e3483d8e2e808b07740e9803b1d2e3c247878f1107b600c473784c30082173c695901519b2006c2968c6b178a207442684e70fbe3c4c23985e7008a321c3618b3707262232022ca5513f233544968e36807b1af44dd8f148077051c7848f0f1e220f6c0188e6f0986173c6ed840d08f100c613680311e12067c788826500760f141f184f6807700c4784803d008a09940298f130bca3c3c08c81531bb600ec04240539a0a3ab40cf8f11158a40343c884af007a01ba018c19f1e2200f402285cf04ca00c469385951c6e029478580ef00a63c347ec823f13623c3c78989031e2a032c27289c702823ab416e8e970c5e03b428a88d9106e1a5c24540ef814a3c2c0cf8f11079e0f5c1968f0e814b00c43aa837702520e844884053895e116401e82650062349c71b819f1e2201146f2841f0f26139440a8f130496176c7874031833e3c4401e804500623c2c0298f0f01b238dc0778f0d02a6376c20f84e5014903be0298f0f00623c2c0cf8f1120b2376c1eb819f00a63c3c82c8ddb06f232ac040803d01b238dc0188f0b1e2237943c587b31e3e17bc07780f11d2e3ab42748d7480a700c478580530286067c23d8153081644920a1c19f1e220f3c22983791e1a050c41d84af049701142e780cf098e14e42434143833e3c441e7803d21461de491f81431bb601be6f2842a80a700f4132805306f23c346938e37086a00ec2574053897e3c2c0a98ddb033e3c441e784c7091e38da018c03100a6376a018c0311e1e0fbc233804504ca34b4270849a8063131c71b803106ee067c78880450b9e0fa46f28793102a00ec21a8f0d010211b47f2913f00de21c435d824b0d7a3c52125c5cf04ca232477f8299018607360e682c880df099422a84571e263c542dc85bb13760f0a01dc19f1e220fa46f28793102a1e347e780c7008a173c243845708a23c54786808100760d4c77f405380a609941f9806e825300f413281290109068626c8dda825303bc74b80f11d5a06a403a805900460ddc0cf8f1104ca) (ReplayFast.packedGroup 6 0x1eac15e8404810b000c71b803b0086099404b403d800638dc01d804304ca025c04c8f131e223c2c0188e6f00be3ab407580031c6e062c01e811f1e1100ee04c8f1300be3ab40018e371e22103c1328d2d1bb600ec07680cd1e1e3bfc232816d19863c2c1eb809b0316068c0428cd32585026e27280311cde03644958f09098610e46f0409988de00c4737805f1d5a03ac0018e371e2209940788f090282026c04c80d3031600646ed889f13b210943d5809f0ab22a2a0a0c0311cde03c4784804100be3ab40758075000638dc788826504b2050400c8043009a46cc6ed8ed70c9e015c1f1894d050e092477b81e504861f4c3bc8777006e01a41b68f0f02da3c2a0a0c0f11e1211bc0188e6f00be3ab407580031c6e3c4413280970316227c3d582bd03460504860855902ea027c0d487ad1d2e053e0a38dda82831a1c2b7846f010200c41328357129a06d42f382491e0e19041b0866d02ba18241698e19068d03c6001811f1c6d017e0a08f130ae206ec02f818b2105017e02f8f0f1e220504789846f0ae23eac78480311cde053c74b80e9113e1eac845925b01e1053e0a081b71e2505060018e37033a000c71b840f00be3c3c66a80ed9bb6033c01d405f800638dc20782651a5a119402f8f1301da15b40a0818b19aa025c7528ddb0076006406684271dfe1a1c67c85f31e590506076856d006240f46968265000638dc02f8f1308ca3c442078e6f0282335404b8ea501b245346ed803b00323c2449580cd084e130c52a8eff0d0e40a42238d7c8283000c0ce8e3681db000c71b819d2465017e2b881bb11ea00ac1a440039e2202040188e6f00be376c06380031e160f5c6f2814f1d5a06344ec8141001603b4784414f80be376c78880031e160f5c6f2878d0fbe103c0de8f13006239bc2b8814f1fb23c241b68390829f103c02f81bd1e2615c46ed8f1100063c2c1eb846f018e3c3c005818b247a402c0f98e968007103c02f81bd1e26376c788803100063ab40a7800b031648f40b2414f8bca37da001c37f018e00c4737818d13b2072c0018f0880bf099402f814f00be11b478880311cde3c3c005818d1d5a051c74b81550dbe3c4a0aac0cb08aa139c0aa40ef84ca231a02fcf1100623c2c02f8f0901de3c3c1e781cc80bf3c2c78881471d2e13a40188e6f09860f2402f8f0b06da00c473784c3007234ac07484e903f2064483280a307b906462618039102e206c3ef907b0fc60e3c44f85270b16110c0c885d683f3498c8078de0839b3c2c78880311cde3c3c00580cb0316063475681471d2e07cc6fb8f130ba207320f9c0311cde173c0e68f130ae236b40158e46839b13a40748453035a210c46c88371096237c245414f87ee053a0decddb018e00ea0a7c37f08da3f940a7849a82db09940b683f71bb6069e06683051dfd05b67f2837f08da4b1c0a7c533093103de236826507ea1e8429d84988113031c029403b9e223c3404080311cde376c019805704ca022478783e90ba2115403488710f161e4484587b30fc6498c74b814f01ee3c242618de10a4e3c2c2718fe5207a06c406182870b6a00ec4d38820829f422c786846d08e23c2c78a84e50d2a396a07bcf1101123c3c2e88ddb07d211540188e6f006601a43c98815090e1e2c3d992631d2e1e443f188710d76020402b82651f5640f40d880c3050e21fc75680f7014a46940e682451e1624ac272852a814b376c7888f0f07d200c4737803300d21e2c3d992631d2e06c43c988150ba21154037840a81133c440188e6f1bb600cc13284650112126424e83c500d21e2c3d992631d2e02946558d931e16139422e81bd1e0d02962328265093219a424e408988ca376c018826502da3f6481e814f258a483411283ef19863c2c71b8089014a3ab20b6cf11006239bc0198f0907c601a43c5908b1bc23c2c66c913e829f0de424890f51cba183411240dd834e01a2024ca2f1d59002e005920d0016037412c8049058e3c1a005c0311cde002c07481a081bb376c0188e6f001603a474b8f0f10de0fa4032c14b1e21002e0058f0f006239bc01c814f1e2201940b680dd1bb6435c6f241cd803e066c3d0848100aa138c495852a81bb002c13288c701b9066e1bc88a11fc90376787800b029e3c44032816d006239bc01c8f0b01ba04143d8881903363c4c27285d10a4d066e1bc88f5251a46cc75681f31e0d037678780cb0092053c032800b06f23c2c229819b039a1af43628f151dfe037414c81c91cf907367878f0b08a6002c0a78f1100ca05b406580311cde00e441c419b9e2209942e885131e26253447a82871d5a051c13c416d879e000c7854065829e3c440058f0f019600c4737803904ca3c3421a808b0f321ebc08280651bb605b41e284d882db002c0188e6f00723c3c7888f0d086a01946ed80cb01161e7440a845104ca121c2898d25118e3c2a032c3e900c9053e78780cb006239bc01c81611bb6053c78690730ff5053e0b08ddb00163c3c06580311cde00e4041811702e63c2c86b81f880173c3c0188e6f00723c24674896f1bb61e643d7800b07b6053a005cf0f1e1225bc3cc87af19d2376c0188e6f0072002c0a7cf11020600c473780e9029d002e4b787990f5e032c261889f00160cc2024cf0f019600c4737803902da3c440248f0907b6130c4b783310f32002c19a404982da))))) (q (q (q (ReplayFast.packedGroup 6 0x130c0018f0d06de010400083f704ca0f8479c8e37086e0e3c40587b324c6020c78940018002051c0008f0b1bb6003c1eb8064801f00c473780330072062c00780031e1a3c2c1b8827b014238dc83d819d009100e600780011e16000c78680311cde00e478781471bb60a7c01980cf01b900e6007800100063c3478580311cde09940a38ddb02963c4420f83d71c6e48fc06c881b1e121f8c2618529229a24aa007c00103623c2c27180391e221394789805b00be3c2c01c8f110002003c0a38ddb07ae00c473780330362138c0018f0d08b2033c02c80690a261e3483d803f027e039c083403f9e1600e47888001001e016c0a38ddb07ae00c47378033019e01a43c5878d1f9e20242728f1309c6010c7848131007e00040d88f0b00063c340188e6f09a210d475692811b41016e78580391e221394789800f0002000c78684590b9e179478783cf029e01660018f0d006239bc01980cf008a01a47848793102a121c21a803f9b2e38da01cc14b0001003e000814b001e138c018803f002a00e44a1403f89c600040d88039027e00a4011802b038500e60189034801f051c000cf0b1d2e003c00084e902c23c42000c001006239bc74b80e900063c34785837108b2016c03c803f0f6a0a447e78da1082e156432780591e26157475680750316067471b80390116032404887751dfe09640f18239231e3bda03ac1af2105016678580031e1a0dc422c8e97000201d41d4803f0f6a0a4420b864f0c360164783847724d5016678580031e1a0dc422c8e97000201d41d4803f0f6a0a4420b869b1e2900fe0018f0d1e163a5c0008075247e0f141b88459001e00c473780e900b601e4132812b044635d41758f131d5a3c1c0938ed7007e016420b88250eee07946998ef680b3099403e86410006016203ac0311cde03a40018f0d06e21164132881710360a4480684170256088c6ba82eb1e263ab4783807d0c8201666998906801f3a5c78580031e1a00c47378ddb0066003c1058059247d003e6ed80011d2e3c2c27184eb09d23c4c78881b50bc2003c945829e801f17840da80311cde00cc0018f0d1e160dc422c88ff1e1e033c034878b0f26422c4048815074a368420b800f0911017e9458f0e808706d40018f0d08b200dc067878b0f26347c404881511aa382445d800f8d2215648ea8f14800300c47378e9701d2000c7868f0b08b20004787800f1e1210dc71b80431bb6243402f8f13036a179423480411722016640d881f201a1e4c489926c808700c473780e900063c3422c804319aa361c0b0818b1d5a3c440d483c909d2227c28a87aa801f3a5c0008f0f1e1609940078e3700b2376c1fe80831e2606b403a40838bca36da03ac0591bb6058478884e9006239bc0018f0d24da1eec40f83d5247d01660018f0d00b2104c788405980063c341fd85f102521402007ce9700023c3c0018f0d1e1611640188e6f1a5a036491a819d03463ab40d4800f1dfe41646ed8033019a016478883fb0be2125c223800c80b30f5c27480690a2a1e2a007c0d9009e33c436a4001806239bc07480031e1a3c2c1b8805b00f2099421a842f1c6e3c240278d971b36361c0c581a31d5a06a402c80cf01a2376c77f816104e209d47888ef71dae13a400081e5001d01660d480311cde03a478580031e1a01643da906b211e198c0ba82870aba3c4c0da86f708ee3c54145828f1dfe09c477b4059835211ec0188e6f01d2000c7868f0b08b2016c03c926d044613a47898f11036a05846ed829f006601a411683450f15014e233803d1152126c6cc8096807b24d4443403b81d63ab2005c291058a3822004c00504ca1b1435e8eff13be3c52001c03b1e12000c1328d2d001638dc02984650be226b45cb849d1e16100402d8ddb001202f414380591e2a432c13188bf08c2065c68f809f0079016623280810d9a1b2448f9229228e109a01ecddb2146069c85340098006014c2328b97078a26b4785803b1e1202040188e6f04ca253400482531e26240c7568e9709d603ac01e822280a702041328f0f00a63c2c2368059018606cc783405980b20464906405380060d6c229800300a601cc01d8f0900b2376c01b878b0f661de4067805704ca088c78985e111ee2534756828700ea06a48534073806239bc074835a80b30584001405380763c2400180590f1600dc029405989c600ec784800321161ecc4738f0b09e2054c789400b80060584005808300763c240018ddb018e01642788f1302a640343c890e480b3376c271803b1e12000c0188e6f1e16243414d878b21161ecc5c880a3120649b40f4400b8076000c0b0800b078a1e84486400b8062000c01d8e6f00163ab40c681611bb6020443782590285002e0398003006239bc0a58e9701d2246478981ad0016002414380591e16240c27580890821016607b80028017000c0a58e9712323c4c0d680311cde03a402c807300763c241328f0f0016032c0c5808508aa3c2c23687a113060f141fc8287214212e2042c3c708a6017e11184eb007b1eec40f8b908077000c0188e6f023e38dc08b81731e1600ec787800b0196063475681611bb60a7c14d878b02963a5c42189191e2500ee001846507f62e5a001c031000638dc01d8043007a017c78483f30335017e042818b007a0dfc236805f1d5a026478981ab006239bc0758f11113e) (ReplayFast.packedGroup 6 0xa02009c003001e469c93c91a90d120e6c0098029044a0c6c09d81f68053004c00792790c0246a48d38003005201c463182f9187d00a62fb892b001e46a403192790e021c1c78f800303be00a405980b513f61ae434d87d88053003c8d492790e0e1c040ef8013234e0e6c37d870911e204ec1898717001e49e438380130df604ec5ff4013801e49e430086fb0e121c1c8d3839b0d1246a4001821b00e200c468c876b0576062400988f1017e12341d7863712d2143a009c0310006003c93c86012352086c038870905763c7c0c4918f056e1dac68c91a70d120e6c1ca80130df624ac2fb802921be030c0c381bf027207ea018c003001e49e430091a9043601c41128f1f234e1a241cd839500261c248ec811121020d8a014c689005201fc03d80b101660d3c14192d3085100a693c91a7073623c437d87070266394a009c49111f61da403092bf21bd003e78f800f00060efc15c400f801e3c7c2fb803e801f3c7c001800f0d5e004a007cf1f001e000c16191910c56230c3ec4013802608cc1178dd4802737c41188eea801f000c101909125521a341cd85fb052a003c00985170b05004e1388070801f1a341018f1f0a3d000e0028003001e004c1cd839502b22552009c003001e05643f9400f8006003c4728614801f17dc001892b005202a4031800f00263c7c1f986af006100a6001806b0a7e00a41fe83f300720ecc0b582e08073000c035802903ea086410d40298c2a46bc30088c10435004e00191a724f20fcc1cd83ff0e124354002896911e1000e25e80a90006004c05980b51d7e1ae2009c0390052011c1934003807200a4023832700721a2403084bd0152011c2fb807d010202c405a8ebf0a7e00ec1f983f721da1b5c38387010df61d4c1c3841b23ba000c0c78012807714fc344806100761b5c82c90ed0e0e4354822825e807714fc05a80b1010201f43a5875308361434896825e807312f42fb80391d7e00ea01cc039072a00a42f740398bee00e466c84bd007708244bb8195068e24dc214403999b214fc014804711e200e41fb85ef1af610241b585b9028e143201cc0290a7e100c1d585ee80670c8401140318c3e1892014c15f008e008e015802300522382005c8cd05c5002638890b880070eac27d825f026600bc0f886010c25000613280031e1a000400580391e120fbc1bb8f0f000a002421a8e371b36365c0d1804f0066080c7898211006100ce01c8f090002002c1f78f0f001e376c0678037014900c600480391e12000400583ef1e1e000c78684351c6e365c696804f001e376c1e280311cde00cc06780690f1a41ec0c58d871d5a03ac08280d50f2620540028451006e3c4413281b508e6179c061806f20220a1c28982788013003c6ed800b078a00c47378033000200e478483ef1e1e033c0348793102a000c7868451006e3c4424384890ba23c4c0da80088073002c1e2800f1bb608c476b80390f1a37942848e36807300c473780371e22130c0078ddb00063c341b7800b00660f141188ed704ca1f7c83d838f086e38dc8a6818b033a00ec44f403780160f140078ddb0002000c786826507ea0fc47878f09019e00dc21780050f2620541528f1508ea067a005c00f1bb600e478483e5007a3c4c00580391e12003c6ed80010086054c8068791006e26b47874043801600e4784800f0002000c78680311cde09947888fdf098605942818043086e38dc022842f094d011603381d3180e38cc4954043801600c401c8e6f1e123c44261800f02ca04cc09a80031e1a00f4789845b06de376c019838f1016204c4048793082a091c6f285591d5a36cc71b403d8016003c000803109fe13c40b2400b80163c3c021803d1e2606d42f2928a8087002c787800100723c240078ddb07c6010a01ec00b1e1e000402483bb003200c4737800f1bb609946968045230e37940668e371dfe00f436a84b8808b000c786845b008a000402483bb005600e4784836f0f16202420a82470ab23ab40d7818303a6270a022c00b1e1e000402483bb003200e478480031e1a0994696843700a638da005c0031e1a00e4784800f1bb600dc022878b0f1a173c404800b1c12169c789404980723c240078ddb0002000c786846708e63c3c78983df006e0114160878b0b4a268201cc0311cde003c6ed803300020ddc01c84e31c220eec8c18f0f0182113c2398f151e26012478883e90ba2016443886bb0d8207444b68efe809300041bb803909c60eec8c191fd00e6052c00084731e26003c6ed84e31c223c3c0678f15089e186c0018f0d00f23a5c0d6805700923bfc145877d1e0e0bac3234057835a003c6ed80cf1e2a015c0018f0d00f200c47378ef7120e01dc14787790f4e436c8c3880d05221a7c2d7847f083101261328f07017e03041af8cef1b9209c40e0403f9256328a01cc039007e3c3a021c9ad1e2100fe783800108ce00140078717241900e60188e6f001e376c019800100063c3422880cf07d601a41608793102a00e474b81b115d213e40378f130ba23c4201cc00f1bb60fac0188e6f0066033c034878b0f660004092926d035a3c4c6948164801f000407781611e22003c787800100063c340188e6f1e1201041b783db085e130c1c7880f101620442ac88090fc62354327801b0a5a14a42e784e30951003e0b09059034200c47378f111e12)) (q (ReplayFast.packedGroup 6 0x267c0088bad180e1c441048996801701548f38317000e0064013806f097a0a240f5802d20260b44171838500a2042c0a28dd7061a05a4005813f124e258400880d514810156013805500df0c5c16888f280ab0c5c25e8289005a07ac01382d1000e0b8c1c28051021605141868169119a249c48a83810712001c3f68cd9253100b6013831701d9009e013831705a20b8c393872d062e001c0ad811d241a155c03082090585009e00c872d0e561c9c80980071b1a02b405e89990aae018490c4019862e00b4013801900aa0bec329828919da3b1403781450216047402882d1016602b40608def093e0d648f381c70aad01be0a2811d00a2001c0378169114e0da41a58aab23ce48ac2ab8d5f03d603d2037c3091c823632016cec522d633b4028810b004e006402a82fb028a01ec329802d09be01ba03dc0550512001c05380ab005a26344934055804e006406f903502b609aa013c027062e0b4417b831705a20a2403d82bf00aa0df203dc2d10e560df415f406f80f61262013c0270e560156393802d802201ba013ce3d062e0b4418782a1000e486a00cc2d1000e00641bb8e85004e0c5c71e830f0542486a013c027003239941bb8e8505a20c5c09b813105121acc02a82e4804f006401383771d0a0b440038317026e24048fe87ed10c9009e1bb802706ee3a1400387ed1c79009e1de83bb042625da00cc0d9070600641688027005a039c0bb82cd00560e041ac83c1015e046494e83170af5039e06c8383070200640158027005a0b44003831701ce0b341ac87ed0781036618b80d881b717ec12d40d99d0a001c06d88af19e6037c1448127114e03647428cf3115e037c1448127000e05a423382d1042a24fc31440d99d0a33cc45780df0512049c003816901b20b448ad84fb029625c4170414b800e38a206fc0df0231036e2bd80db0231049e1688fed024e0c2a03ec58b090219fc19e886b0f7a3c7c347843303fa01f2005c7090c0a002a025c2c31a6a34740a5804b128e42a2025c2090d1a48b417482030095052e0a58547040223820a5c2071ae5051e375860a8287101c0b0840282830f0494e8d450ee603040579156827f07ac028897a80ff01fc08e882c820f041c6ad413b9a86417c4e991a5235d00ce2d385af1659005600a8032827302c41068032826b04bc5ec41339fae2f6a095c2ab055e2a62094c20f064a00fa093c4fb0c51049678d82291ea900961cc8c930c7216cc48288e31d7e276c4cd80250de5047e3888b788233049c73841178cf62852088c6770f99041e03080790b4104163b284ce81ff144c2e940f78ffe2cda078c7230c6503be149914e81db22140a2903481d71a044238aee81cf0f2c14440dd8cda16f433840d9896e0b6438182890c51035e2898f7e81ab1f5c5b3823d1835034e40c87b081a335447eb40cf803e0aac8e940cd84824aaa041d1e70105032e02f8d910ed60d1c036406984020a12022c67b00d100f618c804480731a2440280390079032630382b4818f1c843e240b1841a0c9a054c5411ecd0296192852e80fb415411a885a807b1a24402807d072e00f2051c7f112c9026e31f801e81230d1c0d2405f80be3c7a047c6e32175015e02b808990661f9c2254085872a399a040c6830bfa09bc35a816e804702245c7892b041a02045a9808512760c8401183270c922e32044c08116a609045c48323063a2bf4029c88900a502060448351011e2e3c0408c44811f028c544808f05520d4407f809101360212051c68d0143082428b809f84061bc478f804a8137152401b80998e223f5a048c085013a324c4914089811200445c7408f8d022daa044c08506321c9c21f8b8d055e0d4449d83670bee0bf431f8b88810b02240478085060e2e22047cb8d0c962d82045c325245902265c7864d16c102163228b6081071d8c34186a10faa1fdc36c4081971e006c1a3831112561a14399864900da2e3203fc325011d01f6151911a80f7018424d40798bfa25e203bc1ef121101d615792b480e74a2406b40718e221f32037c64500c501ae8a786d680d308ec13340618d121da403085f10bd643640348757243605da034c7690d1201842f886e10bd60d7c0bb8cf880c31a243b480610bca177437086d706ba1b2a030c68900d21a243b485f300c237446e740698ed2076436b40678df6372a032c71d2175018634487690bda13ca02fc68312d6415202dd2871249016600982050006208c16a85ee80131c7c2d4800880af0e2c42c4053841e0002027cebf02d210a2024c08719cd011e39391ba808b40d439381570e75010e34790ba807f2224000403d9cce446c68a8055114500e61f88d14806f00dc5638209007a31e401c92790df6374a01ec037158e1a34104911b0c7e31d201ccc7b006e0c445634037806e31e401c864918f500e601b8c7900722ef431f824118e900de01c8bbd0ed61a2401e831d164e09049378ff9006d00f601e91a918f600e45de897f003500f65fe8c7a80730aa401c8b2716ea0cf439090bb0f121a3c11a823b20aa31da01dc09d1fad00e65ba8039007631e4156835104b2027418c82c31aa2273201dd1e70073004463d40378aca0c8c01b40318cf608ec16787f4805300a4054801300060a2400282808053001401485fb002607ac0eb80030512232a014c01300063c9c6c680b30512) (q (ReplayFast.packedGroup 6 0x1ffc40088070fd61f6c3e38ae30552312c4da808717be047c36981990dd207fc1ee82ee80070244016806122ea2b8c04a802518e61c444da80030ed62f6c1548132800702440168a63004a31cc3888061194e2b8c6258bdf0ffe021c2d091750d1203fc5c38c8f13ae004c0018bdb22aa156c6b34091812224ac0fe83110e1e006c3248ae11892298434280a68123024400d40a78bfa015a04bc38b0111024639f864d003e024404b409b84ae2b8204bc01b125607f418882510e1e190c56e8a5f17aa2644623409592b202541888209012e0cec515812d14c5025e5a8812d170d025604a8a0906762a1a04ac33906822872048c76b020d020e012800a80f7478c95b4043817e02bc0f6403981c2078200fc03900f6025c00f87650aa60c9439c86f90e46010c0828c168087025c01c801f0eca0c942a987390e4601fc6008043147a164450282c11cc22d8a021c01f00f600e40dc9222803f002c003801f0122013400f8b03174a026c1a39251169a00e454889311752020c06781ce803f02ac0218a3b067e029c390809b00f6025400f82af166e27d485d87ff183e1a3c3f892b7046a4a940114095860e00e2021c09b0072025405580b30086032403a80228193024404e40b380721c4405280368157026c01c83250226007c15780ab06a22a4c04d8039064a044c19b83511c0e0b244f584831ec902ae021809b007201fc192809d0226007c15780cd01a1029e04d9251014e007c53a82ad067a010c1a88039058601fc192809d01a1029e01c83070135010e04d80390086029c016801e814f19fc9288a7480871d141a8809b00721c8c39080a70156148c067804300d502ae0168038814f494404dc007012e307404d82c10b5200e458a8ba71cd233d44588a3d107e029419291b5013a3004556851312c6438a04dc039013601fc04b80390ece2e9c016801f013a300438882af17e619f495a8b62813710b401c4097807200b404d4095860e007a03dc68d00f5024603f803880f7001c3aa874d0072112416180cf0016001c048803980f6006c03d8649003e0c440058007130e00e203dc007175a01ec19b8b6680f701ec00f8007175a002c58c8b370ffe1fc439082af21761a3c4fa8c2d20aa08d47c58b6680f701ec559800700162eb458c82a92536345c34787ff0fe22d9c3c48941046a4154616407b8d1626040234067846a0a32032c5e3043d0146137816e808f080c10486f10c2617fc466403980c21a2401c8753008e01440328715205a22644038d1680a324ac1068205126e14448cf8ee9021a268a023c02d001a24ac00d8cd90bfa1a241c581fd0e1e19345488a2501122e7201cc04700a200e466c838b1e3e07f4321870f0bfa00b40068689153a015651680891769011e0288689007217f432a80470d1e015494d80658c861934556405580161c54016800d00c20b6c3218b1514fa2cf4292889680a31a2401c85fd0caa011c347802d00c60144016800d001600b41e88055141e3384540405585520192028c02d00a100e6016801b00c600e4028c645175900e6016800b0036018c38e800d07a21a247fc834700721a24347861d0dae1b64077805080731d7403288b305521fac4568a8e805b18ec8f3806700aa42c43448763085a00e484089eb005a3fe4192878080d30d1c036919680cf01543b186890db2416c216803900c201fc19288351a9649f201cc0390f4501764ae871a80ab1d8c0338170802f089c85a8017012e01a201dc03b0622018c192805c807701545e58ad5067a00ec0308c99055a19fc03d82c300aa2f2c192807f03a635446328a5b0b223f5a01dcad5192200ec03187150c9232643448095100241dc326902d058214843118c64812b01545e589d7170100ee56a809514b601545e5833d0552404c597803b0d1242fc84b834c80772b5402a8c9905860c9433f805517960aa404a8a5b067a354421e803a812b01545e58c911a2e1ffc03f8c650e222f7c62040558c7601546488061193201ee324806280ab134c03185cf0e1e319404e852106222b546b6907717020ce43bd86811881014634480610282132c35183b516da039486f404d809a01440138bbe809b01545cf804d0c962f0a037c765064a2472035c5fb092a18ca02ac04d178601545e2806b0d1e1a4c34a8bc1177e17f482a91e301e101ae02a8bc50bee2eec0358765006e1d440268bc31bce22d43c18051177e446c5d7867d09021b1c104853c80d701545e28555009a2f0c0c0863f177d0156026864917850146026863f178501360288bc5009a190c5df4051809a2efc8f381291609013618391a903fa20141c58bc506222a542fd86890e1e006c0c28a2701122eba023c06b0db100b63cb84ed0c31009e0058317003333b42fd80271fba336412a86110ea224743aa874d21da0044002872b005a084c02883b1075a44fc316804d008e015417f80190bdd01361d6804d22aa00bc07e892e80ab253c25a879e80a3085466c85fb21da02547414047914a09dc7a58f331e9a3d4472484370cb23172016c5fb004e18443a68ced000a1cac6e39069075a17ba013c027072a00141cd82d70e5617ec0648ced12e60a2430780191995009e3958ced12e60a241ca800507360b5c4be85fb07e217bc07c8948803303cc171400b85a20c5c170800b008e07f48098019000e) (ReplayFast.packedGroup 6 0x26e2078c00f13fd03be007852881db003c5ac40eb801e2f82073c00f17d103960078c3c81c3003c59140df801e2b0a06ec00f188503660078c5c81af003c5dc40d5801e317a068c00f18a5033e0078a6e819b003c50740cb801e29b2064c00f17cd02fe0078c848177003c66040b3801e2d22055c00f196d029e00789fa814b003c585409f801e2caa04dc00f159d02660078af6812f003c5754095801e2a8a044c00f15e901f60078cb880f3003c5b9406f801e2a3a035c00f173501a60078b0080bb003c5be4057801e2a0202ac00f1695014e0078a3080a3003c511404b801e2b62024c00f14a900be0078c868037006c0bc800f198201f400dc00f002a0c8400389fb0036018c024863f1692330405882f48037003c2698c850642001c57a8b990672006462e918b1692077439089b309460ee41e64011895a000a007c311001e006c495805d00de2162007c011001d00ae01580b0801f190c0074027840a01b2007c0271256006c75f805d0272003c017864918ad00be017892b03fa006c2fe86850e1e015c0078374805f0c44007813c804f0c440078643005e009c3248aee804f00bc0138311001e190c49581fd0e1e012c0288a2d13ba2ed2028c01b0bfa1a14007805101d619fc62b404b801e19245a1402f862201a2013c643125607f4188801b0bfa1a1402e800f0e1e009c03090ed00f20e2c025802f14f9012e1548054805f0c0454e8ae503aa2b22013c02715de0abc54e402785520aac5f1400f80361a1402e892b06220214733806b0112006c75f868500ba02144958205005e23141888621004e003c04b81ef16da1ab435588750c0625ec733838b03fa478404a80990096014c00a802f058623841a382df1e5e0544092404b9d7e1a14042802f0b2a012c542409980361cfc0bf856d01861d5c0ed8731002a1dba04bc05d0036022475f8685010a24ac102802f004e003c733809520aa18d41f980151256081418882c30f5208aa04ac01b0d42009c0654093862a0062048c015104501b68cb806d0f5213143ae408b812e3362034c06900350226106892a80ef059c96f800280e71a1c13f8073050501c62ba800280df0e542fe8ebf0d0a08142f7887500ee0372034c0691e3d014e398870f05e601940448ad280930bac0298062805b00b410b804900f6082404540498b0200b603d807f00f600b45e78049179a1a4c33b804d176215343c1863f00764944037853123822f22024c07111062ec403d802d012228a478f820922aa024c54b82c30a620122049c07b005a2f3c0fe820910da2a5a048c07b005a2f3c33e86850e7e488c0528bc9009a120408f8f1f0fc207f41048a970a62329405d86c680e301ec0168bcf176219f4342873f012228a491180a5009a0274038409180f600b45e7867d1e5601fc026407b97a2006c1888a97125607f438786850bfa192442c864317622f3c1c5803b01120614514406b8d0a17f404f405d8c9a007a028d29b1dc6099a025c5bb02fe0172018c8c50e19003e34281e700f5000e0188099000600b45ec8013006217dc018800f23ee000c2a7856517aa1d948258129160d003e00180310b86003c5e38bd30b5201fc192855501ae0132007d1c50061000e0258031005a4944048801f0006192c57040038122000c01880a500a20d4404a804b00de02740169251001e03342fd8723067a4a6c68b868f0ffe18cc035813b1aaa2b7a048c0310bee00c41a8804b00de170c00180a500a200b4928800f019a024456d832b064a3d3a048c09d236a1a64455809280a30254018804b00de02449288a790cfe2c9404e871100ea2bea025c031064a000c1a88095068e022c016804b0412003c7a44031813600c400d80a700a2000a053c031003600c43248095013200c45ec8b3901362b8494d868f12560814484885881031dac040409f81ba01dc1268d3c81370c44018409983a2000a018c0030a2e00c203ed2510c7e018a018c03115c62e1c03e8cad047602646578693067226d462582ab013647d42e5865f1eda220c8d5409b95c62e1c03e8cad047626d400180250242001c0fe826717b500c604c8caf00fa32b43498ae3170e0ce438886e518e600c40418b3a80fb000c0e98099195e2b8c5c38339136a312c653917b00fa2f6c04d87bd1e3e20c44af840f088a0e2c66c409b80061c446398c93000d01f665386850e7e02646578ae31896000c1a8807d0ede1c4467f8c72813301846538ae300062e1c04c8063235213f40c28c73195a24c48098b3a81332e1c571833900c245ec00184fd18e61c446ca8cad00a317f40284095a026000a048c02d1671003e09581348007000c3468209013d000e04880950006029c04c89db15c6298c65780250cfe0aac29b8c730e221dec31f884100c6133462589dd03fa003c8d7838b072a13244628cdc8133029c2a480030156471404c831f0135026605380990c7e17a45ea40998256029c2a480ab012a026455c8a450cfe02ca04cc12b014e152404a867d017e026452740bf8cfa02ce2a485f7013200f46308b251a6218fc01b91f718dd02ae7448c330b26293a053c003014e004c33540a7800e002c00f80030c96026e1618ae117b204bc04d91e5010f0d1c6aa40138c96007a001c091012a00b40308ae314c6329c8ba80030016001c59d8bdb0e4246d468b8d310b5a)))) (q (q (ReplayFast.packedGroup 6 0x3542c78009001a008c04c800b0f4a3f2406781fd24e1008e013802f0e2203542c787490f0e0024928820900c6006e17a8120801b0a9c00d8027005e1c4406a858f0f7a20f43a487f90012001c0118099001a01ac4a0809300a9002e005801a801b0264006801a8047006c013868d24a20824031811900ce09fa006c063022e002e11d806a8013009c004800b0106003401780e7019e1c4419f802300d627143a487ff0ff21a3406e4023804e00240058083001a00bc06780e7067e1c4409a8fd6801b00340058083004e009402682af00ba008c03a90630d1e1ba43ff80a320a900960058083004e1c44012805300ea0142012c00d0016020c0048027004a04c4076802d001a002c0418711004e1d243fc863f00c60824301800900e608d4952898b014900b604a81250c7e018c01681fd0d0a446a016c7110e921f8436980d6804b0cfc01389c501ed0036012800d01ad009600680790016020c0138009027d003600d800d001204a4011c04d0016012419f8083004e0174157808f00e9003600d800d0e22002c0988083022203da006c0ed0036009c0058711010604c4088811f0a9a22c43fc883d001a1a4c1998dc1015e1d84377871f081e168c1978077005900360058083004e01d2005d0130012009c005800d00ba01ac38882af0a2e049c7eb858f00f10036076800b808600240138347001601340528711001a145c04a8125058609f47a4816702c604547aa91c30e310036026858f01ad002e00581d30139002e1a38009004e145c09282c309410026004868b008d0026006812f004e0184004809b009a04e41548023135e0c0c840836319d500260068027004a0184041812f0e221d243fc87cd0fd20114052800b01d6002418b802900f50096041812f0e221f343ff8023241601ba011c08322dd00360138089024e00c43448061009e003404e834309ba02c4497802502ce00dc3888b311cc6008a022c12701da025480e8941254a018c70b801a8063016c38880f301360174026809f0d120b4401884dd003607f4022405b824e018404e805b202601a202dc0270f9a1ffc09589d70281009e050812d011a041403085fd0e7e009c340806f00620194025806d0ed6016c78f80631196017c02b868f059e083c176406d80de1cfc2fe809501ca031c05a914500ad00c62fe800d010249e401880b100860092032c061012e04cc003801501623c7a013c0a1025a018406880df020a1cfc2fe808d0cea009c2d38031019604ec6b390ed072a035c8da826101c100c62fe826f24f2465c876905508e209a2012c025125d009e05081050e7e17f40968061011a19d409d8f1f068643b41cd80b1040a0e2c05d870d0e26009c41f806501b600c409b806d00c60384912901c8277002c00380e101ae031c03c40a18cea0282023c04f008d04ce1bd809481cb026c037809702f6033206ec2092292262c02a406581ca027403290e301b9043605c875681fb16bc01d40378dce00da018c5fd1d7e2652002c10d000a0474468860d072e0e74499874f032601fc25580fd00c61ca4018410d823a24cc3aa85350326184c1588a3480870224021812d1f960432021c08901721d4c28b800d020a3c7c66c804304d2465a044c13b0b3a02e42cf857f028a145c04480e501be1c448f24089817216742cf813b027a04cc0a2851701121c44371809b0ebe42cc4eb4145809a03ac388844d0283404c0524133827a04ec05c859f00f2017438880898afe42e40998088827f039406a871100e904ce2bf87bf1f7642e43768132827b167405c859f0afe169c07580d1006e1c4409f91e5027904fe340813d8a2e025a09dc517024d04ce2bf87551fa63f443b0868f2566006a095d01300ad048602a80b7a03a01aa008c011016e136a077c3c501dd007e1ef801e82370fac00f410b87b2007a083c3e3003d03f6322801e81b30fa400f40cb8ab21682064c5590b91000e2bb8002818b15e400140c38afa000a05fc421000502ee25d80028173166400140b78b2e000a05ac4b3000502ce3a08002815f16140a44043816a010a027c561009d02ae2c484a48013162400440a7a32e257a044c71d00c5009e45880271e3d020e099812111de03f201ac1070b52046c0164017800e005c00d8035010609240e48e2d10ed020e15d80350d1607441134035802e006c1398e2d05761dac34584930dba02bc1b94017934a1dac34582bb0c9e005c37082bb0ed61a2c2468083029a00d2041d2670eae07140d188eb20fd005e716876b0d1626a44d280c5091a1aa406181c50ed61a2c06289a50576193c00b402582fa000a00dc0830246006c05d80250025006e0448511014e032c041801b01920184012800b016633d405c810a8113029c065808901b2164c03080ab016e007c012c025010502de00d80c9067a11f405b40a789fa020e0418105010619d40538046810702fc041858f01b1020e05f801b019204ac3888880801f003c0414025801e009209cc00f105d013e007804e826f003c1734063801e018a09ac00f0a8504ce00788948263003c337412f801e0f42096c00f105104ae00787b68253003c34e4127801e18c2092c00f1149048600783288233003c651410d801e41d2085c00f21dd041e0079226820b003c8c540ff801e45da07ec00f22e503e600789e881eb003c4e740f3801e) (ReplayFast.packedGroup 5 0x2600285650006186c10e8001000e4814358814700110036002861b002e15540028003000e159443e86b7001a11ac37584770029006e0a380198c3e3daa00bc00f000a1594001801711363daa00bc0030c36087430f8000802b3da46ce8f66801f15540024003800a000c11091c5068d0026000801d218e139c71d40038012001c001899c801b00ec31f8c948007001400380031ed20f4c00d4003800a159c38486ff0e16003405c922d0166030405680070b4601c400180fb1ebe003c62d81130566127c6f98013803e3d92007c1151cf201042d1818b001e24848b38e9b01d2040c83d8f610f6a088a007c0050ace1bfc38581151cf2062c27185411ece141426181090996034c077400d800a030405e800701920034009800b1ed200541e9800e802b00fc009c00500120304056800718b6044c159849f068e00466f9811b1ec9003e10780fc801b00141e980bd0182001c06480331ed2002e1a380098c760012003c857000b001c091800d002a001c08e801300c2001400480ff02c60042004c007000a003c59a875f117222dc4038851002601840058009025e020c0038193000a0d5407588690ba9003600980610016001c0078005002e003200ac007001e00241a380151e92006415480d68033002c003811d001e00241a38d65002601840978083000a2cd434091e5217200d407540158012004c030800b210200e2009c015025a0024005812f01061f3400987ff01ce345c04c4015800e00241618125001e021a009c0070326004a006c009019a025467a80568017001c29781630041002626980078016002400383150032008c031400b8046018c004800d00161aec003818909620c8400a81dd05c208142f78823010a0eb430b80e30285008e31f800a802f005c04b401b817a40ea00bc5a90095003608780088017002c00d800d0012001c00b82f503120d0c170400d8016006c0068009000e005c01181890056081410688e08047008c00480070f9e0404012802b0efd009601380f301f20edc05580f48047002400380150a7e016401492d28017002c01180cf067601aa011c1d10011006e19080088017006c005800904120bd200dc00b005e03542c78711004e1d243c3805524a202dc031400d83ba0022005c00b005e1c4401380d50b1e1d243c38009001a018c01181fd0035008e004802f01aa163c38880270016003403187490f0e006c01780d50e22002c04c86850bfa008c04580ce8047002401780d50b1e1c44013800b001a018c38e86850bfa1cfc3df885301e217e403e80a709ae02fc086836505950036342800701e2446c73382050121002e0178711004e)) (q (ReplayFast.packedGroup 3 0x12006c00518b600260048221000a044c003849705660042004c00504420acc6f980091ec200340078f5f020e02a2007c00504420acc6f980091ec200342e38f6501b202a2004c2210566042c6f940018006186c10e8009056608846f98001253e00368fe929d00263d7a000c0090442000c30d821d00020064002861b253e11d45c586b68013001453b80050c36000c006800f0aca21f400486b70dd611dc23a82f08013001400785650006186c10e8001000e006c002861b001a003c00491670aca000c00a89210d623b047b18f690aba030c06286fd09dd0056006800f0006186c10e80010c3e3a847c184e71f01) (q (ReplayFast.packedGroup 1 0xc003801100fe15547b3896d0a263d2402682af18fd004600291c50011001e002800d0002000c00491c5000e32c45ee82af12da3d22007c00914ee) (ReplayFast.packedGroup 0 0x5064a001401e800b000a002441a8005001a0004007803b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32883 : (runProg 6 (evenMask 217) (s32883,get4 s32883 0) p32883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z895 90),Z4922,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6850 u31 31),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u62 Z2792 62),(R Z7141 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z440,Z4244,Z440,Z440⟩,⟨Z1379,(R Z5429 u93 93),Z1379,Z1379⟩,⟨Z2234,(R Z6196 u28 28),Z2234,Z2234⟩,⟨(R u121 Z2958 121),(R Z7579 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4508,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5554 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2351 62),(R Z6592 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z7765 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R Z4976 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1914,Z5690,Z1914,Z1914⟩,⟨(R u52 Z2623 52),Z6888,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5244,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u102 102),Z5814,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2852,(R Z7256 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z485 90),Z4351,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5461 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2254,(R Z6368 u31 31),Z2254,Z2254⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7612,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 Z689 80),Z4558,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R Z2396 u102 102),Z6708,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3384,Z7833,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5000,Z1044,Z1044⟩,⟨Z1937,(R Z5720 u102 102),Z1937,Z1937⟩,⟨(R u52 Z2674 52),(R Z6972 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5265 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2147,Z5869,Z2147,Z2147⟩,⟨Z2888,(R (R Z7353 u28 28) u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4408 u93 93),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 Z1520 62),Z5492,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2278 76),(R Z6456 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7659 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4596,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1816,Z5613,Z1816,Z1816⟩,⟨Z2440,(R Z6755 u31 31),Z2440,Z2440⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2744 u61 61),Z7022,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4114,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5289,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z6049,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2930 u116 116),(R Z7502 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4451,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u80 Z1642 80),(R Z5525 u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2318 u61 61),Z6524,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7734 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z808 80),Z4656,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u52 Z1832 52),Z5636,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u80 Z2487 80),Z6817,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 (R u90 Z908 90) 114),Z4929,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R Z1868 u116 116),Z5672,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2550 121),Z6856,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3833,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5228 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z5791,Z2053,Z2053⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7154,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4320,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1388,Z5439,Z1388,Z1388⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4520 u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1706,(R Z5567 u93 93),Z1706,Z1706⟩,⟨(R u62 Z2360 62),Z6620,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z7786 u31 31),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4982,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1921 u102 102),Z5700,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2655,Z6920,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),Z5249,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,Z7320,Z2858,Z2858⟩⟩,⟨⟨(R Z515 u12 12),Z4360,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1455,Z5470,Z1455,Z1455⟩,⟨(R Z2266 u12 12),Z6408,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3058 121),Z7617,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4564,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5594,Z1791,Z1791⟩,⟨(R u63 Z2407 63),(R Z6722 u31 31),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5009 u102 102),Z1053,Z1053⟩,⟨Z1948,(R Z5729 u102 102),Z1948,Z1948⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6982 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4080 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),Z5272,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2161,Z5980,Z2161,Z2161⟩,⟨Z2907,(R Z7364 u31 31),Z2907,Z2907⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4422,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5504,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2282,Z6472,Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7688 u28 28) u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4610,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1820,Z5618,Z1820,Z1820⟩,⟨(R Z2451 u127 127),Z6772,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3757,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1100,Z5048,Z1100,Z1100⟩,⟨(R u71 Z2012 71),Z5758,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2764,Z7050,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),Z4204,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5295,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨(R u57 Z2937 57),Z7518,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z602,Z4460,Z602,Z602⟩,⟨(R Z1654 u94 94),(R (R Z5532 u93 93) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2323,(R Z6544 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3304 126),(R (R Z7738 u28 28) u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4668,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,Z5650,Z1836,Z1836⟩,⟨Z2491,Z6822,Z2491,Z2491⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z4953,Z943,Z943⟩,⟨Z1876,Z5677,Z1876,Z1876⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z6864,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩⟩,⟨⟨Z272,Z3859,Z272,Z272⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,Z5797,Z2073,Z2073⟩,⟨Z2826,Z7167,Z2826,Z2826⟩⟩,⟨⟨Z473,Z4332,Z473,Z473⟩,⟨Z1392,Z5445,Z1392,Z1392⟩,⟨Z2242,(R Z6260 u31 31),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z669,(R Z4535 u102 102),Z669,Z669⟩,⟨(R Z1736 u50 50),(R Z5577 u93 93),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u62 Z2367 62),Z6652,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,Z7803,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4989,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1926,(R Z5708 u102 102),Z1926,Z1926⟩,⟨(R Z2660 u116 116),Z6955,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3882,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,Z5255,Z1206,Z1206⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2873 u127 127),Z7324,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4376 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5477,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2270,Z6420,Z2270,Z2270⟩,⟨Z3071,Z7629,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4576,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1797,(R Z5599 u102 102),Z1797,Z1797⟩,⟨(R u63 Z2415 63),Z6735,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z5014,Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R Z5735 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2723,(R Z6993 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5277,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2171,(R Z5996 u31 31),Z2171,Z2171⟩,⟨Z2914,Z7385,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z582 76),Z4430,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1606,(R Z5513 u93 93),Z1606,Z1606⟩,⟨(R u76 Z2286 76),(R Z6493 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),(R Z7696 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4624,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u52 Z1824 52),Z5623,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2459,(R Z6796 u28 28),Z2459,Z2459⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1105,(R Z5208 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5765,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2770,Z7100,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1367 u31 31),Z5305,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2220,Z6076,Z2220,Z2220⟩,⟨(R u57 Z2945 57),Z7547,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,Z4474,Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R Z5539 u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,(R Z6568 u28 28),Z2336,Z2336⟩,⟨Z3317,(R Z7744 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z847 65),Z4700,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z5656 u102 102),Z1846,Z1846⟩,⟨(R u80 Z2498 80),Z6838,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z4968 u93 93) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,Z5684,Z1895,Z1895⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),Z6869,(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z3864,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),Z5239,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u102 102),Z5808,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z2834 63),(R Z7218 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4340,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1424 90),Z5452,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2247,Z6276,Z2247,Z2247⟩,⟨(R u57 Z3021 57),(R Z7599 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z678 u16 16),(R Z4546 u102 102),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u114 Z1752 114),(R Z5582 u93 93),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u126 Z2384 126),Z6664,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7823,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,Z4994,Z1030,Z1030⟩,⟨Z1933,(R Z5713 u102 102),Z1933,Z1933⟩,⟨(R Z2664 u116 116),(R Z6962 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5260 u102 102),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2877 u127 127),Z7331,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z532,(R Z4392 u93 93),Z532,Z532⟩,⟨(R u62 Z1509 62),Z5485,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2274,Z6436,Z2274,Z2274⟩,⟨(R Z3120 u122 122),(R (R Z7643 u28 28) u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),Z4584,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,(R Z5606 u102 102),Z1808,Z1808⟩,⟨Z2428,Z6743,Z2428,Z2428⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5745 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,(R Z7005 u31 31),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u122 122),Z6016,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2926 u116 116),Z7494,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z586 76),Z4440,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5519 u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2295,Z6504,Z2295,Z2295⟩,⟨(R u63 Z3228 63),Z7713,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4640,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u52 Z1828 52),Z5629,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6807,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5214,Z1118,Z1118⟩,⟨Z2024,Z5771,Z2024,Z2024⟩,⟨(R u62 Z2780 62),(R (R Z7128 u28 28) u31 31),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5418 u93 93),Z1375,Z1375⟩,⟨Z2224,Z6172,Z2224,Z2224⟩,⟨(R u121 Z2954 121),(R Z7569 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z626,Z4486,Z626,Z626⟩,⟨(R u65 Z1692 65),(R Z5547 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2345,(R Z6584 u31 31),Z2345,Z2345⟩,⟨Z3322,(R Z7753 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z856 65),Z4712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z5661 u102 102),Z1853,Z1853⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z897 114),(R Z4923 u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1865 u116 116),Z5668,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2544 121),(R Z6851 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R Z1127 u94 94),(R Z5222 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z5783,Z2047,Z2047⟩,⟨(R u126 Z2800 126),Z7145,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4246,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨Z2235,(R Z6200 u31 31),Z2235,Z2235⟩,⟨(R u121 Z2959 121),Z7581,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z647,(R Z4514 u102 102),Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z5556 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2354 62),(R Z6597 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R Z7767 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),(R Z4977 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1918 u102 102),Z5691,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2630,(R Z6891 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z2854,(R Z7258 u31 31),Z2854,Z2854⟩⟩,⟨⟨(R u90 Z486 90),Z4352,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),(R Z5462 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨(R u121 Z3046 121),Z7613,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z693 80),Z4560,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3385,Z7834,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5002 u102 102),Z1046,Z1046⟩,⟨Z1943,(R Z5723 u102 102),Z1943,Z1943⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6973 u31 31),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4068 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5266 u102 102),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2151,(R Z5918 u31 31),Z2151,Z2151⟩,⟨(R u52 Z2890 52),(R Z7356 u28 28),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4412 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1585,Z5500,Z1585,Z1585⟩,⟨Z2279,(R Z6457 u31 31),Z2279,Z2279⟩,⟨(R u62 Z3191 62),Z7663,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4602,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1817,Z5614,Z1817,Z1817⟩,⟨(R Z2448 u127 127),Z6757,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,Z5034,Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z5754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2751,Z7023,Z2751,Z2751⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4116,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5290,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z7508,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4452,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5527 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2319 u61 61),Z6532,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3301 126),(R (R Z7735 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z811,Z4660,Z811,Z811⟩,⟨Z1833,Z5644,Z1833,Z1833⟩,⟨Z2488,Z6818,Z2488,Z2488⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z909 114),Z4932,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1869 u116 116),Z5673,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3835,Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5231 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z5792,Z2055,Z2055⟩,⟨(R u126 Z2813 126),Z7155,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4322,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2239,Z6248,Z2239,Z2239⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R Z4524 u102 102),Z652,Z652⟩,⟨Z1712,(R Z5568 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2362 62),Z6632,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z7795 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4983,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1922 u102 102),Z5702,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2656,(R Z6922 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),Z5251,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),Z5832,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2863,Z7321,Z2863,Z2863⟩⟩,⟨⟨(R Z517 u12 12),Z4362,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1464,Z5471,Z1464,Z1464⟩,⟨(R Z2267 u12 12),(R Z6409 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3059 121),Z7622,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,Z5595,Z1793,Z1793⟩,⟨(R u63 Z2409 63),Z6724,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5010 u102 102),Z1056,Z1056⟩,⟨Z1949,(R Z5730 u102 102),Z1949,Z1949⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z6983 u31 31),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4082,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),Z5273,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2162,Z5984,Z2162,Z2162⟩,⟨Z2908,(R Z7366 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4424,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5506,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u76 Z2283 76),Z6476,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3195 126),(R Z7689 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4612,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u52 Z1821 52),Z5620,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2452 u127 127),Z6775,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3759,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1101,Z5049,Z1101,Z1101⟩,⟨(R u71 Z2013 71),Z5759,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2766,(R Z7059 u31 31),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),Z4206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z2207,(R Z6061 u28 28),Z2207,Z2207⟩,⟨(R u57 Z2939 57),Z7521,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z605,Z4462,Z605,Z605⟩,⟨Z1659,(R (R Z5535 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2326,(R Z6548 u28 28),Z2326,Z2326⟩,⟨(R u126 Z3305 126),(R (R Z7740 u28 28) u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1837 52),(R Z5653 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u80 Z2493 80),(R Z6829 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z4954,Z958,Z958⟩,⟨Z1879,Z5678,Z1879,Z1879⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z6865,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5236 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2075,Z5798,Z2075,Z2075⟩,⟨(R u63 Z2827 63),(R Z7178 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u90 Z476 90),Z4334,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨Z2243,Z6264,Z2243,Z2243⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z675 u16 16),(R Z4536 u102 102),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1738 u50 50),(R Z5578 u93 93),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u62 Z2368 62),Z6656,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3359,Z7805,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4991 u102 102),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1927,(R Z5709 u102 102),Z1927,Z1927⟩,⟨(R Z2661 u116 116),Z6959,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z5256,Z1210,Z1210⟩,⟨(R u121 Z2121 121),Z5845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2874,Z7325,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4380 u93 93) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1472 u61 61),Z5478,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2271,Z6424,Z2271,Z2271⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7633 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4578,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1799,(R Z5601 u102 102),Z1799,Z1799⟩,⟨(R u63 Z2417 63),(R Z6738 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u93 93),Z5018,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1984 7),(R Z5736 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2726,(R Z6995 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5278,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2173,Z6004,Z2173,Z2173⟩,⟨Z2920,Z7489,Z2920,Z2920⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4432,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5514 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u76 Z2287 76),(R Z6496 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),(R Z7697 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4631,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1825,Z5625,Z1825,Z1825⟩,⟨(R Z2475 u64 64),Z6799,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z5209,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2771,Z7101,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z421 65),Z4216,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨Z2221,Z6084,Z2221,Z2221⟩,⟨(R u57 Z2946 57),Z7548,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,Z4478,Z620,Z620⟩,⟨(R u1 Z1677 1),(R (R Z5540 u93 93) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2339,(R Z6572 u31 31),Z2339,Z2339⟩,⟨Z3318,(R Z7749 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5658 u102 102),Z1848,Z1848⟩,⟨(R u80 Z2500 80),(R (R Z6839 u28 28) u31 31),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z4970 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5685,Z1897,Z1897⟩,⟨Z2613,Z6874,Z2613,Z2613⟩⟩,⟨⟨(R Z297 u102 102),Z3866,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1167 71),Z5240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u102 102),Z5809,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2836 63),(R (R Z7248 u28 28) u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4342,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5454 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2248,Z6284,Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z7601 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4548 u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u114 Z1754 114),(R Z5584 u93 93),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u126 Z2386 126),Z6672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,Z7827,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z4995,Z1032,Z1032⟩,⟨Z1934,(R Z5714 u102 102),Z1934,Z1934⟩,⟨Z2665,Z6964,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z3922,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5261 u102 102),Z1223,Z1223⟩,⟨(R u121 Z2128 121),Z5863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z7332,Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4396 u93 93),Z535,Z535⟩,⟨(R u62 Z1510 62),Z5486,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2275 76),Z6440,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7646 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z746 71),Z4590,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1813,Z5608,Z1813,Z1813⟩,⟨Z2431,Z6744,Z2431,Z2431⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5024,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5747 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2740 u61 61),(R Z7008 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4108,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1316 90),Z5285,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2185 u122 122),Z6020,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2927 u116 116),Z7495,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z587 76),Z4442,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1637,(R (R Z5521 u93 93) u102 102),Z1637,Z1637⟩,⟨Z2304,Z6508,Z2304,Z2304⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7714,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4644,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1829,Z5630,Z1829,Z1829⟩,⟨Z2482,(R Z6808 u28 28),Z2482,Z2482⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R u62 Z2781 62),(R Z7130 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨(R u121 Z2955 121),Z7571,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4494,Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z5548 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2346,(R Z6585 u31 31),Z2346,Z2346⟩,⟨Z3323,(R Z7755 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z859,Z4716,Z859,Z859⟩,⟨Z1855,Z5663,Z1855,Z1855⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6844 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u90 Z899 90) 114),Z4924,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1866,Z5669,Z1866,Z1866⟩,⟨(R u121 Z2547 121),(R Z6852 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z265,Z3829,Z265,Z265⟩,⟨(R Z1128 u94 94),(R Z5223 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2048,Z5784,Z2048,Z2048⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7148,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4248,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,Z5433,Z1384,Z1384⟩,⟨Z2236,Z6212,Z2236,Z2236⟩,⟨(R u121 Z2960 121),Z7584,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4516 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2356 62),(R Z6600 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,(R Z7779 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4979,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1919 u102 102),Z5698,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2632,(R Z6892 u31 31),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3876,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5247 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5820,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z7283,Z2855,Z2855⟩⟩,⟨⟨Z493,Z4356,Z493,Z493⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5465,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2259,Z6380,Z2259,Z2259⟩,⟨(R u121 Z3047 121),Z7614,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4562,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2402,Z6718,Z2402,Z2402⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5004 u102 102),Z1047,Z1047⟩,⟨Z1945,(R Z5725 u102 102),Z1945,Z1945⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6976,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,⟨(R Z1231 u84 84),Z5268,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,⟨(R u52 Z2897 52),(R Z7358 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4414 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1600 u93 93),Z5501,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2280,(R Z6460 u31 31),Z2280,Z2280⟩,⟨(R u62 Z3192 62),Z7672,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z787 80),Z4603,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2449,Z6760,Z2449,Z2449⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,⟨Z1088,Z5039,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5756,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,Z7024,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z370 71),Z4196,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5293,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2194,Z6056,Z2194,Z2194⟩,⟨(R u57 Z2935 57),(R Z7512 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4456,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1651 80),(R Z5529 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2320 u61 61),(R (R Z6533 u28 28) u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3302 126),(R (R Z7736 u28 28) u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4662,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),Z5645,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u80 Z2489 80),(R Z6819 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 (R u90 Z910 90) 114),Z4934,(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R Z1870 u116 116),Z5675,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u114 Z2596 114),Z6859,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5232 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,Z5793,Z2062,Z2062⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7158,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4328 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,(R Z5443 u102 102),Z1390,Z1390⟩,⟨Z2240,Z6252,Z2240,Z2240⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7591 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z657,(R Z4526 u102 102),Z657,Z657⟩,⟨Z1723,(R Z5569 u93 93),Z1723,Z1723⟩,⟨(R u62 Z2364 62),Z6636,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,Z7798,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z982 20),Z4986,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨Z2658,(R Z6923 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5253,Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z5833,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2864,(R Z7322 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z519,Z4364,Z519,Z519⟩,⟨(R (R Z1469 u31 31) u61 61),Z5474,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2268 u12 12),(R Z6412 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z3060 121),Z7623,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4571,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,Z5596,Z1794,Z1794⟩,⟨(R u63 Z2411 63),Z6727,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1062,Z5012,Z1062,Z1062⟩,⟨Z1950,(R Z5733 u102 102),Z1950,Z1950⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6988,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,Z5274,Z1235,Z1235⟩,⟨Z2164,Z5988,Z2164,Z2164⟩,⟨Z2912,(R Z7369 u31 31),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z580 76),(R Z4426 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1604 u127 127),(R Z5509 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u76 Z2284 76),Z6484,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3197 126),(R Z7691 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4614,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1822,Z5621,Z1822,Z1822⟩,⟨(R Z2453 u127 127),Z6793,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3760,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1102,Z5052,Z1102,Z1102⟩,⟨(R u71 Z2016 71),Z5761,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2767,Z7095,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),(R Z4210 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5303,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2210,(R Z6064 u28 28),Z2210,Z2210⟩,⟨(R u57 Z2940 57),(R (R Z7522 u28 28) u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z606,Z4464,Z606,Z606⟩,⟨(R u1 Z1663 1),(R (R Z5537 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,(R Z6552 u28 28),Z2330,Z2330⟩,⟨(R u126 Z3306 126),(R Z7741 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1838 52),(R Z5654 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u80 Z2495 80),(R Z6830 u31 31),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z4966 u93 93),Z961,Z961⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z6866,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u71 Z1161 71),Z5237,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z5799,Z2076,Z2076⟩,⟨(R u63 Z2830 63),Z7216,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4336,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1421 90),Z5449,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2244,Z6268,Z2244,Z2244⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7596 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4540 u102 102),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u114 Z1741 114),(R Z5579 u93 93),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u126 Z2377 126),Z6660,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7808,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z4992,Z1023,Z1023⟩,⟨Z1928,(R Z5710 u102 102),Z1928,Z1928⟩,⟨(R Z2662 u116 116),Z6960,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5258 u102 102),Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z5847,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2875 u127 127),Z7326,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4384 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5479,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2272 76),Z6428,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7634 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4580,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1802,(R Z5603 u102 102),Z1802,Z1802⟩,⟨(R u63 Z2420 63),Z6740,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u93 93),Z5019,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1986 7),(R Z5743 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2729,(R Z6997 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4096,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5280,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z2924,Z7490,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4434,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5517 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u76 Z2288 76),(R Z6497 u31 31),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3207 126),(R Z7701 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4632,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u52 Z1826 52),Z5627,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6805,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5769,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2772,Z7107,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5308,Z1372,Z1372⟩,⟨Z2222,Z6088,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7553,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4480,Z621,Z621⟩,⟨(R u1 Z1678 1),(R Z5544 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2342,(R Z6576 u31 31),Z2342,Z2342⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),Z4703,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R Z5659 u102 102),Z1849,Z1849⟩,⟨Z2501,(R Z6840 u28 28),Z2501,Z2501⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z4971 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1908,Z5688,Z1908,Z1908⟩,⟨(R u52 Z2619 52),Z6878,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3868,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),Z5242,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),Z5811,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2839 63),(R Z7250 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4344,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1427,(R Z5457 u102 102),Z1427,Z1427⟩,⟨Z2250,Z6292,Z2250,Z2250⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7602 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 Z680 80),Z4554,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u114 Z1758 114),(R Z5587 u102 102),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2390 126),Z6677,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z7829,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,Z4997,Z1038,Z1038⟩,⟨Z1935,(R Z5715 u102 102),Z1935,Z1935⟩,⟨(R u52 Z2671 52),Z6965,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3966,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5263 u102 102),Z1224,Z1224⟩,⟨Z2131,Z5864,Z2131,Z2131⟩,⟨(R u52 Z2884 52),(R Z7333 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z538,(R Z4403 u93 93),Z538,Z538⟩,⟨(R u62 Z1515 62),Z5489,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,Z6452,Z2276,Z2276⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7647 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z748 71),Z4592,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5610,Z1814,Z1814⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5027,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5748 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2741 u61 61),Z7011,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4110,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),Z5287,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),Z6040,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2928,Z7500,Z2928,Z2928⟩⟩,⟨⟨(R u76 Z588 76),Z4444,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u80 Z1638 80),(R Z5522 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7731,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4654,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u52 Z1830 52),Z5633,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u80 Z2484 80),(R Z6809 u31 31),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),Z5217,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,Z5779,Z2041,Z2041⟩,⟨(R u62 Z2786 62),(R Z7133 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5424 u93 93),Z1377,Z1377⟩,⟨Z2232,Z6188,Z2232,Z2232⟩,⟨(R u121 Z2956 121),Z7577,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4495,Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5549 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2347,(R Z6588 u31 31),Z2347,Z2347⟩,⟨Z3324,(R Z7759 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z864,Z4722,Z864,Z864⟩,⟨Z1857,Z5664,Z1857,Z1857⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6845 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),Z4925,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1867 u116 116),Z5670,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2548 121),(R Z6855 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1129,(R Z5227 u93 93),Z1129,Z1129⟩,⟨Z2052,Z5786,Z2052,Z2052⟩,⟨(R u126 Z2807 126),Z7153,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4316 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1386,Z5435,Z1386,Z1386⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R u121 Z2961 121),(R (R Z7588 u28 28) u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4518 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5564 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2358 62),Z6616,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3339,(R Z7783 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),Z4981,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1920 u102 102),Z5699,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2651,Z6919,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3877,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z7307,Z2857,Z2857⟩⟩,⟨⟨(R Z514 u12 12),Z4358,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1452,Z5466,Z1452,Z1452⟩,⟨(R Z2264 u12 12),Z6404,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3048 121),Z7615,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,Z4563,Z705,Z705⟩,⟨Z1790,Z5593,Z1790,Z1790⟩,⟨(R u63 Z2404 63),Z6720,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R Z5005 u102 102),Z1049,Z1049⟩,⟨Z1946,(R Z5727 u102 102),Z1946,Z1946⟩,⟨(R u52 Z2683 52),Z6978,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4072,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,Z5270,Z1232,Z1232⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨(R Z2902 u64 64),(R Z7359 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4416 u93 93),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5503,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u76 Z2281 76),Z6468,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3193 62),Z7675,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 Z788 80),Z4608,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1819,Z5617,Z1819,Z1819⟩,⟨(R Z2450 u127 127),(R Z6770 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3756,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1098,Z5040,Z1098,Z1098⟩,⟨(R u71 Z2010 71),Z5757,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2761,Z7027,Z2761,Z2761⟩⟩,⟨⟨Z387,(R Z4200 u93 93),Z387,Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5294,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2196,Z6057,Z2196,Z2196⟩,⟨(R u57 Z2936 57),(R Z7513 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z599,Z4458,Z599,Z599⟩,⟨(R u80 Z1652 80),(R Z5530 u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2321 u61 61),(R (R Z6536 u28 28) u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3303 126),(R (R Z7737 u28 28) u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),Z5648,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u80 Z2490 80),(R Z6820 u31 31),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),Z4935,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨(R u114 Z2605 114),Z6863,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z271,Z3858,Z271,Z271⟩,⟨(R u7 Z1145 7),(R Z5233 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5794,Z2064,Z2064⟩,⟨Z2825,Z7163,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z472 90),Z4330,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨Z2241,(R Z6256 u28 28),Z2241,Z2241⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z660,(R Z4528 u102 102),Z660,Z660⟩,⟨Z1734,(R Z5570 u93 93),Z1734,Z1734⟩,⟨(R u62 Z2365 62),Z6644,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z7799,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4988,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨Z2659,(R Z6950 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1200 20),Z5254,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2117 121),Z5835,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2872 u127 127),(R Z7323 u31 31),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4372 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5476,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2269,(R Z6416 u31 31),Z2269,Z2269⟩,⟨(R Z3069 u127 127),Z7627,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4572,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1796,(R Z5598 u102 102),Z1796,Z1796⟩,⟨(R u63 Z2413 63),Z6731,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),Z5013,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z5734 u102 102),Z1977,Z1977⟩,⟨Z2719,(R (R Z6992 u28 28) u31 31),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),Z4086,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2169,(R Z5992 u28 28),Z2169,Z2169⟩,⟨Z2913,Z7383,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z581 76),(R Z4428 u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5512 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2285,Z6492,Z2285,Z2285⟩,⟨(R u126 Z3198 126),(R Z7694 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4616,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1823,Z5622,Z1823,Z1823⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3762,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5763,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2769,(R Z7097 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),(R Z4212 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5304,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2217,(R Z6068 u31 31),Z2217,Z2217⟩,⟨(R u57 Z2941 57),Z7542,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4472 u102 102),Z609,Z609⟩,⟨(R u1 Z1666 1),(R (R Z5538 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,(R Z6560 u28 28),Z2332,Z2332⟩,⟨(R Z3315 u127 127),(R Z7743 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5655 u102 102),Z1845,Z1845⟩,⟨Z2497,Z6834,Z2497,Z2497⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z4967 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z5682,Z1894,Z1894⟩,⟨(R (R u114 Z2611 114) u122 122),Z6868,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z3863,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),Z5238,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u102 102),Z5800,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2832,(R Z7217 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z479 76),Z4338,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5451,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2245,Z6272,Z2245,Z2245⟩,⟨(R u57 Z3020 57),(R Z7598 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z677,(R Z4544 u102 102),Z677,Z677⟩,⟨(R u114 Z1746 114),(R Z5581 u93 93),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 Z2380 126),Z6661,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7822,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,Z4993,Z1028,Z1028⟩,⟨Z1931,(R Z5712 u102 102),Z1931,Z1931⟩,⟨(R Z2663 u116 116),(R Z6961 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5259 u102 102),Z1217,Z1217⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2876 u127 127),Z7327,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4388 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),Z5484,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2273,Z6432,Z2273,Z2273⟩,⟨(R (R Z3119 u116 116) u122 122),Z7639,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5604 u102 102),Z1805,Z1805⟩,⟨Z2423,Z6741,Z2423,Z2423⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u93 93),Z5021,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1987 7),(R Z5744 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2732,(R Z7003 u31 31),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z363 71),Z4102,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5282,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨(R Z2925 u116 116),(R Z7491 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4436,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5518 u93 93),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2289,(R Z6500 u31 31),Z2289,Z2289⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7702 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4636,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1827,Z5628,Z1827,Z1827⟩,⟨(R (R Z2478 u16 16) u64 64),Z6806,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z5211 u102 102),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5770,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2774 62),(R Z7119 u31 31),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5310,Z1373,Z1373⟩,⟨Z2223,(R Z6136 u31 31),Z2223,Z2223⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7568 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z625,Z4484,Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5546 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2344,(R Z6580 u31 31),Z2344,Z2344⟩,⟨Z3321,(R Z7751 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5660 u102 102),Z1851,Z1851⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z4972 u93 93),Z969,Z969⟩,⟨Z1911,Z5689,Z1911,Z1911⟩,⟨(R u52 Z2620 52),Z6887,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5243,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,Z5812,Z2081,Z2081⟩,⟨Z2848,(R Z7254 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u90 Z483 90),Z4350,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1430 76),(R Z5459 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7608,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z683,Z4556,Z683,Z683⟩,⟨(R Z1760 u102 102),Z5588,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z2393 126),Z6692,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z7831,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,Z4999,Z1041,Z1041⟩,⟨Z1936,(R Z5718 u102 102),Z1936,Z1936⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6971,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5264 u102 102),Z1228,Z1228⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨(R u52 Z2885 52),(R Z7334 u31 31),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z545,(R Z4404 u93 93),Z545,Z545⟩,⟨(R u62 Z1516 62),Z5491,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2277 76),(R Z6453 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7654 u31 31),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4594,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨Z2438,Z6753,Z2438,Z2438⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,Z5031,Z1080,Z1080⟩,⟨(R u7 Z1995 7),(R Z5750 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2743 u61 61),Z7012,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),Z5288,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2187 u122 122),Z6048,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2929 u116 116),Z7501,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4450,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5523 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2316 u61 61),Z6516,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7733 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z804 80),Z4655,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1831,Z5634,Z1831,Z1831⟩,⟨Z2485,Z6811,Z2485,Z2485⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),Z5219,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2042,Z5780,Z2042,Z2042⟩,⟨(R u62 Z2787 62),(R Z7139 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨Z1378,(R Z5428 u93 93),Z1378,Z1378⟩,⟨Z2233,Z6192,Z2233,Z2233⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,Z4506,Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5552 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2348,(R Z6589 u31 31),Z2348,Z2348⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z876 20),Z4724,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1859,Z5665,Z1859,Z1859⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6849 u31 31),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32883 ok32883)
