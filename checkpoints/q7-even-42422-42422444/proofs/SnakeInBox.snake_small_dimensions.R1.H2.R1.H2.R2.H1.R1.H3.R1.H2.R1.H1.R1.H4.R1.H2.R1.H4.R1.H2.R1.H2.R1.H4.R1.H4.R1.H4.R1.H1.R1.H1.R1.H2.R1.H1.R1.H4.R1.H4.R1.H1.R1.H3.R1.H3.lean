import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s41740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 909828290133966874) (lf 57349)) (node (lf 10805829783) (lf 105562445234240) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 8043645207327418089526) (lf 125907571876035) (lf 125907571876035)) (node (lf 729121) (lf 1130525563401519142) (lf 729121) (lf 729121))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 7453376409769309945894) (lf 79791760605864921497911300)) (node (lf 100067236438150) (lf 963856087935942684) (lf 100067236438150) (lf 100067236438150)) (node (lf 1044945627757707400) (lf 131956697071716) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 7453160220494521352200) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879587985) (lf 3506547) (lf 8781650087062056714310) (lf 11879587985)) (node (lf 385063) (lf 963864884028997672) (lf 385063) (lf 385063)) (node (lf 14430150867) (lf 1026937270118940756) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 8781559980984648679432) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12416458889) (lf 981879282806915083) (lf 12416458889) (lf 12416458889)) (node (lf 828762948696850582) (lf 8855256905078282829868) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601495457864) (lf 1130491477332590612) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775456473) (lf 7305586274501646270484) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335429) (lf 3178785) (lf 7305703374689027883040) (lf 1335429)) (node (lf 12953329809) (lf 1026937272333533268) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 8855392018564662329398) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 1130525564072607792) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3211601) (lf 891813893100847152) (lf 1155085)) (node (lf 10994466657705893576714) (lf 7822239228152575868956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15772377291) (lf 8043735284817523802176) (lf 15772377291) (lf 15772377291)) (node (lf 13355929156955920744490) (lf 6493974564656153624584) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 14227767336) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 8855491117547673960538) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 7305577262904345001996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10404368998033136959498) (lf 1026920777309929479) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362575901) (lf 8412580083304722071596) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625001034) (lf 138001058545686) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 8781623044573571514400) (lf 2483101701)) (node (lf 12013887651) (lf 1080981565829988363) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 125357211287616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 8781695110963702595632) (lf 81605370723245044590002182)) (node (lf 33538124898341) (lf 7379562406379015110684) (lf 33538124898341) (lf 33538124898341)) (node (lf 129757137633420) (lf 8855464081656258527296) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584194661) (lf 7453232278088559411208) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295474325) (lf 85770967498780) (lf 14295474325) (lf 14295474325)) (node (lf 864788446912544912) (lf 109958008471592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 138002266234954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 828750301761896460) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477269) (lf 14228217940) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 8855392013067104190508) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241869909) (lf 1130522264061280282) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3326257) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 15369281669) (lf 128652189450342) (lf 15369281669) (lf 15369281669)) (node (lf 5973286921) (lf 14227914836) (lf 5973286921) (lf 5973286921)) (node (lf 62129454243881) (lf 8190984947447971807240) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 3359083) (lf 1044957171689521246) (lf 1187857)) (node (lf 95119232770189) (lf 9150539909450900865052) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8634058121173113978952) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 999900281473581064) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805764245) (lf 9060532264) (lf 10805764245) (lf 10805764245)) (node (lf 12349489316) (lf 1080989262411497512) (lf 12349489316) (lf 12349489316)) (node (lf 8191327264458147414166) (lf 1130531058946473992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 8781442889593360089100) (lf 974935) (lf 974935))) (node (node (lf 990879889489084564) (lf 16107044871) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 8855491092258906521644) (lf 14161584323) (lf 14161584323)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 828750302701420570) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548869) (lf 3293463) (lf 1071957876719599642) (lf 548869)) (node (lf 14966579351) (lf 1116998270033264704) (lf 14966579351) (lf 14966579351)) (node (lf 14295834821) (lf 7822320307239519846454) (lf 14295834821) (lf 14295834821)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939))) (node (node (lf 13490004101) (lf 3211591) (lf 8781559997477323096102) (lf 13490004101)) (node (lf 57727112241189) (lf 6715389547731715719196) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 16643981414) (lf 1663051) (lf 1663051)) (node (lf 131957033566408) (lf 8781325793804024987656) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1812111379) (lf 3424633) (lf 8781695132953935151192) (lf 1812111379)) (node (lf 11879702695) (lf 1080958476085461032) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1080980466318491732) (lf 14698602707) (lf 14698602707)) (node (lf 131407344681134) (lf 8560289124092278980616) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 828750302433935496) (lf 1053936880133685292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1107986675685179542) (lf 116559775957036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384969) (lf 1130500273425743892) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315186392) (lf 7969687075554907602964) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1335431) (lf 3391779) (lf 8781442900588476366880) (lf 1335431)) (node (lf 2885984291) (lf 1080980467862077524) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425509) (lf 118759604789336) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 1071957878195994672) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 8855256896282189807644) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 9150539929242110165056) (lf 14832722117) (lf 14832722117)) (node (lf 131407411962027) (lf 7453205256490795139080) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446953) (lf 15704342568) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573217476) (lf 1117018059967348836) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731804336) (lf 8559955859918876213260) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 711654513434574986) (lf 1080963975187660854) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532527) (lf 9150449846254446313516) (lf 532527) (lf 532527)) (node (lf 12765570287405265141786) (lf 1130525562327777302) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105565) (lf 8560262109091584475156) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 828753601907441700) (lf 4630618117)) (node (lf 55528088969251) (lf 1053962168901124186) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 136352327729216) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 1130534362850115672) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433745) (lf 3514795) (lf 999906881764573252) (lf 1433745)) (node (lf 26941055082509) (lf 8412580074508629049372) (lf 26941055082509) (lf 26941055082509)) (node (lf 778319) (lf 8855491103254022799424) (lf 778319) (lf 778319)) (node (lf 16175177963) (lf 8781397851398063046664) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256632915856606773254) (lf 1105960) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1080969475564880016) (lf 963886874261880872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748167) (lf 1130485978969063432) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7305649320498383061004) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280076) (lf 14630469639) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441808032) (lf 963864885103083564) (lf 140750441808032) (lf 140750441808032)) (node (lf 6241820701) (lf 1130493677161185312) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 3244351) (lf 828755801064947750) (lf 73735)) (node (lf 56628003282983) (lf 136348770959462) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125765) (lf 119861129461846) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 7231790284410349322248) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139277) (lf 3342701) (lf 8191246189211708604484) (lf 139277)) (node (lf 1062946280693907620) (lf 981870487519576092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 925775) (lf 1053952271081848904) (lf 925775) (lf 925775)) (node (lf 62129856897071) (lf 7453367386077380771848) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805764233) (lf 131950724382760) (lf 10805764233) (lf 10805764233)) (node (lf 12349374612) (lf 136347495743528) (lf 12349374612) (lf 12349374612)) (node (lf 9076798001593970114710) (lf 1130488178260787212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1044936278015803404) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 109963377180726) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 1130514568150859812) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 8781650062872800903194) (lf 548875)) (node (lf 2214830097) (lf 1026930675263766600) (lf 2214830097) (lf 2214830097)) (node (lf 125907571875973) (lf 900819987877920822) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 1130522265135022122) (lf 15772459235) (lf 15772459235))) (node (node (lf 106507) (lf 3342663) (lf 8781650069469870669862) (lf 106507)) (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 7822320312737077985344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 7231817306008113594376) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 954863182198259752) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9150666041026793046100) (lf 14698569875) (lf 14698569875)) (node (lf 7584210993) (lf 5682263784414951669772) (lf 7584210993) (lf 7584210993))) (node (node (lf 972878685320429704) (lf 12214255623) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622839) (lf 11543560236) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1130525562193559572) (lf 16711885013) (lf 16711885013)) (node (lf 1153058409375531192) (lf 7305649324896429572116) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1044936279357980704) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 981902375571374166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113812943986883) (lf 1026920777444524086) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062977070778040516) (lf 138004682702958) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11610988677) (lf 3359063) (lf 7969885249331675054128) (lf 11610988677)) (node (lf 1053937981860438154) (lf 116558702215196) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906463885) (lf 8855401031261475225664) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234498218) (lf 8781370829800298774536) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 117108525670547) (lf 9060024331) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191824) (lf 963875879145439272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573102740) (lf 1080992560946430054) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 811091) (lf 5903651734897633214476) (lf 811091) (lf 811091))) (node (node (lf 981871590588432522) (lf 1116992772475125814) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1432179869500162078) (lf 900814490319781932) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 120410684874907) (lf 1130493676758532122) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640652382) (lf 7305631311597431685142) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8560081973902582349860) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 1053967664244621323) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933166964745) (lf 125357748158536) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118569510) (lf 1130534363923857512) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695883) (lf 3457381) (lf 1044943977549987910) (lf 1695883)) (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 8043735289215570313288) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 828759097586614280) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279781031942) (lf 109960223064104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 1080980466318344232) (lf 1499315) (lf 1499315)) (node (lf 135804250415303) (lf 1130494775062216712) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 8191102043237306908684) (lf 958565) (lf 958565))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 8855419034664868462636) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 138001058627616) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 3408193) (lf 882806693175001126) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 1117024658043895920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 136353804124246) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738601) (lf 8559955857719852957704) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3342703) (lf 8560262135479863541828) (lf 3288604689)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 1513271052682723344) (lf 8043744303011894837332) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7449960527) (lf 7453376393276635529224) (lf 7449960527) (lf 7449960527))) (node (node (lf 14563860617) (lf 11543085067) (lf 14563860617) (lf 14563860617)) (node (lf 30239992635415) (lf 7084369473998944649260) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1130496974353940492) (lf 66526426882133) (lf 66526426882133)) (node (lf 136356019486902) (lf 7969885229540465754124) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 6375612447) (lf 900825483422728203) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 125356540198966) (lf 1613893) (lf 1613893)) (node (lf 122610177982622) (lf 1130496976098770982) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260687) (lf 828755800259641370) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7305658338692754096160) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1080973870792310856) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 138001058758704) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3244363) (lf 1044936280029069354) (lf 1155211)) (node (lf 10920940888539839889416) (lf 8855211860285916020764) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698537163) (lf 900825485436059712) (lf 14698537163) (lf 14698537163)) (node (lf 58830516477995) (lf 8559982879317617229832) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 1080963973643681832) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 9150611998930776129622) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 6272559594774731063308) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029725442067) (lf 864791188308672523) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581241) (lf 7379562415175108132908) (lf 1581241) (lf 1581241)) (node (lf 51133398212635) (lf 1130493676490096662) (lf 51133398212635) (lf 51133398212635)) (node (lf 893021) (lf 8781442893991406600212) (lf 893021) (lf 893021)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 8191246169420499304480) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 117656804704342) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 109964048269376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070777794724) (lf 1130514570432561222) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 647185) (lf 3391835) (lf 8560262124484747264048) (lf 647185)) (node (lf 26941055131685) (lf 10469818396) (lf 26941055131685) (lf 26941055131685)) (node (lf 120959836651660) (lf 8855419045659984740416) (lf 120959836651660) (lf 120959836651660)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613))) (node (node (lf 1220741) (lf 10470088732) (lf 1220741) (lf 1220741)) (node (lf 132504104607919) (lf 1080969471201902632) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 137999716098084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 13422878792) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 8043735273822407524396) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224362949183415074970) (lf 138001058578458) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303889133760) (lf 7305649325995941199894) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 1044936279626416164) (lf 10000375941)) (node (lf 15369281699) (lf 1080989262411497483) (lf 15369281699) (lf 15369281699)) (node (lf 4899512329) (lf 136352864600136) (lf 4899512329) (lf 4899512329)) (node (lf 57731273498697) (lf 6124949611188743929864) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 3408231) (lf 1044946176573243466) (lf 1433759)) (node (lf 90673421238059478307602444) (lf 8633977032190565351452) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 882806691161735176) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708439) (lf 117656804573224) (lf 14429708439) (lf 14429708439)) (node (lf 12282388627) (lf 1117010363385823272) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 8781415867995595816972) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 1138790) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 8855464070661142249516) (lf 5570617411) (lf 5570617411)) (node (lf 6376087639) (lf 1130522264463933472) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 8560181045397803286550) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3522881) (lf 999900283486847014) (lf 1122313)) (node (lf 100617059360931) (lf 10469310492) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595131529) (lf 131956025983066) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 6493929528659879837704) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10805715085) (lf 3482023) (lf 8781560015069509140550) (lf 10805715085)) (node (lf 7449485359) (lf 11543085096) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 9150548947436481200212) (lf 5704933443) (lf 5704933443)) (node (lf 110620845065368920025317422) (lf 8781541966586139164680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563942549) (lf 954857688062918700) (lf 14563942549) (lf 14563942549)) (node (lf 101717107957927) (lf 8043600165833586163756) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1130525561656688652) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988264583256) (lf 8191327223218675843084) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253975) (lf 981890281211904064) (lf 253975) (lf 253975)) (node (lf 11953868501719538221060) (lf 136351656640566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 778329) (lf 1130511269750145062) (lf 778329) (lf 778329)) (node (lf 3195157) (lf 8781415875692177211418) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 972878684917268506) (lf 90117)) (node (lf 14966595743) (lf 1053947873035026439) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 8412580088802280210486) (lf 14295802051) (lf 14295802051)) (node (lf 1585318752055656480) (lf 1071947978631921702) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 9740205152082650513412) (lf 3260741) (lf 7969885243834116915238) (lf 9740205152082650513412)) (node (lf 819750800901554310) (lf 981870486713860124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 136354743648356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 7969669054559328321544) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721505079361672) (lf 3252619) (lf 8560262138778398425162) (lf 792721505079361672)) (node (lf 7449468967) (lf 981879282806915112) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913600174) (lf 8191327221019652587528) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14563942537) (lf 1026915279751708683) (lf 14563942537) (lf 14563942537)) (node (lf 1107986675685277862) (lf 9150404810258172526636) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 119311441764553) (lf 1130493676355878932) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185305) (lf 7969669061156398088212) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597573) (lf 3211553) (lf 7969786161343779700768) (lf 1597573)) (node (lf 864779649745649808) (lf 1026937269984591883) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 9150539923744552026166) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598382910851810972958756) (lf 1130534360165761072) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 24740152582149) (lf 3244369) (lf 972878686393663536) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 8043600157037493141532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 8412670166292385923136) (lf 129206509461699) (lf 129206509461699)) (node (lf 13355938164155175485482) (lf 828750301493461000) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1243008891726479364) (lf 3539325) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 62126769446957) (lf 14630469672) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 9150639022727563657306) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445818464107210014896) (lf 7453151215494289850380) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87421711769747) (lf 1026920779927552054) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 864785693300752428) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955625000986) (lf 1130512368188047382) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056429) (lf 7969885233938512265236) (lf 2056429) (lf 2056429)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 8781650066171335786528) (lf 4630585349)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 12885737536) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 1130531063375659082) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 3408225) (lf 891820490707484740) (lf 1187979)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1053947873035337792) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7969741112153366380552) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408773) (lf 1080949679992307723) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880044) (lf 1053952271081603112) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151126) (lf 138003608412254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7305631306099873546252) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 14362402902) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115221553312) (lf 9150539918246993887276) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241869853) (lf 1130525562596212762) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 8560081966206000955414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 8191246171619522560036) (lf 13221798021)) (node (lf 1026915284114751620) (lf 131950455947366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028745) (lf 128657088397396) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755017) (lf 8781280757807751200776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 3391851) (lf 1071978769453793374) (lf 1140957193)) (node (lf 97318390243469) (lf 8043744272225569259548) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1026930673049174088) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929871) (lf 1044936277747367944) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659209) (lf 9328967720) (lf 10134659209) (lf 10134659209)) (node (lf 12349489300) (lf 1117018059967332392) (lf 12349489300) (lf 12349489300)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974903) (lf 909828289194442764) (lf 974903) (lf 974903))) (node (node (lf 990879889489084556) (lf 16107044875) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 778319) (lf 1130496975964553252) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3326231) (lf 8191246166121964421146) (lf 286727)) (node (lf 999887088878043286) (lf 954873081225707592) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15369576645) (lf 7896107283534492270646) (lf 15369576645) (lf 15369576645)) (node (lf 7181492323) (lf 1130511270018580522) (lf 7181492323) (lf 7181492323))) (node (node (lf 13490069641) (lf 3227975) (lf 8191327237512327004198) (lf 13490069641)) (node (lf 26940786663433) (lf 94568469331996) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 131957099724906) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080077512) (lf 5903651732698609958920) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1812127763) (lf 3449251) (lf 8781695136252470034526) (lf 1812127763)) (node (lf 16040468655) (lf 1116987273641295912) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1117009263874326612) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 8781650052977196253192) (lf 1974385) (lf 1974385))) (node (node (lf 972865490509791368) (lf 1080958476085461003) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986125593821334) (lf 117659287601196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 1130512368053829652) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186360) (lf 828750302298767380) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597575) (lf 3178789) (lf 891813892027105312) (lf 1597575)) (node (lf 2886000675) (lf 1080980466318344203) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 138003608961118) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10537279629) (lf 3424597) (lf 7305793455477668479024) (lf 10537279629)) (node (lf 129204227498147) (lf 9150404801462079504412) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906463941) (lf 8043744292016778559552) (lf 15906463941) (lf 15906463941)) (node (lf 131407411765419) (lf 7969714090555602108424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (node (lf 62125695639569) (lf 16107044904) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573217428) (lf 8855491123045232099428) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011597586608) (lf 8781316788803793485836) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8043492070650799079562) (lf 1080963973643681803) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532511) (lf 7822320301741961707564) (lf 532511) (lf 532511)) (node (lf 122610379350171) (lf 1130531059885998102) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 5903651740395191353366) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 55528357437477) (lf 1080983766396960858) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286983) (lf 116561655005256) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 1044957167193227358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3375461) (lf 1044942878038360132) (lf 1695889)) (node (lf 59926672416805) (lf 864776897207730204) (lf 59926672416805) (lf 59926672416805)) (node (lf 909391) (lf 9150639008433912496192) (lf 909391) (lf 909391)) (node (lf 15906726117) (lf 7305676339897124077576) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256777031044682629126) (lf 327691) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080969475564863632) (lf 981901273039798312) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881991) (lf 1130488177992351752) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 8560027917512914272268) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663780156267462668) (lf 14630469643) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027619828400288) (lf 8855401020266358947884) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853205) (lf 1130494776672829472) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 999900282413105174) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3277119) (lf 828759099599880230) (lf 188423)) (node (lf 56628540153895) (lf 1080992562489983082) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 125358687682646) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227529) (lf 7305577260705321746440) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731785) (lf 3162479) (lf 8560181070686570725444) (lf 2214731785)) (node (lf 1062946280693907596) (lf 8855419025868775440412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 925769) (lf 1080973869248725064) (lf 925769) (lf 925769)) (node (lf 7584211023) (lf 7969876220142187741192) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416458903) (lf 136348770959400) (lf 12416458903) (lf 12416458903)) (node (lf 1499191) (lf 1080992560946429992) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130491476795719692) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 1071957875780075532) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846491) (lf 16643981323) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 116560447045686) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 1130525563267301412) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 7305658335394219212826) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 7305649331493499338784) (lf 286739)) (node (lf 4362346525) (lf 109960223309896) (lf 4362346525) (lf 4362346525)) (node (lf 15369674949) (lf 8633977046484216512566) (lf 15369674949) (lf 15369674949)) (node (lf 15369789635) (lf 1130525563669954602) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3457353) (lf 828759099868315690) (lf 221195)) (node (lf 57727112224777) (lf 8043555121041219354652) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063694858) (lf 7896107289032050409536) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030211084363) (lf 7305604282303086018568) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866342) (lf 981884780365135912) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8043744303020015894674) (lf 981902373356781654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161841) (lf 5903624713299868942348) (lf 7584161841) (lf 7584161841))) (node (node (lf 972878685320413320) (lf 12214919222) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 128654404042796) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 1130534358286712852) (lf 16711885001) (lf 16711885001)) (node (lf 2056427) (lf 828753600833699860) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1071957877122252832) (lf 1335443)) (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 8634103147273783115830) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062977070778040484) (lf 1130514570298343492) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11611119757) (lf 3490135) (lf 8191246178216592326704) (lf 11611119757)) (node (lf 1053936882281627786) (lf 117658213859356) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14832672909) (lf 8412697187890150195264) (lf 14832672909) (lf 14832672909)) (node (lf 9224444023324234301610) (lf 828752500516749320) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 100064618266635) (lf 14295408787) (lf 14295408787)) (node (lf 91882494649641645491159056) (lf 981890277923356712) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 1117021358502264934) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 1286173) (lf 12886007872) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675210) (lf 1130494776270176282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 7969714098252183502870) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 891813892295540772) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 1053967666459263076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 13422608456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 3506533) (lf 1071965575314260038) (lf 1302663)) (node (lf 90673421184014633310388236) (lf 7896107269240841109532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 1974509) (lf 7969786148149640167432) (lf 1974509) (lf 1974509))) (node (node (lf 12282159251) (lf 109960491499560) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 1117009263874179112) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 1130496974085505032) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 828755799320117260) (lf 958549) (lf 958549))) (node (node (lf 121506840682651) (lf 15301959780) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570601027) (lf 9150566939844758159404) (lf 5570601027) (lf 5570601027)) (node (lf 14832803997) (lf 1130511269347491872) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 8560172038198548529174) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3440961) (lf 891813892429758502) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1117024658312331376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 125358956118106) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139051561) (lf 5903633718300100444168) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 270353) (lf 3408241) (lf 8781623064364780814404) (lf 270353)) (node (lf 3288719403) (lf 1080949679992913948) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8412679184486756958292) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 7969885227341442498568) (lf 7449960495) (lf 7449960495))) (node (node (lf 14564139159) (lf 11543863340) (lf 14564139159) (lf 14564139159)) (node (lf 3691307031) (lf 7379517379178834346028) (lf 3691307031) (lf 3691307031)) (node (lf 5973401673) (lf 1130500272888872972) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 8191246158425383026700) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 954868683447631936) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 12214648886) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610177917086) (lf 1130500274633703462) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293455) (lf 7969759136447480545306) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 8560036935707285307424) (lf 1106053)) (node (lf 12953329823) (lf 1117002667811340360) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3293515) (lf 1071957877793341482) (lf 1269899)) (node (lf 10920940892388331929608) (lf 100066027552796) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15772278987) (lf 8633977051981774651456) (lf 15772278987) (lf 15772278987)) (node (lf 13355938164705535475786) (lf 8781343808202534502408) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 1116992771199516712) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 9150666042126304673878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 6493920523659648335884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404098780955983101962) (lf 900819990092513334) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 1130494776001740822) (lf 52232909905995) (lf 52232909905995)) (node (lf 892989) (lf 891813891221798932) (lf 892989) (lf 892989)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8560181050895361425440) (lf 1089541)) (node (lf 11476983971) (lf 117654589980683) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 116561118134336) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273482311) (lf 1130525565549002822) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385035) (lf 3440987) (lf 8781623053369664536624) (lf 385035)) (node (lf 33538393350187) (lf 128653330300956) (lf 33538393350187) (lf 33538393350187)) (node (lf 129755929673868) (lf 9150566950839874437184) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584194667) (lf 6494001586253917896712) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408773) (lf 10469212171) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607917) (lf 1116998268757737512) (lf 132504104607917) (lf 132504104607917)) (node (lf 47834326425623) (lf 138000521404464) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7969687071156861091852) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 13422911560) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 8412670155297269645356) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224371956382669815962) (lf 1130511268944838682) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 1071957877390688292) (lf 11074117765)) (node (lf 11611185285) (lf 1080989264223535204) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 117661971955796) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 828739306377019400) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 3424615) (lf 999917876880851032) (lf 1695903)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8855401035659521736776) (lf 14966972619) (lf 14966972619)) (node (lf 1941677) (lf 891813890416492552) (lf 1941677) (lf 1941677))) (node (node (lf 14429905047) (lf 119852807553035) (lf 14429905047) (lf 14429905047)) (node (lf 12416606373) (lf 119853613269032) (lf 12416606373) (lf 12416606373)) (node (lf 135804653068439) (lf 1130514566271811592) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 828759097855049740) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 15704342535) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 1053936877919060012) (lf 6644359235) (lf 6644359235)) (node (lf 778331) (lf 1130525562998865952) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 8191327228716233981974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134925950981) (lf 3547567) (lf 1044936279760633894) (lf 40134925950981)) (node (lf 819750800901554310) (lf 864776894657396764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906121) (lf 136354072559706) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 828744803935240200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456909) (lf 3359091) (lf 8191327255104513048646) (lf 11879456909)) (node (lf 3154468903) (lf 864785690750451752) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 981901273845153876) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090831) (lf 7969903241739952013320) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416360585) (lf 954857684640038923) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1130534357749841932) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988130267224) (lf 8781623033578455236620) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375596055) (lf 1026926274868150279) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 7379562420672666271798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376071201) (lf 1130512369261789222) (lf 6376071201) (lf 6376071201)) (node (lf 3227925) (lf 828759098794573850) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 999900282681540634) (lf 155653)) (node (lf 10671579287) (lf 1080969471201902603) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 864791190858891318) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683))) (node (node (lf 9740205152083120300038) (lf 3342661) (lf 8191246172719034187814) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 85768752398364) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 15704342630) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803273) (lf 8191029983444245594120) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3375481) (lf 8560289168072744091736) (lf 1204243)) (node (lf 909359) (lf 1026915279751708712) (lf 909359) (lf 909359)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913600174) (lf 8560262102494514708488) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14564139169) (lf 94567060521004) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277846) (lf 105564659515436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564384981) (lf 1130494775867523092) (lf 14564384981) (lf 14564384981)) (node (lf 141303956185273) (lf 8191029990041315360788) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1138823) (lf 3244321) (lf 8191147090228696973344) (lf 1138823)) (node (lf 1335331) (lf 1026937272601968724) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8412679167994082541622) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678058756990325784612) (lf 138001998348358) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 999900284157935664) (lf 80999653353768227677749252)) (node (lf 10994736874783114616842) (lf 8412535038512355262492) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129207314768067) (lf 954868680964603968) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 7231844327605877866504) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62125695672337) (lf 15301640232) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 9150666044325327929434) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 7969660049559096819724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120407194837147) (lf 100064618659894) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362526767) (lf 8633941012189639344172) (lf 4362526767) (lf 4362526767)) (node (lf 12765570287955624935450) (lf 1130514567211335702) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2056413) (lf 8191246162823429537812) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8781695102167609573408) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 128655746220096) (lf 4899528773) (lf 4899528773)) (node (lf 65428391780391) (lf 1130534361910591562) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1187975) (lf 3440993) (lf 909834889216999492) (lf 1187975)) (node (lf 33538124898317) (lf 7896071240443822080028) (lf 33538124898317) (lf 33538124898317)) (node (lf 647243) (lf 1080969471202213952) (lf 647243) (lf 647243)) (node (lf 7315693613) (lf 8191102041038283653128) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 100059182333963) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 1080973869248479272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 1130480481410842632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521677) (lf 14362001419) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750441873584) (lf 8043744281021662281772) (lf 140750441873584) (lf 140750441873584)) (node (lf 761941) (lf 1130531060154433562) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 8560181053094384680996) (lf 7231862348606289805445)) (node (lf 1368103) (lf 131950724382822) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 131955623329876) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 5903624711100845686792) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3441003) (lf 1071984267011932264) (lf 2214731789)) (node (lf 130304007577765) (lf 8855401011470265925660) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998051014) (lf 8855464086054305038408) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856929839) (lf 1071957875511640072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12416376981) (lf 128649974317067) (lf 12416376981) (lf 12416376981)) (node (lf 101167016476820) (lf 128649974825000) (lf 101167016476820) (lf 101167016476820)) (node (lf 9076770979996205891734) (lf 1130484879725854732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 972878683977744396) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 16107266160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 778271) (lf 1130500274499485732) (lf 778271) (lf 778271)) (node (lf 3260685) (lf 7969714100451206758426) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 8781541976481743814682) (lf 155659)) (node (lf 1318945) (lf 963880280480464968) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 8043681236124437119030) (lf 13490495621) (lf 13490495621)) (node (lf 6913024067) (lf 1130512369530224682) (lf 6913024067) (lf 6913024067))) (node (node (lf 900799099506311300) (lf 3260743) (lf 8560262118987189125158) (lf 900799099506311300)) (node (lf 57727649128487) (lf 7379472334386467536924) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607107) (lf 136355146301546) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355549880520) (lf 6125012661583527231496) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 3422773267) (lf 3473785) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 12214255656) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8855491114249139077204) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 8781695088973470040072) (lf 7584211049) (lf 7584211049))) (node (node (lf 972878685320429716) (lf 1080958477897957420) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953526455) (lf 119858310889516) (lf 12953526455) (lf 12953526455)) (node (lf 136903762026697) (lf 1130514567077117972) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315055288) (lf 7305631310497920057364) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1204363) (lf 3195173) (lf 972878685319921696) (lf 1204363)) (node (lf 3422904355) (lf 1117009264881107028) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 8855419040162426601526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132901) (lf 138004280049768) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611021453) (lf 3473749) (lf 7969876242132420296752) (lf 11611021453)) (node (lf 783720904639398026) (lf 105563585773596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 8412679173491640680512) (lf 13624713357) (lf 13624713357)) (node (lf 129207851638955) (lf 8191075019440519381000) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 91880723694654925561987088) (lf 16643981352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 972894631594852500) (lf 9150639028225121796196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974947) (lf 828744804203675660) (lf 974947) (lf 974947))) (node (node (lf 981871590655615114) (lf 1116992772206690358) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 450607) (lf 7896107278036934131756) (lf 450607) (lf 450607)) (node (lf 122610245066955) (lf 1130534358420930582) (lf 122610245066955) (lf 122610245066955)) (node (lf 140754267504860) (lf 828747003898052630) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 828759099465662500) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 125353386098788) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047028807) (lf 117661166649416) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 1130531064717836382) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 3391845) (lf 972886383511928902) (lf 1302667)) (node (lf 33538393350157) (lf 8855301932278463594524) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 1941739) (lf 8191120055436793167880) (lf 1941739) (lf 1941739))) (node (node (lf 10256777044238822162438) (lf 1138728) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466419) (lf 1026937269984591912) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1130491476527284232) (lf 135804653084887) (lf 135804653084887)) (node (lf 1126035161941164210) (lf 828753600296828940) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85837127663781805736230924) (lf 14630871130) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 981879283612598316) (lf 1597507) (lf 1597507)) (node (lf 1810651) (lf 1130496975696117792) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3309887) (lf 7453277330577507614758) (lf 319495)) (node (lf 30239724199971) (lf 1080992562758418538) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 14362132566) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227497) (lf 7969660047360073564168) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473609) (lf 3285391) (lf 8560199085085080240196) (lf 3288473609)) (node (lf 1062944631225090188) (lf 9150566931048665137180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 598033) (lf 1117002666804559944) (lf 598033) (lf 598033)) (node (lf 7449960551) (lf 8191237149027105013768) (lf 7449960551) (lf 7449960551))) (node (node (lf 14563942551) (lf 819749693805658119) (lf 14563942551) (lf 14563942551)) (node (lf 3691405351) (lf 1117024657037197352) (lf 3691405351) (lf 3691405351)) (node (lf 5973401685) (lf 1130493675819008012) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 7305793435686459179020) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846487) (lf 16644137080) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 117659958689846) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982670) (lf 1130531060825522212) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211535) (lf 8191102050933888303130) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 6494001599448057430048) (lf 548883)) (node (lf 10625612834976808796176) (lf 109960491745352) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295801989) (lf 8855337975369133785142) (lf 14295801989) (lf 14295801989)) (node (lf 15369789603) (lf 1130531061228175402) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3162443) (lf 8560081977201117233194) (lf 352267)) (node (lf 57727649128457) (lf 8412490002516081475612) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 8043681241621995257920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084331) (lf 7969687068957837836296) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 100062403674152) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8855419057754612645974) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992432) (lf 6051198665889813790732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 12214255627) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 131952938975276) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117012018962530504) (lf 1130488178931875862) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2056411) (lf 7305658332095684329492) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7305793446681575456800) (lf 1597587)) (node (lf 11476967587) (lf 1026938369496236043) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 8855464076158700388406) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044961022799544484) (lf 1130525565414785092) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 8781541988576371720240) (lf 6346382602072256233604)) (node (lf 1053937981793255562) (lf 119857237147676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906414733) (lf 981890278728876096) (lf 15906414733) (lf 15906414733)) (node (lf 9224435015574619766954) (lf 7305649318299359805448) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1286293) (lf 109960223064075) (lf 1286293) (lf 1286293)) (node (lf 106114751783085) (lf 1026926274868150312) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 1117024657037197414) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 18143888236565) (lf 12885426187) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575921) (lf 9150485875051465343020) (lf 4362575921) (lf 4362575921)) (node (lf 9224371956933029675162) (lf 1130496975293464602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 8191075027137100775446) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 972878685588357156) (lf 11074084997)) (node (lf 11611185315) (lf 1080989262411497479) (lf 11611185315) (lf 11611185315)) (node (lf 5973286981) (lf 128656283091016) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 5682227753418909384712) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 3539301) (lf 972888582535184458) (lf 1433735)) (node (lf 90673421238059478307651596) (lf 8043681221830785957916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 954873079011115080) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 8191147077034557440008) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642899) (lf 116557292929064) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 981902372551442472) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1130500272620437512) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 8191120057635816423436) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1106022) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 1026915279886385196) (lf 6644342851) (lf 6644342851)) (node (lf 1810589) (lf 1130512368859136032) (lf 1810589) (lf 1810589)) (node (lf 3211529) (lf 7969885235038023893014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3473729) (lf 909828290939273254) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 774704900767809564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107668906181) (lf 14630568026) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 6051207670890045292552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 401425) (lf 3441009) (lf 8781695121958818873412) (lf 401425)) (node (lf 3288719399) (lf 9150666010240467468316) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8634040113371674230868) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 8191246156226359771144) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805747849) (lf 864785695783780396) (lf 10805747849) (lf 10805747849)) (node (lf 7986405415) (lf 7822239236948668891180) (lf 7986405415) (lf 7986405415)) (node (lf 8120901719) (lf 1130512367516958732) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 8781541968785162420236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 253979) (lf 981890277923356679) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 128655075131446) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 101166210785318) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326223) (lf 8191120065332397817882) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 828759099197227040) (lf 1138821)) (node (lf 10805813393) (lf 963886877550231636) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 954863183406465078) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1130514568956166192) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1400971) (lf 3342667) (lf 8560172049193664806954) (lf 1400971)) (node (lf 10920940892388331913224) (lf 7084369465202851627036) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698504387) (lf 9150485886046581620800) (lf 14698504387) (lf 14698504387)) (node (lf 13355938164705535475754) (lf 6051252706886319079432) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 12885426216) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 1053962166686498906) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 828743704692031500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2039993) (lf 7896071249239915102252) (lf 2039993) (lf 2039993)) (node (lf 52232909840411) (lf 1130496975025029142) (lf 52232909840411) (lf 52232909840411)) (node (lf 761917) (lf 972878684514615316) (lf 761917) (lf 761917)))) (node (node (node (lf 872488965) (lf 3326247) (lf 8191327234213792120864) (lf 872488965)) (node (lf 12013854883) (lf 117657073139798) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 117660629778496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029942616135) (lf 1130534361642156102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 3473755) (lf 8560289146082511536176) (lf 647199)) (node (lf 26941055131661) (lf 131951865233436) (lf 26941055131661) (lf 26941055131661)) (node (lf 129757137682572) (lf 1026926275002662976) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315742821) (lf 828753600028393480) (lf 7315742821) (lf 7315742821))) (node (node (lf 1745045) (lf 10470121500) (lf 1745045) (lf 1745045)) (node (lf 132503030833297) (lf 954873077803057192) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 16845832309) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8191048000041778364428) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 14228185172) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197695665) (lf 954857685848326188) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810525) (lf 1130512368456482842) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 15369347237) (lf 1117018061242564708) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 119860995244116) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 7305541231908302716936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 3457383) (lf 1044953873154637912) (lf 1695919)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 909828288926007304) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 125351036780555) (lf 118209782145171) (lf 118209782145171)) (node (lf 12013838485) (lf 1117012562409111592) (lf 12013838485) (lf 12013838485)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 8191147079233580695564) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 15704342539) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 1080958476085936172) (lf 13356277955) (lf 13356277955)) (node (lf 6376087583) (lf 1130531060557086752) (lf 6376087583) (lf 6376087583)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 1071957877524906022) (lf 9740061023700435124228)) (node (lf 95668720124038) (lf 900805692213231644) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044953874296258756) (lf 15301656676) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807456308923179341512744) (lf 7231799291609604079624) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715081) (lf 3391859) (lf 8560262136579375169606) (lf 10805715081)) (node (lf 385067) (lf 900814488306286632) (lf 385067) (lf 385067)) (node (lf 6107619411) (lf 8855419056655101018196) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090799) (lf 8191264170624869285896) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563844233) (lf 963864887317676076) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669479) (lf 819749697026965548) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 1130485979774369812) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299993) (lf 8781650055176219508748) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 778271) (lf 1026926274868150283) (lf 778271) (lf 778271)) (node (lf 11953940565910847266820) (lf 7822284278442500816950) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 778273) (lf 1130514568285077542) (lf 778273) (lf 778273)) (node (lf 3277077) (lf 8191147086930162090010) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 1044936278955327514) (lf 286725)) (node (lf 14966579355) (lf 1116998268757737483) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 8855301946572114755638) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1130500274902138922) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731907717) (lf 3162439) (lf 8560181054193896308774) (lf 9731907717)) (node (lf 22542605918217) (lf 1080949679992406044) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296242312) (lf 16107044966) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136355549880548) (lf 8559964864919107715080) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1543675923) (lf 3408249) (lf 8781650096957661364312) (lf 1543675923)) (node (lf 11879702699) (lf 94564845453352) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1053958868151615572) (lf 14295916691) (lf 14295916691)) (node (lf 131957436039342) (lf 8781623031379431981064) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14564139145) (lf 1053936877918584843) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1130496974890811412) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 828747003763834900) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204359) (lf 3277089) (lf 8560081971703559094304) (lf 1204359)) (node (lf 2617548835) (lf 116557293076564) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 8855401025763917086774) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474425541) (lf 138002266783818) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 1044936280431722544) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 819740900933943324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 8855392024062220468288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 7305631303900850290696) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1243039678052057092) (lf 3383707) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737416572945) (lf 835624) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 1080989262411513956) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837104) (lf 8191020978444014092300) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120407060603027) (lf 100064887095350) (lf 120407060603027) (lf 120407060603027)) (node (lf 532535) (lf 8855301941074556616748) (lf 532535) (lf 532535)) (node (lf 12765561280206010400794) (lf 1130522263792844822) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105581) (lf 8560181044298291658772) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 1351717) (lf 1026940571136852058) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 131954281152576) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 1130525566756962392) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3490145) (lf 972885284000301124) (lf 1302673)) (node (lf 33538393350181) (lf 8043645193033766928412) (lf 33538393350181) (lf 33538393350181)) (node (lf 647239) (lf 1116998268758048832) (lf 647239) (lf 647239)) (node (lf 13429734148749317144620) (lf 8560036922513145774088) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 47832447049751) (lf 100064886702120) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 1117002666804314152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110882003) (lf 1130484879457419272) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 8781370831999322030092) (lf 1859795) (lf 1859795))) (node (node (lf 85837127663781805736280084) (lf 14362435670) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441873568) (lf 8412679162496524402732) (lf 140750441873568) (lf 140750441873568)) (node (lf 761885) (lf 1130534358689366042) (lf 761885) (lf 761885)) (node (lf 3285391) (lf 891813891356016662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3211583) (lf 6494019617145101828134) (lf 1105927)) (node (lf 30239724216359) (lf 136348502524006) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527523827993837576) (lf 136353669906516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273269289) (lf 828743704423596040) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288473613) (lf 3457387) (lf 7969885260326791331908) (lf 3288473613)) (node (lf 130304007577741) (lf 8412697168098940895260) (lf 130304007577741) (lf 130304007577741)) (node (lf 647241) (lf 9150611991234194735176) (lf 647241) (lf 647241)) (node (lf 7584211047) (lf 7305793433487435923464) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563860629) (lf 131950455947304) (lf 14563860629) (lf 14563860629)) (node (lf 11946721428) (lf 131948912361512) (lf 11946721428) (lf 11946721428)) (node (lf 9076798002144061472918) (lf 1130485979237498892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 999900281742016524) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489035404) (lf 16643981319) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 105565330604086) (lf 14161600707) (lf 14161600707)) (node (lf 6376087639) (lf 1130512369127571492) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 8781370839695903424538) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 8191327230915257237530) (lf 286731)) (node (lf 2214846493) (lf 981894678989979720) (lf 2214846493) (lf 2214846493)) (node (lf 125908377215173) (lf 8412616117599299239990) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 1130514568553513002) (lf 6913024035) (lf 6913024035))) (node (node (lf 1138699) (lf 3293511) (lf 8560289140584953397286) (lf 1138699)) (node (lf 57727112241161) (lf 7822194192156302082076) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 136355548954736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621449416) (lf 828747002958528520) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 864791188308672552) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 9150639019429028773972) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684649324680) (lf 1116987274916986924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1515703) (lf 125355869110316) (lf 1515703) (lf 1515703)) (node (lf 14564368585) (lf 1130522263658627092) (lf 14564368585) (lf 14564368585)) (node (lf 1121531562716496056) (lf 7969714097152671875092) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335435) (lf 3227941) (lf 999900283084193824) (lf 1335435)) (node (lf 6644129827) (lf 1117009265149542484) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474179749) (lf 130854232694894) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10537246853) (lf 3490133) (lf 8781532981377116962864) (lf 10537246853)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832722061) (lf 963875880219361344) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234498250) (lf 8560009900915381501960) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 954868679756480552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990909030104334484) (lf 9150666049822886068324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974931) (lf 8781325796003048243212) (lf 974931) (lf 974931))) (node (node (lf 981870491076804746) (lf 1116992771199516683) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 450591) (lf 8412616112101741101100) (lf 450591) (lf 450591)) (node (lf 122610245001371) (lf 1130491477735243802) (lf 122610245001371) (lf 122610245001371)) (node (lf 909407) (lf 828750302432985110) (lf 909407) (lf 909407)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7305703376888051138596) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 125353654534244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528713) (lf 119860189937736) (lf 4899528713) (lf 4899528713)) (node (lf 108203214755541699262988326) (lf 1130534363252768862) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3424613) (lf 999907981276201030) (lf 1433739)) (node (lf 90671650296583557193433100) (lf 9150449837458353291292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6375989323) (lf 7896161336625625464904) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 8560054936911655288840) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777044239291965446) (lf 105562444922920) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691405347) (lf 116555078336552) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881943) (lf 1130493675550572552) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 7453232280287582666764) (lf 991349) (lf 991349))) (node (node (lf 88521223397525) (lf 15301640199) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 1130500274231050272) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3350935) (lf 8781442903887011250214) (lf 581639)) (node (lf 56628540137507) (lf 1117021359777448042) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107668906183) (lf 131955757547606) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 8191020976244990836744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139273) (lf 3309935) (lf 8191327254005001420868) (lf 139273)) (node (lf 1062946280693858444) (lf 1026906483793362972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 925713) (lf 9150666034429723279432) (lf 925713) (lf 925713)) (node (lf 61030076833871) (lf 8560172030501967134728) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12416376969) (lf 11543085063) (lf 12416376969) (lf 12416376969)) (node (lf 3691405335) (lf 100067101294636) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603593) (lf 1130494775330652172) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 7453376395475658784780) (lf 16577650871) (lf 16577650871))) (node (node (lf 270367) (lf 900825487650652224) (lf 270367) (lf 270367)) (node (lf 8338874188302428700867) (lf 119858981978166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 1130534359360454692) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3375389) (lf 828753601639006240) (lf 548899)) (node (lf 10805829789) (lf 1053952273028038728) (lf 10805829789) (lf 10805829789)) (node (lf 15369543813) (lf 9150485880549023481910) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 1130534359763107882) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3195211) (lf 999900283755282474) (lf 614411)) (node (lf 10920940892388331929636) (lf 774704904660156444) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198019) (lf 8412616123096857378880) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 8191047997842755108872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 1053942375476805672) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076869) (lf 9150566962934502342742) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363561) (lf 6124985642184786214924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 50029859676187) (lf 12214951990) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1130491477466808342) (lf 1794139) (lf 1794139)) (node (lf 958525) (lf 8560036929110215540756) (lf 958525) (lf 958525)))) (node (node (node (lf 1597603) (lf 3227943) (lf 7969885240535582031904) (lf 1597603)) (node (lf 12013838499) (lf 1026938372113596502) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1080963973644075062) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062975421309026468) (lf 1130534361507938372) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 253969) (lf 3359067) (lf 8191327243009885143088) (lf 253969)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 129757137682628) (lf 8634058116775067467840) (lf 129757137682628) (lf 129757137682628)) (node (lf 9224444022773874507946) (lf 8191093033839028895752) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14295474325) (lf 819740903416971292) (lf 14295474325) (lf 14295474325)) (node (lf 132503030849709) (lf 105559961894952) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 9150666053121420951658) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 7305604284502109274124) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236557) (lf 12886040640) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 7896161321232462676012) (lf 4362477601) (lf 4362477601)) (node (lf 9224371956933029609626) (lf 1130500273828397082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952513) (lf 8560009908611962896406) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 999900283352629284) (lf 13221568645)) (node (lf 125905692565667) (lf 1080989263955099748) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 131954818023496) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 3359079) (lf 999910180299456586) (lf 1695879)) (node (lf 90673421238057828838834188) (lf 900805694226759708) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449862223) (lf 8855392028460266979400) (lf 7449862223) (lf 7449862223)) (node (lf 1941733) (lf 8781442887394336833544) (lf 1941733) (lf 1941733))) (node (node (lf 12282224791) (lf 116553870016523) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 1026938369496236072) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 138001058430984) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 8560054939110678544396) (lf 991351) (lf 991351))) (node (node (lf 121506572230805) (lf 835595) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 8634103141776224976940) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 1130514567882424352) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3506497) (lf 972878685722574886) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 819740897712603164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 128657491050586) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 6124994647185017716744) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940489) (lf 3457393) (lf 8191264204709729747014) (lf 9731940489)) (node (lf 401455) (lf 819749693805658152) (lf 401455) (lf 401455)) (node (lf 6107603027) (lf 8855401042256591503444) (lf 6107603027) (lf 6107603027)) (node (lf 7449927727) (lf 8560181037701221892104) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458901) (lf 900814492534374444) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 7896026213243641315372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 1130514566540247052) (lf 66526426882121) (lf 66526426882121)) (node (lf 1693419988264583272) (lf 8781559983183671934988) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596059) (lf 981890277923356683) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 131953610063926) (lf 55531042021381) (lf 55531042021381)) (node (lf 1004422578034032798) (lf 138001058676774) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178773) (lf 8560054946807259938842) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 7231916398394055458848) (lf 1204357)) (node (lf 12953329821) (lf 963886877818667092) (lf 12953329821) (lf 12953329821)) (node (lf 47833655337027) (lf 8634031089679745056822) (lf 47833655337027) (lf 47833655337027)) (node (lf 107598678076773038304280644) (lf 1130522265537675312) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1663115) (lf 3178833) (lf 882806693846089776) (lf 1663115)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 7896161332227578953792) (lf 15772246211) (lf 15772246211)) (node (lf 13355938164705535279146) (lf 6125039683181291503624) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 13422362664) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 1080983764853375066) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419314353) (lf 7231790286609372577804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404368998033204142090) (lf 963870384875814966) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4362575917) (lf 8043645201829859950636) (lf 4362575917) (lf 4362575917)) (node (lf 50033349713947) (lf 1130500273559961622) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711431637323710524) (lf 999900282278887444) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409359877) (lf 3408169) (lf 8560262115688654241824) (lf 1409359877)) (node (lf 15235080355) (lf 1080981567373705302) (lf 15235080355) (lf 15235080355)) (node (lf 963883583378350214) (lf 119859653066816) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 3490139) (lf 8781650074967428808752) (lf 647215)) (node (lf 59926672416811) (lf 136349911810076) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970471896088716) (lf 8634103152771341254720) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7315742765) (lf 7305658325498614562824) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537312389) (lf 1026906486276390940) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 1026930672914726952) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 138001863581764) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023603) (lf 8781343810401557757964) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 14227767307) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 8634031084182186917932) (lf 141300197695649) (lf 141300197695649)) (node (lf 761947) (lf 1130514567479771162) (lf 761947) (lf 761947)) (node (lf 3195139) (lf 8560036930209727168534) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 7453376408669798318116) (lf 11074183301)) (node (lf 125905692565637) (lf 128651921014886) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047159881) (lf 125358553464916) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 7969624018563054534664) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581133446) (lf 3228009) (lf 1071975470918910040) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 8855392004271011168284) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 8412697192288196706376) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 972878683709308936) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7896026205551422750854) (lf 125353654517800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416491669) (lf 125351171489832) (lf 12416491669) (lf 12416491669)) (node (lf 9076798002144061571270) (lf 1130525561388253192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 8560081960708442816524) (lf 974951) (lf 974951))) (node (node (lf 720662262378037388) (lf 15704612970) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1116987273641771052) (lf 13624713411) (lf 13624713411)) (node (lf 778327) (lf 1130534359092019232) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 6272613645666841002010) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 7305793449980110340134) (lf 9740205138888510980100)) (node (lf 100066766635142) (lf 954848888546983964) (lf 100066766635142) (lf 100066766635142)) (node (lf 972888033719779464) (lf 128658162139236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803301) (lf 7305586267904576503816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 3473779) (lf 8560289158177139441734) (lf 11879456905)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 9150566961834990714964) (lf 5839151123) (lf 5839151123)) (node (lf 131957436268750) (lf 8560199052099731406856) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 14564139157) (lf 963864884028997643) (lf 14564139157) (lf 14564139157)) (node (lf 135801968320663) (lf 8633895976193365557292) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 1130488178797658132) (lf 8120901705) (lf 8120901705)) (node (lf 141303956299961) (lf 8781695091172493295628) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805829787) (lf 105562176798784) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 7896071254737473241142) (lf 13490495683) (lf 13490495683)) (node (lf 761889) (lf 1130522264866586662) (lf 761889) (lf 761889)) (node (lf 3326229) (lf 882806692369694746) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p41740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641e352bb8f264aea95fc79318894af63888c8aa5770e9c5fa52b986664ade38586fea56b1c2c38052b381361e4c15982b1006603648d952b1822606c2957c1ff24094ab60ed83caa39308148e452ab81361e5408981d5035d076e07c81daa55336d434b8dbe8be317c46a552a785e60bd46f852a589c617ca93dc4d3099e49ea951c2911bc14a8607b9252a53f031c06691bca53b4a7494f8d65036a35a294fc1bf036e35fa94ecd811b5e06ec6b5529b86be351a94ccdd703da369294bc1e91b9a07ac0f68db5239236723e3c7c725254a560a4810b020e35fa949c06d0fe220e406086f504ed4a4606091ef108d21164898844a51f1e543c98e0f22ca3832946c22b0c8e09da945c903106d4a260a48d9ca50f03b40738d44a50b0a141458d4ea5072094940c9030fad49a6036828b24d149de07892771b9549fe34b8dfca4fb1e543c984d109aa49ee6fe91651bf549e603580c1244a054293bc0ed24eb06046a852738f2a14cc29e85f71c0149c607a80c0a4df0f7c260526d81e203b46a6526b8f26330c3738cc8a4d300fc03e52679bfa191c71c5265922a1f828e2d1c5065d498e3ca87931b6636fc32391651b7944ae39b879f225623ea8eec6210e6e4774465526180b602d2443c88724a5497e04a806d04564904151925d906a496e48a8846a447488c41b525980da490291bc4df246d495e0f581b70182029c92ac7eb12261f7a929c09900a202d2928c7930dc23212443c7a502d2058c0f047bd807a1f2404082730fa6005c3de88870855493e3708bdca433134426a8e388f9b224406087cd0fe91f26419883b0f7a1f243e9888f243149363f780c08f8703043f587ef0f7a1f0c3e9888b24334864040524b818210ac3f792499206222a923c2e105614916036806f1bf5490e11282b4a48308ac139523f9c36191c1eb842ea47b0f5c29e842ea46f1e5491b523b80660ad291cd2051b9d48de2ac85f6a46b1e543c984d109aa48ce70e91651c35472604d91c8a463459471d522f9b7a45946df522d82164882915c07d000a052290ec0f50996487290dd21b0181487e265921ea45348940605221a4420302913c903100933263c98cc90dda3312912c8052447240c3f752218f8e1fc290fc2f901ea4876060871124371fcc198885f8f92217a90cc0090855485e34b8da4a42b024c04a8db483b702640ed91bca427244c400521180fa483e06091c3a3861f4a409c8ed102548365f086e717b5482e1d98214a41320e43e3c7c7100e05228efd1df1065481e0f98148a40b07448f5520382ea0d8a900c913106547fe48a880ea3fb0bbc8fdc235056947e626d85f2a3ef244c44351f5898e01bc0fb80c10fde1f0c44585d9085147ce06091f1901e47be48a87eca3db085406091c3104147ae3ca91e9813606b28dfd1bf036e02646bd51e7818e0d028f2c80711da20e28f1c14900fa478640091df92261f4a3fcc9150ff1477649388faa29f027c8a751db8f9220ea8ecd1650ad1475e0c08d62a3ab24a48e9c91b11c5474641d80c10f921fca8e4c7952391473e3f187c30ff6048a8e6c09b2391472e1158270a39304540d851c7865a4716060885b2387244c3f551c18f2a1e4c07a832d10b61ef43f580c1098a131c8dc51bf836606d40db8d931af646f602c80b4a3771e543c984d3099e46e671e91651c8946de6f791b5846609ea47bc3910f151f3e3e788f6a3671e548d8c09b036146be3a18739087610f426f8562a35b10242e88528a35708f411f874c8fa31f4448751a982b60e1a8d3c7590cc61dd28d2c21d03cd468e3b284230a8146861a88362a33f1db41c8878ca33b1db43da83950f19466e0ad8564a33308dc01c51978c061d4c27a88c5115614728cac23500b6098a431c92710c5464e06e85f4a3230e741b1518f9152246c461518d8a0216142e981370a55462e1cc813d06c51de63a78778a31317343d651878ed6162c8c2c7b523070e6c3c648ab921622aa45bc927116d460645b8927120945fe0808340a2fb1a143c4517b8a8245e645388b1924e22c28bbc33f0672037a8bac741225d45ce18682aea2e31b342e684a1096d45be484890b118945b631887ab0a5145ae3a9856f09ea146a8b3c4df22cd45a62ac8555023d459e2a59148a2cb027c26c83e5094d458e8af844d1de5458606380cb0be521964898864a2bf117c2258ef6a2bb01dc21d515b911a45664768806a2af080c2f9515581a2035c01c42398f3e233c485891c846f08dc11c874ca2a701dc26c843aa2a301dc26c8438a29f136c253514d8ed617b28a5c4e301bd452610185eea28f1ed43c8514587c20f8c1ae874ca28703140698222a2831b6c3d6513f869244f606c8222a27701c407f808ca27301c489bc479011944d608083bb069144ce09582550071159e18587068ac3159c39e85608be3356c2ce8d5e8bdb17c406d85eca263098412c8038a25f17543d6512d8b421e7c45b912b924e245a894c30f0561449e11d82aca24b1d3c3bb86212247241c466c91b119944862df85a2a23f2414492c927124944762ba857b19ed446e3a7875d0ef144661d083a3174d2b36566839f1531445e282850700711b9635f8b6a8dc71b8c37280c0a22b08ec1868282a22716fc2ec911189fa1682887c5750afe324a886c5750afe302a168c3230d860b423bac74f0ee9) (ReplayFast.packedGroup 6 0x4d8e3848e16a6c34d84975535da5d607a403480ef26ba4d8641192e703d201a43f78903100a177c0a7535f871e0e129aec2fd01814bae98b882325ce07fc10381e9018e036406680690f2a376c70980eb012a0bf49ae80c10fd61fbc48989030fbe208440292eb02920ecc1db8105000a041c71081af1b220d040d992ab056e02946bc535d840e1e543c9935b1c8245942638e3aa6b7036c06c879309a21c2472748239046081c1b58ddd1c024c5c709819525ea036c06c80d3019a1e543c9827b006e490c2538e4f269f1a5c72048239bba07fc0f480db01b2033403487950f264d3c9578dcb24f64d5c6fc8df125660ad415b8033006e08d40d784a71bc206cc6fe8097104624543f080a51ade4c946f983b705ee0a448e348238fda208c06083a5042937e66ee927b255e065497a81e901b603640348793012a0bf406087ef1206222c6fc8dfd0d2e4d663848e04a6af00f401f8d6f255636126fccddd24f64b9c06d80cd00d21e543c99165094e37ec1e683df0a7a10a42248df8a4f71e543c9927aa6ab0c1470b5353876e0cca9a8d3171bc646d606c80d323694d3e1b5934ca36f0dac06c80d3236d4d3606c80d305014cf6224842aa66b08cc13e52e7a392081c6d492e72487036c06c922b8f261c226eec2072392036c06c87931bba36a438492e6a41703640668793239609c49218d9c9bbb07fc03c8ddd241603ac9368dcea417377490591c90e8a1ce4132838b032a4bd410381e901b60364034922b05160a1c7108de5266a23b49a19348a457482c0f4830123c5482606c80cd0f26472c13892431b99478e034922b118220ec1388013000e478a6eed20b040e07a406c80cd00d21e4c6ee830124124cf491588c11076472c13892431c2548ae03487db101248aa904cddd0602482c0ff81e901b201a407580e31ad64aac9928d811b9a041c90491caa67b3774180920b03d2036c06c80690f264cf447687f1107209c400780c10e124d2e26b91baa67b482c9a1933ca447488c13a53478e12377a99ecddd241647243a2873904ca0e2c3ca8b129bbb03640638ddd06920a1c14780ef241647243a2873904ca0e2c0ca92f5040e07a406d8069267a4cd4476934926964d1c3d792f71bd54d2e10393431c9e1c6472653498f2a2fba9a3c287051e065497a80d901b6081c0638ddd06924cf406687a50f2a1e8c3c986970f5e49bc72053459bae45946ea5343900e07a403485d9029d4cf699e93131c264d0c70a533d9bd637b43d787191bdd3776143828f01de081c06d80d90f260ecc6ee933d1bc637ac959833b0e0a1ebc6f7533d840e4c4c7098e15267a4d0e38c933aa67b4c4c06d80d90f261c1499dc7af1c2d4ce6476886aa66f37349898dc89bbb482c0ca92f503fe081c0f480db01b201a43c9933511da201c41392eb1bb637743d793231bbd4bae0f480cd00d21e540a48215020a4cda905c373241549be93784a6a41707fc8e480690f42365c075830124160f24965828b076e26d48e481ff1b2e0edc1038da9267207a406c80c10fd6244c42d83330e164baa905d1c92416359c01e82071b524ce418081ff1b2e03ac0f4806901b24cec06087eb122620843ef80c7019a1e5499e81af03660854052934187664cfe15b8340a67b47240ff8d97022635f40df80a6a41747241038da926720c040ff8d9701d607a403480d9267603043f5891310421f4c9558d7d007e01f41438d9924164bca99dc095012236749928d66a6731e543c984cf09a636948b28da2a66f06cc0d752cb86e6367a905c1b303fe47240f48d991b2e482c965533585f608ac04a87930fe220e406082770dde1c248dd8e4ea667489c4085331a57631128f7c019018247bc3df532f918221328fdc7190e0137963c98de51c0e02748fd532d87621e4c43688c10fe6030426b91bb26570c2c3845313846a4c4a994c4a71bd122064818880912321bc448532785e24c9417e8df0a64b02643c982dd05614c8e38c8704a6434954060531f922a4c763f680c0a3e303048f8819aa6370c2c39052af81d6038c6e592af1add4c6608481071b6647246cd52958f2a4a540a4809b020a06ba98bc09d25d94bc697883b8a62b03ec1a053138f26027416d82b2a6234a0c10a530f80d2038c9874d83807a00fc6c18d6525e63622987c0a500fe4c3694087e2a617042c0a452d180ea4b42984c09505414c1e966829710862432966c74f25994c161cf831d07714bb63c992eca5eb06b497a838f23921d1439c8384a60701a407581ed042a05249138824a6031e542f652ff911610aa97ec8a510de1fa297dc84d11821f9a97ccdb125ef03ec1718340a5eb06b41c78db8a5e7026407d82e324c14bc64848872a5df091c1b352ed84760c3415a52eba3921e4c06d82070e0a4ba66d492e78f5e36b2972c30904f54b8e3bb92e18f3e241c48d8918908723e442152df8e721d0c96ec56902da157a8e1c44f0182470c03f52db803e01440f381aea5b30f140bb83c8a5af1e840ba817b078d4b560b292d382c20f1a0d6c79313be4aec95f83990f2a1e846dc81ad078d1f463e888aea5a30c248da52cfa2de180a965c7a501b2031c0ff92cb06814b363ab8776a5970b8c0f352c987320d8245cc91b117106b60ff821f035924264858908a58f1fcc06052c582420d8a454c91b11514b0e09a8362a583)) (q (ReplayFast.packedGroup 6 0x490c6d686ef24d51f9e06c80cd0f26089411582b51b391b8e03487d70412208c6ca8d9b0406365c0758ded01260c040f480db01b21e843c9883b1066230448987f310b61f9c96583c906664afc38586e30e0a36b23f3c2090fae080c6cb80eb104636540498d9b060207a4034883b11821fcc0608837120621243f380db01b21e4c9048d9d04560a9c378920b8e1236b2904c8230412365404982031b2e03ac06c80cd0f260ac499282b724de359a6f6c30103d2482c993883693331e543c984d109aa4d123ebc7d71bda48241b981450e8a1ce41c58b0d06e60c0441181e901b601a414592931b5e4d246dc8db7077603bc4cc932ca5270a1c1458373060207a406d80d90f26024c97c8dcf01de4cdc11583b110d623b49499346a5f30a2c1b9820325f24d8c71583bb1c414dae2ed8beea4d70c0c03480ed01821fac3f789131206216c41b833304e61c2c36f926aa6d310ec2218080a6cf246c981c8fd0e6d48261d98ded0fae051441187450e720dcc1c5930326924824586936381260c040f480c701b201a41458287051e38846f58e4d06820d2498992f70e320adc7098d791c9e08ac07184cb25220a82904c09306e60c040f480c701b201a4101930b100e23b441c884b24120a2c1438dcf266e0d0411592e6a6bb240c402930aa693370c1018daea6070dcc97cc5db269137b63eb814510461e543a287390f261d0c6d98dcb04060e2c7008ded23b216746fe91651bf615a429e927b874e2fb28ecc3a7269137b63eb8dcb0406380493d80d9104636cc04981e901b6033403487950f2637b470287050e1647646f882b5056200dc15b84a71bfa1674930833b1be603b417b921aa4c31e5461f51d98fae372c1018e01028a208c6d987950e721e4c3a19261187e16742f38dfd23b230f2930c0d90fae372c17e80db0f2637b470287050e16080c700927b043249846f983bb1bed49864118db3012607a406380cd00d203b490d82b7057a0ae46b792611bc137b63eb8dcb04061ebc7004de580d20a1c020807c8faf07a43eb930325f237b407580690602478c1478de526ba208c3c980d9019a0ac490a81e9018e01a497a8db71b8a36d41a2822b0e32371c26586970182498c3f7928b04ed379698181e90fae03ac18091e3050e4be40a287450e720e2c6f6882301b603643c9936325ea36dc6d893131b6a379419d87051b8e1a5c93186e1186d4d8e0f4830100d24d769858805264f240c43483b0a6071f5c10681451046082c6f680eb03d203640348db302164c2c9939303100a35bc0d981b512063614434929f26ba37c49acc2fd07611f5e10681451046082c6f680eb03d2036403483731b66024c0858df7264e35bc9ac81b3036a361494f82b726ba37c417e936325e637840bf8041045237fc150884912061f5c402807f0ae6052a9b1cd851bee1e8c1af82e8a6bb0adc034932505c237cc6f082f705220104196807d10bb4a0442e5359904636cc0f4934380d24aba993c8231b6607a403481b7255f042c049927d03354a9e9078084a4fb1e544088903100a052c6fcc5330bd937b61d383b301d6208c0f480c701b201a46fc8de51b66024c9858801100e244c47687df0fa61fc46f680c124fa3784020807d052237cc1a09327056e4d746b7527d81d6031c066806924fa01f401d803d1ade4bcc05a8df305c24a9a93ec8231b66024c1d980eb018e036418c8df325e60d046b782b724df00f49ae4ded81b603643c9927d26b13796075882303d2036c06380d9019a1e943ca87a30f264abc97c8de51b6e4bd46f68db1262636d417d91e3051e0d246e287191b8e49bc9544ded81d6208c0f480db01b21e4c14391e306061c246e34de583d24be495780eb00d2024c9858801100e244c47687d30fe237b46b98de5007a0a1c03e52f981d60a2c17a91e29bdb01a40f4930b100e23b440089130fa61f7c95780eb01b603643c992f91bda478c03e830300821c2498c4ded81d6031c06c8287051e0d041a482b726c64d0c18193190e3238549898deca6c7024c06c80cd0f26089400382b51ae24d760db80a4a687024c0f480db01b21e4c38492932633385c9898deea5f301a40f4930b100e23b44258093018e036411582fb06824b9e15b82a0a55f03ac0f480c701b201a4957809326162004403891311da1f4c3f8883910964b9c1458287051e3794992834106924bdc15b8de31bda08ac17d87190546030413b86ef1bdd37960f480db01b21e4c6f282fb018248d43848e229bf30ecc10688230f4a078c6fc92af01261e94106882303c601a40f492af26162014481881102164bae0d9819aa5cf03ac0f480db01b201a43c991e300fa0bd417d8303008237949929362a55f03ac41181e901b24abc8f182f505f636dc9928db4a55f208c06c828b050e4be46db4df9904606cc0f480691b66024c085930b100a240c408819a9bbb113c021807e904707a406d80d9019a1e543a287390f26472410381ff1bba4b9c41192eb07164abc7008dcb26ae37e46f892b3056a0adc0198037035e129c0d98dfd012e4c641db93491be64d0c99288ed1ade1f940525319a6ae4abc10a9303104e4c644768d850fca4aac0528d6ea5d707fc98b92eb26ca13249ae5365812a4d862fe8dcca6bb4c5c0ff81e900d24d746e680eb26ca4d840605365a62e036c06c8793060a) (q (ReplayFast.packedGroup 6 0x131c921933726524a74101934126ab4bfc70b5329a4861b8c06d80d901a603343ca8793268e4ca4253529d8dc64c5c921929d26aa4d7470b5355a53a208c3719317242a131c0f4806924864cdc06087ed122a211c407935503354da66e681b51b0d4a7694e88230dc64c5c90a84c703d201a4921933701821fb448a8847101e4da40d0935580260a8415b9354a6d306cc41186e3262e485426381e900d2490c99b80c10fd6244c3e98dd31b9a113c0db8d7125e6378c020807ea6c7113c03f529d8dc64c5c411921524864cdc26381e900d203043f68915108e374c3f78903253a4da40cc81b3100a1e549b182090bda14cc9b893730296365a9b9c1b526da35f29b8c8230dc64c5c90a81e926da4dbe6ce8d671b324a7c973c22925cd4db6034814aa6d306dc6e68dc904520b0c15053639ba6490c411929d04164d8c0da93690e8a05941b053699b261ebc6c853638dc64c5c9219337098e374c411921503d2031c06c80d32682373294ec1b30dc6208c06c80d30e8a1ce411992f304f64a741af815707094d7695792fea6ab208c3719317242a131c0f4806924864cdc06087f111da21ac6e980c701b2034c9a8c28106820dac1d983b0a68301a406087f111da21ac3f68915108e09f4140822506d60a849a083b0a68f1b8c98b8823268b4bd49548dc6a67b1a5c24a52af90461b8c98b8db503d201a410492af1b394cde17e9354a65300dc13e4ddd9bba36ea993c36b04f54be6299810b029546d694088a29ba7374c8da92352486388a937c6970921482e17e8015002e068424682a6a36b208c3719317242a374c70382fd03d201a406087ef120620144118dd31b6e1b8c98b81e900d21e8c9218e232416373c3d78e210412367c0858149255e0dac0d981b5036e36246b991b505d24a7a905c20323771ebc7104dd3a486374a8dbc29508a61f0e03487c29ba7482c371931705ee49bc411921503d201a43d08793236e4be406091bb0fde37341e48903188a222c34b8dd2a5f3134499351bb840649bc371931705ee482c8db8823242a07a403480c10fd61fc448988ed10b621ac3d78e1307620dac8da92f91bd546de41186e3262e48540f480691bbe385c1018e4f237603043f587f1122623b442d886b076246dc97cc29105720cb2905c6e3262e0bdc9378823242a07a406d80cd00d21e543c9920b1b8e377c10082031b5a393c08591bb01821fb43f789151206203c44581a10b3a39148b284a71c7a0f341ef853d0852112471b520b80d2208c371926f262e0bdc90a81e925f24ca434b932701821fbc481888b1ba74c9c06d80cd00d21e543c987af0dda482c1018dd722ca129c6ea83cd07be10ac2248dd2a417036c06680690f2a1e4c7209165094e38ec1e683df24154c9e3ca87931332135c993532d880a18da97cd21525f24ca66e6820325ff1ebc70952f983d21e543c987af25f24bfc42389150fda03044cc932789aa080c9185323a2ca390297fc793054a0c7459452f989a203043f68915108e225c153801709214a4e29e9278a4df0edc93786e301b61e4c06c87050f4208341e4929325f24c5c17b87a325fe482417482330dc6208c6e381e901b2034c034827b1c620dac1bd83b11b5a4d7443452ff90461b8c98b921503d2036c06c80d3019a01a43ca87930dd6471c14892ff04f64d4495f803704661a5c99452ff90461b8c98b921503d201a437580c10fe223b4435836b07614be6190832316394a4e93787a1041a0f241db8c46a4df1e843d192430e4d486690c8e3d099a3912917c7eb018148261db8b848dc7036c06c87930e121b8a8fac7950f26133c269922e8dc71b8c3ebc30506023812371c0ef0fae0804371882303d2036406680690f2648247028dc71bbe393c8dd809301821fac489882b23ea385c15a82b1044a08d415b8def050e49ae020824ca3eb208c6e3809303d201a48dd80c10fda2454423880f01b6031c06687950f2608ac15082b7237e066c0cf80150b3a39148b284a71c7a0f7c71b844923e9482607786e30f2a1e4c3d78e012412134426a9231a4623902904d2091c2608ac4118dc3012607a406d80cd00d21e543c980c10fda1fbc48a8903108e222c15386971c8245942538e3b079a0f7c323920ba67a38d2904c8231b86024c0f480db01b2034c06680690f2a1e4c15a8037044a08d42538deb1c820a1c02084d10fce030432387eb1c76244c3e9936886eb0dd41b6912aa3a31a5c63b483381b21c223f3d1d104e51f5e3eb80db01b21e4c90587d70dc61ebc6d446e38fae1d1439c879304120e2c6cd86e305160a3c6cf8dab0fce36b4419826b0dda2fd2419c8331bdb1e4c642483384121f5c6cd86e30516367c1478dab0fce36b44118d95050e36649898d9d01260c041018d9701d607a406d80cd00d21e543c986970de236940609165094e1fbc6d183cd1206113c97f47e781b603643c993228dc71f5c1048d9b0406365c06d80d90f261b8c3f3920a8fe7131406047e78fce208c6ca8093060203ac0f48069106620ec46087f309960302419c3010ddf0e9c13846e38fae08246cd87e71046365404983010406365c07581e901b6036403487950f261b8c13986ef0e12367c6d686471b4645946d284d101821fac3f68913122a1f7c42392091b3a1a5c15346ef8fce208c6ca809303d21e8418a83c9257e) (ReplayFast.packedGroup 6 0x46de3ca86e309c617dc2998069253a0f5c895c44f085138d62718d438f264caa322c10b06eb0dcc93c42cb86ea176c16586450f8703bc04981f51c9e0bfc6a187930f2a459471d84d500d203043f587ef1226240c3e9888b22564c9471087c30f421e8c3c987110e4e1bb464547c380d203043f7890311161fb448a88470f8610ac8db8291002e0f3c7268deb054238d4119862f00c60adc13153258f261e548b28d431c9e38ec26a82ff00d203043f589130fa61fbc481888b225601d43f68915108e227c1849325270209f411286ed054d4c9617f8017054e1b84278512b9c9e38ec26a80691c02191c9be842a8c8b0dd42ed8e4f0f261e5416591651c76135404f80931c264bb470083030c8e03bc0fa809f25da38046a187930f2a459471d86450f860a2c7104d438f261e548b2844f1c7519163c9879522ca38ec04f8307089e49f2165c0ef0595190e7008e4f0f2638ec2cfc64719090db618393248597176c72083750bb6393c268809300d207d418280c10fda24544078847112e0b2c98b926f1c250b2e1ba85db1c9e134404981f500d20c1406087ed122a211c70082cb1c261a5c11582a68597176c70083751c9e134404981f500d20c1406085990b3e4e4c710828b0596134406087ed122a225c37086e70922005c3f342cb813a0c1406087ef120620dc3f5891310b6350c3c98333238a0ed415b82b3044a08d43f382711bd61914321836d059644aa9c9c09d0fd6244c3ef85db01261e4c1839325056235e415b93868333066400c5391889e4e3c36f84f0a71f113c03485d908594e360208080a717032c1a4538987be03ec2605387807a02a29c2c16b07054e0e3d78e44a6f705ac71343758f2a1e4c2ed8375013e459426e84a71c760f7c71a80430892024c03480ef098e48ac178830b06223884700828b03ea485a1bac5db1c8216642cf8d43012601a43c980ef098a4dec06e82f106160c441878e211c02384c145822b03ea03043f687ef0dfe2454481870b108e20dc8e282a723960afc15d869906e94dee9bd922aa6ff131403483d726fd4e06034937f889e10aa9bdc5db26f639029aec0c126ba1faa9bdc5db09c238ec22780d1098a03bc04980690f2607d493e8e1326f30bf49b8c0c10fd6244c44f87010e1613c293ec0690f264bb415a8e01046a0c0493e8deaa6df03b40718d72a42f485c060535d9226227c278534785161f9a904c2bd24114d0e26e8708a647001403f51bd844a08ac13e8dfc9aef06cc06580d1036a06dc6c691bd1aed4abe04e8793061e0ad401b879509ba129a94ec0690f26383c04e92ed061e03bc15a844f1bfa08d41808de924fb03041438041242f1fbc94080808dc703bc3714dd39c9e14f46d64823a6ee3912371c82301b603643ca8793253a1b8c6de916524564d1a371d29d10461b8c98b921503d2036c06c8069242e374c1008203255e4c8c06087ed122a203c423889724561e4c3ca927d22ca4d549b7929fa6fe36b293ed37f1b45374e90b88230dc64c5c90a81e901b6036403487950f264dec10492af2486374c93e9165033e203c48a87ed268603026e9d243242e4a743ca87931ba631dc37893709ba74d7492180d901b61b8c94e937b255e082490b8dd310464c5c90a81e9018e01a43ca879301821fb448a880f108e225c9bc929f22ca4dbe9b7937f821606829bec00900fd4dbe6d2920b26794d7692180d901b61b8c94e937b255e082498b936f26b94dee371937b01b2036c957537ba4861b8c6e9929d2646485c4119317242a07a403480c10fda2454423880f242a07a40cf81e9018e4d549bc87950f264a7c63b9165269f1ebc9a753799bbe46fc15b93298342004c15047f58fea030290bd29d10461b8c98b921503d2036c06c80690f2a1e4c90b8203255e4ca499180c10fda24544078847112e490c9739165268249bc9bbc7af1c814dd66d4859d1b494d06727859d23714b9e71e87af1c75485e37181e901b603643ca87932682082497392af242e49f48b2922b26874d0c9b9cdad09a2369293ec209253a208c3719317242a07a40348da326e6042c93e52afa62e48ac99b5217a5ce4d04104929d10461b8c98b921503d2036c06c80690f2a1e4c06087ed122a203c423937322ca48ac957819b0026042c15392171b594dce6d1810b03354b9e9739243253a132c9b8c4c523714dbe94784d11c2d4b9e371931724864cdc9a0820924864a746e988230dc64c5c90a81e900d21e543c980c10fda1fbc48a8903101e211c44b880526ba4a7c8b292e71bbe375c937d20b24dd4b9e0cc81b30412374c41186e3262e48540f48795036a06dc9738df926d94b9e6be8d6725e64dba94fc1b31baa06d40db8d8b1aea4bcc94f92e71bcd4d7641186e3262e48540f4806901821fbc481880501b2034c6ce930b06d60a029a0c6e3253a4c8c98b9329104648540f480690f2a1e4c17e80c126ba1fb448a880f108e490c0cd8013054e4d0471d8e4f22ca4d3a9a0d29d26814c8e06d80d90f2a1e4c915934b1c764d6c991535d83661b8c98b929d26520bf4411921503d201a43ca879301821fb448a884724864d0471d8e4f1bb645940da81b71c8236446bc8697253e0adc15253418b3a1ebc8dcc7950f2646e2994d28f0b3a384a974d2150342042c974529d81a6036406381e90dc6208c98b92151ba6)))) (q (q (ReplayFast.packedGroup 6 0x499a9d5cdf106da35ba9d4c4c703324e9c3f68915112e024c2478e44a74f0f5c41153a59a861fbc481888b0fd6244c3e9939b089e131c6f393810c8e4e7670085fd1b954e6e72785fd1bbd4e3620e8429085a0f341eb924724ce39126c2c915112e123a6c1c44f098e0c54049806903ea4e6c3eb80c10fd61fb43f78913122a240c3e9880f11164e94299939d1b06058403f8009007e4e046c986471b09360e06b8199032a1b8c03487a50e8a1ce49c6815f0706059403f81e10082360a9cec09303ea01a406087ed122a203c06e80d1033206543c992e91ba649f498982b50a7a3664112939d1b354e963f7890311161fac48987d3089e131c935c06924d54df603487ed0fde2454481880f11164df4214539b89ba07d4263809300d21e943d1939b01820bf41808df127470db425e539b81ba113c263841d03321b8c03480790f2a1e4c3f687ef122a240c407888b26fa10a49c085330e021c646d59395090a313a6d5cdab0c82380429e8d9a9b57393429e8daaa72b035c3a28739271a057c0b98382a71b07d4049810503414df60fa8199012600540d052f9818248940a552ed813212f2937c0c10fd61fbc48989030fa6222c935c07f001210a2923c7950f26478e04f84a696d72d9c3768b6aa37b46bc3738c8a9adb1fbc481888b1ad946be9288c86865b00f41eb80a70fc6240c445832c833303bc0cc512d86e6378634b8bf4905701d418480de87b3203c42388971bc10b2e3c984cb272a46e20ccc79505961b8c8fc819903ea0b2c04986e300d21e541ec84c30bee14cc263882b1c7248dc6d2810b0296201c476884b225a35dc2658e44a25b369426182fd1bfa08ac1b982a723c61bc41458e451a863872415c4c507b11a561db8c4487b3066417e81f50596024c37180690f2a03043f687ef122a240c4078847112e20141ec86951bc238e491b84df1056369234ac3d90d2935de3c993949a830c2491546958f2a0b2c37186490be519160fa80930c89192626f84e31c790f660cc82fd012607d403480c10fde240c44587ed122a225c423880f0596175c37187950c9237846a08d770bee14cc2278429108e203c0498015002e0f640cd82a70542170c1d18695225935de0cc82fd012607d403480c10fda24544078847112e19246f08d7700ea1fac489889f01ba113c8de82a1056e46bc70e92418e2213c28d7c0cb01ba01d404981f500d203043f888ed10d64d426f3c06926f935de324841d03320bf404981f500d203043f78903106e222c3f68915112e211c40786e31bc237f4933822b0fce09dc92889d513b20a8414583a7190e0adc70e8e2718860eec8bb8dd7270235dc00a819a9bc307d4049926e8c930b2c3c986491bc2391427193948c93379c0cc82fd012607d403480c10fde240c41b87ed122a211c16585d71bc237f470e822b05160a9c15092410d7e182c34d864911c7238c48d912b92521ec26f3c2cb0f26378472284e3265537860cc82fd012607d403480c10fde240c44587ed122a211c40782cb24160cb20ccc2cb03321e5437191f88333491c2659247060a07d416580930dc601a43ca80c10fde240c445880503324c5c7078d6d1c1a48dc26f882b1b3935b61eb832d80d21e54227824d9bf210a20ccd247060a07d4165939b0332093416581f5060a024c03480c10fde240c402832d0dc601a43ca8dfb246e137c6cd882ba5f217da196c09d060a01a406087ef120620143f5891310b61b8c3ca87450e721e4c41580d501ba17dc2998d6d246e152c1c58de10516379c15982b7065a0cbc37092ba9bcf1fbc48188370fd6244c3e98069006e089411a827106e646bc6cc84432719378603492cb029e367a6b6c09d0fd6244c42d87d30f26386c1458d6d056e0acc11a8de51bcd35b61828711065d20ae04e86e30f2a1e4c15882b5056e089411a939f0fd6244c4158e1b1bce0a2c935424d860a024c0fa806901821fbc48188370fd6244c3e9841d049a37f49338e1d051609cc003807c849b024c03480c10fde240c44586e30f2a0f5c6b68df3049a03742fb85332255093604e87eb122620ac3c982b1056a0adc11282351bc20104148824c9adb01a406087ef1206222c9764199813a024c03480c105961b8c3c9830726260db415882b5056e08940cc8d6d27431e549cfc4df0be535b63f589130fbe024c9c38d748333024c03480c10fda24543df87eb12261f7c6b68041273a37f46b783d703314e760348647050e1f9a6b6c7ed122a1efc3f589130fbe024c0348de91ada0f5c01e8199833202929cdc305012607d403480c10fde240c44586e30f2a383c6f892ed1c1a48dc26f939b1b394bb6323937ea48f0b2c8db8e45098a385c04e92ed1c0a1f5c0fa80930dc601a43ca80c10fd61fbc48989030fa6222c98c8e230516491c71e923709be36b49cdc5f702160dcc2999278a48f0f5c227809d0dc601a43ca879308520204299803d008217dc6bd8def01ba491a98cc7eb12261f4c70b809d25da38146f29318a36f1e4c27191b7272b0c4438451b78dc6138c0fa8e35272646dc9ca9237264a37c47038d9d27330a2c9cbc37323c54e5626384c51c714e4e17b83011be546de37184e303ea024c034879301821fbc481888b236e4e4c94e8e0ca7271e5427185f70a6607d40499237264a37c43228d9ca64b1e4c94ec30f0e11) (q (ReplayFast.packedGroup 6 0x1a434c810d262e35dc17b84dd09c207d471c93af1c1904360fa8d6d0d321b743e18199012601a43ca87a10f461e4c17b80c10fd61fb448989150fa6203c4238d750e56194c69d8c77272a068422c8013021e043415082bf057231d4305875f0c96235c46c89271236232c47e86230e6e31cc69c862f1a7d34ee6b6869905ee34ec9928e0d236e01dc221845908760f747054d759ada1a6469d87930dfd34ee0cc809300d21e4c06880dd09c207d46fd8301051603043f587ef1226240c42d88370e021c2c8e28333056e4764158836b2396383234cc6dd0f86066404980690f2a1e843d187931c3634ec0fa916509c24c9470e8d771c0e4e4c63b80c10d321bfc63a87ed0e561d7c48a86530c96203c46c81a11236043c08693029adb07d46ba8d6d262e379a6b6c7c31aea35b40cc809300d21f5c97381f501814b9e3d087a30e4e113c37187950fd61fbc48989030fa6222c98c85330bee46ec973927d8e2249f2973c069261638128ddd1bb1c4535d66b68d7703ea113c04980691aea0bf4973530b851602126bac7c3272635d46b6844f0f264a748dbc09300d203043f68915101e1fac48987d303324efc6f84d758f86381c95791b7261638826b6c1f503321f0c6b693171aea1e843d18727277a4cdc227809300d203043f587ed0fde244c48a89030fa6203c423888b276e066404980690f2a068463c80050026020419082a0a77b1e543c98e2318ee1b8463c53b78f421e8c39387950f26381c70b87111a421ebc3768e1326fe136c7074d7583ea35d29bcce210a7a367a6bac0dd089e024c034879326f2138c6b69317089e1f0c04980691c26381c17b8d749adb07d46b6527d8f2a1e4c69086ed1a3d35b63e193b70fae024c03480c1083a1e843d18727089e066493e93bd2782380470284db1ada499c8d753bd8f2a37cc711864718e949f63e187d7277a49f49e0c09300d203043f68915101e1fac48987d303324efe1458081000a06829dec7af1c454ede0fa84e30f8606643ca930b1c0238849bec28b16454c2e22787c3012601a49c98d75a6fa03023e1cd750f86474626184c7099613146bb91b89b0b03046c287ec8f8707d49858d750f864edc6bb931703321b8c3ca85f31a831e543c98e3b1c26393c8b291d11c811f0e9858d75262e024c03493b71a824cdc06087ed122a225c6ba93170dc61e542f981990126393c70987c3267a39026a0cd411ae94ede9db930b1aea0c2403a81990dc61e549dd8101139a037a9ddc5d70f5e4e6a9dcc099013e12f29dbcd7506124c2c915533d87ae4cf29d8c7950bbe31a29c2c53d02954c2e0fa8d75262e4c2c99b809300d203049d881990f2a1e4c9c28c770dda31d29dace1309be38329d8c1f51aea4c5c9858de7a66e024c03480c10fda245440787eb12261f4c2278de6a61735d498b8199012601a426e84e103ea4c2c7068e3905fa4ebe06087ed122a203c423889724154c2e0498069275e030417e8d75262e4c2c70453afa616138c715844f26fb177c9be530b89c2138c0658d7506124c5c03a8199012601a439c874326164ec406093b307760d2438c828104fa0dec1198569275e0bf43ca8e151b3a378c29e829316a94ece17e8dcca7634c2c6ba844f061201d40cc80930dc61fb448a880f05020dec9d883bb044606cc0cf53b19bb6365c29e937ca61735d498b809300d24c2c06085fd275f0bf4709530b9aea0c2403a80690fde240c402828106d60dec2fe930b1b51488e91180c0a7530bec8e5520ba416123a9c6c8891b07245444b4d759aea130c26384cb098a350c8dc4d759b061b8c3ca8d750be54c8e04e830701bd4c66034844f271935d66c184e30fae024c0fa806901821fb448a88970fd6244c3ef84db09be037406881990f264c6422786491c72124c2478697001235d298cc09303ea01a4973c0c10fda245440787eb12261f4c6f3c1992645360e6c18de7253f1e543c984c9098a48c26f3cde71b06350c3eb92e70f261e548b2809303ea01a406087ed122a225c0cc93af08c24ec498c93a903ea024c0cc87ed122a203c9cd929f02da39229d8c44300ee0f3421d53af8fda245440787eb12261f4c0fa93958332024c0349323a646068298cc7ed122a225c0cc8093272a4c629d6c06901821fac48987d30102001c3f352e9867a037a6f3c4c31b06066404980690f2a1e4c0fa92e90fae03043f68915112e4b9c8b293851bce4e529d4d33d26ed4e563d7848f1c81379e6c1806903324ba4261809303ea1f5c060938525ce1b8c3f68915101e4e946f384610886035c1e69395274f14cc21e5395898619143d78da91c8e154c9ca53858fda2454423880f03ea024c8dc931924164e129d2ce0124fb1ebc7024de78f261e548b287ed122a225c6f3927d270b1fb448a889709860664049848f237149f60fa84c301ba03440cc80930f5e49f4720933d1c25379e3f589130fa6379a974c1f50986037406880930f2613742708e391bf60c0406087eb0fda244c48a87df101e211c44b848f0012482c6bace0d06da0ac46ba82b70151360e6c18d430fae113c26381990126065437180690f2a1d1439c879303ea03043f687ef122a240c407888b271a14cc9d28101274e027c253802b006a037c18392e9270a057a9d3c7ef1206222c3f68915112e1074263819901264e9c9c093a9091e) (ReplayFast.packedGroup 6 0x4d2c40388ed0fe24a4c06051d1821a1b8c6de8dc72742474295cc7bd0f2a1b8c2f98c690f7a043437187950f264ae404f84a7006a46cc98152b998d210743eb87bd021a4bd4371921926164a3c1839355012a4d3c954c79501361b8c0d881052392043491a8dad1ba638141b99279252703ac071933aa51f1e943ca92b8a47704349a247c3812a49e23dec0dd01ae0344634810d0dc61e543de923b246a4a3c98b933725261f0a69fc7af1a7d4a3e08687bd247648d463487d7251d48ee06e80d1021a4bd437186492742136c91d86971c714a3e07784c301ba034437180690f2a1e4c3e191c9036200cc08282b524c212248b2928f1bf6368c04a837324414986261810d25ea01a4912809501821fbc481880524aa1a5c6fe8dc51b4949560348dad1b8a3812912c4c301ba034403492611be2367404b83730182489494447c381de130c06e80d1021a4bd403487950f2636f46e39165255236fc989836d0562025c6d88d69056e0304020925501511ef606e80d701a231a437187950f7a06c4019827d06eb03743c980d10f2a1b8c0d88033056a04148e4810d25ea0dd426d87c326e307e46d68da50f8f1a5c6ce47c3a66e03bc261810d25ea01a43e39319012a03043f78903100a1f0c03486471b5a37161b981488f8f03bc26180dd01a201a48ec8e451bfa49843e38da486eb472439c841d01ba1e4c06887950dc606c401982b5020a03bc261810d0e8648d42b48dc506ea4ec299dcddf240a35ea689c5df1a2537160869235266e01a47278e131c0236a43e3c09504560dcc3e34375a66e03bc08692f500d2371498c809501821fac3f789131206227c44593910bb236b41ba8e04a633385c3238df09b8b4cdc0778069267602546e247bd821a4bd46e387bd262e4c623dec10d1b8e0c1422780ef09864bd46d986470f7a4c6695484db23a11ef6086806926260db46d88d69050e1ef2985c10d2607371c8e8c7af1b85371606087ef1206222c9c74c698f260c2c63487089b571e943d193b898d331a408684e3246a138426180d701a203bc18586e300d21e5491d8dbd012a0bf48e481b10182368c08287ef120620140a4930b06e637ea634c10d09c6138426e91d10f2a1ce43a18dab1b7e39048e48da50ad214f46344dab9b56035c068830b0dc61e546e29293836200cc13e4dc59b564c5c08684e3246a130c077830b1b6a0bf49194dab821a138c91a84dd09860344077830b0dc61e546d58dfd24c236fc7208301012a4a4a6d5c10d09c648d426180d106161b8c3ca87931b8a47240d88033056a36ac973c2fd060237c26d5c3d7012e113c077830b00d21e4c8ec80c10fde1c044818719111636ac2144dc5821a138c91a84c301de0c2c3c98db30602476432087010e32371295cc09b23d606c4013811325ce037a8e8c0ef1a860434271923509c2137426180d701a2474417e8095061601a406087ef1206201495c93032617043437180690f2a36f48e481b11b4600cc082814906d64b92981c10d0dc601a43ca92331b7e39048e481b11b4a04149c252b9a3a2025417e810d09c648d4261806901821fb448a87bf09c21374068830b2572025408692f50dc601a43ca8dbd1bf638e40d8822b091a04140898019007e362a95cc10d09c648d426e84c301a21b8c3ca92331b7e39046fe9293a39206c46d2810524ff0dcc94951d18616043437187a50f2a03bc93f93171b6a474404d91eb0362044c95c882b25cf03ec08081e6a57304346da91c91b3a1e5404d86e30362044c6c3803f25ea01a426e84e309c24984709923b091a113c29e807f08524a7e8fb87d2a4ff350c077830b021a034426e84e309c249fc91d9261246a0c04261830b246548ee08686e30f2a1e4c6de923b1c1949fe08686e30f2a1e4c6d9923b1be1498608686e30f2a1e4c6df8e0f247748ec0d8523583f207f46d491c91b8548ce04b844f00d21e4c9b852319c1e4c4c6f451d980d2025c3e6937e821b03bc08651b782d60e2a6f3ce1d099e38826bac3b7187d35b68ec92609a7f1e543c992309a7748d47114d3989864c9247ec5330bed1f0e93f8e048d330acc15b91c4833301a406087ef120620dc3f5891310b61e4c14591cb074e4ae2086c7c303321b8c3ca87450e721e4c08684c3098e131494f82cb021e23f48b292370d3237f247ec4c703321e549be8dfa8d330e2c6d2862386e62fba087c7950f2648ca086c7c30f421e8c086872703321e540878d3b021a188c98b9337012601a40cc8d6d03ea03043f68915112e211c40786988c4707d4086810f0f861e843d1872703321e5469d810d0fae024c03480c10fd6244c3e981991ada1f0c3d087a30e4e043c311807711fa46e4702828b1a720204221846108b2392471b83dd087214cc2a986451b5934e6049806901821fb448a88970332002424748fd821e043469c9317266e07d4049806901821fb448a8897108e203c98b87c30f421e8c08687271ada066431184df11f934ee3888c789a7307d4086810f0fae06646b6810d0f861e843d187270c46137c06e80d10f2634e415a82b1044a0adc9d2809300d203043f78903106e066414591c704e20dac8ec4d39812601a406087ed122a225c423880f021a35b40cc88fd9a821ebc34cd1b92416385a311d27d1c79043e3e187a10f4604343938199277904366b681990126))) (q (ReplayFast.packedGroup 6 0xcc0a68d8b23924cdc19680690dde38e46d28d8d1c1e00fc04a87bd0182130c16547bd80ea01a43f587ef1226240c3e9880500fe052c0a484430a660dac3de46ef83321a6498b923b0f2a026c37181b10226041401a8033029a362c8e49337065a01a404b87f3021a4bd498b87c700ea01a43f587ef1226240c3e988050dde1a5c7068d87251200fc1b5807f0296110c29987bd84f6037421c46ef8fde240c40287eb12261f4c03a80691b2638f401f807f0296110c9d34699865a06640a6810d0dc61e543eb869923921bbc0fc9235273e368a377c14d03320cb43eb86991b1647243778e49021d1bbe0cc87d7029a0cb434c809b2392362c3ca86e3036200cc08287bd0dde131495982b7012e1e5404d86e3036204148f581b31b16472403480c10fd61fbc48989030fbe1f4c40292551afa359c9ab80a51ade01f417092a29acf025c03480c10fde240c41b87eb1226216c3ef82b7021a4bd4145832f0dbe1f9c13a8007044e0dcc0548d9905c2359a6bec0691b3e37146f946ef8f2a026c37181b10226041401a802723d606cc8e493031c6e4a4a34cc10d0dc6371c91d8db71b7e36f46d9809709a21a640fc9235246e365234cc28b01da027408692f500d21e4c06087eb0fde244c48187d3106e1bbc6ca8373244609c436f82250d311bbe14580ed021a1bbc08892691afd1bbe03b809d021a01a46f2807d1b6200ec021823500720f746dd432d8332053408692f50dde4c5c91d91c91b1628ec9b8923b0f2a026c37181b102264cdc20e921900d235f41968e0f1b1a20e604a803f23850cb699b8069012e03043f5891310421f4c08692f50f2a026c37181b1022647ac0d98839065a1a5c99d8dc1876e08526bed23b0f2a026c37181b1020a472420e9219021a4bd40348d7d012e03043f78903100a1f1c6e086971ba6052a6e0c069270a384a3e3c7c71b5935f60348e0f1b4a390404a853d25f128ee70e8e070d2e388a377c199029a1bbc51d83751c6528ee0a681990fae1bbc3ca809b0dc606c408280332392362c3de85f303321f5c0a686ef013647246c587950dc606c401981050f7a107490c8069147603043f78903100a37040cc814d0fae1bbc8e48a3b0f2a026c37181b1020a362c20e92191afa379c95982b723b128ee3a18739083a15a404b8e451b4a3904933853d1475476614580692552471432392509bcf38749658d9f26f2025c93c4d7d8dde026c8e48d8b0f2a1b8c0d88033020a1ef420e921900d235f49aa92931c3a02541159267268d1ef63c980dd056a4982377c10d0f421e8c6e38db30c8e1c9c8d741998f7a35dc3de8e330f7a1e5437185f3029a1ef437781990136472437187950362009c01a8de723b237ea6f3c14d0f7a1bbc0cc809b23921b8c6c587950362009c08280352726379c14591f523b31e4c8ec86fea3eb4e5c6d151d98e721e843d18743087611042b1846f0e55379e0a68e1d1c364b2c6cf8de7012e49e42998440a3a34e646d14199a726043437187951b6e36fc6de8db301da0a2c0cc85f70ab236548e5c1f9272d066608693251b6a025c6db80ed246a370c8fa81988ddf1ef46bb87bd0dde4724719814d1b164e4c915830f1afa3874724cdfd27323692719c10d0dc61e542f992349b171b8c07580ed24724dba6bec3d7099a025c9c9879501361b8c0d88105239201a406087eb0fda1fbc489891512061f4c3df8805106e362c6be8dc19b3649cc0a54d7d8f2a026c37181b1022604148e480690456006401f8d891afa0a2c1b991ca9b171e5404d86e30362044c7038d8724d237c2400c4cd23b11bbe3de810d1b7e35dc0a6810d1b6e1b8c3ca85f3021a36cc145922b061e36d411584cd012e0bdc07680690f2648d406087eb0fde244c48186ff10b620dc38586ef06651ef60a6810d0dc601a43ca879301a2035c06e84c309c6138407792350f7a47240d88033020a044c15a8c691002386c71c8da31b16025c06087eb0fde244c48187d3100a49a40a493271bf520060a680dd01a21e5437187bd036200cc06b827d100131a617e82f71c0d20e607780691b0e00fc9b1480181ba1e4c06887950dc605343de81b100660ad4089810523920434271923501de130c0349393244a025406087eb12261f4c4008e1d1bfa49a46c64801898605349c9810d09c648d407780dd24651ef608684e3246a03bc27084c300d236dc6df8dc31b7a0bdc04b844f07ae03043f78903111610a42fc853d1b8236540b98db8829b31a437187a50f2a1e8c3c987bd029a4c5c184928f2476027c2539389105505363de810d0dc61e543c992b9029a027c8b284a71b7a00d40d8414da57231a43eb87bd021a4bd437180690f2a474404d91c923d606c494781b3004e00d40828113060e4d2c2fb85331c6e392434b8dfd1c7236946c6822b0a960dcc01f8e3f029a2004403891311da1fdc41c812504ee146431f8e33087611ac7214e49a392383c6ce81f9260538de3ca86e30bee01a46d68d931c2e381471e81f906e600fc2a592551c922004403891311da1fdc41c8125239614641478e37087611ac728534b860e043491a92931a7e4c0e3ca809b0dc606c408291c9021a4bd4034809709a21a5c6f88d9d06e6052440388ed0fe2030407580e31b9a48146b85293821a48d43ca809b0dc606c408291c900d2385c7279255012a) (q (ReplayFast.packedGroup 6 0x12da3f9c6430146036c6a187a50f461fcc9d193548c87028c06d8d430fae486492280930e8a1ce43d08201041220243219355262605bc1c183c71ada16746f58ddb06da35e4074804724ad225e07f80290042208e239808c901304346b187c58f5e357a051c0a30ddf0db42cfc7a30f4a12f2196d3210151028e051832d03ea4d12196c1f51c6a48d2051d215065a167c9a286ef112e1d1439c838b25ce1e543c980a31bfa3694722806d0456042c1b98bf50f5e1bb4720827709be17dc41d8533118220240a840a3883a1d1439c838b25ce1e543c987fd01fe028c3e2882318ee1f1c34b83731c09208e20e87fd01fe028c3ca85f309191f163a287390716107426f88230c9312346a08d6d0f5e0eec718448d8b3a4dd41b98e0081471e543c98991132e2fbc5fa848b0b3a1f1c34b848d021638147278649045617dc299864502a2201c40288ed12061f14425881100320a840cd803b01460adc0d980b51af5225e39c859f0e8a0cb41c588971bfa369472292671adf0dcc5f948978dde167c9a287450e720cb41c592e7242a1fcc44b87950be534fe54d83a71559225e3fe8d3f112e1e4c5f68e050d2e4aec6fb83bb188934fe3fe9219248a225c5f68e05107320e46e54bed86e6368c6d687c70c8e37b244bc0cb01ae1e943d1879317ea2fcc34b8e051c7a190425e84b71ca2014489b47fd821a1e4c6a88d49225a358a3f9c7450e720e2c3a185690fe616743fe8e4e8ddf167c9a287450e720cb41c592e70f2a383c6f88d9d1c2e0dcc268862325fe137c2fb85330c8a04346a980ff00e21e943d180e91ae2014425b846d0119188e706931917e5167e3a28739065a0e2c086830b0b3e352c03880ff0c4613846b746239b6636541b987390e8638d46de856917da370a2cfc32d0dde01dc27093a106161e943d1862301fe167a377c7450e720e2c97392151c6a188c3a187391c6a15a46a186ef0fe64dd444b8dfd1c7239041b98bed8a7a2fb244bc7430e7215a49ba859d1c0238ec1b98bed0a72060c72346ef8e861ce42b484c3248a1fcc9ba86ef021637f471c8e411ace49fa3f9c79517de4ec470083731b511bbe261859d26ea38046ed810b06e603cc91046238e8a1ce41c5810d0f2a35446a485f10c45167e97680de865b1bbc196859f02d21bbc1969345112e361c9739237083a4d1490a8d8b1a7e48dc3ca879309a21a5c4ed8c770b3a0f646ed89150fda1fca6c5d2372735361e2cf816900e61e546c38dfd1c72391432387af235e276472091770bee310c1d3815b17e5361e3ca85f30c874e6c34b87af0c85225e19686ef0b3e05a444b4d7f8d2e46f244bc6ef065a167c44b8d7d82de389a44bc32d242a1bbc2cf8823246e4b9c92284c30f26225c34b83d9190a24543f680c101e6372c3238dd4912f130c0658e051bbe08ac07980c10fda2454407884705420adc8df819b0212058c6c948239046130c97393bb1c02393c6ed806d107303cc98f83d88ffb1a5c321459f821a1e543c98d511ab6358c34b8c770be248dc2cf8d58865b350c196810d0ffa05a46a547fd89c60cb4086937b0ffa05a46af47fd89c24914261832d0dde4b9c90a8839122a1fb444480c102d2138492284c3021a35641eb85df0ff920e62618897108e203c2ce920a865b0c2c03992e7021a20e46a58daf01fe03cc1968d6f9b56037a41ccd4325ce138c270832d1ace20e40798dda9acf03cc6eb48398f7a1ce43a1859d276205c42af47fd89da10a23dec10d01e63532377c10d1aa605a470786ef1c2e13446f8806d25ce48546e687bd0fe6385c2688df100da1e543f7890311164d5491b85f71c1a14cc1eb9319085d1ef66e68e0f1c2e13446f8806d25ce1ef43f9c0f301811ef670b84d11be201b40868d530fde240c44587af276a0f5c98c842b089605c470846ef821a354c0b48dcd1c6a0dd62fe8e12865b138c90a82cb065a0dd4371cdaf0d3317f46e144a78b3a38aa1bac4c309c2491406087ed122a211c40784e301960c2c1a082b70542004c11581a11bfa1674700432d8f42138c27083c7021a0cb40b78d5e865b043439c874302e605bc2af85f127610b2e9b08e128333138c6bb414d8246043e47687fc821b05340868199021e4c5c634837505961e4c3ca9165013e122408686e3065a46e46de81b1006a129c26d8d3e865b1e4c3ca809f0dc601a434c832d0362362c01a8113094e130c26d91bb0dde1ef406080950122384c6b8920526c91ef63f58913113e113c92046ef80d2385c41c8d92865b043437180690f2a36dc6ca92151b8e03b426a80c10fde240c445832d248e0f341ef8dbb089210a4299853d0bee370a34cc10d00d247246db92151b8e03b426a80c10fd6244c3e9832d248e0f7c6ee437589ba35da087c199021a043c165d23509b638ca087c14d27261e4c3ca819922ca122408682cb021e36f46fd80ed23924742165c14d03324e4c16587930f2a027c3718699036200d41ba84a68d334e4c1658489021a01a46e38db71b66498c26a80ed05160cb492383df1b7611249d687c9001e09ca196c4db26150b2e3c9879522ca0434371806909ba4abc923803507be46cc6dd8db71b7a36cc90a8043089203b414580810fa6244c3f584c70181066608692f503321a6498b923b23924dc40cc8699262e48ec3ca809b0dc606c40898105006a) (ReplayFast.packedGroup 6 0x1b8490d4d3b9c0a37bc0368285238d33263a28739071637cc71192cb17ce4aec3768bf297db1d1439c838b0f420f249c9879317da33246e58dcd1bbe44b46cb4cc99ada07d404983b701e24afc24587c700d603043f888ed10d6332434b8df11a730dcc5f34cc983ea38141b983b097db1e4c51d933093331e8405183c9021a33245f68d54891b1e543c98c3f188a167434b8e4e833f028c105819f1c3a375c1db8e450f420f243d18793188a1b843938c46833f1e8405183c904164e4c0fa80930f2a067c2468cc91a7234ec6e58ddf0be601b44cc809d0f26037415882b705c203d43888dc9050a471269dd393076e34ec70286958f421e8c39386949a770edc0fa80930f2a34ec2f9806d013a1e4c06e82b1056e487269dc3b703ea024c3ca85f300da02743c980dd05620adc17091c1050a37ba69cc795110e03742f94cc98146082c3d083c90f461c9c6648ddf1bb6167493e4cc98f421e8c39383b70d2a17f4727448d8f420f249c981f5012604343ca8d551be6373c69d8e23091a3884664805101ee17cc036810d1aaa01c426f8e1b0c920f5c32387ef1206222c04684430855332603681f501261e546b980e501821fbc481888b110e03742fb85330c8a367c91b923e910f02743d1879323fa0ac2246c7450e72221a0cfc7a101460f24105939303ea024c3d18313091a067c25380710b3e026407b80df0986137c3939245106a20ec3f68915108e332411583d91c09332607b80510f4a1e8c15386971bbe12dc1db9139188e1c4c72848359c2e37341db86958e223322253c10d0f26358c6a98d4d0d2e1a520cfc0a304161e841e488390c464e4c0cf93bb1c0112369c987450e721e4c51d8df31c0e34ec71189db188a1ebc1d383d92576388448a838b106a48dc9468e1a84170434246820b094e1ff66bd8d5a84171e4c105830f1af1129e3d180a30f26082c04e830f05620ad411a82ef091a03e4014939303ea024c69c80df09c6138492287fd1afa060425386ee9afb0c3c3c9809d056a08d415882b7021a354407a9285256a4712246c20b061e1e4c04e82b5046a0ac415b80a3272607d4049848d1bfa38746f48dd700da0a141db80f11a72471a246c0a30f26082c1878d790f461e4c04e830f05620ad411a82ef044a00a415b939303ea024c0868d39091a138c06f80f71afe3552246d39303ea024c6be8d7f01ee037c2709245273a024c0fa93930c921fbc48188370f420f243a287391b0e0e2c6b6859d091a37ac14282709b0f024c0fa93930c921fac489885b0f261c043858d870b3a05bc3774d879bb637ac078828526a535fe0868d511a9a49b4942806d076e471a6becdcf0bfa3882105c793041603646bcc0db0e11082e051810d0416356c6bc8d7b8302389a6bcce1d0f2a1e841e48dd7076e4a946bac795187e176c7204d6f830238aa6b4c7a103020f123fec10d1aaa1ff47104d438fe203025f6c7450e723884443c59d0dde35b40b7838a90731e943d182eb03c620e44438bed0b3a376c9048d7897db1e5461f8b8d076e0af46b548878f2a373c6b98e21036e167455a48398f2a381c6b88dcd1c2606dc1db859d158d188e08687951aaa35342f88d748417028c1058623107206046fb48398c46028c6f987950f420f246e583b7187e16749528e008c47028c10587950c464a9441c483b898a49c241cc06d272607d42cf883904561ff426280fd0126388407a80c10fda2454407884705420adc92981db03663644084819a9073384c3fec59d03021bbe3a287390f420e0c1e28d6c8c47028c10593930f2a167c952819f81ee01b40fa8093059608ac32487ed122a203c42382a1056e494c31181b3033e066c08593748c93131406080f501e6373a311c0f7110d082e9c981f5012604346a88d531aaa01b407a84c5045603043f68915101e211c15082b7057a0ae46a28d4f0132016c10581db01f2351c05a810925d5082e3ca92a50fe5028e3c980a3019a03640f4820b1b7e36cc04b806d0602490c9a28dc726260db415884d11b6235a415b8047065a03943d793488417188c05180d9019a04343a287390f26350c3eb820b1ab637f4324838b1b4a0dcc3778e0f056a225c5f68e428ddf37f40368e45012607a43c9822b17ea1ebc37886ed1c8209dc101883b1182359c9634649841604346be8d5a84171bbc051820b0e8a1ce46b7838b1a861f5c32486228cbf1a5c99846498ffa031c06987a10f461e4c2cf805110461c8441c8d7f0f421e8c39087a51c0a36b4728837317e62fdc25b865f08da2fa2105c7450e7235bc1c58d430c461074051820b0dde4d5432487950f262fd45f78697268135be05182090402350c3eb862303d2031c06c80cd0f421e8c3c988091ade0ad40b78897078e1c841a44d6f81261e4c16593bb1c9e376c268869707b203cc48a87ed13b603026a1d24301452fb69188289161920e610187951b9a37c46ce84c501e637e432247f3821a357c2fe8d4c8c870a243f346238e72028c06d8d430e8a188c6fe8e4524ce190c1c58d6f1b49190e10493768c47028c06d8d430fae1ce490c9245012607a43a2864307161fcc101859f01420db46bd862317da20e49d546238f26378431147fd821a1ff46a94d7ba432024c08687a50f46358c7028dad1c7a377c1b9810b01e62fcc93c8641084639445f48d4188f2))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c12680a30e8a1ce40cc8219030205a41c282a1091a38c2150c31100ea1d1439c84a6843309340cc82a11ad1066616582a1049a028c98b810d0f2a1e8c6aa8693043206645918c3f063a2e3417485f18466197a0ccc10d033217c210cc0a30cbe008410c4693821a35546ad87a10f46358c3938d3884334c5c2cf80f9013204346aa80750f2a1e8c188865f0466353c17482b9016a2e3410c914b0be1197e188827d80ea09f2246c65f1c4d0a860518075049a0a8498b9337059612343a2873902d206041c2862386120a02246d317242a04346ad8d6317da080c9d08d5907ae04346b1869709a20404184848d06820adc152884d1182226c24842a1849a04343fe80a3049a0c2403a87450e720b2c15081690302129e1c282808877080406f42a18d2a13140868d590b3e0f5c34a810d1ab210ec6b0844d00de0bf40808309262e48543ca87410f461e4c246834125ee0adc6a7863304520a844248903111610ac38484e30be22c8c32d8c72891b04341dd8d5688770c243c991fa8597028c126810d262e354c0c08e08849b1e8412683c901461e4c1658e1d1bae0edc6228d75033239141ecc6ed18850dd611982628597028c12687a107920f6498b837508760b2c03a87a50f46129c046848d08da12da253c79522c1123698b87a10792123416580750f2a1ce43a1808d094e17b42b2816f02b6197c71844a78f2a16242f6448d8f421e8c39388351c0d0b2e16593bb1c42376c1db848c88771e943d1843a86eb028c188824d0f420f241ec931700ea1e943d187931aee032c271883900a21c041ba872a87b34c5c0868d550c46066425343759a820232126c375049a1a4c0868d5b01461bbc72293171c1e07d499b8309242a20246b384cb01820f643f9469380d601bc6d286931c711fce07f83090fda1fc448a88ed108e21ac150880f267d0f6603a885a849b1bbc1ba80a3262e48543f9824d110e02e407f9317266e0c2403a87950e721e843d1874310121c844cc83d9122a219c407865f04fa0084046847b0bda056c44b8564933303cc6ef4887a62e03cc6e6443b80a2015c25f424d81464c5c90a83750dde1fcc07f81f5266e01d43d087a3049a202439088871332137c4118473004610ea4ccc7932432030403789db0d2e38f2443c0ff061201d43f687f1122a23b4423886b101e0d0415b82a110b7089413e480f81fe07d4184807506764d42404c0ff061201d43d08349078e0e4c140424da62e4cdc18480750f421e8c70b84d1049a38344048721112e09f2404c0ff06124c5c3d0834910120f1c41388ed0fe203040b7806b1b39093607f879500de0f5c06087ef1206222c126931700ea110c222808d00ae382a404d3171b9a03fc184834907664b5c9b482148fe707d498b9337021a1e4c6b18d5309a21a5c4ed83d9122a1fb43de80c08ddf028c184879306ea138c384459981e603a46b5437586ea39042fe8dd686eb07d40518309262e48541ba931700ea4cd49dd8ddb01e6131499b87930b324eec7278e130d2e08a44ed83b5a5220a9a1bac1f501460c2498b92150fe603fc34a86ef10b60dd41da834106920adc38c8809101e03cc6e8480f81821fb448a8847101e38ac2ce932926c1202618480ff06921c2c98b83750dde07d440480c10fd6244c44f88871c9a38ec22684f0910f1ce43a1859d1ada0dec2b493b0876b4c5c1ba885b0d2a1bbc3d083c710120ed21bac2fd06ea4eca42dc309098648aa404c7390e8603cc6ed859d2762061c2af46ef80de38ec2fe8dd48d2b13846bb43b581fe07d498b921501820ed419d80c10fe223b4435830900ea4d422cccdeb0bfa37221dac7ed122a211c3d083c701fe0c2498b921500ea0d1415b839325ca089415082ca833f06046dc40a38146067c6dc810d0302352a051c19f1b7e028c9c98db70f420f246d783b7076a16646e386951b6d1a4e10492368b3336cc26280970b3203c40f7806d01821fc4476886b0fd6244c42d83b70d264d4a371c09d22511a4e1d8826b188516662718793256d0ed60cf86e2841701c402a808c833f04340cf87fd0416028c3d087a30f2a067c40487270406175c106939303ea024c3a287391992221c26889991a760e0c37785991ade0ed495d8df71a7a1a4c03680f50e2220ec3cf87eb1232244c48d889f118613c430185f30896137c7124d6f8e22311a69dc19f021a49d4051820b033e1e843d18727110e26640c0810d0e8a1ce4388816b071635241b98bf69333266470c465f8f26197a443c8871c6133263d0939303ea024c1d983c5110e134466489990302027408687931aa203d403680c10e22487c3f582b712260acc42d8235250a0cca664c7a1078a221c3d187271992060469cc10d0f26354c34b92bc99931e843d187270f2628ec8de4809833e202408687fc901320240cf80a3021a33246b78d5e99931d1439c859d0dde46dc6b64bed821a1f12404c7a101460f140cf820b030220224ccc10d03023552443c10d23ad067e10580a30e8a1ce43d083c9033e221c6fe8e1d1bae0edc9c18e4104120e2c69c8da4910f067c06c80cd0f42028c1e4820b0e8a1ce43c9899904120e2c5f682b1110e0b846648dcb1b9e365c6e48373050a2c32664c2b70e8a1ce41c58d6d272607d40498cc9076e03c495f848b1a7635ec6cd806b1ae535ee95f806d1ae7) (q (ReplayFast.packedGroup 6 0x27415a42ad813a0ab2157c09d055d0ac604e82b08fc3027489342b3813a0aca2dac7950b691ad63c986b48b6f1e542db45b98f2a16e22d9c7950b65057e039815e816b026405a46b38f261aca35bc7930d6d1abe3c986ae811b01c404641ab813606aa0d4c09b035106be04d81ae8b771e542dd443d80ee10f221fc077087d10e603b84388f8f122405147c587ca45423dec05522751e9603a9114821b04346af47a3821a35723a1c10d1ab51bbe0868d588d3304346a74695821a3512349c10d1a95192641282148c874c4403e4623812604240da819a8b3f185c01c459991f22152253c0ed24d1123636d82e888831dac3c441db856e076a1b6c6db096d0b2e03b8440854317cc2fa85090b7109ee36782ea849b230443642198f520f120d8c5df178906b60b18362833321bc44e40c192262032051c0a3049a03040cf80a30d2601c406091c90f4a1e8c0cc80c7011a167c95582cb03190666051869300e203048e4809b0f4a1e543d191eb0362044c0f3818d01ee1232060c1990146043406081811ab6025c0ff91eb039e06cc90291c9021a35546a492871a8a351c17b806b03f201140d680a50fc224543f6883a835b043415b82bd2566354a060c199014604340608d5b1c3a375c0bd80f1076e061c71f81ad040e17ec72041ad9c7e47246d28d8d020e01ac6eb929923d606cc10a8825120620140a585330a6e4c0472040c18332086498b8c690f420f2405180c102f6061c1b6806b03f206b406c82070b3209ec6c08dd91bb6041c29b84a684f707e415080f1076e09ea2ccc4cf26b509ee035809701361e5413d81af036647b2150ce1f0bf6388213dc06b00ea00cc082827b06d616640a441ad8146066498b8c6906da07e4035809b0f2a06c408284c5035a0a84253c59902950a866ec85330a6e4c046ed41ad814647ac0d981990f420f2498b8c6901820db40fc806b012e06b407883b723d906b605187a523d6079c07b8795013606c4082803300d6025c0cc931718d247240ca8d89094e28ec0d6836b0542166640388ed0fe2188a253c07506221a5406f827b1c36138c1b5937901e649e21b6c09703324c5c63487a10792028c8e48d971b3e0edc1b684a7099a4dcc34a8da286db4c5c3c9806f1406368c34a87c68183025c8e4810d1aaa49b46a48d4d00d607e41db836d1a8e041c2cc82071abe133c06087ef120620140a4814b06d617646b64599821a47246a4806b012e1e548f581b3042a2094413890311da20143f8814b018214cc26184cf0bee357a1b6c10d1aa635543d192ab1a8a0bac15e8b848433043410c8d5b1bae061c3008e3e8433028c0cc91c90e8a1ce41c587a1079235b40ca81ad09160db40bd8187239208649c98097094e07e431187ef1206201432182070c9206cc2cc81071b1e17e46c8464983f2472410c809b0f2a06bc94a810506e6052c6ff85371c01190e8e4821901361e548f581b1036604142cc4623812e19222ccc1f90fd61fbc4898903104220140a483731be6372c93b8dc0894f47246cb8d9f03de03c41db80c10fd6244c41082151b4e17ec0d98da9040e47aa1b6cd6d032a06b424580972726472410c810d1aa235549368d491a9a0dcc0fc83b701822c3c3f792851206201494d82a1820e05220ccc199061201d405191c90e8a1ce4253819900ea0e3c311419981460664126c1ff240a167a0cfc10d1aad066605191c90e8a1ce41c581990d26067c3eb80ff00e206540d6809b0f4a1e543c9808d08860a841b68307056a00cc0d781e725ae05ec1a4870b049a389a150c0a323921d1439c838b0332067c3eb8195035a1e8432183c70b321d043a282450d321e843d1872105411a6603880ff0d2602348e4809b0e821d0c411847b08f206341f7811300711a4e0298698854303fc03891c90f460d2c17692ab00a206340468593054116660cc80ff0f4a1e843d180550d26026c3ca83490b320364958469981361e943ca92da8c8706640bd87450d320d9a150c21900a21bbc1508dfd2532383c6b38e451bd2390c1158095099618fc32142a18432025c3e384c503f21ef434b8d931332041c15047bd83f237c46e68e171bc638541b980f30c7e0a2491146ef81fe01c404687410f4611e431b86868d331e840cc87a502f603fc3d1805507321664349c721227212da2ccc7a506920d2c06c82e303ce47aa150c219012e1f1c26280c10fde240c402814906e637c434b8e04833f1e943d193a3033d093604b82a0833f0c2c05191c90e8a1ce41c5819901fe01c43d287a10f46067c12683c706820bb49558051031a123604682cb88ee12da126c1990e8a05ec1b3419f814647243a287390716066407f830b25ce067c04a8195035a1e8402a913b088609341e3834925ee1c2c71382a18b3235b410c848b1b4207e49ae424d86161e943d1839925ee12f210cc06b00da366a0cfd1c91c1e37c46e692971b3a025c0368373098a03cc06087ef120620140a48793020a35e48d94199832a06b48e4809b021a1e4c6a88d5b1a9a352418081ef06e606646b186971aa60c1c15a80332366081c3e24199812e01b4086879306161ef426280c10fde240c41b819904ee089411582b51aa50666185810d0f261c04384871909c235843208d58814706640519317268a0c440868d4b0432067c6d742198f261c2427186988333) (ReplayFast.packedGroup 6 0x41f2899c64d225b215446551298c0e4772893c603111624ba88cc39d258544563da87aca15b1db433f8f6f8f661e2a728c5090b69393e08981a89c9b1cfc8c84e49841a391e3da8e3a8a5314a43a386309c8b11142a04e438a0646b2720c7b31a9938fe36487ac9c7b138c3834e3b87360f1a71cc89b11c938de3d987ac9c6b1b443954e238f66388a719c7490c6d38c643f88289c571dac8c14e278bb616fc3014e258b96140c2954dd18d7a3742711c7930f59388645488cd0c3e1cc428d45a98bce16a234fc6bb0d3d387e281852e9c3b09741b34e1b8d0218c270bc0b3098138561cc83689c1717343ab8611094216cc70586ae9c271dbc2b44e118ede0e12280c5010a59383e2ef85750c05383633b92cc9c171b742eb87b09c1314042954e0786a20d92702c4130c6d38063b7815b07091a7e370869e9bff18443574dfd8b9a12842d94dfb881e45b26fcc615007116962ed85a49be722ac28e4df18eae1de26f7c7b70f5937b646188c51152242428e872f0ef137ae396861e9bd3185430980389b9b171c6e64de790b620326f1c57b0a360fc42604de18a0616ca6efc097012a1aec34f4ddd866e4ba26e0c5c11b81376e0a083669bb30c8c16a4dd782fe07826ead2e10ee9374e11a82ae9ba3025c04a8dc29b9f24244724dcd812602441d082130391372e6e288ba9b9308341e34dc592121de26e1c6090d41370627b85a69b7701b4447924923b6493400782729b73026407c80de9b6f17342dc4db187ba11a421c48058c9a21b44024daf87ae114c6d6c42b253e02026d4d2130fbd369e02180ed052a11740404da585ee0edc963824d0761368e02184490856368694f807e9b3f367c858845b2155367e2248451215936767bb86471edd17a62f485090b65366e10281150351366636d84be9b2f1c3431e86f89b2b046c0d44d93a28e088a6c8c1f906e605226c7c11303fe073c0d44d8d84c60d4c1b14bed87ba15645f64d8b81d201240544d398d9634e26c4c1a923d204742d94d8780aa11ec046459f8c32167a6c0c035059535fe04c81e487cf0fa41f3874c9afb025417e91f0876b025417e83b49af7477c1394d7987821eb21dec3bd0f5935de1138de523be09c26bac35106c135ce1a28d6f8f6e0f1a6b6c4df059535ae235915c9ad3132444a4d5f807a357a6b3c03d08b2353a6b1c6d31ac31c7c3d64d5f836e029a6aec6d30e361eb26adc6cd0d6935660dd80a69aaf18443184a039406200a6aac30b0681354e185871906893546265935c887701cc21d4d4f947601fa6a6c6d30f59352e2e887ac9a931b4c8974d478b0614048d64d45879e10a26a0c6fb01bd34f6088815e9a7723ac20d4d398c221ad2664c7fb0fc531a636486b497db137c21c4acd8fc6029a51dc7d51407499405349db8e161a224ccc35b0e99249e0a591e504ed248e44a87f50fa622440408009085124860a592130fed054629e8150923f1464092491d82964ccc0ce491b87ba0b2a48cd2810101245e270891587ba4572474c0ed08c223a2489c3cf0855242e27080de92071b0440749018d9a1eb247fc40b0dae45d431848fb8c5e106a47cc541110a1cda478d281010923be1ee841a91db4cbc15148eb87c60f843a648e98e22132c27848e78f661e421c4c47304150e061c0873f0711212e425933907610cb6048832c8fcf01b43f347c980de1f22470c3e522a5237e09c913291bb0bdc9a948db812e4cf2322c3010c89235e037928c91a3133c91e48cf81224c3a464c65322c5231e080913e904701dc41148c183da4db245fc4c7270122d6048938691670bec92f48af88c2457a040c069010101f6034807c810701a4041407f80d201fa042c069010918963a886248337024c0cd427180da09c2054c09101510a8e04a82a2833b024c0ce41a181260682215c06f0855029604880a48923025c248442980de10a2217c06f085d10b6037842c84ef01b413b427380da09ca13ac06d04e905460358150829701ac0a5414f80d6053a0a4c06b0291123e04b848e8927025c24940a78122029a28fc7530a3d14763a9851c854f02541534495812e12523bbc74f0eed1dee3a7877a8a371d4c28d42a5812a0a92452d11915990b461cf82d08c3f1d4430f46218ea2188244ec90b11b5210648588409137242c467480f9236203a118c91b0461214648d88509033246c40c47c192061f0244bc90311bd20be481882e8ff7240c3fd4895922648ba3ddc9130f75224e48988ea90f7244c44a487990f621e242cc87b10b1207e43d881e911723244634887919222fa442c8c9116521fe46488ae903b232440e486f91f2239a436c8f911b921ae47c889290cf23e446847cb924e1f2a42dc92711c1215649388d68d8f21bc363484d90de23c2423c86f114920ee4378884907323044774831918220c241bc8ed1169209e47688268f7f24543df4835922a21fa416c91510591e7e491879e905324843cf480f92321e7a406c9170f3d202648f879e900f24743cf473792021cda402c8ff0e6d1f2e47d87368d8f23a43634231905208c200cc7cb00311f063e080188f7f1efc00c47bb8f760062321c0eb00d2190a3fec1f526b11fce03693a88fe3042c03592068c4707ac31147ef80ea4b923f6c09d22e51fae3d9917c8d631e4c358428380ea0a0a13fc07504fd0a0603a8280856b))) (q (ReplayFast.packedGroup 6 0x4c2e3e48272a607173c0f35301879e111c21452ff860609ca48cc91911454bee262848f07f24be64408898a5eb45548ae52ed89c245728ebd0270516406a40ac30d04760b7c3f686c906891f9606580c90e11066e15e87e50336001400991d68fcb2054409932f0fca4c2400380a4a5d716740d051d785e6475a948c06b03f64b1a48ec3ed0e9922ce06280c307be018401c472985f609da392c7250f4e1ca22f4c5cd093217a2427c1f3021606d448e483d81ee0232192c0970d2e08ac42787e704e622cc41e8325109a1be2427d2910546213c92d884d263a0cac37c529186420c7c94886f8a5d301d413e802f01bd4b9e48388cd0c3d4b963b7874ca5b70fd496bc6090c3d238e1c791a086971aec2ed834b0e621cbc471869a8697176c35d834b25794b5625084bea5971dbc2af52bf86aa04cc1b352bd8b7e176c2d052bb8dbe182c34d52b18db602cc17552958802104401c52938d8a0e7c125831d05b14a1e1e283150e2949562c98688a4a31bb43265093a0d241d434b907ca0cf226c47a4f5b84d641ea4e3ca690cc225aa4e0c7b50f1524f6162927d13ca4ac44cb83991eb6048409e89c1129a49cc4e9893d0cda27b492889c7227222b44339067048e47d44ec506781320274823493da4e6274c04c809d127a091c823c6db05d924f633486c10eba24f430291249eb70b141cc836306d21cfc3a4824704ba2534162927d13ca274c4cb8399127a27b43da878d0b2613ac4dd493d8cda1b0404f809d0eba449430489df0db61ad2162d04713da24f44f28399132e1d7494392b10e9e25cc9498907101e27944b980cf0186026404e894d068a0c847ad82c5212535ee6bd8080927b0e6482389ed0e9e265c92a89732526419c4a692952562241c40783a3127a4aec33d8671137623fc4e952bb8132027484c82c51ed14ac62e285bf138249fc4e6506d8e9e15fc2e38dc4a0cf0e644cb80cf005e0a0c4a6906704d62762833c973013e026400e809d005e41a47a682bd058641ac824871d04c618bc25d504792e6265c1cc801d005e1ed495892bb0f16276495e89d912e6034406780c3013e02744f2894d068a411c190826b20da34e483389df0e061a5c837504793a627944b980cf01860074017894d068a098c190824b04d6411a95ec67f13a6098c4a6824b04d6412295dc0d1019e1dac2dd929b229a271c4ec85df13be1c2437690e2a5731b5c20d529b81a2033c04f809d0e764a6a95bc633256b1d241b0526187321ed493052b1819e4aae01782828b770344066809f01361cf42fa85baa393472430147378e6e4aa643f851aa54b1b443d652a38baa12f294dc6b50d6e1b243834f8b901e241c3bd4f879f163e1c0db8f1ca4e7026404e86d924e54a1e943894ca4fb026404e833b24f94a663d582eaa52f026404d85d30282079294ac75d0eee19944ec5293813e027435f86c513be34e44e9529190724b1a6e2cdc5100d4a3e06880cd013e026c93485f50b6d4a263a79288a51b18243105289a5c24a1e33b8776a50b13dc28e527f813e026c2e585030b7149f636a82eaa4ef2024433861ea4eb033c06183489b5f13346d7527384ba0bb26f3cde70d3929b638386b2931b1d241b34989931a29b43618988931b1aec35f898ca4e31ea496a4a5394a61b0435e8a6c94a7294c35d8a5aa4db1ef41e541c78426071a2d1c5db0b4549a604f809b24cf14242dc5263807a01fc98688b4a4c3087c1e3525f826a077a92bc7d10a391406280893d026a140449e8099013617540f252438ed61e32280d2431f3a4954280816d078d14069218f9d0a02495606880cf019a027c04e809b0f4e1e843d487b713ca0a8438385b70d6627344ef85db0dc2438a929c0cf01860d127b2c7cf101137ce6f988069c6338c428d4dd58e9e3752280c0cd005a057c9218f9d24a227b404c809b078e05842808f64a4a31dac2c587b50f19490e4cb8399074e26da7a2c1bb1e8914062bf857b137627042048500a47f176c4e64f9d936e0e9c4cb4f659f3a400c0dd8f64a47b0c3411d827ca47747840a45239861248aa91bc72d0e62150291ac7a124670904121874ca463444c2ba85d91172230c301522f812a0bcc963522b846609f2914c06d044e1eea6b5c3dd1ad510be26883d70c8e10ba912c10b2379488e8f185cd1ca1487e04b84cf1129487614a907aa4370c040fe924ca43304e41b452158202482e10180dea4131164863520789c210fa902c30705b647f611a82aca3f719bc3348ceaa3eb1b0489f51f18cba198c32b8ce4a3db448c3bb51e580e647928f5c7150f9e24326d0cda10851479603b8560a3bf00f405351dd8b3a123a8ebc2bd23ad4766426884ea3af029497d9308a36b46d427851d1a61a02928e4c88b1051471e07784c52379247e026891ea38b1b3435851c3820e042c78851c1823646c28dfc7bf0fa946f603592f8a377018c01c51b989aa18f421551b781ba032c13e8021011946ce3888332a35f081408a815e9f0b152c7c1c4df087d3e067c18f850a963e028c1c1ed2452053a1a5c887125e22f443786e10d361cb43d84343869603241a1517d8baa02cc0f3517589c6159a8b9c6e70cc21c528b6c79d2272177c4539163924a1ec28afc5df1b9245428a9cab1074230ea8a8c79d0ada465a8a5c867227f181c310513989ea15b428e51378dce) (q (ReplayFast.packedGroup 6 0x9bc015801b0b0a106c25e86270d5e289c0f68a6b0c8e27fc4c2821301662502535c07100ce3b5c78082f5012e0f5c6c24a2780e2289c3238ee5030a3ac2513ca67144e29ac3bd4e5187ae10bc9c6848e94bf1114227844b09ce09bc0388eeb1db2398c7764961888613ac27684e70896113c2228e550f4e1ea43db87170e3e0c94226914b04de035c06980711ca217d41508a5f12c23b64731c5851cf9297e06980d70bea14cc03a807300e23a0c76186451d292586299858500ea01cc038802b0036106c25684a10c5e0bbc4c289611cee3a347648ebb012607cc17c922492c301c44b086471dae398c74d82f501224c424c2ca5f144e299c4ff89850ea617143bd839f0d7e4b82728cf031dda16d472885210b290c9606b80d501a601d4039807100ce00ac01485f31e063b847628eed1d0a3c2c76a83030c8e3a4474b809303e61fd442686f90d22478c77e8325056a3b32748c07100ea035c06985f31d8a3c2c18180731d0a019c01381ab02fe06140f38e6f1d5a12b408381ed1dfa025c84892209cab1114227844b09ce09bc06b80d300e239547758ed91dda39f42f985030b9605fc2974e7d80e21114039844f1cfa112c77584430b2a06140bf85331d4a39a40f681070296200c6c18eb70b2e213c74885af1dd2468e1eb848e9d6f035c06985f29cab113c27684431caa3adc8d1531183e648928cbc0d3004e44bc0d54eb784de1654299802b0036106c31786d3229601cc03891971dc23adc742818502fe3ab473781ed0096041c0a5880324ca1eb40698071004e17542e684b30356398466480a6a32f1b4c8a580d701a6465a8d1c6d30896452c06b80d3268a465e8c485f294d7243c4458a6a9cab1b4c225914b1caa4d148a580d701a617cc2e587aca2f3019c1b983011266460a8a5c0d701a601c43ca85f302193956369914a9993332472b81bb1d1533260df81b51ca928462c2936092f3029c664812492cf01c404880971cb612b476e495986060bd477287191da109be4ac826f14221e1c4bc859112cd452e29187ac92cf110c06a80c500ee01d4038802b0036452c76d907326ae106c33f896706924c428a5c44301aa031403a80710056006c22784451d7a3b6420d867f12ce18bc1a493289d6b4d5c76d4e87a37e01fa73ac07700e23b6c2268ee29b5b22a44618a6b8b8a180a531c017000e36b2526c07700e601c4743844d1cfd288603b80711d5e11347534a198da61b345354a1192f24d1c4ac80d701a6162c2fa497984de25641ce933512f24cf450c49798b262562137c39b12b216443da895904de1e2c73a934712f2284499b4a198b26266a508c07526a641e24bcc593142525563688630884b010c03f83fb106a1f52137d33504de25642c580d701a601d4993935884df25642c5826f0242164c2b5842514222934519917914411096137895902f2162c09087b50b261094329856b12aa282c50c8a0d1426171491b84f50a3a25444bb88ad0d8a092c8a5495584de25640bc858b02421ed42c984250056006c20d865300ee01c40148a63144e28745148423246e255413189790496417422c8eb494c71ed44ac856b14c617141fa851f115a229c43388b1246e465c303861f0d8a25f427a91a2a32f28e44c286c5232d48de19d83caa32f25642b584f523460fd406b80d300e2187c96d923714be113c8b885ef1dd910964ac826f0f6a164c09084eb141628442c587530b8a1b0450691391156457c403426f92b2164c13789590ad600ac00d84251cd2106c33f858b09d628a4531ca63147e45e62e284f5234645e489c442584de25642b5807300e2282c2c581890b8a2834106919684df256499f803f26b601cc2c5859301de01dc0339361219e3f2c2278107126a01fc5068a130fa610943dd826f2632266a9b0c0d701a617d29adc9590b16035c069807526b317d483c533f92b2035c06980710b164cfa734c0771cd2113c22c8fa09cd301dc0388e6b088a39a24d4c4eb13514d5e227845921854c9e9938966a6ab1b048e453538c8243829a8c76d072a27029a3c07700e23c2487f84631de93c26227844d1e114d1603b80711e06113c87d4959a68a25624b3c6830cfe254427589669cf313d428d495992b20e7486d495980ee01cc0388e79268a15844ac856d0ae625544a8840908fd39e69a9839b0f6a1e3439f92432632462c9a893470ada39e29a9c07300e20e740c8818f026a450a98cc76d07224c629a8c075268a41e29a7c32907714c9e33f932709d626a41358a629b470f3c6d1534b80ee01d4038844b08c23afa993c683264d217642e832ea683035c069807700e617d49a085f29cf3289c135899c9ceb035c069876b0be9258603b807300e239fc73a8e891cf2191c1428960a69320d41fc53479472267c1358958a68b035c069807700e617d42f9876b268314242b2533f8bea3b82848c07300e20dcc742508fa67e423c842863d21214cfe99f90ff0c7e440299fc6410c8e442a99ec3a713dd4cee4e0873f0f6a0f1c0bc9190a66f01dc867533580ea01cc1c053339d3e0a347505015851e0a5480a533185b60d02994ceb3050a3b42826c28b050e4132993c99b04d6284a992c6d904ba4c7e7198360a63301d40398351070d4c4e03b80711db60a1c829531180ee01c476d828b214149ae3ec888d089e49aa987c2f50fcd) (ReplayFast.packedGroup 6 0x111475344e7888a3bba0bbce6509ce01dc03881771b0a3b6a734c7a7098105de273817702fe39a2744c5d50a5d399622c8e649cfb0b240544e65889e139c0bb8077218605fc7d044e789ce05dc0bf8e649cef01d403880f31d3d25864b08e67877a35847284e6582ee139c7338071089e043c2fe81851cc9399e2738177021e01dc73385fd030a3e32733c4e702fe05da4d2c6e70c95139e0bb807700e2139c2928e67089e3e6a273c10f09ce01c40bb844f1cce05e475180f300e205e475180731cf614f44b384d300e201cc73d80751d7a019c4d244e782ee01dc7cd817900e201dc76d84e7205515a63a5873f0ad1292e3ad877882ef043c03b8e61149605dc73e8e7708c217f481b4e7d82ee39f2735c37304e1292e03b8a4b089e11847d14a4b80ee01c45258e6a9cc301dc730844f08c24332738c44f089639c2742c6d31ca139f6227844b00e217f47554e7780ee01c475386011de539c603b807111923c12737c2fb24b135de1438d769cdb11848584e6380ee01cc2308fd49cc301dc0388edb08963b7a72ac285261d394606a80c506911f1e06b80710056491c3a1c7c70e85385e2e0928489cf00ac00d84430836186c075807700ea113c23190d120e6099c2734de58056006c95c4d85888a3b62538c77522c62412535cef308b2439a52fc07700ea4d2c8414a5788c24182526c46108c643f2525c44b1cd91f463e88774933322349249159249a00340a549858c121af431049798e8e1cec2b2496181aa031438e868f0db20d124a0c6070c3d23ee1809396864b174470442678056006c47d410f888601dc03a80710056006c2768325021e3b6c839846108c64d5c86690d104ce3e6c292841b0c3618bc273d31320a601046f282271309099e0878077064a01c476d846126ae116423180731f8e01d483984ed09d6110c8a5826f020e28a403880771db64344866807520e600ac00d8de5094e414c850862f0836139c34785231ac1043e192807700e6043c5258fd6821f099c192899901ae034c03b810f0bea3e92412c62f05c6098a087c267088609bc2768325128225842ca8515030a11640698077004e00fc0838a4b207243a40f685210a4625e47b9810f036606d480584ad0b6606aa087c07500ee421401f80d5024a1fec08788250fb208546f284a70766418c97b90b292f306fc4bc4a4b84ce4d8250cca191fc606ec7a14a19837e06d479b496188c2035c06989609333099c06b80d3128211840bf89618bea4d12273c6b90da628645388a570c124b9c3bd42678a66250422c8461064a139c276844300ee01d4039802b003600a44b0899904ce106c8738e691fa241fc0c28107206a2304401915924ca1f646f284a720ba42ac52582629333035c03980710b0a4d140c58e2522ad099e8a582670a661164231846100ee01d403990e721d239a47e890eb20fe06142a68547020e40d446091590fb2379482e86291331292e15b82e3116a3db2133c53308c611848a5807700ea01cc1339347210e3f6487e8fa70a9a151c0c28107207623048ac87d91bca4194315899884cf14cc03b807500e618bc525818504ce3ef480c8f95007e041c46088030ff201cc03b80751f7a041c0698027024606cc0da81a91fd5099e317861b00ee01cc1338f811f7200fc11382871bca26163ea882d04a1099e0c2861b0a6601dc03381f9130a0adc1338de520263e4408388c11006499445a8f49095a269404b905e84cf01dc03387d30faa484c416814b029e00340028013020e22547c88267049d261606a80c500ee26143e98de520263e44253904f06820e4c8bc4a4b80ee01d40398fd521063e8c83081071bca28a63e98a27a4263642508c7570f6127fe25086ae92c3250422c846308c20c94276844304de25824d2c3730602460a4b0c53300ee00ac00d817f02ee43f48739037134a258420d49a580e601dc7ea81ed00ea420c31790611bca1f4c4c2d21306e6053a4b0c4130d152506192826f00ee01c44a0856b0afe15e43008573148628b475385d102ee38224a0c32500e201dc77a894109ce13b406b80d31de605fc0c28e6b1d4e258429985f492c301c403b80731cfe07b408380751d7e0c048de494180e201dc06b80d3012e024c7788e93109f16bc2f946278db6385a192c26f064a189c221868c8c4f09bc275832514e21134225877b120e22a42278071268e3b8c3138071089a113c2258a111e09189e038844d0896113c782844509ce13ac221826f0b2a28a429985c50a36189c27b8a4a864b113c22684e701ae034c0388325268e3b8c9b085330be6189e226844f00e2112c782817f1ce229349a38627030a2882313c1ed0b2e041c427814b1d32200c2d78d8323463bfa192c445089e112c27384ed09d6110c13780d701a601cc03880671caa1ea438b871f064a25844a086270bea3c0c7708eed1d0a3b542ca852102fe06142d98e6f1d5a041c0f6898521223c2c17c9220930b01c404884ad1cc1189e27684e70896113c72a87b70e2e1c7c22184eb088a1e9c3d4832512c22504226862714bd25062cb807500e601c40338ec31d7a3b1473b8ec91d7616bc17c8ec1012e0f5c24781990fea07b40c28e9e8c4f1424299859700e601c44a085af130a189c7448e511d0126167838e511df5250603b807300e23c2c2b486470ede42444d246278b2e)))) (q (q (ReplayFast.packedGroup 6 0x24c037853503ee1f3498044218eb2181c9738776883f15ec2ba8a1c814b191c97f4019814a006420f844f00e601c42258e82883f01cc0388019104a0294752844f030a39ca173c5d503cd09b62e8852e84cf07440d541778b8213dc28d410f8f62447c3bc404b844e395200cc2e702ee041c41280a5088601d403881850fee26a420f80a300320244050804501d2012c08787ab0f52148c2e68267232e332475280a71d3e3aa474e87df07ae48a2087c177014a0b9c41281850fee107c4d48019009603a404884c70146110c0388ed51d4a3a8408781fb14bd012e226807500e2019c510826d1d8d00660528177104a0b9c3fb89a9083e113426380a30886061403a8071003239dc7608e591d8e025c25987870096258475d404b80e201d40c28e9f03da041c02582f72379012e038807501ae034c299853d0bea3b1200cc0a502ee209417387f71352107c0c284210a6616147528443098e041c06b80d500e2019c7548a21012e0f5c1338e9d0096089c00c8891033210bc2488eb10d221c22210c0a502ee209417387f71352107c26380a3030a041c0388ea51d52395c51080970966043c27584ed03f614f451f91bd0da60bd47338ea084db0114048810703da03941368e5c883f26a401580d7248e12a42558de51b3d09b63f19265244e10840a580bf083e09b26f2c7f705ce20940c28e671d4a28826cfc9a9095a0b9c3fb8825030a01c46cf80911d4a395a6cfc9a9095a12a417387f7104a061405281770242034c03880271d4a3a8472b84c7144203d452f81fb03e63ab474585af03ce06aa52fc04500e201d474f82f5020e110c0338421065a1fe41648ee91d39295e2d781aa945307b407891bc87931edc1e444219006108498e4a19a6124cbc91744218842052a4d4c7f7104a0b9c0c28ea51cc9259e04880971e9d25662cb848e85cf029422782e6926706fc0da8f3a85cf029422582e6905b242496642e782ee04840398071031601c40bb8121104a041c0528e71098e1114775807101a60314499822312b201d476187a300ce0c041b981f9105a488407a8ed305ce399a4acc0910126397c0e88e94926701d40388ec300ce0eec76982f501ea0dcc0fc9221072624ca416c44300ea01cc3d58de50da614ac4d4873d0e960e2a412c0a502ee01cc038801b00521fdc73d8107088a131c73a8ed9021e07ec29e8a191da220b4022804b1cb62094759482d92ce01c43fb844302ee01cc73d81071cc2029426384451db2043c0fd853d14323b44416880324ca3aac73a80751d7a067c06a80c500ce28a46f282671d66089c3df83d71dba12a42568d791cb603a405491bd056e25641a34a2980e201cc73d80751d7a16141c08373133d259e3fb8071014a11144b38ed8943301c40398e7b00ea3af417a80f512ce46f2416c7f700e205dc0398e7b020e01d46c88ebc84db0114048810703da397407287e30fbe489c3e0889504da05223fbc44f0149145687190d70d2e425a253c073031d09460fd853d0295029605287f702ee01cc03b8fc7020e03bc12890cf03f6132403980771f8e01d4839806707020c041b98933244109462eb810e814b02943fb807714323b947368ee50886367c0bb87f7007e01dc015801b01da398c0838a291d9a297c14582f5094e1f543ed87f9105a217c7748a57044e145420d861b04a11456062801b0a2a104c09281b3016a0adc4ed832e9d9b01dc5264a299cc6041c03b80751dae3b342328a29210d3b5e731810701da00fc221807714be129c3e987d5242649943fc8ee91dae11847b84ed79cfa3b5a774c2670a2a049a772c18501493b5e03b80731f72041c6c84d9f814a367c3fb4e8586460e7c1dc4d9f943201dc03a8073030a367c0768ecd08b63f44742907e9d9b03b403b807500e63f548418e8585160bd48e54a1994320eec7424e9988b2118c8754a19877601dc03886ef05ce399c03b818514990b9e06980c50baa088a052c7f702ee01dc752902b1dae40840528a1905ce01dc03886ef08c640ec73384b31dc9286603b80710dde0354062801b016a1754231903b1cce1c741a240a580ee00fc7a180e314323a643f180a5056e03540628ecc9d3301dc0398fb1020e01d474c90189dcb116481a4a1980ee034c01381b30352286276bc17700ee01cc7528fb1020e01d480c87f7145328a42534ed58f0e2582766c39906813ade2e684bc9d5705dc0908ea780e601c40c44e8d837e473c72e47f780e201dc0bb8edb1d1a1fdc7538ea58bfa043a72ec1bf1cb93a6e17080b49cbb039405347f780ee01c43fb81851de524863b7838a8fef15e4038807700e615ac09080d3004e3a943fb8e5d12423a4c0d58a2783a2062a490c07100ee048475287f71cba1bbc062801b124202d45138e9b0db61eb41df91429d3701dc03884b308aa3b9a513c07100e615ac090818a924301c403b80731cfe041c0f9814b10061fe48ff87f71cba06cc092819d009a3b9c2568ef10b3a3adc77a47f780e201dc0398e7f020e1fdc74981f312423a6a3fbc04500e201dc0398e7f020e01d475f80d3004e06ac0d98125144e1fda752c56b00ee01cc7128a1d0ac2175c137857f14593a6e02281bb02493a669138d909d2f18c4748c7470a5d3a3603880771db615cc77981851d4e17f403b80710a66035c06985f51de9399603b80711d4a) (q (ReplayFast.packedGroup 6 0xe5c3c752eb86461c526ebc1851bad45ae37087630f6144ae407912a8fa31d6c3e8916a9c371b4470d484984521f044249308a4d708d493552e78da218e2970c4f7224124860ad89208b4713dc2d14b3da5c2198c3328b3c977f2efc35d86bf17814b8666a867b169d4b6e3618dd4a5ab1d743ac8c1c9eb7175436b80af1eb54aee19091eaa57315e460b503f8afe324279bc499096d336626d85f4999f3cdc6678cd899f340fc2fe910499b333e42b98cd89b8b1d3c6e252af860e03ec1a252a9819617ba6bfc09b1afd471e04b91c6a50b1d743ad8bfea4df03740658344a4d70c1c15752598dc22842916c06b245948de91b8d210d7e2f4291bc6bb0d862f3a5f0cbe10d7e1aec5f252298ba604dc2c78530a3d747ac966522589c210e26d6c5df0aea297a2d3c1950b4d2f8e2b68dac97c334dc3618be297af2f8436186c117ad2f8669586c517c1016602c80b4838f171c0e34c2f985e0e9c65d521b80b2482607d80b4a3f716fc54151f58b7e2b1a8f8d2cf0ef147b68918774959f171c56751798d7a45e28ebc4dd0e49439e36890e6a3ab16fc5dc4f6d8daa3db256ec5bf0b8e2b728e8c6bf2395473e35e91ed25ad472e86791d5232d4726362880e91a70fd496b92a911a54286850877490e7226c43951b380c6106a8cbc6ed0ebe1ec28c1c24b2249460607c80b4a2f31afc5d050eba1d64d0a8b7c4dd0e4145b62c98790a2c7177c3d8514b86821c9289cc4230cc615dc89c8778a28721544825139921a21b432551338d7e41b26fcc6390c66105c6fc50fd84260ee2875d31b0e552216995872a90ff221443f87611c8b13d42ef8e448883162c2204e318ea638c20e6c0a103993b4e3378ed2a1d31b74393491d87d62472873c7b30cfe1c82867c60b0dda1a6a861d1230ef542c610990629b5b177c6d68dbe9a3315b468c50ab8bbe47227bfc6090d7a08e611c86209ec33d843898f7ea143241c45c9112a12319ec3318b5ea10b180c8b78774a10700d48f14a1b8032286a4f7c01913dd285e00c8a16947f177c51f507f860e0ad2833c033006a0ad406e91e2a073036406d9038a02b1b0480a4de38af6378c3bd50658816189a82fc02b20bd418e97887789b871af46e15061842e037a82fc0d723c541761f691e29bc7175448388a91bc54066305875926ce4062827c4dd061e40e281dc243046a18ca81cc2b5006e478a739c7591ce63a826e5c7570af6372c7dc50378cba3fac416c82d125540d63328b50a03b13743825019920e1dda80ac6691f15404e10981cc9fd71d7c37387b09fb338ac38a82850c9934367ec8d0c9fcb1dac2c3855e9fb31b9c6834fd7a03a17f48524fd58dc21bb46754e3b843638ea7e8c0e906593ef637086ed1a1133c62ed85df19e1333e2ba857f199d3ee627b92bc9f4b13dc95e87571f493916722851a919314343a648af919222ba7d8c0f526b93e9e9048ede9f4b46043bb4d3d9a7a06427d1c02901aa0ad2351c60b0dda1a8a7d0c5df0c053e6e1fa916a9f2b102c31b4f9180c613027c6c40d09813e0620b825f0c6d3dc60ff80de9edb0cec5104f5b882e13027a4c80f120e4b327a2c39307011e7e360879e9c7338e43104f438d7634ba79dc3070691373e6e7869e941700645054f378af215ec2b68cdc9e1707fc1114f018eae3712696cd370d8234b20cdc2f70335382e3668e0a9afb07d46be43b583ea0ed2741c04d1d051f3632a87cc885f134c21744218cae10824d2c75f13493bf6077926a9df70f4497d4ef3a02a475a776c6651eb53ba607a91b29dcb01b490d4ed78ec245b26cbc4d51b2d36062708d80900303bc40045458eb6151273ec0471cf90d2e370834a9dab07dc9754ed38d7a4b6a766c5cd25a93b1632b91fa9d8703a40534ebb840617d22d4c4fd0b5116962df85a49d631b4c3954d6781d2359a46ec0f111b9236e26688da91af0bfc46b48d180de2342467c03d119d367e0318d9e943b131450e484f840e213a72ec0451cb9189e2ea86269d5b1edc91b45bb8ed616ea750c6bb257538ae32a91f49b8f0c441414dbf8b8a44e26dec58b1c5536d607f8822916b038c45a4db381261e4c3ca80971b7e45946de80951b6a4c5c6d992af1d42371a6ffc6cb1bfd3aae09a88e2907b014441e47e1861a1f82754c6471cc13a96271830f01bd3a8632389d69b63137c2a58db09d3f08cc1414e9d8b12158274ac65b04961b1489f4e8b86120a02741c519024d39de93780030022368273ac23304fd39ce6e787789ce3184436586329cdb1d2c1c34e67a3c201fa69ecd3d0325399626e8e63861e1aac3814e6194c64c2a394c22b0e512efe5df86c31a1915162b884f50a8924ce4998f451fc9397e3b7843c8cf319ac33c4e5b889e3a6272cc6e70dc233a2526ca4d0cba19dc5a04a4d968e198467648c9949a2322457ca4d115e3c12526c44f149919e633c867516c5395e32a866b0cd233b272acce723e2338a4d4c03d1351379683387149b3f0b6c3178cc9846a098a538c2071c9d297e3ab8a7094431edc3934a1d87a2123a3f6c23b0fd926a607191d100f9047608e85b12361258602784570c3a0fea427c4db109d20963d987f7873a1e2a380c6cd0c2e127c35746ff8dfe037438047cd8c0e47d437391328a471cec3a08747235613b6184827c8967017405a44ab8126042c0f991ee885f) (ReplayFast.packedGroup 6 0x34e43aa8247107a0284670831501f60d0406a80dd080a4f4c01c915d025e22bc16c8ccf0a1a0554513811e85b30b646f88c5885b33254483885105b21afc62a4ce18e860adc04c805d21fe4e743158259082612b45ef8d390eaa0fc441e870b0e4a1b7432f840525da22bc6708c9d1d5641361d38be899c3338464ac39f18711d562b5809900ba1d0c15b90ff273a0964315824707e20284256859517be3aac69c80a3275e0c5407d834101aa175420293d300724b0c2868dd70e9a069c3aa93b118921de48268907115232543d783d8a7634e941cf8779120e214416c83a70d7e2fd29d7d0ff0e4a1b7425683f1275e3124826c7570ef2043c48385d711524f2c8268c95987605dc64a867b16654ebe36e93a50eae1de408789050bae24949e5936aa73b1b4431993df0c22031406a80d70e12452a881c5df18e1338662c883d0e9e1d5c08787790bae241c45481fd22062cf40bb85c5101e146c35f84f3273a3382881d1031e0a423485c8097098a01a4076830126b943fe20990ff2762312464e93aea76343fc9d88a1b0c5e017404c93d8a78307b48de53b1895a34e4317865300ba4ebc2b58ccf026a3aac1b391970e961cfc1a983550bae157c1ee92f4a75f194c2568d390c5e0fc409a8eab06ce0f643a593a98bae4e7482653a187ba4f4a87fc4ad2791435686a8b0c87b3465c1ec504da7424ec25efc6d105664f846ff4bb5a7523acc8269048906715fc625474380ba0fc441e80990da202cc419831501f60d042ea8413080a035406c80dd22ba1d0c9e993df048e44c409783631d562f7c4578b7317622bf45da8f0984d619949834bdf8ad6375c0d385f31e122f7c5b983a717312f7e5ef867b27b53c269d78bb527823c2487f454d889a118c76d45478a8e153411b53e3924216523a1c83d106612b43a186d10e3e44ba464c76f119120ce2568832a7b7198c5834833a7b61b44059872b0f521e8439286dd00ba0fc441e809912ee4f7c12c862b27c2104c202913125da4f4c4198eab27c616544578b86a7c74f2c28681550e9a15843aa856b27c64f945da8bdf97be199c58553e58ef22cf44838905115224940bb936b173d4f8e9d793a517514f8635a86fd05594f7e31987490c2618541b393dd825e00e2419c83309c6081c0d385f2a7b718bc059805d013225dc9ecc40527af4cdc9e9c35306aa00e29e3d3d3021d3c063a78f0086af0d5c9e353d5841206429e8d3d1031205648d853d397221bb45c953afa7424ebc5cd53d182aa06229e4d3c901660acc12093cf8c5e4cda9e6c74f20314f2e284939ca7931b443c98dff0e2e44ba9e0c5db17a54ea69e093a8a78f0d6401c50d5874e2c724a8c01912a120ce27188330541043e3ab810e9ac335843194d178bbe345a801d0d520ee433476f90df20060c0c32381f510014f160d385b8826f101c09b8a5fa57e0d9c1a9803887b3297c1ec8c44a32f4b3448283a7124a2fd48cb8bf2a78732343768c88a7830a441428ebca77f3b8c9ded0a7051641ea9b5d36b0f6104c62e99117007204c429553bb83ce079410b91b0a76f175c416536b874e4daa455cc7b0bb622aa8d4c76f23514ed605992a2a76704d41b452b9989e179c626503fa572308a654c57b17d5327681f8c9d0af232a281fc57b207d4e869d0877aa76330ec9d7c77b120e22a40bb8c3ea757428c1db902ca75341ac8268ed09cef01bc73b53a78ee21d320eec1dd0f594e961d38bf8a747176c65d53a1874e241c4548beb02ee2fba7e9c7571fa5418610e9060a7274e4c835828f1da136662ea8d98a73f1ea40f0539d8b9e16ca9cdc39707050ed611583b4a73330fc7d28c3aa72b0c2c1a45393851a0a5475e539184ba18da416c82d14214e3e18383448a2f1d5c3a891cf0a2e3d224bbc01912ed1a8614f86a0a7130b244d446a189121a829c3c3dd08794e16304869aa707196469a53818ce22ce27e9c7610ec630a23c3cfc50f0e3f4a9bec3a719654dee1d38b7a99e715d467953798da6102425b53778eba460a201c4030a5d4dd601b8262a6e719a4416925885771b8415d51838c121af48c1537181e64d72861d0c30c414dbe2ba857b176d4da635e9368a30719c48c1528d8da6130292bc85110e10aee33482ba9eff22dc97042c1a4ae1dea15dc6c50ea20aec407880d1efe23cc42d87150572235215dc2bb11e623348e9928d058223529b6c6711621448e12591230ef528661798a18a6d31dd4891d12325194d6e46688a9251a4d6c28e5365827e02bc1735363913638aa9b0c899091d39062ea8e40a6b7048497747eb8ed6161c3f5512180be0dd271cc72f22410b1e2c3878e8577182438a82bb058e38e446a4bd797ae1aec35f86bd17b14d662ed85df1a2947562e291d48363176c0d8524f8dc20c8c85f48d58c121a7242cc6ed249d0b5e16b885911a94d4e30587670dbe4d2e135864ca68f05ac0f05229881248a29a2c4db0bdd4d0e26e891d23c5242e03b890a915722ac97048d38af2234a99fc3e705954cf606585f4a66f04d41b3532b8a1644c2994c4e30bdd4c9e3e788bca6370ca45cc52bb8d864aea98cc489096d4aee32e86e725754c5e285843307dd4c4e1cc92c2a61f0c8438a530b8a161d3297fc6e123d522ee1c891a0915722ec45581769b7b177c7f54cdb8f6a15b42bc8dbd19b54bee1948b06a5e3))) (q (ReplayFast.packedGroup 6 0xbbc2ea8b0d066e0bb415b87a31f4638249518033219e1c7c38c88e101b6130c24c84db225e46c408686990fae491434a869303ee011c7e8503b8c2a095c3194e09a0760ad26b0c1ff2361345e2ed8d16961b1b443c986111ac1285e36882ed05de18dc19b86150c220ad24eac76f26151e8e17682ef066e0ad23a1c2610e8504de31783ee826304dc2b585d50f4605047048131143600642ba8a0c8f4704dc66c87a3106604da455c57b14151e8e64e8eab074e40fa3b8c6fd21161c9a1ecd0591ed20b0c84c413787b233643b881318da217540a08d7f026e1ce4015813103cd04de29787470f4504c620c813704b21d0c0c281308f471ce429786370a0e44c239cc4070a0a14ba1ecc5d500561b44260873907b2286c66c85d500561b443d184bd0da2275476190fe8f47105c20285d500561b4431784bd013e4f5a39cc3d91436175401586d10982175401587a3142e105c1f886d10c2200ac04f84a127a64f3c3199131025e07940ca88ab18cd0f6601585d520ba1ce41ec897713aa285e36884bc8fcb1f9439249d58da2475c87f4977803226e21ecc02b0baa1b444bb83d90c5e12fa1ecc9770ca61ce466c86d1266e1d2c3a483510c6e0f641f893a892ef175401586d112ee18bc26049778912194c3bd890723a61ce436893370e920d4c1aa86371eb6283c50b8977161a2752513d1b103c5283e04f8a268e73184482e85d500561b446f889071152452c3198739013e283c24d8027025e1c940f286fd0346037c8cbc1352349283e308863107e218cc04f83df0942283c898514b9be2241c45485d50da21e4c3d6861100561c5c3588dff013a13047ad870109420fc43178a0f27ad43ce1d38b6e941f282c00c8177141d41762ea8cd900561b4482e8ec321e6433c25e51078186033c1a050cf8da2433c87fd0ff0c26101431850ff813e478c87791311bf143ce06280d5068143be09781a703c9433e368871f0f5a491c20284c0a0bf14249724ec381ba3b0a82ec5d519b200ac3688611211645fc1a080c3018a12f424f905d0e3e078c0f3905f0c65422e183830b0d61417e0899130a0bb1e4c368912e9f4b0c1c1564f8b84d632d259ec57b16793c0e06c91e69aab1f946aa4ec381960d02709c0491d85338611a82b299b3087c665c7b72581331e781908b051642da513c3df007127be1cc93b2906715ec4194951820e052a015c02b0f6e1b442ea87ad0e8a4c4a315c697054500ae04c86d10c5600ac2e981410a5e1d1c28285070c6e44c43b8ceab003227bc1d3899a8bd715fc5134497892e232499543139dbe428c145907685b3048c3fc88a0842f031c95441a599b216e2015c02b19c218ac36882170ee20b642b58ccf193a331c284862b01321b4412c82b30bd245740d286310e7625e42af934102aa44c20d2c5cf0da21e543d685090c5618a438b871f092e39d41898653013202ac4a885e911c206942eb85eb232e286c06f41a58a12173c2af91e503490b663b882170056338431586d1198e173c04c80a1048e016c16c913127a604bc0d385111f4a0d8a16cc2d913dd2c3635f90ce92a3173c25b48bd89be45723b8c21719c218ac36886110c6e128439c421799c218ac36888bd0baa02ac10b86310e923e2a16cc9770032254418e82d8842f338445e8ccb04b200ac31586d10c52194c05585d500b6026425b848911c2478c82f914f01ba13748aa93d3068209f439387a1042e2c3406e83410ee12c3666781551bad1dc63298b0d107a1dc49d288c927c6384a3b8c77127913e969a3811e9f171cec3a084b720ba4d0c06e914a9e0f14f49884e139c261ebc95c8f0708b243ca709ce132786441a6ebc56b0ac2333a665c62b0da2331e31b8749266d2f7e3a78f8a917b00ac670862b01321b443c986110c6e18c412386530e7212242ea8259225e1c5c8e2829f055a035489888bd2732312245ec653117a2c361068eab274a4b344888879198e0e9c9828b0c917b04bc05081e1032a2f7c63d8b9718ce2cb41cf8dc1063a22f42cc82ce97bf3aac966890711722f7c87f4cc7971a3e945c44bdf874e1ebc5f792e117d51dc69f193b10f5e1dc239cc6110da237fc35a823527c100ae31586d10056173c0c5449786a24b920c5c49d096d00ae01b8ce10da218ac30986370c6200ac0c5856b199e142c2ea80ab0f460acc25b88e1092e4ebc2af856125961ce473a912f0e2e1c7c66780990626056406f47a38c2600dc24f8bdf1ab5062e368883d19c200d431586130c6200dc31b93910baa02ac6eb82b30ca600ac25b8489092e0fac0c58217a7322ea49d18ccb23a2331a0c5c5d5096e23840558653107a02649d7818b25be16543d1912f0e2e085c06f83131d5639d2709cf0321f643bc85b93c708920c7458f418b907a4e740ea91b1040a062c70993a52793465c3d790fe9baf1c7c1a087ad01b2067c3d191b11bad4ec681e83b7216d4b7e10b80df1d564b7c73a912f0e2e0c4a9d7c5f3109e080c9cec13503c14e46368862b0baa127c25b418b8b2a062a88fc5db180143fe3ab92cd223e4daa670cce10e92097499b4ce18da218ac9c84c95a1b61ebc86f4771a0820edc85d41a59cea1dc418980df0bd606942da4a27981215ec60b4743a2624f4c3a14755a74a31223a1c12f06c518ae3a182b70132017487f939d0c56096420984ad17be) (q (ReplayFast.packedGroup 6 0x258a4b4c76d0ca63dba377c5010ca6274c32d865512d61db47b789e48a031bbc4d18641136225a42808a6092d3027c04e89689363269c06780d10e0e504c1d38a009347033c06889a30e0e504c7ce49a3819e00bc141809f1d8202744d18ec90c7a29844b4c6cd0d65140628080cf005e0a0c068809d0d221c244b489a30c8227624d1ceb90d2e3b224b4c0cf005e0a0c04f8e811d823e3c1b989a692bf149420d48d183e6042c29e931111a1251e52e89b112d619b45399413074e28223f5c7a705d5066e0db819a8ddf285474986ef12d2257c32d8659019e0334016802f04fa254c75f87eb072e057c4a383731cfd257e37780cf005e257c13e8ebf04d60e444d1496994b6196c32a896894b7296c330895e9d27297432d896a949317342f946ef81363a4c04e8ecb013e3bc437780d1019e03343298ef50f161e9c3d487b30e0e0a842db8ef90d664fa434b8a489deb0344067802f25361db43848283147b3be431f8ebe942b0344066865314d228541ce878f0ed617d451e85df1de928564b18a4f0ce6164c50a542f81a2033c3844df98dae37e2a16c6e123cd50ae39f8360a8531b5c31854278daa38da748c5d108263a4470254258b8e17145585423806a143ca10cdb727be16caa0fc5c7158547b68f68e7ca7e719bc9f9541d8b8a2b82a0dc5bf0b8e2ad28fac5c723e9506604e809f1a71505e35d8dc4a82b0e8c2e3880ea82749f41625411820e07ec0a5540f8b5e452294fd29f268d157e20e855ea81b1f4c03e540b83f2254293bc60724ed50260778da0883f107c52154079c121c82223c04d088d4d2e3b3934a8e474ebc7458722a15b0e448565221862a4882a02c23d06c116b62a587c487d70fac2d691e294e336dc53885b2a8070d4c1b054018db218ca50bca17007138262718e08a7ff2bfc1948bc0a3371dbc8cd53f98bb6284297cc3d109224be41fd53f39da615f48f6517b9cf213d48bd4f41a7f24fcc7a04e658e3239929fec4cb242d4fee36b8638a7f306fc7a04ff7812a024c7fb4ea989aa3aa2844c0e3010138e618782b48f63176c49288b71c721ec2298c5d10a6142063a985c9101d3e3e7c790810c7a42227c7c6410c7e43e27c4cf251f1206dc7c74f419e8206d479a53f383763f825b0cb5f27e62d8c5b6865516d12d7e9fa93f716c219745af53f78cae19a45b353f58cca19c433b8d26a7e74fcc69786611a514fce32d866d1a694aae95580dea7cb01049f253f1852a02129f7c04100fd4fb6085814aa7d748cc15653e99dea1674778528383da4a0a9f3c59703554f96148807ca7c70f5c266842aa7c300f403f4baf8d861b045d753df840e06a29edc85f11b93cce04a80931e65011e0db8047014d4f6641d87e8a7af34042bd8d28a79f13641f282caa7930dd49e3c351071a017c1b14dbb9b7610ac00880170fcd4f0e185938b0acd4d0e3659342a77b28748e253b1894236da375c6eb0bc61ec29d7c31105012176076885d01014ea64828a4aa74b131427842c78ed60b1a9d1d3d3007204ac1b1516d873a1ecc8b64f6f87223dba160c4f50ae20b029cec35127094e6609e858f0a594a1e373913f119a23cc943426584ca0e0a80cc86d1259377e25285b2946b14342b2484b843e0f0a34ec38d2341192e12e8a348b370e346ba422d8dc21d5c3a7860b259a20b48f591e7120e24340fe832906360cac8e9886d1bbe3a8434e864b0c9a133c03783d704d61fd411681992032166c247422d845a212c98452218c12219c43792210c410f2619d83c8a3131e548c4539180c6283a9c2c38f1c013f662b88fd91be101e603c939327794de6323863f21a149060ff81a8a42f03d4920419d80d2485a098c03f021206d4075819d026201fa980c4d326014d56263853926014d1e26683d70851090e15882ad04861aba0a8c1fb02a1111e1e784470a320fe29a1c6110d614d061b99076a6571f6403f52df80ea177c96f5311911a45640a552dfa5be41e227fc10709fe150a985c4890d5d283600c8a0c9e8b01d40398f44a5cb13d42a052df80e60dcc7e5528381d60854941807e9463177c2ed8a30a5af0064965c5df14194b062078e1aa553177c4cf52478afe4b3c8d351f18b8a15ec8f85245869a1f2a8dfd1bf010148c629e88c0a4432354123829f05d13f6648388a91cf124ae30386c1125224ac49688cd113a1f3c7ec51e78cee0c8436191eaa3cb0f3c2124a2d8a66107c2b68a2ca3a348cc15a41c78742071a71dc7b51c751f363af87cc9dfb131c77e51c98b7e48c2774c2f91dd143be2e790ee9b3302cc6cc51c58d7a4e1246ac6bd11a946962e8937895bb171456e4f818db63e02827c6ab209d39f635e92d69c0b1b5c70240e781ce39f2766c6cd1d9940ee36c903aa2971d449aa4da580d648824ccc1ef1b4912ee0358998897312ec3d584b8a1ff07b44a84da188b2010c03f48c19dfa113c8ac88c1002a00146d050cf81264c4282ec055233140fe3a891c89fa31d444074fa382be0d541b14e098616485264dc2130b8e180a442c8850e412c3606c80db0e0912fe04c809f097d289e0ae8386942f0d5c46447d78c26101c318421d818e0874513469981ce066a34acc990dda326a349c76f0ac917ae3a4873b070904c68ff87d4821b17ac81f402b8da200ac098825d05da0bbc91e833d142e105c046825d0da2) (ReplayFast.packedGroup 6 0x3c4410287ec90c30a3c1818860a8a34d3478b81e9041223ec787544988c65122a27c0f101da51367898ecb1ca5512e23180ef289313240ce54478f5e3caa9a6d34d071e3c72a22c70b0acd510e0498da4a88348e478a543f80fe002445f543d8f4a025478c543b85b60d12a06c895000e5032a1cc303051e137c26c8f271e46118c07788398bca20e2a1bc4e1059550d629c81491e4a07b40c28f12a867136c79354319d323caa140c30924720a048dd8f14a7d313141e88490a77f11cc79453978e264e9222ec44308ba45741ee8f1ea7270f444b0535183f201ac1b98927249a49e4945801304ed249e006800f124d3ec63888fb090430edc44a8821258e09341b5837b0ffa3c3c7888da5042a041491f5333a7de4a0490f53118a6614f47c452fd83f607c47878f1302d207dc72952ab8ab23c9a931c473236e4572927c07101fe037a91fc1b3035148c60f782f71129487e04a82fd2499485e0b58f1ca3b3056c26384c51e424f3c79151bb850e3c741bd8f16a37323ac8dd51af80ea35949f2807d1e2a00ec1198043007223ac78f514d83f23c741bd8f0e9e831804792489385ea131c03780f509c613747938f23012e224c78981f1249a49247a0906f889635ea7a0d3470a7a14d478781711e49224e04b84c700de3dbc7a09249249a07ec44941f79ede01bc78d80f50522010404087d323ee48048378f1705ea089c51e82711e560dac27184dd1e4e3c8c90f934703f607dc2998f0f235e3c42837cf6f1e3603d4148804101021f6c42f87d323ee411c79584e309ba3c9c79193470a7a14d4787905982da3c92823cf1b052203d417c8711247a0cbc15c8f189f3b03f47298f6f052201040414f8f847608cc8234f8982be3c3a7c3c3bb1e393d069a388930a723d027b7c44f0896394c7a0c1831e493be635587089deb0dec78e4ef385fe0a8c8ec86f89de311b44b54ecb83023c72764ca3d1ca63aa678e818703023c946cbc6011e25005e32384d524924a2c2158017014935ee79281871e3928f607a83030516225e2278ea8912705a4787488f8b5e4592430c63f147a000c0078d7a9073025c26293ac8fdb4e5c787467d83ea3c421bad23d1e310cc61488f1484e70be438880f5098e01bc226886104e63ba414a8e531e3a060478981ef066246e4008935c866321841398ee9052a394c78e81811e260a3478b81ef0e2203d417c8331056e131c037888f249220e49268d97012a1a443f68f1884e709cc14a8e531e3a06041db8f1284e718f422684c704e610ac924837484e71134263827306eb228c90b4273879e3c7c00b80090e220be407a8861065e0adc31e844d098e4a049458897010209cc33e8e531e2e186c02b83751e2a0ae478c87ed0d22365c449889f242d218622684c710c2211c90b4ec19e3a3afe0b781731ca611447924eb383de3aca75cc0eb1d6705ac7894eaf8ab23a663d78f269d2705bc78e4e8188d64bb273fc445089e3baa711c57b16e9381e7a08f869b573104654c3a717e12fce62183a717e515262a885490e99155e8798b848aab15542ab91aa951b17e47da4a7394e60e9c6544a738af630ea10ac0eb042915762ae874c94df0d5c708415982b2063a534c5d5096d2466077891927492996270865f006e0b2a530c1ed0a72053a52dc02322b9293e9d286971142360c2484a3d86060a3c9d64a15a5fa13c2504d23d24720bb2500d1bd0976279600a842885130a2482c907b050e3b8a144c9e5051e0a2475949e5a0920a4c75e49d9a02e41e47dd90731d7a132491849d3a7264efa4e3cef326663aba4d8c5f3251e037a4a9c7b30f261b243d689530f1217348a649a787422aba4d1c39f07422a324a9c9690b9a254a273c44d089e139a4b9c0ff12d7015c04649698b1617b24a9c6c91c4500964ec80250cca25a433187eb12a525a64e980250ce225324a3c1351afd24ce1c78e0691ef15ec2ba8a1e91a313d42b8851c897f1b5c25f458592663e2225fc5d1082612fa192c585027a0c923f5c09f0132102c25c402593da00940688031005a0074017865325ea0b2c2ddc39d058d0a8636d912e819b1b0435d8a5d283229ba03cc65308a63a62012c2a10ca627b447b802500f21db406780c3013202747b7839106921fac3c54079929a009447b80cf018600bc1a0839104fa01e2012c39d004a033406880c3019e4aac47b809f005a026c32989470f161dac94d85bb02be17dc384894d051e41e47dd90751fd241cc83e863d11a101e63298078928f194c06780c30f660d2403c894c91ef194c9a8893c8a03038c93142a1854214044b489ec8a030a8428089470ca61db44b587a911ed25ae36b93b885d71db47b742a185420bac9398500928f271c53942eb819e030c49e8340854314044a389b70a020a844b580cf0a0250640688709005e0a0c1758a3c92d70e9c4d342eb8c82268a150c9ed136236aca0c80d1019e033404f8099013a026c4ef896b0f4e1ea43d982eb05421c144f289730b6e48fc927496b8ca625aa4d8c947136d25ae061801d1361251e04c809d058a1b6417546efa0de190485a45018a021bbc4b58946936302342c9839d0f2125ae061801d011a164c1ce809f0132194c3c887a70f5212f2377c5010ca61bbc3b680c3003a02342c992f08ddf29744b5865b14d1140628086ef149e29a44b48a650cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c795830b1e360c4478b804b00da0454788830f1e3208aca27867d01264eb40828f1d02de394c75f816b010a3c4c3e987db076e2114060889510be0ccc15381a1099a0d2a025c28b28b1005e02583b5002e3c6c1848f1700da0454788867d01264eb48b4931d1d263c7475c8e528097045478883b5002e3c6c1838f1906123c5c115867d01ba4eb4082803524b647fc15381a10d221a5c2cb91e31e45005e00b8f171e3a00cc1bd827e802f0ed4064801f002e0a2c764828d1ca63c844118f28802f513c33e83b501ba04547888093275a00d400b8f2709ae1c247298ec91e42012c31f93bf22b9012e7648f211d963c4c036944f258e217c064804b1e2a237438793bf04151c2633e806d022a3c4404993ad258e476c3848f21281a0292384c67d00da04547888093275a493494083b501ba00d40aa8085088610e200bc4cb289e19f403681151e22024c9d6924d076a037401a87091e423b0400b47098ab20b2a33ec1150cf91a9e353943e8d53136c791455b851e02121dac1151e2204146b691bb10260ed427184dd28a23c9a24ac013051a0a3c78d924f1ca50ed68dd88131ada3be408a8f1103ea3bd478b8119022e041401a8eaf28860ed47919437229e165c0d043b5806a35b4a2194391e423be408a8f1101264eb40fa8ef51e2e01b408b81191d5e1fd40cc83d70e1201b40098d650d2212542cb855b0e9a1aa41da455b8ab617daa21cd6d1df204547888ef51e2e00d408b81191d5e46ec40981051e4e510ca28ced51e45510e7889437287f478c2e685b4a86f01b434886ab076b0ed478c4eaf9aca50fc79384d3099e3c84791855da86e3abc2ae543fa872131c79054398ab250da8ddcef9022a3c440fa8ef51e2e01b404993ad1a86132479384c7098a3c847918559279d35b677c8f2b02aa3a648b480351ada3c8478e8ef51e2e191c03681151e22024c9d681f5249a4a04924816f1d7e516c7295169822e045426b84d509a23c9c7908f2322d24f3a77acef523754eb643082f1238700cc13e48c9806a00cc6e386a706b22324a1b51bb80660a0a837c44f20de394a757c4dd0d4e488a2a4c1fb03e23c3c90b8f12847f01a42648ef928a508f67598d650aaa3c9c11e823f0a923aba759c03705964f3ca1b843d09be3c8c7958f27012e46ec78b8eb304763c6417f82331e2a3c9c77c8f292386394c149804103fa51228e1d1c31e4d46ee26f8f271d663ca48dd934d9ca6470e765945ca37718fca1c4eb388de3abe2fc8f249ccf3abc0af4a658d0e2d84794464383da041400291c3247e190a1bac1f900d63be47338eb30fa64a04909814f029214cc0068d971e56299479084c7243e0dd2759cef91aca368478f88eb00fe110c22784611e423c9429185490879399e02094409b2f132c182924c9b2301b478c80950fa622546bdcf1d0c8b07e47598f0e8c573b2c6cb44bb81d601fa140c1fd089e3be426a806f05fe02546a188950fea45643e988910976191c78b92391d163c541b5804101020a04787853d13ca054225dc09505fe13540378ef90fea224444a87d3089e50fa152c309068a0adc26d83951e464dfc444925b09763c6417f8697054912ee26d8f2326fe22443ee844f1df20b6c3d28f15008202048dd83051e1e07e4400446585fe18aa1cac4651e2e0c247458349068a282436c8687072a3c72232c64722ea3caa13bc4bb0851004e13b8e530026110c0638f1d030e3c944b584551e3d09de00986451e42036c22c846303d33c7c05dcd6b1e51004e77c86451e424d3478b8013099613242628f2b1e4e3c8c104820707ca3c3c78883730176394ca2887f1051e456479487d91d02368478f40bb8026131479184c91e4e191479080bb1e4a11c42d640bb8026132479382031b2d004e77c84651b22394ca218f13002635ec7874013a69a3c5c0368ef9017607a4180924d25160dcc13b80131b4902ee77c86451e424d3478b80db012e024c05d8f231e220f9410282071e1e3c9c9a885330a6e10e42388f249b233be49a68f17275a024c001800d1e2208147878e671b214eb677c8465269a3c5c0f494611e520a3c18093aca8c34d3478b830101b619147908d6b1e3e3be49a68f1700da07a4a29d24d25023682a26c5531e1d510e77c934d1e2e07a410081ff28863c3a77cc0ef01e65132232c6451e4211947298ecb1e263be42388f409df3191479080db22ba23841ee84b888cb191479080db28a611948ae83dd1df23c7aa29d34d10c30c0478b44658c8a3c849a68f1701b621847928ef91e3e35ac794828f08ca000ca294ef9a69a3c5c03681e900863684a2987d304d6484c44a8093001a3c440a482051e1d21863228f21269a3c5c0f480db01b211bc2348f291e3e0a3c43080431e56067404a80971e323be4791545f9e4e51762fe8f12a8b701fc004842a9a8b11146a246458c8a3c3c1008f131af708242fe8f268c8b131c9a68f1703d2191478980f31af614f4793820728873c448e1830106e6510a6bdc6451e26131c07988c11ca6516c6bd4645898e4d3478b8ecb03fe080c7298f111e4e03bc29e8644a8b7131c9a68f170a7218047898ecb03fe394c78880ef0c8951667498e52a8af134c79084d7099e3cac79183e525d951568f0808488cb4d3478b828f28a23c9c232808525023b92a29d34d1e2e01b40f492110126) (q (ReplayFast.packedGroup 6 0x3aa44098e5285270a4c01280130c7e19047958f210616242a149c2931d52394c03a8f17051e01cc77c83010cf90a4e0128ea91ca6005c0098d650ab6114c14782931e2e3c5478e882b25a208cc1be84c306f23be48dc8f1f111e368c790488f9e56219626f8e9888a73aa472984531073204c78b445da35609f2229c55b1e563aa47298013060620e49918f191df239bc90087d308ba3c8426a845288bb3aa4729845d1d520214729483986063aa472984c31df2114c79084df09b23c9c79184631071114e2298e608ab700947548e5300260c2c06f8ef908c6138426e8f211e464dfc44887dd10ca36bc0208f152472156c78b48659d52394c147829328823c5a2adcea90ab6394a413d2ab1e1d208601c83dd07ca3c7c79184572749190e38988dc8aab02348db8a5a83ef50cc7914147898e07b42258539028e00445004147889607b429c8276822f131c222891280973c8478b804b1e2a07dc7648f2a80970bd40378ef90986032c00b80131d923cac26e84e31e463c9c04b83d720de012c6dd92c7112a493432091db0fa649247948429262214d41b58f25022e361c729404b83e207ec7898f0f1d96051c729804b268d07de17a831509ba3c8c2718f2720de025c77c84c31126394c02081f7033a07c47894449862a3cac2718f27044a01bc77c84c3046608ec78a8f1905724bf450c423d847a09f20b5c81308923c9423084df1aca3c6c32182cb0a6615642aa8f0f02d61f4c909882090473be418683111e323cac0fc80951b2d208613f836b03f2053a321c4491e4a118477c8037079a0f9479184c5247a197c78c8f2b0e22293a224cdb10892152c7c28f1f279e11bc0218f231e52204c78d82950e26246210ac2151e3911262218f84842b08541ba8f1a842b0bf404a81ef01d60dac03a8069002e004c18a8643052a0a4478e8f291e2a208411984c3042a209c03f84491e3e018c4114827898601d400b803b00863c7c411ca0f1ad63c8c2668f20842b0edc10a44498886112422d94571e423c947c28f26842b005c00987d30fb2219441387fd042a48fc788464383de0dac78d944f002e004c1db894d1e3a0dec1be83791e1e46bc321923a90273a2c3f6cf1d06eb0dac1bd837d06f20dd478747c38516513c478467d9e1e07e43f6462b89aa0be4a27867d1e32025431587099e4a114473a837b1e1e14e40fc8a008cfb48f4315cec91e2d14de3088636866714f40b98f0e86130c44974415187ba3a020a3c53520b104667c38f12802f046479084c7002e18ac789404b91221f74042401782323c847b783331e5605447658e53002e3c3c9d6806b0096051c77c853703f2248a0a8c3331e560c2478b81511e4e009c016862b1e263b2c7048e5305163c6a315c14706663cac29b8ef90096005c78793ad020a4f02199c04b002e3c3c1848f171df24eb408c83331e41051e02583091e2e046479080171e1e4eb477c81471e560cce3239350828f012c1848f17002e3c3c9d68105061e3c640fc83730f85012e77c81191e42005c787853306123c5c0a88f2700963c44082833303da051c7898ecb0c56394c2ae8f2b1e46191c1eb88bf111a4564a1a8f1c8667005c787853306123c5c1b98333002e3c3c9d681051b4a0544793804b1e22009c0168013012e3c8c26d85af042e037a199c1511e4e012c788801301ba0ccc04b8f230bef16bc2fb4333802e0ccc7874309a3860544793830d1e320c447958095275a0c2478d944f002e3c3c03581f90fea066433e80dd020a004c47e91bc8cfb012c78881191e42165c2d788db1e4518ae2718eba8abb136ca0741519df204647908105002e3c3c3158151244e157478b81fb0a7a01ac9d69279243e3c641868537288d18ae2ae8f1706d600cc13f455d802e3c3c1b981191e4215747958647002e3c3c0fd853d275a041477c892724f115762ae8f1b002e3c3c0fd81191e4214f49d6810506163be48de85378066025404b8f190a6e3c8a2aec0171e1e07ec08c8f210a7a4eb4082944f0c563cac8de80330ab918ae08c8ec91e41157604a80971e323c8c18785378d560ad21f5c4d31e0d012e0258f17002e3c3c0f9809302323c849d681051df2131c1b98da4876b4dfc791404b8066012ca2784ed1e35012e0ca83eb0066012c1da43eb82323c8400b8027005a00cc00984c309aa134c7958f2706220a0c06f8359023e14442868216876b005c787809303e60cce08293ad1b4907a62648f268233005c78781f90231068638991b4823300d40d082cb002e0ccc7298ef922ba110c2998f0f275a04140a581e9238e45642658f230fb23cac08c8da1010a3c5c78f828f1d023ca2199c03503420b2c1998f270a9618ac79243339df2005c78781fb09924d340f4c0350342457422182cb0a66005c78793ad020a052c8de915900064caa0d0c0171e1e4eb408284c309be13647938f2303f6025c77c91bd1df2005c787806b0986137c79381fb275a13647918097112a1f4c01a85330a6e10f4792846908e23c7c6d08e5282d7513c6d093f103d1046600b80331aca132c2648f2b1e4e371c4648359111e0fac08f41178102001c138411589be1384a18404b86d609fa00bd3ad020a00d46b28115022e04647888093076a19f400b8f2b06160c4478d8f17289e01b40258f2128723c9c2ae8f231daa133c8f9404b876a) (ReplayFast.packedGroup 6 0x513c05282f106223cac1868f190886020478a84cb01ba01a41e78e75042a0dec7898f0f1046492421485330a7a3aec793408180820a4415c822901021f4c422930883ef01d47548e53002e35941488f151e3a08cc73a837d03ed08f68a6819c844f07e478741f786b646e2052c23d1e42019418a8ea91ca6004c9158f1500820a4419987db10be411c13e844925d101967548e531e3620e478d80a500ee004c1138065099613147958f230616027c06f40659e3a3c6c1498f2900ca3cac1cc824e80cb3c6c03281f71e320bec77c8ea91ca601a46bd8095249a4a2c394836b014a005c00983731cce3c3a113c1f71e3208ac17d8ea91ca63be478d80a500ca01a406e84c309be13642708f271e463cac0fe8697012a1fd4963884d265e1be4232870b056e0d120fbcea91ca6089c78e82871e2a3c6c052807700264c8c0fb84df0776517a113cef91e36029403b806500260b7c99182a50986137c26c84e11e2a3c9c7918f2b044e025c18181fd0fcd0b7e78e8ef91e36029403b80651d52394c03480131e32025417d8e6f2516476c16f896301be130c26f92c7061307f479342df9e32025477c8ea91ca601a41858f2b0c8a365a152cf1b014a01dc1498f291d52394c0099323054a367c26c870b1e3e3c8c140c04308b22462052c0a51e42019400982811e460b7c78c809d264620ac78b80731e1e3aa472981f90602200216fcf2100ca3aa472982811e460c2416f8f1686130a7c1408f23014a004c291830910561adc795869713bd0b7e17d8d7b10010a0679084c71d52394c2278ef9014a01941498f2900d2005c009809f10563c5c14082df06823c641278f1d1e56191490f9249251610b446b853306d60dcc7c443418026394499142df814a004c04f882b1e2e3c8403282df1e560c2c06f80731e1e0d047318f188683131c7548e531df201a478e864506e6487c945872885bf131c7548e53089e3be4032806906060e541438f151e3a0eec78981ef054a3c646c8921f2492516a152c30728750a0679082931e521c7438f8d650f5a3aa472984c71df201942548da31e3d07de1839330814b3c8403282931e52037405287ab05be07dc12783491e561c2c1408a091e2d0a0615b84c31d52394c1818395050e3c5416d8f19050208ac15241f785be130c0328ea91ca60d0478b8f871e2603ac0fb8f2b09c613741ba8f271e46492404b8ee483ef3aa47298303072a0a1c78a8f1d05b63c643228281100207da1cacea91ca63be444b43759d52394c26e83b486830b7c3d58a0885bf0a4c0328f291aa63cac7548e53089e3be476184c300d20b7c78b92391e2a3c741dd8f1306ea07bc3d293331e310b7e7548e5306063c741dd8f1303de200479184db1d31029614980dd1e52359405282df068a3b0c38e834085bf0a4c06e8f291d52394c1ca871d05be0b9478c8f15050e3c5c78e91351e2608547c787ee872b0a4c06e8f291aca0e52152cef31e4e1a5c35440a5852601947908f291d52394c6b280a51aa6093c26e8f2326fe22443ee833300823c541728340814b130c7908ea91ca6019477c844f0f92298c14980dd1e52359479580a51e2e0a9479184db1e4e0a0478c8815072b1eb438f834906830ef478e42a589863c840328ea91ca6113c77c8a630f923cac0528f1705263ca46b2848909ca358c1524333889e020a08cc45912320f4404186df0fa621ec248406585263ca4032824f1e56114c78b86471e4204644708f2309a2025c03b83031d52394c03480131df20ccc18393230682137c16d8f271e2a0a1c02085f91e4a48440f881fb1e2605b478743339df20a4c7948065049e3cac2298f170c8e3c8408c88e11e46134404b83031d52394c78c822b05963c7c1ee8d6b087a22f47618f27056e11942fc932f1e4a4a44a2642cb8d2e1344021845907a24be4527861b13b5046622184531e2e0a4c7948065049e3cac181846b1e3e0b2c08c424f8e324e5208cc01300ee4c8c7548e5300863be42298f170996364403f406588a63c5c1498f291d52394c00980650e320ce479583030c8e3c8403b824f08d63c7c02182cb26460462165c4df09b23c9c7918097047d093e00988650ab501962298f1705263ca47548e5300ca354c1a28f2b01ba0bc418386471e323c846b58f1f00860464344915d11c234e41e68f2309a23aa47298ef908b2396452741199d52394c2218ef90996364425d811880cb114c78b82931e523aa4729806900260cd477c8813049e3c8403b846b1e3e010c0328f19012a0bec115823f1e4e137c06f809b0062027c78882cb1e46156426283d109563c3a11fc46b1e3e3aa47298549047d01961498f2908d601dc754801700260b6c9918065086210d47599154849f204c221829308a63c5c77c82b71e523aa47298647098e0e547958f27049e29941998f191cca0b6c7918f15050e010404087d323ee4d1c29a85931e490cce7938ef91d52394c034809505f608ac0fe86ff258e1a44476424f898e10742218ef9056e0a4c7948ea91ca6186c1278f150c5e0b6c78f847f1e320f3c04a8ee524923c74199842890270a4c2298f17066a0adc7948ea91ca61a2430d88131e42191c2278f2b049e3c5416d85670dfe137469c424f850e089c0208083049e20c43ed4813802604542adc07701be00c48ae42939d52394c149883888a7))) (q (ReplayFast.packedGroup 6 0x149e2ba8a4a8a4708242fa44e58b3e31a2270c4c71181029630881030dae14dc766823500b60b8405244ab88164fea254ca8b073e2ab224ac3a3172d119603b93a088a713042e691e3097111263408632882b133c8ee43bd9bd209740a441ab822606aa1dac11303fe06aa1cac25d042b1eac10a8e3306cd0df6288850f22610dee35a84ad05d90dd6006867906ea19bc3318d2686eb19e41ba8d2e86f31b344ff43758c3619e49c14365806e0ab4159830f0e010d062bd8dd48663186408143118066007c131430d8cda1b0c3738de51d290c263c98e3e8607164c3b6878e85eb1edc36a833b0e550b7e37e8d4085974f4c1b342b9931a18d2153c41504d90a963d484c0852b4f1c2cd429386a20e3c09c836485230d441b08e1104b6057401c4283871e35d213ac351124109ce1d08ab484e3172456a424f813e136c9054017802e3d7c7a582b91ead08fe3868711217908f6103934484771cf43a583848453197c358422786760f1210ac4070832149c52f41e986aa04bc70e419d881214c20b5c40f0a5a1d1c70d41498db218da0a1c6dd268504963fd812482330fc43134115a73e0f2a081c4a11ab502ee12d814306cd029605a80c922e20aba041c5c7283902063d487a7096d01f636d93b480cb13240fe8894809703ec97985d525ee37bc1a24017802e42541619050802f0b2415e904a80271ea40f3400f81e635a2006ce551d8a395c67740078dfe1c1c26e86b48007000c430800305ee0032001c013000e03847548e530006003c00b867d1e2d003e0258f1b1d52394c1458f1700963c6c7548e53001e0cc2025c003017a004c787800701c2032c06480c31d52394c2658f2b002e3c5c47d84951e521c642b34017898e3c847548e53099205aa007c233000e0016064827c8007004c787800701c2032c7548e5300d207e40018f1b001e3c5c1b988fb051e35dc79480051e29003e001800d88a63c6a001c00d1d52394c00182910516019478a82331e2d000e00380e11d52394c0098f0f03f2000c47d8f16800700347548e530006010478a8233000e0324141400380263c3c0fc8ea91ca601a400380e1242200340098f0f000e032404a8003001e3c6400b8f15046a019402587d3240239ac74f8f1680cb001c0648ea91ca60a2c1418f168097001c0708ea900fa394a00bc00d00263c3c7548e530522005c78b83731289005ea1e800d80963c5c04080831e3e005c04a8f190476025c7918007018a4e4478a800d06d6004c78781f901c23aa472980651e3605248f093e481070204006800306d6004c78781f9000e03847548e5308b248ec03f408180263c3c0fc800701c203247548e5300d222543e9806501023c6c78f8083052248ac78a408180263c3c0fc8ea91ca601a400380e1112a1f4c06580c50186005c6b280651e36040c78e837906fa020478a804105223e740ce8f2108c602ea040c2332371019675487ed1ca5012e1b580131e1e07e400380e101963aa4729806911f635dc147828b1e2a3ca478d8005809622546d287d3000a368403f8f1f089e35ac790404b800e004c78780e11d52394c04a800d1e3205246cf91591e3e1f646d04013800e004c0808f131e3a05cc7a0403b8aea15ec64f40139e363aa40038315242e040a003c04b1e42029400384df0611001e0528227022a02040258f2100ee019401d8f1705ea3aa4729828b002e004c0af836b03d21f4c90087f304e209d478c8007013a4f3c48d80df1e463c7c18781191e5507a608a804b1e423aa4729806500763c5c145944f0106021478f844307ba10e208ac0a500963c840fc81fd104d0296040804b1e4201dc032803b1e2e0bd47548e530516513c00981e91e3202740528f1f00861164041819d0fa61f6c04b800f2402217c791827109b2037c1878f2b074e3ba2052c1e91e320274040804b1e4201dc032803b1e2e0bd47548e53289e01a400983dd014a493404b8f2309b2037c1878f2b00963c8404b8f2309b200ec78b8d6b13ae18fc79440a580963c84052915d0096045479041e98102012c790806500763c5c17a8ea91ca60a2ca278069012a08ac917924d265e4a040418f1f07ba029447092ed1e463cac34b82a6814b3aa4729806500763c5c22187c28107010c22c80828103019401d8f1705ea3aa4729828b289e19f40258f21002e004c8ec815f0ab207a2025c41d00ca00ec78b82f51d52394c145944f002628f4025844f098e3cac0408f19013a0c3c06f80731e1e07e449880a483ef16ac0d540a580d24a9a040c03b1e2e02542638ea91ca6113c03282f50516513c0348d7b254d00ee7548e5300ca513c05282f106223cac1868f1900763c8422780811e2a132c04a8e75042a3c4c78e81850e1100ee01d80a5061a3c641888f2b01ba0194a278ea91ca607dc6b58f1f11c20b2c79141f7807602941888f2b00ca1c4418a8ea91ca63ca4392829508c62d1201dc0a506223cac032871109960c3478c809505e2033c03a944f1d52394c22180811e2a08cc0fb82291e4208fc794816b1d52394c034801703fa512444a803b113e2082114c4430996513c7548e5304e63ca473a823d1cea3aa472980431e3e11d431591a083ef3aa47298065014a0bc41868f19012a033c14a8f29047e3c840fb8228847f3aa4729823f02d705ac79342299e3e3aa472980651e3a) (q (ReplayFast.packedGroup 6 0x66c2b88fd68e4b3644413817b167608cc276865f1cea04f41ae9385151a35ea387c25d16c235ea0cdd0a9206603c47b5909b033640222b8c82307861c943878de11ca615c49d5491b9122246a415d02f1ece06dc802482782fa3642392c82b104e2dac18e8cb0847f1c9411f90bf2086367c8854e39863a0ca45f24da18ea21d4c6824a17874234fa26ac3cf09a927564ea8a169b0f368481443eb81260faa045ce51011608cc6c384ed1cea197c1818d9102ea05ec7e783c31c72395462186e7188d38e61e18e391bc23f0271cce391f5d39567db83b71f85394e68490351a2137863878cc51bc2333226ac06f09aa492a6ddc099013e12e26c3c08b151b08cc32f92390e49022e04582331b0e39d413e80d901ba3944729873f0ede17d46dd8a8d1f6a18047ed4e539ca238cc73a4e519cea38fe0b188e29c730edc7e04e33871e0d441c24a8d8bae38cc2fd8a8c9c231e547084e338bfa3eca708c74d0a23144428780389be715ec5a84d9f8e260edc6cf4de18cca2ce26e3c399078536ee0c092029b5f131c26584c521f136860a390b496770c0c73a4b0b96da2c2c1918b3a9b3f33049c08ccc9ab301146ac4d9191c639d26bdd0a721ca437438882a29aef39d4471812b00aa01c4119827d019e0ffc01c4bad8d062eb26b9c6110e0d0a8e88e8d1b0ada3442115c22b05f60a8a6b6c6cf0c320aac3584d69a8aa052a6b2c1f903ea07bc7d54d638d060b1a6abc74f25c51556288811e800b11cc9318037000a15526a6c0f508ae4e5a6a2c09d1d49350687a909d0d2e43b269bc5f919f134d61d18b889a67132c7d84c6981b2031c1008d731e052f2608380451d192b3609187fb15992f0e5e181de978f36540d780d30b9a03949e94bc3a60608125ddc963271a4d1a12fc6d90d02097c81d9294896712f425984b6848b0aac122419d8b1e06725dcc58f1c852ede10391e8975b102c4894bab8af6385a5d2c0fd04152c063ac86650eed29f656b866514f9296e0748a5a95ab15ec561425f84be18c2556c2a90d6529be35e884c94d71dbc535425f9bd2097c31c4a6b84761592532c0cf14dd298e268927894b713141964a4f8e261c348144a4b8b8a507a51ecb250d7a2ca2504c6ad0e990bf618082fd20d1150639f8564835f046c0d744fd89fa179c2a049ff8ba235324edc12d027600e243fc6c325d5204e3af88128fcf19543f3456f8ade21fa098c1eb0261051e0798146934b1d848b140e5893a508a023c0e5008d266607693f08d3307d434c498d851648724b1c4cd23450c0e1cb830292bf131c6a249318db64622224c6d1089124ae16e92ae924f0b848ca44038ba2100a491c0e327c1248601e9088923714d498049198b9637821dac1cf0769244e3658d56921702447994205840a473228bc6bd0a2d23f6038905c8e6f1d4c39b47a38daa1e8a469c5c511a523ee3ad913891eb03c44cc418b8b9a062a478c79520bd1dc6364877091db173479b45a38b82168a337c66f212108f62d7823c91bb017c8cc41f783e64fb2025c2e30095075e103811303ae07da46dc5af229d235e18786ab1ba5232639e8e6c918323042258e7e918329ac22a84611dcd227636b8897881612da322c7b50c8916862d0848914d1224e33987690846181c135864e8e571b44340872a911f0834324d2cf1495150e11a8e3889ff13d43ad857b0b8a1de48f88907120a22a445888d11cf2150c27f804d03da048c07987fb0c9105360a68d4290ff171443f48739d2a21cc9824865869a4d9a430c6e712563faa42cc7531be521363a78f48908b181c9a548398cce09ac84342278f6e089a418d09b1ed60af4854482b904e1b8437383231985209e42c920c9047208c69a86ed1a6d208e37086e71a65208635e86c5174920561c793a302724682409c60b24a10c36190830c90031d443a98cd28fe7184401587ed8816386a3f3c6071fd640644d247078d6a1abc18787068f93501c39547ab80c2257a3b3c66126a51c2636886328cfb0e446ba464587360d8439f878c8abf221c45c882911860704301449786a2125a1edc64507b61c242af856d0ece19f45d68683178d19f63b391870cfa4e743e1868326f51d9e1ce87670ad6490c3da87ab0cf91f0e1d38b728f574e7487947678d8215b43298b01073a2f2430386e70e2a23cc47a88cd113a38ac9a582471aea2dda33ec67d1745157e38483db0c8a15ac3298bab0d062eec57f8bbd0c0e1b043af86e712561c548b18feb11ea2edc2eb85db113a1dac5dc89a50a12157a384cb970af62e2233cc135032514de365853687b70f6c2bd8645172e15b42b58679175a2f243418bc716020ca45ce919d230a2ddc39f826b0f9a1be612392c88cf3461c33c92fb174519e633e832915fa1a0c582839d0cf11aa62848dfc8cf30e9c57b86a9125219e2354c8cd1c56091c6ba467da30e194c5cc868317422bec3af86e7125619e62fc8fea87b719142b586530e162eac57f93ff06560c6c5cd83db0d062eec5de919d16ea1d9c8c38bb71b7a1b9c49543db8c8a194c5e18bbd0eb21ddc4828863124a2434436936f0aea2bfc9ce8b7504d619e436e86510c9a1ccc1ed837703f21bac13b4679977a2bfc1b5826b0cf239d413f8353259119e61cc91368c8b15e45c4462ba24235d22d5c4c709e1156e02483f927b2029a2a4c58b2485) (ReplayFast.packedGroup 6 0x389219ec04301d63a1a137c019027e4f7203bc01901662dac19b833d0baa45f40f2857100fa126c24c87a300663582038c1011e75006600c897700e226cc2c9864480e326cc00c839b00e101d632a928680e3006403885931366461c00c92d704dd01c600c826f1366461c8a380710bbe01d2038c01904de01dc03886830c5e23049654075936600648c38a39228e194c3da826f1462091c51989310b9a25f403a9287147d0a3e1e783f881af13d442c40d384ba1b6495b40198032252203ac9b30f8e34da039d0cd20ee191c86f40678f520f2a00dc74b0a81006600d8a1b01a6006c4d9807300e200642998a2d0b2a149c50589070b8a13d4454851d02420e640c7401980362834069801b1366006406b88ab13660e6488d890d10da241c454875d1416171400c893500ee01cc033828f0a3a1cc427d84f900ea175c8f8810f099603cc1d683af1b2e46f492484291f8d01d600c8075142609ac332934b05cb1ebc83c428f94160484753820d23e2175c2b4836281af3d144cd40d38e4a26ca00dc9b31e8a034c14785890ad626cc1cc8b69137a264c4e1911b120e22a46df81210bbe0a3c069856b13660e6400d85bd00e601c4447818881a70a3c2c489b30732290c4d680d701a617d496f428f93660e645b4828f083e01dc0398e9d0036035c0698a48851f26cc1cc807100e6064400d80d701a60a3c1c985f507761734518428f93660e6414789ad14ce09ac4f4428f93660e64253812100e201cc0c8820d16d2006c2de8077051e3a742eb8603118a242488d8ded13390a3e333820d00ee01d40398071219a41dc76f8fc9051e42141b9853d133d006e6948b69003503566738366818b05046ed874b1d1100a60a08ddb0e9614aa013c7b72549006e03880751366009c06a83bf0782274c546891b0d26232400d802905ca098c31780c5016a39a2172c07100ea26cc01380d5077e0f044e9891b151a1a4c46487b704ba1a1a06ac9b307321f1c03a8071003600a441587ad01aa274c31686db04c5035606a80c505ca1b4c1a2482b804e1f1c03a807114020a248a089b30f8e035406283450e3a35e2013c9b307321a4c48d8a8d1192034c06b85f513b20a2c7eb80d301ae17d403992f3004e2cec2fe8fae804f034c01381a9105624e259dc07300ea0e041b992a893b301d480b80eb00ee01cc03889d89193035c0698075004e17d41b081a90e9616d45189079050e415a349c693123626cc06b80d300e217d41cc8ea30bfa3b82349c91b0d262a3406b80d300e2009c0bc818506c606a43a585f50b6a28c477046939236107c03889b307323b7a20fca2d083d15a603b80730ad10e4e4d9807500e60e4c464869293d301d483b491b923627a44d987c7073235e459d49e9936601d4038858907320c4c4f4857b1379246e4d980d5018a1e9c36986db068a0e641e243bb9366246c1dd90da951b26cc1cc8a8c9a6f1b4c6f74d29873226ca546c9b300e601c410f8a8c9283196c4a045cb8b96387a676c7a90e4d339e3a5852e96c71a1c24149b396c60e3c4d946498aea1922663c75d1aad2dae05986db05dd290e2c98589148502de05b807e92fb25f43628a328d2701dc03985890d252da62c7813d094d2d8e99a89b393660e9c4c94b3b80e601c42c48190951b04d40c44a6ba6823f22530c5c91fb126e64dc9052940301d40388bb49373191c82d493d8d7a4d6a48dc07500e2331a333c75b0eba267a32cc6590cce34a43398cec8ccf199c32d8ce68cb32d1c5b1865916d1129e03884a6904f018c6c6480b8d5e1ad418793ea8e4b462c3a5813d0e4a09b2273ce5b09ce3bda392c13d1c2a018c1cc91a1127a462c39f83550e8a1d2c3928827007200644054827827a462c3a58402901700e447e80731372163c0c7478996de0e8c54d472586a6462a387c6d70826174474b458d881650a2294c683081e16343c487a70f5214a235bc73b0e7a16346fd416b8b1e05aa34cc0530119197e3868713217515c604d8f7089db06dc34c42778526023211dc5950337333c86e414f821a0e9c64e414781964572002c055000a0234064922a811743ec2269104800b0014178922a800b066c002808b028e07ec6c8882702ea35dc221823309da39d413e836b01b209dc264823b0a7a00440a780f501e6202c811891b203d08ee11d80f50d6d08ee26481fb047617f47f14277826a393a008ca01002209da11fc091012e3ce211dc0932459051e73a823f2472066c0028d9102f6209c0ba808b028a35dc02a8233247a09f432f80cf01b2037411d8a6b0e1e437c07a836b02f615c43928113236216bc821814722011c9607a81451aca1c9453084c721a529860358da5249a042c913900d14c23f9a392c09501263fe22b8c17b028a17ac1b5807107de36bc01c8105022635946d285f50ae11c3e6c390ba8d6f03cc8104571812a024c7fa423f904e36440bd8e75011605140cd8005046609f453580dd01b248f42768175088601ac2fa81f9047e34cc04a9096847f42cc85b81472049066e6c8817b104e05d41198b3b09da39d413e865f01b203741e1813d026a0d749c28a8d0bea066c950825d16c233e469b823f0545066e6c8817b1cea022c0a2823304fa35dc2f5812b01b204d40d4835d270a209c23e93cf01ba05d42fa865f247a1adc5468d65027a13b459d870f0e4a)))) (q (q (ReplayFast.packedGroup 6 0xe7c5ca4d7787460e8457d4d658732267a6b0c39f171d23263db83c5078e086c464417f82f205fc1e34bdb8db2097431c45eb822217aa5b3c40528511b965b386650cba1b920f3c99b03cd2d9e5ed8b6696732ce433b86651989114e36887ed0816184c2294d49882650a26a2c481279e4cfc53484b9019602d2698c44d22f5342635f8dc497b71aec3618bda99d7459423e4bdd8cca2f725a4cceb1be619745a44ceb8cee19942bd8d0896a30964130888f27312ce65a88b3899c700943298635057230363098c0c96a3197459b4b4f969e19dc33285c51a110a4e1498a4d1766102c1498a4d1766194c67184aa969f2d4432e85c5169d2d462e28b508dcb1b945844ce38ca62ecca14861319c52d9e69886bf17b929365b38773149a2d143328cea96cf19ec33a866316cd29962bd8a64981f270c29748dd99d21afc5d846318ca61f5c01286310e8e1d0439d88dc85272ecc1498c0e9a533de480781b7207908a691e822899cb00943298d2885271b440128653071e0a4c130825919ca2554200899e85270e3c329863305263392694c939135a18c2673c17f02f6121a672c0250bd6054c4d64ce3804a313a62dc57518b5114e25c84531d86475a3f2c0b525e61f9266fc7250b29334e088836699a343ac3904c1588a645bc25c4c0f871e00945d98c15080a105c1ab939d0ee61b44607859519a633440a988aa99a31b44012835719a6334409588aa99a70094329863312921cec0a9838499a3063c5d2818c989f096440a4c159766194c36886310e761d240128c15135a054c9af4c4b8bbe326a60acbb30ca609849fd48ed91da17d2607c0250ca61f5c209870f0c62303630a89c2952b0e7c1d08a94981315d46574bb3975e2c943328c7c975f195c3388b26967f15ec59f93d696d3195c3388b498af62d3a51fccbd0cca2cd2254c4a9147e0e8c5c24b41806e008c1314b3f8cca2d3259dc38d0b361a74509c3c7279219be0b08380894f19bc253866f14262cfa121c2430d652b5e1a8838d0b364f241c14ab3871a089a557c0c726792a361d08ab294cf103405884b894cb15d45a44a1199e22842315c62b06c5297e0b38384949317d410385b8948729e43388ab6947f0e8425448dd91ba14ba4edc4e30616037a462c13d033920ce33893f689ff177c27f48018242238a2aac1a70aa91d8e2ef8575021d199e1a888e3071e23141b0459f874242022afc5c50b8e2b422a0cad707462ec2293c3f1048e03121e4c25b00710c2662c800d94661c942cf800d061228cc5578df1121e222c48388b911521edc6288c4b0b920f245c386d52312313c2d18e27036a385a1e4c3a3207d0c260068a3317d21d74628821f0f6e0f245c38b1f230631542ea8308857702cc92f42718f2a35220d7c7b9225d045605989da801b00343928a32801b316408a8c511896315c006883317d21d8c36085c51ba9045662c800d035e04543ce879b18a2312c62b8aaf10660e8c3bd8b87120e243436d8e2107e245c462a821d8dc215020d7c1af18b106f610f821c835f0dd408a8c51189620cc62b879d0f361dec48388cd1c420fc48b88c5505761f1c5c3411598b20dd40d7811504e2314462b86c1109906be0068833022a2fa43ae8775120e22a45198c4b155e313c70b8121037a0e641b181af0d1e401a08ac37518b228fc519852707320452293c80114861d743ba855f1896315c2938c4e8abf241c45c88a919a6337c2e084f71c2e05dc5ef812107e2157c3334a43900230546078a43202904562b5821f026a4ecc0c9818d0f7a081408a4a3f98b24b344838c51106622e4454879d0f36312c62b8c4f1c4213dc70b83f10242157c5c382bb18aa1b342ed85a08abf17542af427184e228fc5684a439812170460646678cce2ebc6724a3f8b92170c6684a398376359a519d04d187128c691982b2945b0f9c8ae4a1b871e2832509c66519c523563628dc490b7232c42d88d4941f223c2954933827a24ca506c13d2341282e08f82a70071280629780d50a0e141412d82550071269e4d38c3893d3032489e49db8ba6389429585072775209e61c839f170d0d6e1ad8826803300646a24571803215c24ecc0191c21144600c851093ab00644ea48dd803223724e1c01913b5097e00c825e937b00645324815803220523e4c0190f91139600c84e4872b00641ca42cb80320b2a1bec01906f90ef600c83bc849f0064127429180320a4210ac01904290b7e00c82de936700648dc49b180324e424d6c0191bd1268e00c89b0933f00649d1499d803238224cdc01920c1264e00c8a0e8e8700643a144978032125a4bec01927a525de00c8a5e86af00641ab4949803237e249cc019252924d600c93229237006490a48df8032377246cc0191b71232600c9176918b006446f48ab803244c206fc01901bd00e600c8038911f006488b482ba3a623623e3c1191cf91e8e109934e8d27268c56083a31731199e36286c1176519566c485b68b4f38c43978dc4843b04d48be40ab8baa02ac10e459f906631622afc0b31b32079424485a684e3170413841b98bb2157c70b9151114e06e47bf455f837a157c97045698db602cc17645418f9e1b0491087148a4f170480a44a78ce2195c5a04347a11603ec1a34499803214446ef8038883f1d341e0c0190b3d050e14f814287771b348c44393827a) (q (ReplayFast.packedGroup 6 0xa401d8775120a241c3a7879d0a4e2bf46688c211879149e3cd8775120e474c6a280b30db6328c65684f519e903160629229221d031606280291b561d7429340c588260312293d3690a4e473a6f4c6810955378e12e840f017537863b38cae9bbf1afc8914da19b4229da6eec25d0cb137164be8360928737344a14d7b994e35e46bd407196d601c42b446a18eea241c4668e7d07e2261412386090d7a474c3508ba69b730bb483f82ee9ac32ae46b0481384d6204a6d7c74f14f6303457d4da58c1609ac211864e93271a0401546278c4e264c03e4da18b8e2f7a6cfc6bf0d762e9a6c8c7b9126135ee0148ba70d7e0d026bbcd57282e1afc5d34d6180522bf46ab4d598d7a35121b8c4f50eba0dc26a2d3690c1247b42a2c24707e21a821b8c60b279a108c32783710a892a6e1d08a9a9a6b0e841cf8a889a672e745628c0d8d7e505232cce05097e303474840bba57e0ef40a4874901750a9e3a582a6801b1dcc00644a7894e1962689c0e91ab113f63b084fc83e31d7c0f843ed8e8e0fb2270c0eb09c108b635d822c92932d9c4a440c5a52e03125d9c68117651ade34186b681cb17340724b678c262d9a11fc093047d14163a78da08807141420145a18b7e168267ac5c51bc5218603491be868317141a046a785f234ca0f8c66d10c103c60789230801f07c400743ed87da1a9a679c5cd14e108b6332822c91a71af44694395a4e60e521ded27307791d0e3a1813e8d4315a43508d9895b715ec2ba8ada99cb34d45584ce397260e8c55d4a8d951a30f2668cc3b073e2e22619ca9d07462dc2610c60909ea491449e4bdd988a0e7c5c94b6597360e8c5614b5f9b562d3e362855695cf3754663910c950b171461049378b7e171c57345d38b8e2b222c1c5c5183515062e38a88854f0d4c4e182a712f911f62df8c5c8267171c49b402996be04cc01486530732034a146c28d214500a60998b5f005211f42a085830746174c5424b1994f20e8c57c413396be00a423e854116321b64012865304ba2ce431c83a1082204cc5424b19805211f459c839f0b07160c32e8677160d2c5655b83a3171d2c2655b83a118812bce65688d1194507a655e83a3172900a614980290cba19dc0f48b148dcb1b844d241e983d223142a041e9805219dc23e865d03d21d7457941e98d762d92099d03b03d224e41de402988fa2c645af81330eba150401286e5005211f457940298b1e00a2579cb4f169237122e9c13507324c4c10f8e1506a60d541308ce50f4e0f1a099cb5f02661d3c372847d150a171c40789070eba2d243bc41298e7604a2062c141018a3a2413085d28b072f74584413388fa15042078ce304b20984012888f02660a4c329852d0b0633442b586e51b8904ce2de86d7026514b6207852d1bf6184c4e146e588fa150432986e504ba12aa0e6c77920c6241c18a8819039a0bba542caf30cba19dc5424af3950e19945794b19852630cc58c4b5f88fa2d7a675c5c50b8e2b7a668c75b0eba309a619c665186d30760c9811103212ece20792e6975f15ec2ba8cf496ff0e64113447d88fa15040128bb316d3097c12e855502560d9a5a1cc43073e2e4257ecd6118812ae62e28ca2947f15ec67948978bb6344a2aac74906a60d54259c9391c3511f65d984b30da2150401286530baa102c3f68f5b112e1d043a4873b135a04a609492c3147e121c23e816f0aaa459251fc589030e3512297caef07462f52259c4b30a82194c57e84b30a8228fc960840f0e8e4e62099c1330a5d2a565c883a3157128fe5b48baf147e2a5414983a716862dfa5b4c4b30a82194c3db86d319a2469253acd7714f60e7c53a4a7d94fa2a5c1cf8aca94fb0e841d18ba2948715ec60e44b3896615043298a4308a62cfa521c4b30a82194c521845388a61f942554a43896612a4149875714fa30ca3f2c05b0fc912ce2598541004a194c59f86d10732290a59fcb690ee62cfa521d2b704c209646c38ce491bb393c1b144b38f6e150432986d31d621c84442833f0dba137425985bd0b9a2374255840b147b4bcc25c48dd948628f446e4a4394860e8c6754a3d947a3c0257ec56b15f9307e2e28c1e827f0d841b4813f12f93426137897d06c513fe27f8c3c997f2f9c1cf8b6e986737145bf8820982717142e38aa094fb292c1d385c514f92dfe1d38f01162f2c5c5bd86bd16fd2c5e35f86c5186520864109179197d237646e8b1714fa1afc6094ceb95f219c45c74a3d8eba1de44828925147a19c49fc8c7299d31edc1e24cd5827225f2609c57b1e012d0e1498b3d8b8e2a9258bc29316f619c457b4afd881246947218cea94fb0a4c9b68c1a91bb0a4c6198671162d150652687731af61502387c213260918c660986bf16e51506149870f19d2129c31885410eb219942af8afd14fa2d0c59e83a31a1115062af8c1111ba150466a875d0af63712674c70f19d21dcc6bd470f804a194c253825d2076500497387490c263874030812b007118c62e886d30ca6104c38792e7026704cc3184ce98cc619ec6748b071b130e8c5424ce999d21d746c44d87806a267a674c6630cf6361a5a1cb430cca33a26c4c6630cf62d9458391331509361e1498b149af700ac2534cc399861afc5d145d384b2223a014c5d302821ce4014852b0a0f141c455444d8db6352a03cc079089a115c7734d79988e) (ReplayFast.packedGroup 6 0x91c4c28bf0822b04540998c130b061d5c2e54133864a04f40ce910c822b16f43bd81cd120e04f408a88cd167a04cc73e83f1140107363bd890723a623343cc8c130b06182486185451cf904b62e9927304ba4c941b081391291043601d8029025a097c0868cbf039a290c3ac8d570d7e388a0e6c03b005204b40868cbf17be1afc5b7410d84be1b5c3b985d304ba048409a812b02720ef41ca83f1081604343bd89071152147c5fe8aa104264b540e6412d883204b401d802909aa29bc17f44d5825a00ec0148bdf0d7a32a46014419825a00ec0148325027a0674886877b17be243c35e8b171116300c612811518962a92096c03b005232fc0968beb072a1b6c6a2872f0b962fc2096c325022a04b21caca9b17cd0d0669a8c32825b00ec54d9285118a04b217fc57b1835097e25f813d072900ee1d3803b188904a609a85d28177027404c82ec80770e9c014875d00760c9405d8129149612a417f412981761dcc12f85d5026a35fc20c81291b3e00ec192875d005230ec1a080bb0ee6175409a8d7f04be106409480290eba2c743bb890d10da35e43b38bf2825309842ea81351afe1b5c015840b0d0215543f68827113a1d04094425f817600ec192875d04be2c749bb855684bf20846b040bb80760c9401484d50176174c09c812b077a102c3ae8773149632743ba89071152097c61d45d384ba1b6c1b385d30e924cb212fc121027204ac12f851e8ba70974939836705961d247c0413b8b9204ea283cd9511b902ee014803b0db60c9428380bb09aa0c9452585d319821aec31345d38eba1dcc3bb890d09aa0c9452586db0f7224c42e984f70af6163a2e9c21d197102ee014875d0eee02ec4864507805200ec26a85068b1f1d3c3ba85d3120d141e1928a4b0eba00a43a78777120e141c2c78c408c4f1d743bb89070e9e2c24407458f8eba1ddc483874f239e4fcc1f8857b064a292c35e880f0b1e174c27b8c3e8ba71824432893c8b1f23344c2824723a61b6c2e6893124d203944d38589098212dc0588489059625f46e18361053e05ec246871f090d141e1928ca30d7a454c40744d58baa04d46bf84d504ba106226ad18d026a13543ae8773231a0adc2e986270d76163c6c885068b1f1ddc48391d3119a163a313ccc10af61a822e9cca30b9704648e744d58eba01dc12e825504b602cc26a90ef0c4d02ee05d8ca28b1f18248e785451309141e36d8507196513563698777120e13546598ca30a0f13dc6a244d5919a1f1a229c2e10971106636b933706e31d241aa83530c6e101420b803885ff355c35f855682d737448e28dc305fe212206ac73901aa10644bb403b874e00ea08ad297027a100c15392c322fa061408a413b8b822b1a062c25d24e64c941b08401082225f205dc21d194d00ee01d910f018a1d74014874f0eea241c4868905121e21b4458816b0176292c09d8d3308a6355c35f8b9b17320dc4661445396ca15bc349413b8eba00ec014910f0eea2434436813b195e204c598425f87e20ef209dc16b0db20974062875d007600a48878775120e02ec52589051162243443688a90276097c53088d107e2048431b87491c39097e6488ca51b4a2cba05dc13d08a602ec014825f15cd114e8fa84130b9502ee05d86bf12ea0e5620986590806141c136425f895202ee1ca927304ba02ec70e8739083225f20b5c0290eba00ec887825f0eea241c466816b192632b47698c9e82d7031412f8a4b00521d7401d910f0eea24144588907115205ac57386bd192e3914651416b8eba443c525816b0eea241c45486491496163a12fc75d00760314096c029027a114c887812d04bd114e8fa85cb07e2473c2e9425f80522b9c35e8daa825b04f4584879b0c12473c86183f1048e174406a403b89aa03143ae80290eee2434436812d0076114c12f8cb11bc22cc212fca4b0eba1ddc486886d120e22a412f8d771152292c12f88a51b5e1d9c53e425fa4e6097412f8e1d0e920d544f9425f824204ac468825e88a7253c3408452929f49cc5b4412d89aa03143ae80291772378c09691f51b3e12a46ab44d5888603143ae80290e9e1ddc48389051152249445888c50076292c0b5894f101e1af465689fd15e6328c0908a6109ea2b042ef91f125ca26941d783ad04221352560c75d0eee243443688430c164f341a68367048e2cd41358299052e193c07691e4929f2a343ae88c50076292c0b58777120e22a44a7864995e607042ef8648929f292c01d875d0b1f1ddc48389050e9e30848a9416b8eee2414483874f158a2b246108ac282772b045628ac306e22b2a096c6810b1e103c0b58bb3258204ec673812d1cea43744d6907b181209ac4a74afd8d1a209a4a4c40512f9209e5b388ab1291149e34693fa818b2bf429380290eba031401d8773104e2d0c2e28341282e33d40158cb099eb1ae43b984f51a8a00ac6cf482795fa149c014875d018a1dcc5a186d70056209c0598cf509ea324c2758cb0904f35ec275882696871dcc648802b09d6329a57ec52700521d740628afd18760d0483286bf17092bf629380290eba031401d8775121a21b48328b4310262c724f9c3531272052212fc9f304be329c59787671949149e014875d018a00ec2938afd194632b41a084f50d7245e46a2c0b319e92bf60148775120e474c35e8d5906822e6c6ef8b1c8a4f))) (q (ReplayFast.packedGroup 6 0x10bc110821b05be1c02217c7b70d923ab41e587191f4a209211ac52707321edc665822104361654217805f02560f141cc86c906761c64412809d046a332449a899f094637fa293c3990d92149c9648e150c8a1d241a981790eba3ab438c8fa50d61149e1cc87b70d92332c110821b0a8205e43c6873b2536149a2a0c6c90d3a4644a0987490a4f0b7c3589205144108ee664882481a7034c04183990a82149c73883750475149e06985270a83034c70a85410c89113e2279072800f001c35840d38732034a38ed2b921b5034e38e878710aa1654041821b085e017c095885901a6096448987411a7237fc44dc30f0559216638e878706ea216242ac39911361c743c38083183a333c468837510a92346a0c8826914f20942b380070c2e455244dc71d0f0e1652412c6b10d66027c1e0482180f20c223c3c39b2676451a38ec68d0e3a1e1c1cd87b507891e1e04192050202234c6a993430d111d761cd87b507951c76723868c8c6343c42318eea85ff0e6ca1589c082ff018420d408381060e640bf87c707321edc273417f82fe0e6404182ff0abf166c1b0873f104a157c1cc8361070e1d24384873f104a129c410455f9d5a165444d42ff810605fc17f838787321edc1b1873f104a0e1a17fc17f0732020c3db805f02560bfc10d822102f205846c98ccf044e0f1491c83812826209c2a284a7114e0c221b9c025104e129a17fc3991ade020a0bfc39901061edc0bf819189ce1f1a0bfc39901061edc1e2839906e6020c2cd941306d204e41b08353133e0d543a2817f0ca60cec38e87190fde37bc938855f0322490417f8ccf0c62119498f868a8c6323041ef90028abf05fc2ca442fa34223721b9c39906e633a4041437382fe0e6404187b706e60e1e8d083c70b2a086c46e42ff82c20bfa1b9c08307321edc969808306760dcc91c817f0ca60e641c382ff82f2333c2af838114d6305c5b98a9f181618c41d182fe870f05fc1cc859503210dce041833b00be0c041b987c514790dce041833b00be0c041cc872e860318bc2a2417f8732020c3db830106d205fc32242c3a0923d3416190688603020c1cc87b7070e0f142b591850e7e464402f83990f6e467c468867f06761d7497982630a8a33240b09413119200dc6c7843d11822fa43c383010972136c1b98fc51e5a3f2c7d68fc7085e038c73d47878ad623042618f4d1f763af483982fd01c614e43c0c1f900210e1e041867f07321edc1c3919f230a234439f919100be2dfc44d82630a8a058401b843d118229ac5f4438781060e643db83c5010619fc4a4839912ea3634011843d00b646441ad87450f020e1c3db88d10622194c38e8def1c8e05b492089770e5e2fa44d383730f0e39ec7968a391f59269e8388f4d1d7a28e47f449778e5e17344b492b91f3d25d604187b702fd25261cc8227010524f634c83688d2f0e6434b45278a4e1a3a46ecfa3031d234e12e86888a8b4dd420d4083810615121c3c3990d3a0d449e48167070d234696883c4914f43c4432c4591e0921263de8ba51b8d20860bc819a8a4f0e6429340838106208443283991091226e3ae83c290cb020c3b9868c90b31654667885587324372424c0290ee6066a410c0830ee6165216dc2db24d51f1e1b4805302ea02343cec0ff1b8d149e1b0835306d235d409c8527025a1014162899e8ebb06446348d3c8e8326c41ef825908351a5e3da869709cf2e949364003807e00f4001407980f2139a39cc06100c60da234bc64502fa0da2349ceff1d9e1a5c786465fa41212e2313c62708c6115c76c46279dc61164865454d8a9a189a324c65f22121c4485c46279dc6113c868456f8e920fba277c855114d0fae3708de487b717242e08aec826f0e640964083873204dc667859501060f6c66e86e10bbe437c86d8b0d09c617d21edc4eb010716546678e29010633bc57a8d1b1a22177c3b0856f07b634bc349812d10520e8c5f243db89ea234c1fa8d30826f0e643da81370c8a461439f836302421bfc8a3865307d61aec275855f1cb2437c717868904ba0f6c96c83150e2a23cc606880f15a63b5c56843eb87321ed432291850e7e0d8c313914707d6335c7ea8cdb21bd0fae1cc83eb1f4e18bc34443eb8af215cc67b41378dfe1ed41cc81370c9238ec0bf8e47078a141c1b1836902da088439f878b0d1209741a280dd05e213ac277843f1cb23f3c80490d307d6438a324c7b5073219243da83990f161a247238179030608841b4862f04ba315c1e2834501ba10fc397ceb526ae361209bc7b507323e1471d817f1c8e17d41b180d101ba1cfc3c58689073205e4110836306d2093c3a5874906aa04dc455471fa1a641f432090e48d4304ac4134693825a2f82324c73f02fe0d8a313c17524d9172e27a915f10b1151662a84eb191515063da817e8a3f1d4c404886707ea187c3988e308a2f450c3bb44d59586170c6504419a4fe24fc2e18a46877b03941ab430796d615a418391d085ff1d6c2ba8dd4839b201c6ab889b1bd5043612386248077043401d8bf4822b49cc2e9812b15f9043608a810d0076097c099c5c517d50456086879d007600a408a81330b06145c01d813317d50456014803b021a04540e685830b8a2dd46ef8b10839b00a401d877b120e043408a87990f3a073459e85411bbe36820e6c13d0806233494b82a71bb6) (q (ReplayFast.packedGroup 6 0xd9c01d874506a910de14186d7086e004c2058399263d10de01d853708160fc432c885911362fac21b857d17d110de9668beb120a249448388a902ee00ec21b851b09e6382c5f7489b8cb200ec29b83f1081621641e5889b0afa28ca44dc3cb259a24144928907115205dc01d8437074e146c61f84f31c1521962be817690b75064162803a90b3194c7388028883f1e4c20f48558d024b9a1bdc2ab06f51fbe3f78b0a909705d42424849a83222ac29b48278dae209c319422ba4ba08aa41cc8e125da1aca3f7ce39199a38e43f7482b825604e401c48279f2a1a32410c6c305a70c84169480b90b62612403cc670ada31c23f7c32117511f361358c748f930c7485847c795f22ca46068a7884330e6410c47679d4220ac3b3479d84fe39d4a0147418e82308a3aecd191a091d062b68c2889670964259473994ca2d642b68b52896726b4259472d884620e238ec5b523ea355a11dc31104751c662e68d368cd7194c48980288a3f19ac28f46a18d423122364cd2d0d7a3d0a1aac3670d9a17543a5873f0e920d54177880b015e12849dd42398ca608e235ad363100d105e36b874912fa105c31b4021804202d2227c44f00711a861d08abe86670104199444f8a22113a349c2650f991a3e39682388cf34c6473944eb8c0e19321e3c4eb078d19be69386c317a9197e32f86c10d8a2e5232fcb8f0d86320231fc57b18b518f62e28c648c63171461d45b58b6a1b0c3628cc08b6b2e9c3608ba08adf132c2f1810e8acf1d4493b455f99da12da2a2c5cf238114ae69f83cb08ca29843aa451391c2245c35744eb80665082273c5d5067d128e2518b9686eb144c1ba44d580761d52251c39f1891126668786ed1a1512562e28fbd1a19120e3a5856e86cb185c1b2806688cb49ec61e445f8c0e1892227c4a507dd10c61f284310e0d10de69f85c907950f6e1ed8cff0b862b8209dc13b09a90f2e61d83a717d50f1e3668d5b11361aba1e2c5910a561ea43c6437587824e9a19fc79312010bbe4be836505dd08e63a882388613457497688e101ba090a177c74900ce25f211ac0e50b9a4a3c01c42219046438a10ac8f7145e15b452241a5a40a229a045c66f0785019e24f8d5a80a710cc241401d834a16d2009c399003a014c41e821f011604d40094053803a014c424801d01161e9c1b4931f02ea1e744b54053803a019c04587a700a61ef45d283c280a720f41b482ef00a644ea033c01d2542019c02a84e70e4a1e9c3d485450981019e3e3801d80ce3aac00e406780ce06f400e4083827e095412d8d0880cf00741cc808300ce0884015867f042908860419187058a00741cc80670e8600d457e4067803a4c4c03382c5003a0e64041821f026a4ecc24c81890796004c2a787a900b607844be93d1093a4f2a033c06719b20072033c01d00ce4c4a10ac76b1381019e033835d06b61cfc31e83990d122704410406793de00760419187003a4e74041401d873200743db80670789020624a8abe80cf0074110839906760b14470808106d20d8c97980668103007419d86d30f6e0884392921b0102017c47084b90602117a040c01d0676486c11088e1058a0e641b0806788ca12e200ec2210e4a0e6400e833f11c2019c1b48363048e1d2423284b900b61a3473a942913a60dd46c684a3124e1b6c10a86b509d5019e3468399061239d44e9805f11c20cfc03383dd11de09644cf406780be0e6425c806704ba020411a406780ce128a184c68d11c20cfc1cc83610e921194a1481390612019e227865f02f2019a19fc09d01320b1494c8678803b08843928399003a0cfc1b4836325e6119447084b8867f1c94110801d11c20cfc979805f078e12e200ec01d0132027c16284b924e623ba1e3c3dd11de457412e926e867f1a34470839901060d8431f874906aa0d4c23288270272267c1ba84a3086e12e44958d5b0ace2ca46a084590d2508861cc82210f6e0f14392868f04421edc369839901060ce419f863125e60f1c2af824f0f9212e434bc62f0d1518c6041836906c21d2c39f8631078d0886392868f0d1a0e6434b836306aa209c11044eb89d62ca43ab936916491a5e392868f0d1a1a8411044eb89d62db2110c68d07320882347c01d00620b14a0992730d1e106c410465f896e12e43d386db0cbe4ab233cc2c50db64ee231fc36105120d4c3f7463da4de2d048ae463182f205842b2455f8abe0d8c3a5873f25b9157e0b081790ac1119639c84648a4f387412e87492801117e1ee891722ba1c84937444f8a4e117c227454191c24bb46ff4527889e085622a84611ddd035610a80d4894700345a34083810604d41cc84a301060da43de884a8947020c9308cdf010612661cc821f0cf1113e318845710c9020e3928082885f1e949d79342870f113c75e4235a5e64ab2110c54d061106462f6871c81a7034c31f864121a5034e839863d20f9020e06980830f6e022e1cc81908107034c041839904421f1c34b839909ce2e9402a820b0f52030c5578595199e33e41ba891304b2267c01a83dd09321c7404593590cea345a110c0d30d2e1a3210dd0cd088a431a069c0d3073208d42af80d3046a0e1c09581390732020c36484a30442086c113842f05be00bca0c82628947332c069442f904a02744138cc8846b0e6404180d3046a166c9648e1506aa0d4c09c9413133e) (ReplayFast.packedGroup 6 0x7340ce83a708861d5c3bb8905124a4dac4888879120e206469f83ab1b9a084c4c886a7077106763ab804f17ce310c0278d3f007643544db8c3f0e32176c36e87011ada20ac0ce8949187507363ab8777009e043430d800d03620e9c3ab8777120a24949b588d317e634fc3d78213248d06c648288b1120e22a402781b11886013c30d800d121a21b448388a921aa30fc449884508ca0c941e541b1809e30045fd884504320c945fe4199809e12a408681b1074e04340cc81b10eae1ddc487888b120e22e445482f511a22a245bc91a51a8e084c24491c916ed06c63ab8777120e013c8fa903f0aad0666086804f0eae1ddc483890d121e2334454886d111606c40cc83a70681066608681990eae1ddc48388cd11522434436890f11160e9c0d841998eae1ddc48388cd11522434436890f111606c402782f5033106c63ab804f054e06c42b7824283632e7c5cc8ba315f621142bf889317360c940d8410d8ee6013c01d810d081245c41f881cd049214aa0e6c04f007645c41f8840906720e9c027803b0812292c1f9842114fa07321f9c04f169d0ce6027861b0682304c5af81cc821b013c01d83390492186c00687570eee241c466804f08ca2fcc303804f0076128436688fb0dba04343574339809e1d5c3bb8907119a0ce427e83f30adf29d474a8a7c89fb0ce41d3804f17090fce3bb8907119a0e9c121c6c504863a5464c906d1595090e1218a7a8673013c3ab8777120e23341a082a70aae0bd63ab8777122221e448388cd0d8a0bd474a930504262a9a17ac24314ed0a9e6028b711d2a2c3a124c4a10b9a4a3c36685090bd2499c6fe8207097a02b44d182df155908666028bff084615dc27e419995122dcc5b88b790afe176c64d404f809e19a43388b2b009e00a43c986710cae194c30d87b70a520bd44ff8add0eae2cfc32a886511a905ae9648cd51c29013e392819904322dfc966890d0db6087415b92cd120e23344c28757239e013c8e98dd119d627845958c65134e15ec12483f30b2e15bc2c784fb0f824d840b54219843206645bf8bf5259a24344368c8b1652209c64242438b8e21320ccc219259a2414492861b04862f5c1538339172a1b849fc9373259a1b84264875703fa4bfc17b80f5120e474c6e891cf277a06644b787f486730a9c10c8b92854f0a9c30d821904862f5c96689070ea25052121c2190a520a9c966890d10da241c3a882430f8e338c3c4881315290a9e10c875715762a2c8c18a7884874b3448387570486170c81f884d0d7a2e4a121cb8d18ee460c5914219a59a241c46682190f361be410c879b00260a9c19c82430d9a4b344828925121a21b448388b9134e168c9fc82790dce13dc3928c608b472fbc591882718e90ce69668907119a12842e6928f01ca0ce44be85a30e8e181453892ef0c41168e081889b0556144219cc0b1081a3b32153d2cd0432168c0098243058a0ce41d1879b120a2494486886d120e22e446686190df20a9a30ccb7917a22c0c4138bcc86734b343cd8905124a241c45c88a9119a23b49fc86dd0e020a9c30287490c32188412383670242270c5d58ce4854f4fe436e87010d9a1e4c3b98279067213cc6a382a7274d168e12182190f364b3448388cd0b460e8c37c889b06f2142436e87631715168e9668907119a1be444d83790a121b743b18ae51522479c5404243a59a2414492890d10da14a41218f6d0dba4fe42d18bee848708643c986cd0f6e352c3cd92cd120a249448388b9119a090c19c86f98c0a1d2437c8620867309e427b8ce484874b3429482190f261b343db8d4b0f36090c1d18b8c8487241449289071172233447693f90dba288419c8919257a122412149198e6213dc3108a8f049629fa476ca9315063a545744279a7f209e495e421980260864476941a91a7171c46948eda84a102625086cd0a06351c20489192762081c4764219843221343608935134f4b3448388b911521c944bbc75718f22af463285db129125d642686c117ed25268f892e1036a2eaa49ac84d0d824b3448388cd021a226c1bc85090dba1d8c637410d89421d1c302874919e645c41b383f1021924ae2e391fa920316fc2e38aea91bb16fc2e38a9291a716fc551457da59a241c81f884d0d822e0210cc793259a241c69b85bd207e15f419d82188b472c8c38c8c748afb4b3448385290f2634dc2e888cd0b462bfc2be8bbc8b474b34487888b120e22e44548b8d0af62eac2d18e27036a2a2a468ca8916ea2de42bd88a79756168c0da8e2691370de46fe86dd276d21966c48654908b0fd443248278dce1c620e6c74f03991c6632d88448d6f1b2c41345298f2a1c621f6c4dd07d9019e30b806688071adc294435d8806282a19ec069067901d6360807483cf35fc0f3435b86ba0d6a42cd2b327d5209e06e8d728fa3026c5e3468fa1d24fe232cc68f1aad19565828657160d15f674a8b88886f15f43e8441782ba0e1213cc6dd261506c65ce8a910362326a122c22d1529001e13c800681b712841bc85cd0e0e138c06d865483271194519842317e505260c9818f0402057a09bc43724e604dc3a48149080a105a09bc137104e0d8432c843706c2091429b48279bd2004a32cc38f00750916202838f0c220d9c939842f048a20aa09bc437026e0a0c01d86110ee6209a21bc4371d5604d49d9839910b6))))) (q (q (q (ReplayFast.packedGroup 6 0x17662fe9017020241ac06380c9019623647a680fd1d7a132413883d70f1222d43f187df249221ec9a385d9091d1e2613880e101920adc16482bd209241a46e986910922226443d9281113e248419084f08e9b228c290c2710a41187e3e9892286673af45da83332091150e4c6892084e3032c221827120ee11542259071122a41ca22bcf930a8641d2138c74d04e241ec23184571d7a41c407e82f99b620bce80b82e58bfa41e2138c74d0886032c1728151240e41c42a9854b04e223847dd907901fe03dc07e907512ce01ac8358f4d202e187c3ef887b001e4fa41798691253a41a2172d07d05f20b923afc7af20f90b96172907c85f3132c3a6844301c236c42d6907120ea116404b8ebd030603fc07b8171202e41ac7a68fbb0c3e0be403581ed26411d362de83868c7b4c740f6863182e23eea30fce5d02fa3e4a2dec0f71e9a03f480b817d02e23e4c5e48fba8b0733248344543836606dc7f4811314ad11f628080e7056e0af482488d720d10eee0b38fba84e33af41c384591ad641c2099c7931c821fca013c133004e150a099c2710265046625081b0804f160c01381cd2849009e23e87950b7a009c31e847d0b7a1e5401383bb0c3e479c08c461f88fa1e54a1285bd0c3e445436b81cc8b0717145904119823250940de874c8233160c08c82710ea9160e3a6858304e200322c1d42502522ae413885828c3f171463346098a224f1401c4583874e160a08cc1190e9909c67559424823311f4138811887d71db49cd41198a8650942de928f07d604a454286090b0604642e28bfc8c1317145884119a84a16f494783eb065219b42d58119183d0fae05990ef0f2a1db433e8351072209544d98083093a366208cd4250f3218241f581190c3d150e1d38630821b150c185810c8a872dac2a192b084e31ecc3af827088fb171423e475fa84a16f4a138745223109c6a12827123a91d362e28b88891b0c54246471d8eda0e443c59255233d1c660f781f51fc11c5e12e94008a071a0c00944098a0610221e3c6110b9a128428483c683032e940ba818106d1148694089228837148420d47078e1a13c237ec9ad28511bee2cb85ec8cd338ac9ac42298b1608a21e2c13d0cd20f1237cc39d14191ade12e81368d6b1aec01492fe8cd31d2c8c84003800601fa32bc74d046e046c4d8465581d60212327c06f012e133492642a58f4e0a922b2c5650ac214248b04619843e00ea305cedd1dc2167474745e98aea42822dfc6c10d6916ae250807c833313d40cc45a38d9a036a0d8cd390d6e47f202dc40b0a6e18443f686d70e0e34e406581b10972016c74d45a184962c6a2c7c65b0c0e193a13cc907120a22e4492827884531dac3c74007a47a001c114457d8a6a40ba2bbc4450b5515be90991f70a7a134c4f282508693036406383488ad3171c8a5452b81ba4e2a28fc26b152d13f60808348898301a40378eda84431bfc2f68d17044110660128a37144a2974160893f0b9210645124495a342017c12c8357092d113e52790450e22409a218c431089d114e12e8d74867f0cfc8d0415d882210040ae8938882f02c46dc43578c260c463b78357082e00e20aec15d062226f413e444d8db2185412b8636884720f425c44219c4e463c70b43118ede0c42204c5cd094250821f9c60b1bcd0fbe1f885a087771b7424a83958c220de21bac6c30cc21b9c1ba43038d060c0a1bacf65261d0d661ff84b886ab1bfc41190c0867f1db43d9878d02ce38ca19cd19d066f164c00943259b9242aa188c359144d0bd63668431093e0fba177c76122550aa6376912a854f1b0428f423b8eca1b9c11d42638af21d7c21185df22f508ee2ef912a83cf37f41bc810327622abc103801883331d4489440af8b8e16fc2ba8ae281570ffc03cc067093e114a03bc2e109c90036027800d01660a9c2ea821f00761e4c03e809f0936127c05583371aba35b403c826f00ed02ae03e849f0936027c05985d516d64ac4154807984aa09bc0f3400d801a087c0cc400d843e00ec1b282a70d9a013c2ea87930c3602ac006912f128e04d41aa8311015e3324131823b107213941988717277620f425680788157087c027803b054e0d943b986cd0baa1e4c30d922905ea44bc4a3813505de0d541888cc904c608ec19886fd0df61c5c055899b01be078410383250b1229cc67c43258f260dd2057c5d5015e3e4217ac5d5015e3e32153c21f00761b343c9804f0ee606ba121c49f0071078e05986cd0baa01c42b48b6b22fa078c15482ab02260d2495188b30981087e027861b0399086624f83ff0c2e4c5a0e6c1350732087c9d9936522fa36320d8c6cd093629a20ced0832361043680e807c809f0434419819d009e00ec3c98773021a1ee48a085bd089a24c43ab8777120e22e445481cd0362285c66386c112ed06c60ce804f0ee604343dc803b0f2645042de81b1039b0434027839512e906c6027810d0eae1ddc486886d21aa2fcc4138c46833b1dcc027810d0eae1ddc486886d00761ee419f85bd03620674027803b0ee604343dc833f0b7a06c41dd87570c360e9c38e41b1821a013c1a0857c833b229453a882714f90436086804f033319c486a410d839a1d5c3bb890d10da241c45c88a9009e066408681b1142e06720d8c04f142e06c20e6c7570eee24344368907117222a40278199021a) (q (ReplayFast.packedGroup 6 0x3aec9ea85f482ff018483b802f20e2012429992430f6a085c75e94090fa647dc909895f20e618042ac90171f76080c0fb8223039e3fa2030d079008f17e483b402f808e018483b802f20e6112c62685391f76058407d4047827a01840bc901702ce3eec0f6817d1d7a03ac2ca802f20e60e1c26384e10a7a41e4023817f07c20f8c1ef896920ea165c6db81e712c6081c43d85f5113e138c2788e5920f9011e83984c701d616540e28c57050218bc82493ef0fa61f5494091f710f649941389075095a08f47a680471fd109c61eb864f27c61244374869104e10a0683d87130e1a41ac8ba907c838b1b4433f90e712a61ecc271888480c301840be81c51d7909060bc9016838b0184299802f20e6071480b84e1077507160bc80618a6600bc839907700c23af477e91590c02405c0248241038901860308049011909c637f907c805f018409e88ef05023fa4017803302223eec1ee88e1087a457445e89170a8241d429980dd098641e40fb859d1006360c24982b5212500be017806104e223ba017c06107ba00bc01692f4850304f403088ef0226026c138c3dd12fa22ac1b04241839e004c785421780921a6205ecefd017a456480b81f7076a3fa20fcc6010bf2405c83c84df229107167f4816103ee3eea0d5d07307a21f1483a410188b205f475e40ffa8120f449a487d481f314e494f892281ef0bf4a2540e181d2285405340ad82da3eea054c4cb099241f44ce90788093012483c80a90bfa405a054c0ad0196031c06488d902023d3483580a9056e0af48348241055902a607b87e3018e032406588d91e9a03f475e803d01c202a207bc0c70192032c46c8f4d01fa148475e40f18b2e287205ec53909c101265578533017a41c40248ebd28121f4c8fb921310f6257c839854b0ab241dc7dd81f71fd2502c7c98601202e039e1da85970b5e287483a404981fa012480b90730a96070a024c0bd20e203dc7a680490a66257c4448d8324ca03c205ec53301ce02fc05e84cb098e41f483981511b62156483b8fbb070203e413880ff01fa11b41e18a3281f341ec056873f0e9609c407080cb018e03240618ebd0c02405c46c891b1e9a41ac4e9803d0e2635a442e810b056e0af47f4885920d1039e29980ad0e921cfc3a58271019603240618df701f23d340d5901701fa246c75e906b05ee07140fa81f91fd23eec2ac907312461f4c8fb934720ea195c07341c59d7a01a4048827101c2225430f41ab8a6609c407081ef03563af407f906b05ee180483b854b0a9e41cc0088fba81f303dc07c8ebd202e06ae0e181a18a96178483940ad815a41dc0d08f4d01f203ea0d0c1a120e2030c065832d0192071480b891b20d606ac75e80ad20ee09c449185010fa61f7415b82c9057a21ec423904920d223a46e9907d0d221aac9f490748343030c065832d0192071480b891b20d606ac75e80ad20ee09c449185010fba0adc16482bd108e412483488e900c633246e9907d0c5e1aac0d084c520e9071605681c38c0241da0d5c0ad20ee03f407dc601202d03c607b8f4d01fa405c72e8f9301c2031c05380f1036606dc2cb81ab1fd102b62de80ad1e9a0a0483984c7065a09c406580c70192030c6fb8ebd01f6405c48d906b0342039c0e29071038641d475d85f30a66165c5dd41c5848e030c06580c9202e246c83584c70342194c01e856b0bae09c407083cf038a248410b87e30fd24924440884712be045c1fd93fd09e21d94275912d1c55085e06180cb0192246c83580e1116a0c842bb88a324923aec299895e838b00f43ea87dd24ca20d442388b5014e0fec27882cd0ad1039e835904906664c3407341c387be11d4031862f23661eac20d8ebb109e153c2a3835c81f73d3475e803d0a4217843f18899042e165c078c0e1018e3974053896308ad035e49187d5106a1f4c8fb803d098e359c6c5895f1cba13c414781c3038a1b0c06b40ad850241cc196827101c203dc07d8ebd20d6150c838805d01e20ccc03f8999007e41ec7c984750a4a02b418040f1850241cc263827101c21f4c3ee884701e213c22f0c5330a9e13847dd40f1865a0a0407c854320e2405c07d906b20e6131c03782710e2641ec23a80f08bb312b483a40f1876e03c41e189f08a8703e480b80fb20d603dc75e9073098e01bc13880e101960324021807f0fa61f74940887b108e150c385871120fa1c0c34881ef243e4fa483486ab20e9150e8fb895f0a6603e480b80fb20d6131c037827101c24e9483a823d1fd2024c0784281865a36c4838854320f60a047a680f701f603e475e89d320d6405c6d3871327b61f6a140c0cb065a150c83d854b04e20384140906b01fe3af43a6855120fa4f3c83a944527491546265870685030cb46d890710a8641ec2a583150e263e0c2388ebd13a60a049e790748a87152c2378f82865b032c06380c91bee41e426485fd0bf2405c83b80fd11b2040475e8f4d20d60cb483981a108de10fc23785511459068613880e120f606842a1432da0f2176483a80c70192032c2fe901711b23d3404880fd1d7a01a4080906b04e20cb415b82c9057a412483488d720fa1794353432d818e032406585fd202e23647a680fd1d7a00f4034810120d617e483b84c904e2038445a87e30fd2492494088470a86248419984f10e160c6c19685e112be41c431784750d11) (ReplayFast.packedGroup 6 0x11dc0e1901680cb021403280a99d7a003c7c98045020e3eec0848fe90142233c230907702da2f0c6cd4065856e02840248065271e0b0a053c169202d01160078f9301d201145664015801e3e4c02290711ace384c75e87e30ff6005422a80a6802b41c470987e30ff6359c75e800f1f26011400a80a7a0ee048c0078f93020e18c200ace130fc61fec0748519123e00542ad408581d2003c7c98045014e41dc042907108aa1464709855b0fc600540924085814e41dc385800f1f26011407383dd010a41d426280e1088617e445e9078810b039c0428049015200be0078f93008a00ba073c0a720ee1c2c0078f93008a41cc22584c701c1029e074800f1f26011407380a70a66060c80b81711f76280c87f40a781ce03a40078f93008a052c83980a70fbe21ec0bf818305f105fe23887c520ea41c450e85970bda41e42fe81798306405a0a5c70b001e3e4c02284c7029641c422280e08297039c024847712d5039e0078f93008a3af4073802e820311a43e240e79d7a359c83880e908860e1c6d8907923be1f8c91393870173003c7c985330aa650447dd40659d7a41248358bb5271100f6299809f0092024405c844308d211dc23a90731d7a130483d80ef1246131c3e991f7085a034c08084dd1f76153c83c803d202e019421d40b98a66003c7c980b9010a16b42a990791f7607ec4a8880322b249943ec89231d7a060c0a540b98172039c75e40b9817200f40bc9016807b003c7c981bf007905e62999073020202b2032c2f100c9040677e9159001e502c7c940e7895a3d3407480b920e6131c29980e720ee04040b480fa820314cc839800f00923eec2b0818d049e0bc43c040e7801e3e4c0c18171202e3eec72e81ed01ce1f7a05cc53320e6003c7c9844b070e41dc25681831e9a405c0b88e5d1f761f8c91390fe810b110c0248085020202e2042c443009241e40bc896b010905e622187c50a66136402484ad1e9a03a426481791f7625ac02041798122003c7c98049020e07ec8de895105e2200c2b892650297397480b40859d7a110c3e28533001e3e4c01f8fe9095a01047a680e91f7606ec04280a68203110c2d6846120ed03e671a87bd0e1103c621c84df20f248943af40d783063af205fc4df0bed02f675e94090faa1fe47414043808612ea05cc96b1d7902a67788ebc80833af423083870aa641da017c92301c628ea007c00f20ee180480b8161008241c40079077005e110c7dd80a90132027c0128f4d20ea41ec23c846b1d7a03e483940a99f76003c83b80d720f20104838802f088602a48398539017211e475e80bd1dfa165c8ac81f71fd216bc08040b99f76003c83b80a9005e18044259016815300bc0209071001e41dc30090170152035c83c84df01e214cc75d40a9888602fc05c84cb098e131427480a920fa41cc83a906b08d611b483d89d31d7a26643ea87db24ca217c23e832f03b63d32080cbbb20e903c606b907904060104838802f009211ac23684df20f63af401280ef01be0bc48678d8f1fd1039e8fb9213085200540a5403d81e600f46a740d7801e011a020c00f20ee010402cc5f920f10106020901702ea0162042cda903ed01660078041202e05847dd8ebd28121f4c909887b01ce3fa40fb8533038901060e1800f805e110c2b5858902f205f40b390171d7a3eec020907308d211bc838907b28121f4c3ed887b10be17f483c804b1fd2003c83589d30c85012e26f823d040e41d407885ee801f50243ea88350fa6484c012804320e607b403480f31bea024c08581f70fe21da4025800f112a132c262907d20ea36041f2836f00b21efc112803900be2584824405987a60f5447c404ba8121f4c90987f1008601241d282fd250606cc0db8f4d05ba0162020c179202e059c7dd81ed02fa3af403480f3005e162422184c709c214f483c80d708ea04047f4809300121f8c92682f720d601046af8f4c808305f475e806902f2405c0b38fbb03da03cc017858909c214f483c80d708ea04047f48093098e110c004924d05e2042c83d83f10a7614fc2c9856b027a37d46fb804b0caa1f4c8fb92130fe2021482480410bb2009c1eb93e310c218ec1a787370f964ea45a94085826a4bca025c289096a012a004d07b083a3af46fb92492502248c03f80851e9a00244e98289117e12d4069830b0095040683d8ebd005e110c11e820720ea04049408923010a3d344e9828903aa4bca080c0250092228c32782f101be138c2a8907c81af059c7dd8179202e05f475e84e10a7a41e4263841d01e600bc2c4856b088601246fa90710902010ca0483cf1b46194c3e987d50fba4a049099265108e035c7a681011fd207540eb823d06da0162080c4e10a7614fc0f6806901e6024c08587f10f7e0d3c3078d97100900be0bf8241020205fc0b38fbb0342162c626802f20e214cc0e783cf0355073e0bf853302fa3af40179071008603ac03f87d310f6073c83987c520ea085c95c84cf12b1085e8398f8520f1073e0bf817d1d7a00bc838804301d601fc3e9887b034215bc83c89690b2e17344b1928f20ea08f424e8fe91056024c0858225067906860bf813d0b2a05e40be90171d7a0684172410182fe00bc080907082ff04f40bf9077199e004c13a814e82ff00bc838804900c205fc34c81c58bda165c75e94090fa621ec50e907509b6))) (q (ReplayFast.packedGroup 6 0x41d40078f93007e03bc03f87d30faa499443d84cd0aea14d483c8533008641c4024820104460f5c0a9919d00963d3402e918112c6124411385970d220882025c009202e00541009073000641d40078f931a263fa49f38962808f002480b816d002900f60049017002a05b401e8533001e012c00f80470291012e2998009202e0054100804702be00cc01680351a11011e00791a0807b002480b8169002b41cc00490171f76005401e8539030641da01ec0151f76000c83a9073007a4d1c00490170306112c83b403d801e3e4c4469159281500567dd9073000641d40078f931d7a00fc01e8387002a4d1a01ecebd1f7641cc299853d20f20e1c00490170406003c7c9803f000641d483983d7099a03bc03f87d30fba47dc43d884727c6258c248803d09e1010e00490170406000c83a84cd281203bc3e987dd1b4621ec42393e9143a4e9401ec6df0b2e4ca483e4015911a22448ac87dd016e2542004c5fd0012070a008c06908b603ac9078042801341e40088009002a011c1c3883d1e9900560078f9320f2005475e803f01d601fc3ee88470fa603040089073008e3d3402b8fbb03da00f40254057a0f2011c7a6801120e6003c7c980151d7a00fc075807f0fa61f74423820903de012e04c800320ea13341eb91f7085601bc04b8049112a0bc406f84e320fa1ba42784015802a0024024896a808f003c02b8f92802b000c83a801120e613341eb801520e2011c45087d5009610ac0378097281203cc9d28ebd0c7a1c2c17886e91c7a41f2025c015000641d4008907307ae133444480479b06000c83a86fb091d00666c1804a802b0044839800320ea003c00c8f9280130044839800320ea003c7c984430012005400cc5330a9e4d1c0238fba8013110c0019075002241cc1eb84cd00de003c7c9804908ee11d475e907b01e600fc03f80090fa620448fb842b01a607bc90f9069003200f6103803c802b41c400190750022005423d8ebd28121f4c43d804b8df6287200ad071000641d4079844320e641ec00a8fe9040e01042bb88a3114249246c18117143a034c2cb93288083009402487130e1a41ac4ed907c802b000c83a80f3001e3e4c02683d7099a01bc04b8109036a00547a6804b1a9a1544020906b20fa412418593930c3a21f497c8d7d0f761a44834822505ba0aba025c1b50212013416c4041800641d402485771a9a1544385906b20fa0c2c1718344802308340078f931b62152c838801108e23af4a0487d3018221ec025803d8c463fa2008c54b09be10e40118010804329242f64011801e012404685230311000e0078f93007a405c00180571e99000e01e901705ca000c839803d202e01040078f930b5a152c008844308e23fa475e86fb026100462a58207017d000e01e9017001e3e4c001907100223fa4049810903d606d402c806b00920bc418282fd05ee41f483586ab05ba0084157406b801e00f400884af03c1019635586e280b3131c03780f3009a0532008c06500b2000c8388445098e00f480b80f30082027c024820701be0bc411e85330a9e3eec0f6801080cb00f41794059807a405c26d82e4808f456c87f403d807a011c9e79072808f010405684c7008200f4028800320e2011c75e94090fa6484c94080ef00d201241289079047a093c7f482f1012607cc9264051801e3e4c08380ac808f060c020403d800641c4020803d0fa6502406b403d8a66000c838804123ee484c4af90730a9602e483c40038082003c7c984ad1e9a00f40809073002a03a40df81bb202e3fa40c18ebd070e000c3e9816d1f7615bc2ae9078808301840078f9300823d3483b84ad20e2011c75e94090faa20d42239073031e15640e2404780823d34256907120ee003c7c9804720e6111c43e91f726aa18040538fba808f01047a68051016202cc0078f9320ee12b48388519009a115429884b1008e3fa408483e500b24124032891f15a21ffc239883b20f618741fe4065a0e241dc22a8093001e3e4c0da901702d23eec03581f300ca11cc6da92ed20d61a9c83e4065801e3e4c824907720e21464298907b0c72187462f405980823d3402880b3001e3e4c83b84ad20e2146429880471fd20124979838920d641ec3898059036a405c12782031b2627a41138b491a21016683580411e9a41ec38980510166003c7c99077095a41c428c85310092070c56f9017044e27a41274051801e3e4c83b80411e9a12b48388519009a11540238fe90212012402880b50366247c3ff883b07fa186c6c6800f00823d34256907100923e4c0238fe90212014405a81b320ee247c02684550a321ffc41d83f9079a027c09f4051801e3e4c83b80510179011e83b80411e9a011c83c85af176e074407d4041801e3e4c020901700af06fc00a404580923bc2020d077001e3e4c00a81bb1fd201642d784db22ad00be94f807e802b003c7c98085002a01140848fe90136015c03180651d7a00bc835804120f6274c231871313522a1c5a282b71b1a10043a14041805e41ac0328ebd002a015c031800f1f2601140838fbb0c5e010446782b7057a160a020c443070e01049c3402f80ca003c7c98045020e3eec00a808501520adc0178443070e01041ee926f087100be032802f1d79019600a805700c6003c0708f9280af003c7c9801500ca015c070c045020e3eec024808d02d2) (q (ReplayFast.packedGroup 6 0xa4c01386c5109904fe0d9804f0d8a04fc1d18293048e050c426413f836604fa0a1c933004d04fe1d186c5009e0a4c2e3865882631904866409f813a027c06780d114d9049e04f824280eb1e9474582e880930e6c3da879100921a14009404982921914123813f0f6a050c03a879100261a0c8ce879d2486049c0248b56824f05243228247027e1ed40a180750f22004c341919d0f3a049c392813100922d320a5c3ff05e905263228247027e1ed40a180750f22004c34181270f1a1cf4921919d184a04c48d68c1a82871c940a18127026231920a1c13f0f6a490c8ce8c270f3a0124595413f827e1ed43c6873d002646b4630413f8f6a490c6368127026336fc45488c30b8a15b42ef8e490c05049e3da878d0e7e4b12057c56d21b5016609380590ee600a45d788f7199e1ce4057803b0c3228fc35b813704c24dbc007942d01c20a8a057ceab050602fc56d8247120e0e8c466936f130a1adc51f4059815e00a402c86b7024e2ebc5378a3e80b3049c0578029175e01649b74127827a1c94471803a81833aac01d40af818202bc013856b072503060609229004d03062bf80c0824b2c7c62b83212635048e12e8360823f3f7486e81651f51045e3a88902821706c409b4109865203da010c4a1004237f2082c75b0eea243c4458905124a3e846d68dbd03de1bdc37a9370820300a496640ff892a0d8207dc6d706e103de34886b481e71d6c2f440e3873e038a078d27310b503be2e081b881b71b3c06d40e78ce2377a071c6c31bb1038613084b281bf1b4c2af40d78f6624c2069ceab001903062ba8c4c817f0a4c96640bd87220cfa05cc777120e243442887cf05a2050c43f40b7882617444478c0e815b1e7402440a9873a4eca053c39d11cd02361ce83c481131b9c32e91ea810b1844960407f881e19aa035c6830b75018633f899280bb017426784d721f1017687b84d12201016635f884c80af1cec3fb40558c2618da029d0072062426485384ed1ed1014614389b8801312ac12c80091272014c455404d87e219aa025c4f704f101261358002808f1db497840458eb2145c3264043867e1db422980430d121e3a021d1a106a21db452f4041865219b43608fd1107e00f61328296805f0e6c016c79d0005006628182fe802f18443f64015895600240cf8495002a000c1b580090a66026c04e808f0132027c0128f691dc6426486c900701c60bec0ad80171f9a43940f9810b14c5005ea0c942e802b12ac0048e752456033c0cf8494801316ec00481370032005404e8099002e1b641764017804a026404e9253002e263a00ac009002a00b4208840102f60b2a016c009002a05ec15c40158012005495a8634802b16ec0048137005a322401780191ce211b437f8014805b0024044802d280a057413f402d8c6a18541ab827e8033002442a844908da104423b874912f2006466989ac8033002442a8477089211b44bc86d1026e16ec04e8099004a0bb44c7816f07b1002600285bb005a00642008009115500662dd8019000a00b612e827510b627b200cc00900aa1bf2004c40b0011003e1cc800e802b4de438f400980120154007c035005a00cc4cf40098b120e3c0aa850d001e158c0048435122600d400a86d11c3622143a487a906be047c46d889c802b097448986ff0a1a00b401985bb06be14b400a8c8910460e641a187ef06aa42ec8578f990a3234443308b52802b0e6401d400f8e7650a2004c9130a1a00142dd817b02aa466c51a89790e7e255470e86ff07320d0c01d8c890fde208c3778354800700bc75e80190886003c7c9803f002a010c83880ef00fe1f74423800320ea1314235907b007a41dc004901709e217e483c82030081010e01e90770032110c0078f93005e3af401f800320ea146407f403d8032110c0078f93005e3af401f80150012405c0019075012e11bc234907b20e203bca0483d1084a1f4c3ee861d10f6211c82493e9143a4e946a686910b2e19b483582db22ce41e42ee80f6803300bc75e803d20e211640219079003200f4838802f1d7a005402280b922b21f64a0440458032003c01e8f9320e241dc28c802f031e05540ac800320ea010c83c84cf07a23af401f8009202e0fe443e883b10f61f7424784151246165c7f482671e99010e00c802f002a003c2ac854b031d00660019075007a41c40178ebd28121f4c3ea887b003228742ed9078807b00541ee803d0a6603c201ec043005e005401e815120fa003c02290770bf241e42ac818e808b00bc75e80ef000641d40348015012e36c42a990791f7602e40fd92271b2d010e00a803d02a241f41ee802f1d7a002480b800320ea10e462684df08c241e483b805102da3eec0fd8305238d00f683d802f1d7a00542318c4d007a3eec5f6855300c100f60178ebd20f6118c0078f93007e03bc03f87d3242600540a2895103f641e46d8818e805f0054022802f20ee00540019075001e3e4c838804d07a2115428c83f91df621f4441859710f620dc9f48691007a11cc83d80290b0214cc0fc403d8006108a017c00902f1005601e801520e6002480b800320ea003c7c981691d7a0e1c01f80ef005d00f6839804720ee0054004901702d23af4228800f1f2600fc100853301de01fc2b687d50ff200f40af8105024d00f6839804720ee00540049017007a05a475e84510006) (ReplayFast.packedGroup 6 0x38c4da8013007a023c4ae81370c221b2c12c8261001e0e64086411d807a01c4706410d933e24e4218410b80e202fc01e40e380e226d401e80b3817e087a038c9b500e2241c45c8093012e278c2d28529139501f63db872a80e326d4038803d043e274401e86b7120e474c04b80950d3e00f410f890710a201f452889870d8600f409b8965048e02ca03ec03d043e01f44c18137120e22e4049809701c616944c040e38c22035e1ca8103061e47f203ec90710a21b0c03e824701c501f601e821f026e2742038c9b5120e233403886c1007a0a4c2cd8247227e275a038c70b120e474c45c8851007a023c049809701ae0e3435b859b048e043403889870f261254085897f0b5201f44c0410d8d86038e059894a81af214404880950b362574123882100e229443c9869d0242166c1a8838d052a023c4c1825501ae192c4ea86170621035e4548dbf0e4a288a059c091012a0b4a038c03d012e02546e780be80cb04dc01ec0b301ae25c4032803d074e2512032c0710742024c0488095063a038c03282d50f32072440e88772609038e109807080cb166443a9304807b035c4f5806502b2024c3b6803d0e160c8c1a1839106a23fec6cd8384807b00f4123867d13d500f603883a100ca024404a803d16560c741678857103a250a01ec9eb0eda01c41d08091012a0e441a890ad05d6275c329803d0d8a181c16b8620807b024404a895d063a0b3c42988410079036e49d85c31395035e0388159136a035c6e68171102d035e0ac89b501ae01c46e6881f0b8e0e8407180650e1604344e8861101b504363a8879e81c7038c06bc9eb01ae278a071c071012e02540598dcd103621bc34f89dc816705644da40719276019603280711d5626ba038c15900ca0e9c503406582b205941c8816500ca024c04b80911ec601c4800406582ca02cc032884f0eda36cc0478093012222ec097839106a219f479a891d1156249a059c9b500ca213c0ae8093012a0e5c7f8407d812e025434f84a1130d01c60ea88ba80cb01f403281d500e222ec4ca406580ca01c40bc899480e30e9c4da406580fa01c404892b30fc2019405982b102da03640d385b114621dac3b6815f279e275c071816f0f5e3dd4797853d08c9038e03881d502d102ce03e807100ca1f8435286ad0166038c08e81d1068e04340bd89d7211e4f3c2c389e3089e1804324417b93ae2384847410da5661a940ec87ad00ca1ab43c187850219047603880650d4a1ab405980e301223df44f1871106863d72071c7e101221ecc3b8872101c6275c156868502de00dc18440b38f5e02ca086c1d103aa06341bc820481671ab4352807100ca01f495980b303b2074407187ad068e17f408689e2816701f4059807100ca02442fc858b1ef502ce03886a502f6019495980910bf217f47bd8f4703a607fc3d68e37023a1e0c3be80b3246a3e947b0417b80e21ab43528065256607640e880e30f5a0d1c05985fd021b113c2fc8783208102ce2ef8a4080fb01c403e806500e201f43f0809301660ac415980dd006e488c4eb93cf021a177c4e2410da0223fb4323900a816701f4038809301221a9435680b31e7a404407183471ffa1c444f140e38f661c9c3b89314816701f435686a500e2038c04980910bfa02cc4f187270ee24c548bf8f3081c71ecc4f180b38bfa038c05985db06f227da071c3790bb62602059c091012a038a03ec07d012a024c7fc8db300e239041a18fef0e22262c502831d165501f604980951fea01c426e83ed00fa1ecc08687050bf20c2c059410d8f661e9c4858093012a0d1c2fc80b39fde3fcc3c18ff70e26278a03ec90b1b66024c04a85fd1fbe12c40ee407180fa01c405984dd021a068424d816c816701c4059817f021a242c0bd8091012a35c404792b1031e39041a4418fa362237c08984fd22f905ee06c830b04f60672086c0b302f604320bfc17b00e202cc048904f031e1dac3b689d7279e1e940d0816f040a05fa0c7c071209e063c0d091c1023a05b43c98a08834305ec059809301223cf43d78f3e831f01c482780b3011e40e46b685d50e02063c13781e4831f1e4c72087011ada02cc04781ff03460b9c01c805f03c505fe4e280910f5e3dd429e8f2e82f705ec1038203057505ee03880b323f208fc8d880330be6020e048809701ba138c26f808313ad05e60488095072e3d4a086c091012a3d643d78f548107367413e8f4e80e31e542e79427016601c404186db09424a8a038c5cf011e0aec0f2823f00e212740bc4083811e1e542e79427021a43bc150817b0b621274041877f060e08dc1e4417b812e02447bb89dd0dc2278a0bcc35f010505c64e588b70126025c2d2416f9ea23df43238f7282db40e483391b082d33384159835306cd05964da815d874e2652071c0e324ae3a120acc9eb02ab0cdc02441518bda225c870414d9c66059c8d041438dae1e4c3f981ae827f49f404f40e7801a286c0a680e7027e0adc0a1839f09fe33420a1c1430019053610f859b0d3a091c090829301ce009c09f86c50eae02fc89289070e6222a431f851d1d562ac2073c2b70c360034073814986a2166c1c693c92351039e09f800d02860e7c0a4835105261b1458e824b2186181447886c5052604fc0a1839f02922c7412590c30c0a039c3bd82b717ba334461f86cd009505267558ad48287)))) (q (q (ReplayFast.packedGroup 6 0x199433d8c10807b1b4438590b9053a020c05a871b01d64424457803c80df04dc1308259008e03c42b5814f0fae270c5074063808e435201fc0470076244c1f8861100ae00ac01f8b1f14f62cdc2e3857f0cc6469c6a48907187622a421b817716620f1c599403f9872310c0238057005619ec9668907115215fc031808f007d018e01d891307e2184454e85c71a9230ec7ec817717fe0f1c600403f8cf604dc023803b085e244c30886d10a26091c776826b0e5a0d7c9838f97211a025c18a8185030e041c4e3803f0dee018a022c0df01b61b4405386110e421b7407c80470e46435401fc0570056011c01f8bfb0ec615fc5ff810f078e447a01fc757122639c412386110da2144c621866516023bb4135882d120a0d7c0229307210e3b1c7cb81fd075a218c399860d0c1e01bc269803f01da0ddc083809081bf036c36880a70e421b7402390d5074e037a07fc6650cf62ec206fc0470eae015c015834101be30445538b7d0afe1f2206fc0470d22199441680571602244443c83a903fa1994015808f01be2dcc3878a9e81bf0d0430d870b1a7e010e2bf821320da4c1483186c701ea25b402140db808e015c3aa40a780ae011c26a405780ae19fc3c34057817a037c02b87b30cfe1b440538d550e41029e33f891307e21ecc05385910882036c07f40a78cfe029a07fc465004e28cc1e5826317e5037e33f87b31c69015e3d980d100ae1c5c068c6810cfe01f435b80250ea901f6009833b00f903261158728816b1ef44b9863881471afc64540238886008a01ec03d1aa1026e01e8104802300f40084091807a47ba031c03d1451017e01e88f480a700f49ae4043807a1fd2018c03d1a8500961c7835106c2009402f91a0804b014c11980470be2008c0218653163e004c346868b247209f491e802b04ba18b431480c90d62316405a92cd122221e45c38025006220c2029c2752342008c02980431d56018c62c813718a2039c5c340638046017c0218047025604f42ca8ccf03221a2c12c823480a7010c02384530d15010e02180530eda0d44315838280a7008c4dd8023002642b409283431c32056400990ad0686008c092835106c2011c3b6802306a2098412c862913b217b495c90a4808f0d441c78361273a014c023838f1436066c1c7835106c604ac029804706e5014e029838f0299014e029838f06a20d8c1c781670701014e3b7876d1d560e3c009800506fe48ac06480d90b2a04f4111818880631a54376930504262b62012cc5300470e3c01280230e5e35d4002803106a20faa018c0911aea001413a8aaf06a20094011836302c605f409e8dd7043500961418025071e00c40a2802306a2018c71f819f11c6048409e81671a761db434584a700a50096018838f06a206b4018815b071e05140118351033e009420388eb0eda0dfc0018363050604840b3869700a60a4c6448ccf0261014e8688ee308a2047a012c01300620e3c229835106c60a0c62781610c5e026c04e8099004a441c0294031871e0e04719876d00460d441b08697000a1532011c0230062056c9c3403187ba397c719402381a20fa40118351006200dc1f280a313aa10fc0658091240e0f9c3b68013071e189c097868b02463b0c06f40d1871e03440a3809081a3067c313814102ba0d44345843d22ba034407f415d9cbe0d443d9919f087a154c1c241418c4e067c0a08689087a45740688159892a19f20a0c68d0c4d04be3b6868c80eb39d403a411d818e4b0c2a291968237042c6e28255133d043628584331fc9042e12d92188207224c2778f9a8203127c02d408d811a04f4726401f803e003a071c5930091036e342916c81af09ac06ac39d005902ce1cc802c812f3efc0b9908c812b12fc09e840f16a20352049c0d924560e02048c20b04ed023e2f186f5105902162e3820f0bca180a041c06d00d20a6a038c03d0a3613ec27c91ee80cb125c09b403d807a019448380bf010625141d38070810700f40328907010901960328819007a023c04186b713a2252c338809104aa096c447813d048e2744466826d07e2117c4eb4091807a4afc048836706a20032048c0b300e2024c0488121028224ec20483a101b6072a041c0e310a201c401e8091012a04dc123810b12e101964df80651172024c04b8dc101ae04044e580b30d9e01c41d9803d0ee6023c250825504b624c428893b11bfa081c3dc8249155e17d416f8083124e1aca080c097012622e46e089cb0166023c2508101021a040c155811b0e96144409c8366823712842e693b1284233cc08d8366821b1d1c3a48cf306cd04062d580b281af019435b803c80cb22e40598093012e038c3088065048e04046e0810d01ae2602086c24710a201c4048809502170e7c167831d129504064288071012202544bd839f059e0c744ab40e393a22144038809112e24a4c4a540b393ba00f403883b3007602cc4728909017d02ce4eb8097012a1a8a03fc6bb101d01c64da8071007a02cc03f8071007a275c580895c80ff00f403880e300fe2cac3ab87770cf619ac2058c5680ff01fc038803d010b2c044eb407f80fe01c401e809712b64b346f88dcb005215fc4ab8085163d038e01e807101c61ddc32e89d681c71d5c01e407f936a14a4038803d020200f4038810b01c626d4009810d023a29644d5911b259a01fc2bd8a2a821b) (q (ReplayFast.packedGroup 6 0x39c43c802f08862a2c4b78b8515f2084c3ab88c507722e2417b83270756029c8f8408f8bb6001a045c00d1d5612a2044c8c5005d020e02780eb180501fe1b580ad191101ee294800680e3007c11a406b84aa4b22030d0c9218a16747ff40498a3e2a2201ec8c108fe028a017c025003100ae2e6800680330064017825f005500be00c80a30ca619ec33a803d165500ae9668905124a0064078809b0d9618440098039000e00ac0258c3a8057006404d80f1259a24144928039000e1adc09b87570d9618443b980a3005e0124595802b0afe243c445804b0bb6326c53f4049848e02e41d38af6805f006404d81370eae091c01780b9074e006435b8b6e807304dc1be8e0a805f4b34488887900321adc09b809b0ee6004c3658611005e00ac01e8697014a001c04192cd074e012c5ba402f874e2fda00cc00d002636aa003c02f0026001c01c80190b0e012461f40398032001c2f680391956177c046839d0b2602bc61d403981c6001e003802f987e006600c8070800f31ec0178039000e2c8c5c691e70dce31d2020c7b700c223fa003c02f000e31e44e6802b0aaa4c4a01cc6b718f500be0e6800680333aac003400f87ea028a003c00f0032038c003800f005e300459980d7196900be0388007805e003c0038339017a0e441a8876d0cfa22ec12381210df23174013803900822bac1098be31c023452020c35100821a4c5ad403999721a4c65a402f807231ca007c00f18f50066007802f014600642bc808d004a01aa00cc08d004a0064035cb4b1832035c67d40198026009403d8013004a01ac00c8ac680d7028c035839d0026001c2e48089074e01fc2a48cab020632d2044c02517dd01fe3d982a7197101ae009802500724df461540398072377401c92730db2003c035807f007e349203fc07f004a01ac02b8b2b1a3e035c616407f807203141ce806b0072003c4a78d2480d700e412e800f000e1c2c03584ab0816194c341853707b633fc64488231a461d4c03f86bb07e623cc14f848d0e2901ae01c825d24e603ec1b0870b073a045201cc00f000e00e4044806b17a62d74692809507b633fc3a98375191101ae0448039000e1a0c201806b175a48dc01385ed0116023c3a98b4b19f633c43308e4a811f023c6368b5506ea2f12047c80f125208ec3728d1c8117009c67e8d151a42347c9ac87530ec20aa2044c013001e022c044808f0276023465d408f8116022401283a711a5022e009802500f5022601c8013001e001c0448b9f197232ec0468c3b0ea60dd465a4089804a01c61d38bee8073003c02b8017005f00940098c2e802f1a043688de90fda102c5b386110fca0a9460a400f80e2003c0128017026e1a043f58b67189d005e01c8c7301ce2e32007c04f18e601c409b826101e200bc070800f002d00be038870b005d01c663c8b2300e200e43ab800725121b0c5c64071925600e4044808b00e22402045c937026e0964130803906ca506405b8026811300e407388dc802f005c01d40398d6e00e40278c7280731adc6398a1b007202fc4838007004e045c013800711c6048455a80bf122221e44838819004a110c3ab8213038e404c4e48b2318ba0ee48f881f501d20c640534039804a0a4c35b80071436009c42686bd007232dc4fc86670506019c24f83ff124e12e2038c70b246e022c190942d01123472017c013004a028c017803d0ca601c403dcb33074e2c4a038c6b7259a244443c8071154630043878b7880e30e9c0038137048e0344966890f11162434421890711521adc5638b9f13ea47d465a8317063e21342bf808f010a09ac15f829900f6097c61d84590a3601c439887350461034698383a71f1500be65c83a7185900661d38aa2800f09cc5918c3f000e31ec19c802f0f9a2fba003c01918e609cc61f80f901ea013c2cd80d118ee1b3c003401984e603e435b825d187e006463d40f9971a03d61d18ab481a302fc48388cd0d2200a4123898518e61adc5c6408b979e2f341168b028073166c12e808b007249f452940398b36097419c8255071a1a7414a8351004a007c01c80d10e760f8c1f4838502c605840b38ead16c503462cd8255052a007c01c808b04ba0e3407282270672166c123838d052a0d4436486ff16c21a1c05f90e51c5a241c4ea88cd0bda0544870866901a1022e35c8007827e166c12a838d0d3a0a5411380f5000e0e040458111066a069207ac5eb078103ae1b5804f1b55037e19d87b71d623db432986dd01bd02ce13580b281bf20b42ed8c7281b728fc3ae40d18dda1b9c69540b582fa060c41e8e06814f178c02940a3804a004c519409b8026009401d409785ee03d402940918aea026a037c4f70bb60fbc0bb40638cee02e201ec6b7002600f201fc0d1007d011e02386c30145011e5ca86bb172501162bd8bbe8087194c2c68a4c807f40ec12e85270c66184c415403d808a1ea402b802b008e1b4430d870b00761d5c09b842f007e018c0378779122221e401e804301074c141098d3e8087011c3ab824701fe1f0c0218003260e06141db901a807b018c023875700ae1b4402287a9007e01bc09b82470076244c3088513085e00ac30d870b007a03fc84687c300871de44888879121e222c01d8691074e0d045be8a89010a023c1348042807b1d5c3bc891110f22434421831d260a0e9c1d583a9007a) (ReplayFast.packedGroup 6 0x1adc471810b05060484095939d04aa106409384e510560b841ac401d8032002c1c7802f002e231401380bf121e222c1498443001a1dcc9ce80db004231ac00e85df19362ada010c59b0d3a1edc509401d801a31ac65e89fb01210066017800b0002029400086cd013e00bc462800b017e24144928907001a1d3c00c8a95004e203c00e80390cdd007600c800b005e231400086cd013e001c0108611003900860068d0100de2bba00ec007005e231401380bf120e22e40008793026e016c24b848918da225c888401980021b3404f802f118a002c05f8905124a241c221800d0e9e00642d180390942173404a87470b66175c81b8bd914aa2bc4681941500422b5c2da40198032023c81b4019800e00bc4628001001a0064308802315e1006600380010d9a027c01788c500161e4c006801d0032122402d802380de340a00cc0070526003403780f31a06019467b400b805e000400580190816040400f8848803b0134580800100962b7c95d8a8e8033002c35b801d00322df41d38ba28033006400586b7003a29f409b82470eae00bc01183a715962ce466292cd0d86241c46290811875008e000804d180a018c61b401d80160134011809d003a4aec1d38c46803b002c35b801d005e04dc026802304d619945808247121a210c14c809d01da2414431886d0eae110c1d38ba7075a0ebc37390372696194439984d306ee14f473b4023803a013400586b7005e005c01192bb00530c74603402397020ca45b8401d809a19940058137048e1adc9838f0900320d040268b01122221e400e92bb155243f4603401d86822e0402487a316e1006604e800b801a36ac0008019003a008c367813f0ee6002a011c00d000e176c81b80df190100760068c7c803300bc026800d118a006433293f515de30c4680802301d5006601788c5004e1d5c006877300322bbc6188bd50a5e34049eb80eb25b601bc03d8d2680330034966802f118a110c026801916f626845528c1b257600840378c3500f6020a00cc04d016603aa000c0370e4a007401b8001009a00a40188019190a321ca168b908053007401b8001009a1adc0148019259a2434436803b008a2e4a01dc02900764aec645403ba59a2434436822d0075006600c8041012d01164098b6e8077204c5fb401d9d5600dc000838d0d3a048409b8259009e1adc01d80bf120e22a4013804d0e9e011c4078989008a2efc70b851d000e13cc07285cd046a0c44089811101260072023cce3048a07a201dc037000201f401783512626005a01bc0010d6e00bc01d80bf120e1d3c06088c5002e009c2548047101d00c635b8001805e231404480010062009c0068029162a2132018c001001a01e2011c52900de001a005c9310f6e0e64085811b006e01c2000c001001a31fa000c001001600ec19d87b70daa00a49668905124a1a3c8c4800680170004005939d0e1600a402c8ab3259a243c445800d18d602142e3800d0bbe1d8c7078c9b0de61bc410889fb0046014a005c00d01122ada000c029259a24144928757056e022402680a706d602ac375925901ee04242f2832b06364b344868843001a0ec44349339105e00c403680690002002c12982988157003464040a780524b344828925001a00ec053800727f21b84578806f0e4a340a053c00d190200ec0068029259a2414492890723a61d5c375925901ee175c2f2832b0dc21aec15b80a709121a7c34d822f139e2862053c6db0b9a4ee475b85b70b6602c43e8806b0a21022675581cd007501e663f86bf171d01be2bd8df1121e222c48388b91152229a026c089001a2c9403c80270d6e29e45908af90af601bc02686bf0d862ca40998b2a80df2c842bd8df1120a249448388b911521adc57c894d00f229e4017839f163a1b5c2ea840b00de2c9c003852900722cac33c8b2880f300340d9807916321adc59240798366009c0068b25164200bc35b857b1e022be43618078813b00bc35b801681371aa4003404d97be01342d34097802e006203cc0171655013e130813680430e844888879121e222c2bd821319360ee426481fd012d0036010804f001a02fc48388cd05260a0c123898500f2277c3334079801a0a4c05f8907119a013c1418247130a238c0908021005e231436d83ff273a062c02c8907115201e40034071926201c43dc40799c2e318a010c04f001a00846dd828300f2199a010c00d273a00bc1ff840d009e231400680a7013a1734250809b251e182401040a791ee199a04ec02f009e00341ff83f1017e241c454800702ee029c24488c5120a249404e86dd14210276017804f001a10341f88351017e241c46682930db61abc35987470c0a1cec04e923d083e1894123836702220e2a053c02f118a001c05f89071172444c50f8666814b1b6c04f82830156199a010c5cd0f260ef428893b103ce00846cd873b01ba11741c5409b85560cc204ac73b0b45013e02780950f6e087c30d8b3a812b013c10f80bf120e2334149809b012a261204dc09b01ce013c10f80bf120e2334149836b0c361dcc2cd8295071a091c9e48cc91c56000c06486872131026e073804f043e1a7409082931d562a643928bc10b924e741608bca812b091c2cd408b8b66001a027c0e7009e20cc045861b172a197c5c28af9259a213448888790bfe4d3a027c08b0e16034c02780bf1222))) (q (ReplayFast.packedGroup 6 0x1dac07e883d0026032c01280ad11c215940b183cb1a7e03342c24015955e000400a80fd018e023441e80171c9e00660128013079634fc0668d290bfa40b200bc0fd002a021c06380c3004a06340af80331b0d0056063817d06c636540098025016a34fa006cdab0cb64352005c39d0003002c00088c50129002e3928000801303648c940018012003402686e1008a1d4c013800b002e0054479880f000201ba00ac00b0096002401b8321002e01a438a4001806e00fc1cc8eab0002011a006c0450012002c01b804b06420034048830d01090036004803f0026005c02d80e9010a12247dc932722e5002e01f80090e161b6c00587530a0a018c017825d01ce166c042807900ea1bfc006804e801700fc03580130016122400a80af14ce006400e82e100ce359200ec03f0026002c244801514ce01ac057801f0971006601f8015015e0024385816b0026025c3a592c8802b007404c803f00d6006400a802b00161224009836d003f0ffc6b2401d802a002c24480e080331b6c12d8416802b0134004870b003a091c12e809116c2002c24580090dc2005436d803f0766005c10e8985101624b446588cd006e0064479871506561ec401c8041032e1ff4126922e803b002c244803f00d61b6c0098009017636e4058801d01f625f404883ff090610742ed87e701090076964803e8033176c8b5400b8012002c02686e1003a00fc00c802b002a01ac0188043006e007c05980210bae022c05c80850ece011c1c682908043005c8e58084803f005c02a808900420bba005c03f003200ac00a806b001202bc00580c1012200dc01180890732007c08d90d727be02da011c09b00f5008602280550102022476b89a50382449a00ec0150071006600a8019004600242ed8fb9110e24bc7f58084803300540188045001200fc00b8019014e015400e834b009900761cc8013015e006e10c811a8033005c40688b7017d00560de803e801300fc02487b7002e014c004801506d2048400c802f0e7202ac01a4019807e004c5bf859b058a0d842aa8091069a00247e98017010a000432d804f00b200ec0418198802b0124029803f00262dfc00a82c50032006c12c8261133d006e01b804900a60054004800100b2012401f8053003614143db802716fe005c19281cd00dd006e00a8009011e000439c4015807e2dfc010803f00262dfc004869d0242007401f87b7002e018c10a80ab00c9002601f8013003e162400d868100120054a09401b807e004c2c48b7f02920b1401e8e15259205ac219801b02c235ba01ec03f16fe052416281cd00de02440098589003e009c00b8247168200f43a587450e7e0d6c47e80850c0e08e4243403d807e004c5bf81cd06c60524162806f0b1235bc0ba803d086a232201ec091004e00fc0098017090a00f403f808480a70e6401fc03f00920114064803900a6005c2cf88f3006e0ca48b9808480d300dc3308084807f005c034803f01221414022805300820324018807d0072203441488b7103a01c41f883f700da0adc03b809d1f720ea41d58a5a80ef00ac050928c80e3005c4048867006e2504042403f8daa00fa034c04b006e01c40298027002e01a43a9804480d3203c43893050192039201fc043007d005e00b806880db2004036401781d62dfc03680eb16fe005c04886bd009a1ae44718283025604e412a812701b64ee403b84bc80d3005c04886c50095005e0758069002e024a034c0690252012402587f30d7e013200bc40b002e1a045ed40eb80d20122074c0c100b501a635c80690d821aec048804d01d2039e073800a8137175c2ed809a81d31b0c025400b84ba174c005882a81cf1844226825706f50396109803881c7179c63640e18db600ac25e40a18142027206fc02b018212da06dc5d50056014c01c85d1008a084c036880108424e7404040c99d5601b205fcfb9008902de05b80bf0191028e23380a281af116405140d38ce6028a068c573014503362bc80a2800f16dc00340c98b72001a060c4a1000d02fe25280068173127400340b78a1e001a059c509000d029e2b680a680d70d4c035409d8b8e0272057c6cf027d02b62fa92670be502ae2e285ca814f1e5c07740a58ea216fa04fc0bd0e3902761d09012812f185c0a5407b83e20212018c027118a004c012807b074e171c0184095804a01b2049c025002601b203fc65307e2159a000c00100fd02460008c82811f00043a040898002440a042c0011911020e00085a081030004403407d80021a8203dc001159d01e6000849880e30004251406f80020202036c0010ea901a600080cc80cb00045224063800228ba02cc001185101560008c7080a70004624404f8002308a026c0011919012e0008b9680930004647404780022fe2022c00118cd010e00089ec808300044f3403b80022e0a01cc001157d00de0008b2c806b00045ac403180022aaa017c00116a5008e0008ae0801b09ac701400b8dae101402a400180021adc005800d1d5600bc6d540018002008c0068bf10002002c00683a7039a3102000c00b00021dcca0c861100621fcc09b81b1091217541b280430232139c9668007120e22e412c874304de0efc0f081950b4900c6000800b0ee6050a017c1cd0015008e755800a803b096440a8019806a03845a0400b805e0064462800b000200343b9838f003a) (q (ReplayFast.packedGroup 4 0x560008057018a1a0c1a180138f3a274a005c001011a0f2c006805721aa002c0628d630d06164c1a184650f3a15b4001828d21b9003e006812d0002003402b90d50686155c0098ed0801b2fcc000800d002a1a243d98549000200346d590d5011a11943b280d10326181c06980270796003c27a851b115a219c435886d0c4a028c143858e802b000486a8dab001a034c04682290796064c00790d1270e432a006c0011b564354006868517e60064232802d04d6265c00a801b0bae17ec086811b0aae21cc00b401b83e22fda00ac00117e64354016826b132e1e742c38685002a0d0c9e180730866046a00ac00117e64354016826b132e1e742c386850626428c239801500e6155c00d86fe803300040068bf30d0a4354299808d0b260f2c2b680191cea000c135801d0626428c2398479002a01cc2ab86ff0d9e177c86d86fb01bd00760008593069214ac9e185f519290066000808d079615b42c9800d17e61a1486a93b320aa035469f828504d6006485188c72059003600082c708ca00340468593079615b486e401984262f9a006c00d17e5005e1868c06802b0c84014401386420c74623400b8016000441e8013015204d40c0820b023a077a009c013041624f2009c001011a20f406380fd002a162c2a487a90a0e006400080c70a0e) (ReplayFast.packedGroup 3 0x20e7400081550002000c1a8876d070a002c05e8383004a0dac91e815b1d5602340ab859302a606a4013809f0cfa1e9c3d087a9048e001491c8233245617c445d80cf01ba0bc44f48009027220ac8a2933f0e32209448e84c1000e182c030800d001e004c00a80112146017c8164011802215f200ad0cd002240aa009c42700b9003e6378c6b151a0292006cc6d01c6145486d856d1a0d002e00083030049000e000800b001e003402b90d517e6000c93a83432786046c12e932501aa0f740284003a1aa00340058015001e004c3ce8003176a0a2c31780d7213d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41740 : (runProg 6 (evenMask 217) (s41740,get4 s41740 0) p41740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h102 h104 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R Z7356 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R Z4452 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5435,Z1741,Z1741⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6440,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩⟩,⟨⟨Z164,Z3635,Z7612,Z164⟩,⟨(R (R Z968 u84 84) u115 115),(R Z4912 u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R Z1867 u104 104),(R (R Z5574 u29 29) u93 93),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2704,Z6758,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z368 71),Z3840,Z7831,(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5064 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2112 121),(R Z5774 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2873 u115 115) u127 127),Z6873,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4223,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1388 u95 95),Z5219,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2266 u12 12),Z6112,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3105,Z7046,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3469,Z7437,(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z4566,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1770,Z5470,Z1770,Z1770⟩,⟨Z2582,Z6524,Z2582,Z2582⟩⟩,⟨⟨Z247,Z3690,(R Z7690 u28 28),Z247⟩,⟨(R Z1044 u29 29),Z4956,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1905 102),Z5609,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2744 u61 61),Z6782,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,⟨Z1195,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1195,Z1195⟩,⟨Z2164,Z5832,Z2164,Z2164⟩,⟨(R Z2925 u104 104),Z6894,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z625 u29 29),Z4345,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 Z1516 62),Z5241,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2316 u61 61),(R Z6196 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3195 126),Z7145,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,Z7485,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4611,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u115 115),(R (R Z5515 u29 29) u93 93),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2623,Z6664,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7732,(R u7 Z317 7)⟩,⟨Z1081,Z4979,Z1081,Z1081⟩,⟨(R (R u102 Z1976 102) u104 104),Z5640,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u62 Z2783 62),Z6812,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4102 u115 115),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1229 u84 84),(R (R Z5133 u84 84) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,Z5930,Z2210,Z2210⟩,⟨(R u121 Z2958 121),(R Z6936 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z664,(R (R Z4384 u29 29) u93 93),Z664,Z664⟩,⟨Z1652,Z5274,Z1652,Z1652⟩,⟨(R u62 Z2354 62),Z6280,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,Z7548,(R u65 Z70 65)⟩,⟨(R u90 Z910 90),(R Z4696 u115 115),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u40 Z1836 40),(R (R (R Z5546 u29 29) u93 93) u115 115),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2673,Z6728,Z2673,Z2673⟩⟩,⟨⟨Z334,Z3801,(R Z7766 u28 28),Z334⟩,⟨Z1108,Z5019,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5683,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2827 63),(R Z6845 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4170 u84 84) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5180 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6991,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4409 u29 29) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z5307,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2408 48),Z6352,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3373,(R Z7297 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R Z7361 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4464,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1749 102),Z5444,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u76 Z182 76),Z3644,Z7622,(R u76 Z182 76)⟩,⟨Z974,Z4922,Z974,Z974⟩,⟨Z1871,(R (R (R Z5579 u29 29) u93 93) u115 115),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u115 115),Z6763,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7851,(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5070 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5780 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6881,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4240,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1392 u95 95),(R (R Z5225 u29 29) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u76 Z2277 76),Z6128,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3118 u122 122),Z7064,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3479,Z7443,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4578,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨Z2590,(R Z6553 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R Z270 u38 38),Z3708,(R Z7696 u28 28),(R Z270 u38 38)⟩,⟨Z1053,Z4963,Z1053,Z1053⟩,⟨(R u102 Z1955 102),Z5615,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2758,Z6787,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z467 76),Z3882,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1200,(R (R (R Z5111 u29 29) u84 84) u93 93),Z1200,Z1200⟩,⟨(R Z2183 u122 122),(R Z5855 u115 115),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2929 u104 104),Z6899,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R Z646 u93 93),Z4358,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5245,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2321 u61 61),Z6224,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3202 126),Z7168,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7491 u28 28),(R u1 Z42 1)⟩,⟨Z868,Z4636,Z868,Z868⟩,⟨Z1822,(R (R Z5519 u29 29) u93 93),Z1822,Z1822⟩,⟨Z2633,Z6700,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z321 71),Z3763,(R Z7745 u28 28),(R u71 Z321 71)⟩,⟨Z1088,Z4985,Z1088,Z1088⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5647,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z2800 126),Z6817,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1233 u84 84),(R Z5148 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2217,Z5964,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z6952,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z676,(R (R Z4389 u29 29) u93 93),Z676,Z676⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5280 u115 115),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u62 Z2367 62),Z6296,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z7253 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z4704 u115 115),Z924,Z924⟩,⟨Z1846,(R (R Z5551 u29 29) u93 93),Z1846,Z1846⟩,⟨Z2677,Z6740,Z2677,Z2677⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3817,Z7800,(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1124 u94 94),(R Z5031 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5698 u115 115),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2832,Z6857,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z577 76),(R Z4180 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5185 u84 84) u115 115),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨(R u57 Z3034 57),(R Z6999 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,(R (R Z4414 u29 29) u93 93),Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z5419 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,Z6380,Z2438,Z2438⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,Z7396,(R u1 Z14 1)⟩,⟨(R u48 Z773 48),Z4490,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1754,(R Z5449 u115 115),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z6480,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,Z7631,(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,Z4928,Z982,Z982⟩,⟨(R Z1894 u38 38),Z5588,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2719,Z6771,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z3864,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5092 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5786,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u40 Z2888 40),Z6885,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4313 u29 29) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u90 Z1424 90),(R (R (R Z5230 u29 29) u93 93) u115 115),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2284 76),Z6160,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3123 u122 122),Z7088,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7451 u28 28),(R u65 Z30 65)⟩,⟨Z833,Z4590,Z833,Z833⟩,⟨Z1792,(R Z5494 u115 115),Z1792,Z1792⟩,⟨(R Z2607 u122 122),(R Z6568 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u102 Z292 102),Z3716,Z7714,(R u102 Z292 102)⟩,⟨(R Z1073 u93 93),(R (R Z4969 u29 29) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1960 102),Z5622,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2767,Z6792,Z2767,Z2767⟩⟩,⟨⟨Z473,(R Z3903 u84 84),Z473,Z473⟩,⟨Z1206,(R Z5118 u84 84),Z1206,Z1206⟩,⟨(R Z2188 u122 122),(R Z5863 u115 115),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2945 57),Z6917,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4364,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 (R Z1574 u29 29) 31),(R Z5253 u115 115),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨Z2339,Z6240,Z2339,Z2339⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7195,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7520,(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4679,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1827,(R (R Z5526 u29 29) u93 93),Z1827,Z1827⟩,⟨Z2638,Z6712,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z326 71),Z3780,(R Z7752 u28 28),(R u71 Z326 71)⟩,⟨Z1098,Z4992,Z1098,Z1098⟩,⟨(R u7 Z1993 7),Z5664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),(R Z6829 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z519,(R Z4142 u84 84),Z519,Z519⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5154 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2223,Z5980,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6968,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4399 u29 29) u93 93),Z680,Z680⟩,⟨(R u1 Z1666 1),Z5289,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6312 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3615,(R Z7589 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z4722,Z938,Z938⟩,⟨Z1853,(R (R Z5557 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2681,Z6746,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z342 7),Z3825,Z7813,(R u7 Z342 7)⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5753,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u63 Z2839 63),Z6863,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4199 u29 29) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨Z2245,Z6056,Z2245,Z2245⟩,⟨(R (R Z3069 u115 115) u127 127),Z7018,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4423,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5425 u29 29) u93 93),Z1712,Z1712⟩,⟨(R (R Z2450 u112 112) u127 127),Z6404,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3386,(R Z7333 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7416,(R u1 Z18 1)⟩,⟨Z787,Z4502,Z787,Z787⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z6496 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R Z7650 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),Z4934,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1899 102),(R Z5593 u115 115),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2738,Z6777,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,(R Z5099 u84 84),Z1187,Z1187⟩,⟨Z2151,Z5805,Z2151,Z2151⟩,⟨Z2911,Z6889,Z2911,Z2911⟩⟩,⟨⟨Z606,Z4319,Z606,Z606⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5235,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2304,Z6180,Z2304,Z2304⟩,⟨(R u62 Z3191 62),Z7127,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z7471,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4602 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R (R Z5509 u29 29) u93 93),Z1813,Z1813⟩,⟨(R Z2612 u122 122),Z6632,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,Z7728,(R u7 Z306 7)⟩,⟨Z1077,(R (R (R Z4974 u29 29) u93 93) u115 115),Z1077,Z1077⟩,⟨(R (R u102 Z1972 102) u104 104),Z5629,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2772,Z6806,Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4066 u29 29) u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1217,(R Z5124 u84 84),Z1217,Z1217⟩,⟨Z2198,Z5898,Z2198,Z2198⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z655,(R (R Z4374 u29 29) u93 93),Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),Z5269,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2346,(R Z6256 u28 28),Z2346,Z2346⟩,⟨(R (R Z3315 u112 112) u127 127),Z7208,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R Z7529 u28 28),(R u65 Z66 65)⟩,⟨(R u90 Z899 90),Z4683,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u40 Z1831 40),(R (R Z5530 u29 29) u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2669,Z6718,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),Z3786,(R Z7757 u28 28),(R u71 Z330 71)⟩,⟨Z1102,Z4998,Z1102,Z1102⟩,⟨(R u71 Z2016 71),Z5670,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),(R Z6840 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4154 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1277 121),(R Z5163 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6004,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z6981,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,(R (R (R Z4404 u29 29) u93 93) u115 115),Z687,Z687⟩,⟨(R u1 Z1674 1),Z5300,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u48 Z2402 48),Z6336,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,Z7276,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7594 u28 28),Z141⟩,⟨Z954,(R (R (R Z4907 u29 29) u84 84) u93 93),Z954,Z954⟩,⟨Z1860,(R (R Z5563 u29 29) u93 93),Z1860,Z1860⟩,⟨Z2685,Z6753,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z362 71),Z3830,Z7822,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5759,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2848,Z6868,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z585 76),Z4214,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1369,Z5214,Z1369,Z1369⟩,⟨(R u48 Z2253 48),Z6092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7031,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4440,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1734 u38 38),(R (R Z5429 u29 29) u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6420,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3413,Z7342,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R Z7358 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4453,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1743 102),Z5437,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6445,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3637,Z7614,(R Z165 u12 12)⟩,⟨(R Z969 u115 115),(R Z4913 u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1868,(R (R Z5575 u29 29) u93 93),Z1868,Z1868⟩,⟨Z2706,Z6760,Z2706,Z2706⟩⟩,⟨⟨(R Z386 u104 104),Z3854,Z7838,(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),(R Z5065 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2874 u115 115),Z6878,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u76 Z590 76),Z4231,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1389 u95 95),Z5220,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2270,Z6116,Z2270,Z2270⟩,⟨Z3114,Z7049,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3470,Z7440,(R u65 Z23 65)⟩,⟨(R Z808 u112 112),Z4567,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1773,Z5471,Z1773,Z1773⟩,⟨Z2583,Z6532,Z2583,Z2583⟩⟩,⟨⟨Z259,Z3691,(R Z7693 u28 28),Z259⟩,⟨Z1046,Z4958,Z1046,Z1046⟩,⟨Z1909,Z5611,Z1909,Z1909⟩,⟨(R Z2745 u61 61),(R Z6783 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3879,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1197,(R (R (R Z5107 u29 29) u84 84) u93 93),Z1197,Z1197⟩,⟨Z2173,Z5833,Z2173,Z2173⟩,⟨Z2926,Z6895,Z2926,Z2926⟩⟩,⟨⟨Z626,Z4348,Z626,Z626⟩,⟨(R u62 Z1520 62),(R Z5242 u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2318 u61 61),Z6208,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3197 126),Z7154,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,Z7487,(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R (R Z5516 u29 29) u93 93) u115 115),Z1818,Z1818⟩,⟨Z2626,Z6668,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),Z3759,(R Z7741 u28 28),(R u71 Z318 71)⟩,⟨Z1082,Z4981,Z1082,Z1082⟩,⟨Z1977,(R Z5643 u115 115),Z1977,Z1977⟩,⟨(R u62 Z2787 62),Z6814,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4111,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1230 u84 84),(R Z5134 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2212,Z5942,Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6939,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z666,(R (R Z4386 u29 29) u93 93),Z666,Z666⟩,⟨(R (R Z1653 u94 94) u95 95),Z5275,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2358 62),Z6284,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3322,Z7246,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7549,(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z4698 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1837 40),(R (R Z5547 u29 29) u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2674,Z6730,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z335 7),Z3803,(R Z7767 u28 28),(R u7 Z335 7)⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5693 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2828,(R Z6846 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4172 u84 84) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5181 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2238,Z6028,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6995 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4411 u29 29) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6356,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3430,Z7380,(R u1 Z10 1)⟩,⟨(R Z754 u95 95),Z4474,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1750 102),Z5445,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2518 57),Z6464,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u76 Z185 76),Z3645,Z7627,(R u76 Z185 76)⟩,⟨Z976,(R (R Z4923 u29 29) u93 93),Z976,Z976⟩,⟨Z1885,(R (R Z5581 u29 29) u93 93),Z1885,Z1885⟩,⟨(R (R Z2716 u84 84) u115 115),Z6764,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7852,(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5071 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R Z5781 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6882,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z594 76),Z4243,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1393 u95 95),(R (R Z5226 u29 29) u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u76 Z2278 76),Z6144,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3119 u122 122),(R Z7072 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7446 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4579,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨Z2596,(R Z6560 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u102 Z288 102),Z3710,Z7705,(R u102 Z288 102)⟩,⟨Z1056,Z4964,Z1056,Z1056⟩,⟨(R u102 Z1956 102),Z5617,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2761,Z6789,Z2761,Z2761⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3883,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1201,(R (R (R Z5112 u29 29) u84 84) u93 93),Z1201,Z1201⟩,⟨(R Z2185 u122 122),Z5857,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2930 u104 104),Z6900,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z647,Z4359,Z647,Z647⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5248,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2325,Z6228,Z2325,Z2325⟩,⟨(R u126 Z3207 126),Z7173,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7510,(R u1 Z43 1)⟩,⟨Z877,Z4638,Z877,Z877⟩,⟨(R u40 Z1823 40),(R (R Z5522 u29 29) u93 93),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2634,Z6701,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R Z7746 u28 28),(R u71 Z322 71)⟩,⟨Z1089,(R Z4986 u115 115),Z1089,Z1089⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5648,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z2803 126),Z6822,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4135 u29 29) u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1234 u84 84),(R Z5149 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2220,Z5968,Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6957,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z677,(R (R Z4391 u29 29) u93 93),Z677,Z677⟩,⟨(R Z1658 u94 94),Z5282,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2380 126),Z6300,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3327,(R Z7254 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4710,Z926,Z926⟩,⟨Z1847,(R (R Z5553 u29 29) u93 93),Z1847,Z1847⟩,⟨Z2678,Z6741,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z339 7),Z3818,Z7801,(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5033,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5699 u115 115),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z2833 63),Z6859,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4184 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1341,(R Z5187 u84 84),Z1341,Z1341⟩,⟨Z2242,Z6044,Z2242,Z2242⟩,⟨(R u121 Z3047 121),(R Z7000 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4415 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5421 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z6392,Z2440,Z2440⟩,⟨Z3382,Z7325,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z7404,(R u1 Z15 1)⟩,⟨(R u48 Z774 48),(R Z4494 u115 115),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u102 Z1755 102),Z5450,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2541 121),Z6484,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,(R Z7633 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,Z4929,Z986,Z986⟩,⟨(R Z1895 u38 38),Z5589,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2722,Z6772,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1177 u95 95),(R Z5094 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2131,(R Z5791 u115 115),Z2131,Z2131⟩,⟨(R u40 Z2897 40),Z6886,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4314 u29 29) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1426 76),(R (R Z5231 u29 29) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),Z6168,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R Z7452 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,Z5495,Z1793,Z1793⟩,⟨(R Z2608 u122 122),Z6608,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u102 Z293 102),Z3722,Z7715,(R u102 Z293 102)⟩,⟨(R Z1074 u93 93),(R (R Z4970 u29 29) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1968 102),Z5626,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2769,(R Z6796 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u90 Z476 90),Z3915,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1207,(R Z5119 u84 84),Z1207,Z1207⟩,⟨Z2189,(R Z5864 u115 115),Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z652,(R (R Z4370 u29 29) u93 93),Z652,Z652⟩,⟨Z1606,Z5255,Z1606,Z1606⟩,⟨Z2342,Z6244,Z2342,Z2342⟩,⟨(R u126 Z3301 126),Z7198,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R Z7524 u28 28),(R u65 Z63 65)⟩,⟨(R Z889 u26 26),Z4680,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1828,(R (R (R Z5527 u29 29) u93 93) u115 115),Z1828,Z1828⟩,⟨Z2666,Z6713,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),Z3782,(R Z7753 u28 28),(R u71 Z327 71)⟩,⟨Z1099,Z4993,Z1099,Z1099⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6835,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4144 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2224,Z5984,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z682,(R (R Z4400 u29 29) u93 93),Z682,Z682⟩,⟨(R u1 Z1668 1),Z5290,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2393 126),Z6320,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z7270,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,(R Z7590 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z4724,Z940,Z940⟩,⟨Z1854,(R (R Z5560 u29 29) u93 93),Z1854,Z1854⟩,⟨Z2682,Z6749,Z2682,Z2682⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3827,Z7814,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1132 7),(R Z5048 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5755,Z2083,Z2083⟩,⟨(R u63 Z2840 63),Z6865,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4200 u29 29) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u31 Z1358 31),Z5210,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u48 Z2247 48),Z6060,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3071,Z7019,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4432,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R (R (R Z5426 u29 29) u93 93) u115 115),Z1720,Z1720⟩,⟨(R (R Z2451 u112 112) u127 127),Z6408,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3388,Z7339,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7421,(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z4506,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨Z2560,Z6508,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3668,(R Z7651 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z4952 u29 29) u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1900 102),Z5594,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2740 u61 61),Z6778,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,(R Z5100 u84 84),Z1189,Z1189⟩,⟨Z2157,Z5814,Z2157,Z2157⟩,⟨Z2913,Z6890,Z2913,Z2913⟩⟩,⟨⟨(R Z620 u29 29),Z4322,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u90 Z1433 90),Z5237,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2306,Z6184,Z2306,Z2306⟩,⟨(R u62 Z3192 62),(R Z7130 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7472,Z35⟩,⟨(R u65 Z849 65),(R Z4603 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u115 115),(R (R Z5511 u29 29) u93 93),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2616,Z6644,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z309 7),Z3737,Z7729,(R u7 Z309 7)⟩,⟨Z1078,(R (R Z4975 u29 29) u93 93),Z1078,Z1078⟩,⟨(R (R u102 Z1973 102) u104 104),Z5630,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u62 Z2774 62),Z6807,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4067 u29 29) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1223,(R Z5125 u84 84),Z1223,Z1223⟩,⟨Z2204,Z5910,Z2204,Z2204⟩,⟨(R u121 Z2955 121),Z6928,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,(R (R Z4376 u29 29) u93 93),Z657,Z657⟩,⟨Z1649,Z5271,Z1649,Z1649⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R Z7530 u28 28),(R u65 Z67 65)⟩,⟨(R u90 Z907 90),Z4684,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1833,(R (R Z5542 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2670,(R Z6721 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),Z3787,(R Z7763 u28 28),(R u71 Z331 71)⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6841 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4159 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 Z1316 90),(R (R Z5167 u84 84) u115 115),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2234,Z6008,Z2234,Z2234⟩,⟨(R u57 Z3021 57),(R Z6982 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R (R Z4405 u29 29) u93 93),Z689,Z689⟩,⟨(R u1 Z1675 1),(R Z5303 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6340,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3357,Z7287,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z157,Z3620,(R Z7595 u28 28),Z157⟩,⟨(R Z964 u84 84),(R Z4908 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1864,(R (R Z5564 u29 29) u93 93),Z1864,Z1864⟩,⟨Z2686,(R Z6754 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z363 71),Z3833,Z7827,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5060 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5763 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2854,Z6870,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z586 76),Z4215,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z6100,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7033,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4445,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),Z5431,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u48 Z2461 48),Z6424,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3415,(R Z7343 u28 28),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R Z7359 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4459,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1744 102),(R Z5438 u115 115),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2507,Z6448,Z2507,Z2507⟩⟩,⟨⟨(R Z166 u12 12),Z3641,Z7615,(R Z166 u12 12)⟩,⟨Z971,(R (R Z4916 u84 84) u115 115),Z971,Z971⟩,⟨(R Z1869 u104 104),(R (R (R Z5577 u29 29) u93 93) u115 115),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2709,Z6761,Z2709,Z2709⟩⟩,⟨⟨Z387,Z3858,Z7849,Z387⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5067 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2875 u127 127),Z6879,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4234 u115 115),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1390 u95 95),(R (R Z5222 u29 29) u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u76 Z2272 76),Z6120,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3115,Z7050,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3471,Z7441,(R u65 Z24 65)⟩,⟨Z811,Z4568,Z811,Z811⟩,⟨Z1779,Z5475,Z1779,Z1779⟩,⟨Z2584,(R Z6544 u28 28),Z2584,Z2584⟩⟩,⟨⟨Z268,Z3696,(R Z7694 u28 28),Z268⟩,⟨(R Z1047 u29 29),Z4960,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1914,(R Z5612 u115 115),Z1914,Z1914⟩,⟨Z2755,Z6785,Z2755,Z2755⟩⟩,⟨⟨(R Z462 u12 12),Z3880,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1198,(R (R (R Z5109 u29 29) u84 84) u93 93),Z1198,Z1198⟩,⟨Z2177,Z5835,Z2177,Z2177⟩,⟨(R Z2927 u104 104),Z6897,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z629,(R Z4350 u115 115),Z629,Z629⟩,⟨(R u31 Z1558 31),Z5243,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2319 u61 61),Z6212,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3198 126),Z7155,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7488,(R u1 Z40 1)⟩,⟨Z859,Z4616,Z859,Z859⟩,⟨(R u40 Z1819 40),(R (R Z5517 u29 29) u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2631,Z6672,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z319 71),Z3760,(R Z7742 u28 28),(R u71 Z319 71)⟩,⟨Z1084,Z4982,Z1084,Z1084⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5644 u115 115),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2790 62),Z6815,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z493,(R Z4131 u84 84),Z493,Z493⟩,⟨(R Z1231 u84 84),(R Z5135 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2213,Z5956,Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6942,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z667,(R (R Z4387 u29 29) u93 93),Z667,Z667⟩,⟨(R (R Z1654 u94 94) u95 95),Z5277,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6288,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3606,Z7550,Z87⟩,⟨Z917,(R Z4700 u115 115),Z917,Z917⟩,⟨Z1838,(R (R Z5548 u29 29) u93 93),Z1838,Z1838⟩,⟨Z2675,Z6733,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),Z3805,(R Z7768 u28 28),(R u7 Z336 7)⟩,⟨Z1115,Z5026,Z1115,Z1115⟩,⟨(R Z2024 u104 104),Z5695,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2829,(R Z6847 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z575 76),(R Z4175 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5183 u84 84) u115 115),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2239,Z6032,Z2239,Z2239⟩,⟨(R u57 Z3032 57),(R Z6997 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4412 u29 29) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6360,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3376,Z7303,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,Z7382,(R u1 Z12 1)⟩,⟨Z758,Z4478,Z758,Z758⟩,⟨(R u102 Z1751 102),Z5446,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z2521 57),Z6468,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3647,Z7628,(R Z190 u84 84)⟩,⟨Z977,Z4925,Z977,Z977⟩,⟨Z1888,(R (R Z5582 u29 29) u93 93),Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u115 115),Z6766,(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z404 1),Z3862,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5783,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u40 Z2884 40),Z6883,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z595 76),Z4244,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u90 Z1421 90),(R (R Z5227 u29 29) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2282,Z6148,Z2282,Z2282⟩,⟨(R Z3120 u122 122),Z7075,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7449 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),Z4582,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1790,Z5485,Z1790,Z1790⟩,⟨Z2599,(R Z6564 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u102 Z289 102),Z3712,Z7708,(R u102 Z289 102)⟩,⟨(R Z1070 u93 93),(R (R Z4966 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1957 102),Z5619,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2764,Z6790,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z470 76),Z3884,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1203,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1203,Z1203⟩,⟨(R Z2186 u122 122),Z5858,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2939 57),(R Z6907 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4362,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5249,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2332,Z6232,Z2332,Z2332⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7178 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨(R Z885 u26 26),(R Z4674 u115 115),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z1824 40),(R (R Z5523 u29 29) u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2635,Z6704,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z3776,(R Z7750 u28 28),(R u71 Z324 71)⟩,⟨Z1090,Z4988,Z1090,Z1090⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6826,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1235,(R Z5151 u84 84),Z1235,Z1235⟩,⟨Z2221,Z5972,Z2221,Z2221⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6961 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z678,(R (R Z4392 u29 29) u93 93),Z678,Z678⟩,⟨Z1659,(R Z5287 u115 115),Z1659,Z1659⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6304,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3328,(R Z7255 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,Z7582,(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4712,Z928,Z928⟩,⟨Z1848,(R (R (R Z5554 u29 29) u93 93) u115 115),Z1848,Z1848⟩,⟨Z2679,Z6744,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z340 7),Z3823,Z7806,(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5034,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5700 u115 115),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z2836 63),Z6860,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z579 76),Z4193,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1352 31),(R Z5190 u84 84),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u48 Z2243 48),Z6048,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z3048 121),Z7009,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4416 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R Z5422 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6396,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3384,Z7329,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,Z7412,(R u1 Z16 1)⟩,⟨(R Z779 u12 12),(R Z4496 u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1756 102),Z5451,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2542 121),Z6488,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,Z7641,(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z4931,Z989,Z989⟩,⟨Z1897,Z5590,Z1897,Z1897⟩,⟨Z2723,Z6775,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5097 u84 84) u115 115),Z1182,Z1182⟩,⟨Z2136,Z5793,Z2136,Z2136⟩,⟨(R Z2900 u64 64),Z6887,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4315 u29 29) u93 93),Z599,Z599⟩,⟨Z1427,(R (R Z5232 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2289 u112 112),Z6172,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7100,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7461,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4599,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z5496,Z1796,Z1796⟩,⟨(R Z2610 u122 122),Z6620,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z294,Z3729,Z7717,Z294⟩,⟨(R Z1075 u93 93),(R (R Z4971 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1969 102),(R Z5627 u115 115),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2770,Z6799,Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3927,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1210,(R Z5121 u84 84),Z1210,Z1210⟩,⟨Z2194,(R Z5866 u115 115),Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,(R (R Z4371 u29 29) u93 93),Z653,Z653⟩,⟨(R u31 Z1608 31),Z5256,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨(R u126 Z3303 126),Z7199,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7527 u28 28),(R u65 Z64 65)⟩,⟨(R u90 Z895 90),Z4681,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u40 Z1829 40),(R (R Z5528 u29 29) u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2667,Z6715,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),Z3783,(R Z7755 u28 28),(R u71 Z328 71)⟩,⟨Z1100,Z4994,Z1100,Z1100⟩,⟨(R u7 Z1996 7),(R Z5667 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),Z6836,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4150 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5157 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2226,Z5988,Z2226,Z2226⟩,⟨Z3018,Z6979,Z3018,Z3018⟩⟩,⟨⟨Z683,(R (R (R Z4402 u29 29) u93 93) u115 115),Z683,Z683⟩,⟨(R u1 Z1669 1),(R Z5298 u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6324,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3617,(R Z7591 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4904 u84 84),Z942,Z942⟩,⟨Z1858,(R (R (R Z5561 u29 29) u93 93) u115 115),Z1858,Z1858⟩,⟨Z2683,Z6750,Z2683,Z2683⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3828,Z7817,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1135 7),Z5054,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2842 63),Z6866,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z583 76),Z4204,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1359 31),Z5212,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u48 Z2248 48),Z6076,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3092 u64 64),Z7021,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4437,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1726,(R (R Z5427 u29 29) u93 93),Z1726,Z1726⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6409 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3390,Z7340,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7434 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z4554,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1765,(R Z5468 u115 115),Z1765,Z1765⟩,⟨Z2576,Z6512,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,Z7665,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z996 u28 28),Z4953,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1902 102),Z5596,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2741 u61 61),Z6779,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,(R (R (R Z5102 u29 29) u84 84) u93 93),Z1193,Z1193⟩,⟨Z2159,(R Z5828 u115 115),Z2159,Z2159⟩,⟨Z2917,(R Z6891 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5238,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2310,Z6188,Z2310,Z2310⟩,⟨(R u62 Z3193 62),(R Z7133 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7483,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4604 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u115 115),(R (R Z5512 u29 29) u93 93),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2619,Z6652,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3738,Z7730,(R u7 Z315 7)⟩,⟨Z1079,(R (R Z4976 u29 29) u93 93),Z1079,Z1079⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5638 u115 115),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u62 Z2777 62),(R Z6808 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4068 u29 29) u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1224,(R Z5128 u84 84),Z1224,Z1224⟩,⟨Z2207,(R Z5914 u28 28),Z2207,Z2207⟩,⟨(R u121 Z2956 121),Z6929,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z658,(R (R Z4382 u29 29) u93 93),Z658,Z658⟩,⟨Z1650,(R Z5272 u115 115),Z1650,Z1650⟩,⟨Z2348,Z6268,Z2348,Z2348⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,Z7539,(R u65 Z68 65)⟩,⟨(R u90 Z908 90),Z4688,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,(R (R Z5543 u29 29) u93 93),Z1834,Z1834⟩,⟨Z2671,Z6724,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R Z7764 u28 28),(R u71 Z332 71)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z6842 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z535,(R Z4167 u84 84),Z535,Z535⟩,⟨(R u90 Z1322 90),(R Z5170 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨(R u57 Z3022 57),Z6989,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,(R (R Z4407 u29 29) u93 93),Z693,Z693⟩,⟨(R u65 Z1689 65),(R Z5304 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2405 48),Z6344,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3359,Z7288,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3632,(R Z7596 u28 28),(R Z162 u12 12)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4909 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1865 u104 104),(R (R (R Z5572 u29 29) u93 93) u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2689,Z6756,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z365 71),Z3835,Z7828,(R u71 Z365 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5061 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u57 Z2095 57),Z5765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2855,Z6871,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z587 76),Z4218,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1376,(R Z5217 u115 115),Z1376,Z1376⟩,⟨Z2256,Z6104,Z2256,Z2256⟩,⟨Z3103,Z7035,Z3103,Z3103⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4447,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1738 u38 38),Z5433,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6428,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3417,Z7350,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R Z7360 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4463,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5440,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6452,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u76 Z178 76),Z3642,Z7616,(R u76 Z178 76)⟩,⟨Z973,(R Z4918 u84 84),Z973,Z973⟩,⟨(R Z1870 u104 104),(R (R (R Z5578 u29 29) u93 93) u115 115),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2714 u84 84) u115 115),Z6762,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7850,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5068 u84 84) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5779 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2876 u115 115) u127 127),Z6880,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4239,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,(R (R Z5223 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2276,Z6124,Z2276,Z2276⟩,⟨Z3117,(R Z7058 u28 28),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,Z7442,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4570 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5478,Z1782,Z1782⟩,⟨Z2589,(R Z6548 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R Z269 u38 38),Z3707,(R Z7695 u28 28),(R Z269 u38 38)⟩,⟨(R Z1049 u29 29),(R Z4961 u115 115),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1923,Z5614,Z1923,Z1923⟩,⟨Z2757,Z6786,Z2757,Z2757⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3881,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1199,(R (R (R (R Z5110 u29 29) u84 84) u93 93) u115 115),Z1199,Z1199⟩,⟨Z2180,(R Z5854 u115 115),Z2180,Z2180⟩,⟨(R Z2928 u104 104),Z6898,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z632,(R Z4352 u115 115),Z632,Z632⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5244,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2320 u61 61),Z6220,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3201 126),Z7156,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7490,(R u1 Z41 1)⟩,⟨Z864,Z4628,Z864,Z864⟩,⟨Z1820,(R (R Z5518 u29 29) u93 93),Z1820,Z1820⟩,⟨Z2632,Z6692,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3762,(R Z7744 u28 28),(R u71 Z320 71)⟩,⟨Z1087,Z4983,Z1087,Z1087⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5645 u115 115),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2795 u38 38),Z6816,(R Z2795 u38 38),(R Z2795 u38 38)⟩⟩,⟨⟨Z512,(R Z4132 u84 84),Z512,Z512⟩,⟨Z1232,(R Z5136 u84 84),Z1232,Z1232⟩,⟨Z2216,Z5960,Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z6945,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z675,(R (R Z4388 u29 29) u93 93),Z675,Z675⟩,⟨(R (R Z1655 u94 94) u95 95),Z5279,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6292,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3324,(R Z7250 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3608,Z7567,Z88⟩,⟨Z922,(R Z4702 u115 115),Z922,Z922⟩,⟨Z1842,(R (R Z5549 u29 29) u93 93),Z1842,Z1842⟩,⟨Z2676,(R Z6738 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z337 7),Z3806,Z7799,(R u7 Z337 7)⟩,⟨Z1118,Z5030,Z1118,Z1118⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5696,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z2830 63),Z6856,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4178 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5184 u84 84) u115 115),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R u57 Z3033 57),(R Z6998 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4413 u29 29) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5418 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2413 63),Z6376,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3378,Z7306,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,Z7392,(R u1 Z13 1)⟩,⟨(R u48 Z762 48),Z4482,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1752,Z5448,Z1752,Z1752⟩,⟨(R u57 Z2522 57),Z6472,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z194,Z3649,Z7630,Z194⟩,⟨Z980,Z4927,Z980,Z980⟩,⟨(R Z1893 u38 38),(R (R Z5584 u29 29) u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2718 u84 84),(R Z6769 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z405 1),Z3863,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R Z5089 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z6884,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z596 76),Z4248,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5229 u29 29) u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2283 76),Z6156,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3121 u122 122),Z7078,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7450 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),Z4584,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨Z2602,(R Z6565 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u102 Z291 102),Z3713,Z7711,(R u102 Z291 102)⟩,⟨Z1072,(R (R Z4967 u29 29) u93 93),Z1072,Z1072⟩,⟨(R u102 Z1959 102),(R Z5620 u115 115),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2766,Z6791,Z2766,Z2766⟩⟩,⟨⟨(R u90 Z472 90),Z3885,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1205,(R Z5117 u84 84),Z1205,Z1205⟩,⟨(R Z2187 u122 122),Z5860,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2940 57),Z6916,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4363,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5252,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2336,Z6236,Z2336,Z2336⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7192 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7515,(R u1 Z45 1)⟩,⟨Z887,(R Z4676 u115 115),Z887,Z887⟩,⟨(R u40 Z1825 40),(R (R Z5524 u29 29) u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2637,Z6708,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3778,(R Z7751 u28 28),(R u71 Z325 71)⟩,⟨Z1097,Z4989,Z1097,Z1097⟩,⟨(R u7 Z1992 7),Z5663,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z6827,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4140 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1250 57),(R (R Z5152 u84 84) u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2222,Z5976,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6965,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4397 u29 29) u93 93),Z679,Z679⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6308,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,Z7587,(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z4716,Z932,Z932⟩,⟨Z1852,(R (R Z5556 u29 29) u93 93),Z1852,Z1852⟩,⟨Z2680,Z6745,Z2680,Z2680⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3824,Z7812,(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1128 u94 94),(R Z5042 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5705,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2837,Z6861,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4197 u29 29) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1353 31),(R (R Z5208 u29 29) u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2244,Z6052,Z2244,Z2244⟩,⟨(R u121 Z3060 121),Z7016,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4422,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1706,(R (R Z5423 u29 29) u93 93),Z1706,Z1706⟩,⟨(R Z2449 u112 112),Z6400,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3451,(R Z7413 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),Z4498,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1757 102),Z5452,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),Z6492,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R Z7649 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z4932 u115 115),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1898 102),Z5592,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2735,Z6776,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),Z3873,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,(R Z5098 u84 84),Z1183,Z1183⟩,⟨Z2147,Z5794,Z2147,Z2147⟩,⟨Z2909,Z6888,Z2909,Z2909⟩⟩,⟨⟨Z603,(R (R Z4316 u29 29) u93 93),Z603,Z603⟩,⟨(R u76 Z1430 76),(R (R Z5233 u29 29) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z6176,Z2295,Z2295⟩,⟨(R u62 Z3190 62),Z7105,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7470,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4600,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5500 u115 115),Z1802,Z1802⟩,⟨(R Z2611 u122 122),Z6628,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3733,Z7727,(R u7 Z304 7)⟩,⟨Z1076,(R (R Z4973 u29 29) u93 93),Z1076,Z1076⟩,⟨(R (R u102 Z1971 102) u104 104),Z5628,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2771,Z6803,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z479 76),Z4064,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1212,(R (R Z5122 u84 84) u115 115),Z1212,Z1212⟩,⟨Z2196,Z5869,Z2196,Z2196⟩,⟨(R (R u57 Z2948 57) u61 61),Z6925,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z654,(R (R Z4372 u29 29) u93 93),Z654,Z654⟩,⟨(R u31 Z1614 31),Z5268,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2345,Z6252,Z2345,Z2345⟩,⟨(R u126 Z3305 126),Z7200,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7528 u28 28),(R u65 Z65 65)⟩,⟨Z897,Z4682,Z897,Z897⟩,⟨(R u40 Z1830 40),(R (R Z5529 u29 29) u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),Z3784,(R Z7756 u28 28),(R u71 Z329 71)⟩,⟨Z1101,(R Z4997 u115 115),Z1101,Z1101⟩,⟨(R u7 Z1997 7),Z5669,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6838,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4151 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),(R Z5159 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R Z5992 u28 28),Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6980,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z685,(R (R (R Z4403 u29 29) u93 93) u115 115),Z685,Z685⟩,⟨(R u1 Z1672 1),Z5299,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3618,(R Z7593 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z4906 u84 84),Z943,Z943⟩,⟨Z1859,(R (R Z5562 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2684,Z6751,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z361 71),Z3829,Z7820,(R u71 Z361 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5058 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u57 Z2089 57),Z5758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2843 63),Z6867,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z584 76),Z4206,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),Z5213,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z6080,Z2250,Z2250⟩,⟨(R (R Z3093 u28 28) u64 64),Z7026,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4439,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R (R Z5428 u29 29) u93 93),Z1732,Z1732⟩,⟨(R Z2453 u127 127),(R Z6412 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3412,Z7341,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z7436,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z4556,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1767,Z5469,Z1767,Z1767⟩,⟨Z2581,Z6520,Z2581,Z2581⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R Z7689 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨(R u102 Z1903 102),Z5608,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2743 u61 61),Z6780,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,⟨Z1194,(R (R (R Z5103 u29 29) u84 84) u93 93),Z1194,Z1194⟩,⟨Z2162,(R Z5829 u115 115),Z2162,Z2162⟩,⟨Z2922,Z6893,Z2922,Z2922⟩⟩,⟨⟨(R Z623 u29 29),Z4334,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u62 Z1515 62),Z5239,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2313,Z6192,Z2313,Z2313⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7134 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3509,Z7484,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4610,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u115 115),(R (R Z5513 u29 29) u93 93),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2620,Z6660,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3739,Z7731,(R u7 Z316 7)⟩,⟨Z1080,(R (R Z4977 u29 29) u93 93),Z1080,Z1080⟩,⟨(R u102 Z1975 102),Z5639,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2781 62),Z6811,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4100,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1228,(R Z5132 u84 84),Z1228,Z1228⟩,⟨Z2209,Z5922,Z2209,Z2209⟩,⟨(R u121 Z2957 121),Z6931,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,(R (R Z4383 u29 29) u93 93),Z663,Z663⟩,⟨Z1651,Z5273,Z1651,Z1651⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6272,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z7546,(R u65 Z69 65)⟩,⟨Z909,(R Z4694 u115 115),Z909,Z909⟩,⟨(R u40 Z1835 40),(R (R Z5545 u29 29) u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2672,Z6727,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z333 71),Z3795,(R Z7765 u28 28),(R u71 Z333 71)⟩,⟨Z1106,Z5018,Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z5681,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R Z6844 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z545,(R Z4168 u84 84),Z545,Z545⟩,⟨(R u90 Z1328 90),(R (R Z5178 u84 84) u115 115),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2236,Z6020,Z2236,Z2236⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6990,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4408 u29 29) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5305 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6348,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,Z7605,(R Z163 u12 12)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4911 u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1866 u104 104),(R (R Z5573 u29 29) u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2703,Z6757,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),Z3839,Z7830,(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z5766,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2872 u115 115) u127 127),Z6872,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4219,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1387,Z5218,Z1387,Z1387⟩,⟨(R u48 Z2259 48),Z6108,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,Z7036,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z733 71),(R Z4450 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1739 102),Z5434,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6436,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3420,(R Z7354 u28 28),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41740 ok41740)
