import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s24635 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 7379517379178834346028) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 105564995961004) (lf 1144040757645852758) (lf 105564995961004) (lf 105564995961004)) (lf 990909030104334484) (lf 3195205)) (node (node (lf 12013707411) (lf 8043645206227906461748) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 792723697592205320) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101321425) (lf 954848891969896476)) (node (node (lf 86322065875085) (lf 100063075024950) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 891813890684928012) (lf 106115557171377) (lf 106115557171377)) (lf 140203773452463) (lf 1035933476472012864)) (node (node (lf 161631833481250) (lf 105560633163840) (lf 161631833481250) (lf 161631833481250)) (node (lf 15638012101) (lf 882806692369694746) (lf 15638012101) (lf 15638012101)) (lf 140203773386943) (lf 7379517370382741323804))) (node (node (node (lf 1409359877) (lf 8043645201829859950636) (lf 1409359877) (lf 1409359877)) (node (lf 6863008549520194945170) (lf 1144037459111051360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 136354475966664) (lf 3473749)) (node (node (lf 117108525670547) (lf 1035926877187522612) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 104465953177608) (lf 12685107357) (lf 12685107357)) (lf 15570862244) (lf 1116987274916986924)) (node (node (lf 14966579351) (lf 7822284280641524072506) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 7674566191972782178324) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 1144024265844047944)) (node (node (lf 101166882275492) (lf 1008916274136924232) (lf 101166882275492) (lf 101166882275492)) (node (lf 13624713357) (lf 7674701306558673305632) (lf 13624713357) (lf 13624713357)) (lf 3260675) (lf 9150449837458353291292))) (node (node (node (lf 1663115) (lf 9150539918246993887276) (lf 1663115) (lf 1663115)) (node (lf 11437260579116744491030) (lf 720657306387382280) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1810651) (lf 3408225)) (node (node (lf 819742003734659206) (lf 1116991671688364084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 1044943972181000200) (lf 106115691405471) (lf 106115691405471)) (lf 131407277777063) (lf 1116991672963498036)) (node (node (lf 1335331) (lf 9150539925943575281722) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 8560289130689348747284) (lf 13490495621) (lf 13490495621)) (lf 16712130791) (lf 1008926172358901850)) (node (node (lf 3288703019) (lf 1117002666804641864) (lf 3288703019) (lf 3288703019)) (node (lf 16040714443) (lf 8191246172719034187814) (lf 16040714443) (lf 16040714443)) (lf 3277083) (lf 981870486714236956))) (node (node (node (lf 106505) (lf 7379517383576880857140) (lf 106505) (lf 106505)) (node (lf 12953526455) (lf 999881586956746760) (lf 12953526455) (lf 12953526455)) (lf 140202833862875) (lf 3424633)) (node (node (lf 120409073885339) (lf 8043681236124437119030) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751548574) (lf 828744804203675660) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638257865) (lf 954865384644313146)) (node (node (lf 11611185315) (lf 900825484362317888) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 891813891356016662) (lf 44535120453701) (lf 44535120453701)) (lf 1810621) (lf 1144050653854679160)) (node (node (lf 11879702695) (lf 1035944470044786772) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1044942878038360132) (lf 5839151123) (lf 5839151123)) (lf 3408183) (lf 1116978477548830748)))) (node (node (node (node (lf 1335429) (lf 9150404810258172526636) (lf 1335429) (lf 1335429)) (node (lf 3557187619) (lf 1008926170815397978) (lf 3557187619) (lf 3557187619)) (lf 52232641372183) (lf 3293511)) (node (node (lf 12013756563) (lf 900818887292551220) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 891803990382395400) (lf 103916399648923) (lf 103916399648923)) (lf 15101305041) (lf 85770967580700)) (node (node (lf 6936696433977169445004) (lf 8486484158687564480566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7121298999747529801888) (lf 828744804740546580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7584210993) (lf 954873081225707592)) (node (node (lf 15503515811) (lf 8486484164185122619456) (lf 15503515811) (lf 15503515811)) (node (lf 22146539586) (lf 7305658338692754096160) (lf 22146539586) (lf 22146539586)) (lf 1153061708313116862) (lf 8486322014807327686684))) (node (node (node (lf 11074117765) (lf 900814489246040108) (lf 11074117765) (lf 11074117765)) (node (lf 1387137825643986964) (lf 1144050653250650224) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1558297154224275530) (lf 3408215)) (node (node (lf 12147925125) (lf 8265123228703135580212) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 114361557975048) (lf 12685058221) (lf 12685058221)) (lf 57731273482311) (lf 900818890580885556)) (node (node (lf 53330676293661) (lf 7822320309438543102010) (lf 53330676293661) (lf 53330676293661)) (node (lf 945866985711370435) (lf 7674638249566820237332) (lf 945866985711370435) (lf 945866985711370435)) (lf 2023543) (lf 1008922873824018516)) (node (node (lf 127555698294950) (lf 1144024264971305032) (lf 127555698294950) (lf 127555698294950)) (node (lf 14832672909) (lf 8191246169420499304480) (lf 14832672909) (lf 14832672909)) (lf 3482023) (lf 8265042150715703230492))) (node (node (node (lf 11611119757) (lf 1116987273641639980) (lf 11611119757) (lf 11611119757)) (node (lf 11437512784544503480342) (lf 882786895388639240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101304989) (lf 3539297)) (node (node (lf 1319061) (lf 7822257256844736544822) (lf 1319061) (lf 1319061)) (node (lf 140200686117047) (lf 1044957166320730120) (lf 140200686117047) (lf 140200686117047)) (lf 1071984270166769830) (lf 900819990092513334)) (node (node (lf 3422871587) (lf 102262098280506) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 828750302432985110) (lf 14295801989) (lf 14295801989)) (lf 16577781943) (lf 1117012563415990362)) (node (node (lf 103915460059301) (lf 1035944469373567060) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 891813893100847152) (lf 62128917192777) (lf 62128917192777)) (lf 3227941) (lf 1116978477548617756))) (node (node (node (lf 270345) (lf 819754095744565300) (lf 270345) (lf 270345)) (node (lf 16711622839) (lf 891797393312530440) (lf 16711622839) (lf 16711622839)) (lf 140202699612319) (lf 3539321)) (node (node (lf 6862900449933387776138) (lf 9150485880549023481910) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 7010456379322219577356) (lf 1581121) (lf 1581121)) (lf 1949898) (lf 1035930177937129530)) (node (node (lf 12148056227) (lf 900825486107148352) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 1044936278686892054) (lf 44535120453641) (lf 44535120453641)) (lf 1720444884563640414) (lf 7822194192156302082076)) (node (node (lf 12819226795) (lf 9372062998708729348180) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1044943977549987910) (lf 14295916691) (lf 14295916691)) (lf 3391803) (lf 6862999537914772619308)))) (node (node (node (node (lf 1335431) (lf 7822257251347178405932) (lf 1335431) (lf 1335431)) (node (lf 12550840499) (lf 9150621008329054142554) (lf 12550840499) (lf 12550840499)) (lf 1843413) (lf 3490121)) (node (node (lf 46732801122323) (lf 9150485879449511854132) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 101166881308680) (lf 855787295844221098) (lf 855787295844221098)) (lf 17248821409) (lf 810742499986800684)) (node (node (lf 8117414155484147122316) (lf 8486511180285328752694) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933327044768) (lf 828747003763834900) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7583965233) (lf 981894679258415176)) (node (node (lf 8486322024707295297670) (lf 1116998268758130752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 7305703374689027883040) (lf 14698504387) (lf 14698504387)) (lf 17249067201) (lf 8043618171436002656284))) (node (node (node (lf 13221798021) (lf 900814490990870572) (lf 13221798021) (lf 13221798021)) (node (lf 846777897163571348) (lf 720652908340805640) (lf 846777897163571348) (lf 846777897163571348)) (lf 122610245066955) (lf 3391835)) (node (node (lf 7822230220957683957892) (lf 9371927873127721943092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 891817184522125320) (lf 1564735) (lf 1564735)) (lf 61029808365607) (lf 981883683873701940)) (node (node (lf 123705863954589) (lf 900822187572265018) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495683) (lf 7305793440084505690132) (lf 13490495683) (lf 13490495683)) (lf 8121147447) (lf 1117009264881107028)) (node (node (lf 11745468587) (lf 9150566955237920948296) (lf 11745468587) (lf 11745468587)) (node (lf 120959836651660) (lf 882806693175001126) (lf 120959836651660) (lf 120959836651660)) (lf 3178761) (lf 9371846795140289593372))) (node (node (node (lf 1695883) (lf 9150566939844758159404) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 999880487445102600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3482023)) (node (node (lf 1269787) (lf 9150422830154240180278) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 6051198665889813790732) (lf 105015911309471) (lf 105015911309471)) (lf 66528037642343) (lf 100064618528822)) (node (node (lf 12013838499) (lf 9150566947541339553850) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8191075027137100775446) (lf 56630687883331) (lf 56630687883331)) (lf 206716307161192) (lf 1035951068658057312)) (node (node (lf 103915728511117) (lf 8486484175180238897236) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 8560181059691454447664) (lf 14027448521) (lf 14027448521)) (lf 3309863) (lf 9150566931048665137180))) (node (node (node (lf 663585) (lf 837768492509249588) (lf 663585) (lf 663585)) (node (lf 16711622837) (lf 101165807435784) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161129118) (lf 3359103)) (node (node (lf 8043618172539877081226) (lf 8265096208204882935862) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 6493974566855176880140) (lf 175926222913568) (lf 175926222913568)) (lf 925741) (lf 900825487919087680)) (node (node (lf 12148056197) (lf 8043735284817523802176) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 8560289131788860375062) (lf 57729259970569) (lf 57729259970569)) (lf 141304358953199) (lf 8486276978811053899804)) (node (node (lf 1450033) (lf 1117012562409111638) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1044949475108126800) (lf 1744981) (lf 1744981)) (lf 3277119) (lf 810742496698466348)))) (node (node (node (node (lf 1597587) (lf 9371783753541599313964) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 9372063002007264231514) (lf 12282388643) (lf 12282388643)) (lf 16711950537) (lf 3342667)) (node (node (lf 10537312403) (lf 8486457135990288580660) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 909823886718533640) (lf 855786745484361882) (lf 855786745484361882)) (lf 6913024035) (lf 954857688062918700)) (node (node (lf 14966595743) (lf 9371981917422762115126) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 6125039689778361270292) (lf 5033746499) (lf 5033746499)) (lf 811091) (lf 109960491827272)) (node (node (lf 15637880999) (lf 954873079682203720) (lf 15637880999) (lf 15637880999)) (node (lf 14698504387) (lf 891813892027105312) (lf 14698504387) (lf 14698504387)) (lf 1157564758855778496) (lf 7822284264148849655836))) (node (node (node (lf 145140366778372) (lf 8043735273822407524396) (lf 145140366778372) (lf 145140366778372)) (node (lf 1499191) (lf 936825693675814920) (lf 1499191) (lf 1499191)) (lf 999920078253801626) (lf 3211615)) (node (node (lf 152837887811602) (lf 9371954894725486215220) (lf 152837887811602) (lf 152837887811602)) (node (lf 69823216705591) (lf 936856480001851400) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798886) (lf 1035926879402246196)) (node (node (lf 15100813469) (lf 8043735281518988918842) (lf 15100813469) (lf 15100813469)) (node (lf 14295834821) (lf 8191246162823429537812) (lf 14295834821) (lf 14295834821)) (lf 7986798679) (lf 126452897726550)) (node (node (lf 12550758563) (lf 9371954905720602493000) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 999900283486847014) (lf 14966989007) (lf 14966989007)) (lf 3277079) (lf 8486457122796149047324))) (node (node (node (lf 1433759) (lf 9150620983040286703660) (lf 1433759) (lf 1433759)) (node (lf 106115288719541) (lf 101165136265224) (lf 106115288719541) (lf 106115288719541)) (lf 69825364451415) (lf 3506547)) (node (node (lf 102815008792731) (lf 864791189785149494) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551833775) (lf 7010429357724455305228) (lf 140200551833775) (lf 140200551833775)) (lf 16712016103) (lf 100064618741814)) (node (node (lf 801734203301724323) (lf 1116994970223247418) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 927851487757353094) (lf 8560036930209727168534) (lf 927851487757353094) (lf 927851487757353094)) (lf 16712016057) (lf 1117019160485757030)) (node (node (lf 846773498580123788) (lf 8486511196778003169364) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 1044939579503476798) (lf 1728595) (lf 1728595)) (lf 3424565) (lf 9150593952646429409308))) (node (node (node (lf 1812111379) (lf 9150422829054728552500) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 909815090625380360) (lf 2039993) (lf 2039993)) (lf 53332689952801) (lf 3506559)) (node (node (lf 15944730714125) (lf 9371900852629469298742) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 8560009903114404757516) (lf 141300197744825) (lf 141300197744825)) (lf 16040911055) (lf 105562445103168)) (node (node (lf 11611185285) (lf 9150539929242110165056) (lf 11611185285) (lf 11611185285)) (node (lf 12101532530700077006856) (lf 828750302701420570) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 141304358756543) (lf 8264952078723155656732)) (node (node (lf 11879702701) (lf 1117015860944044118) (lf 11879702701) (lf 11879702701)) (node (lf 186922681532436) (lf 8560289158177139441734) (lf 186922681532436) (lf 186922681532436)) (lf 3440961) (lf 9150395803058917769260))))) (node (node (node (node (node (lf 1106053) (lf 7822239236948668891180) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 136347495825494) (lf 1466419) (lf 1466419)) (lf 52232641470535) (lf 3227973)) (node (node (lf 14161191059) (lf 8265006135112823734324) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 101166075904008) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 17248821471) (lf 85770967367708)) (node (node (lf 103914386186389) (lf 1116992771199778870) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 936849886958714892) (lf 106115557105825) (lf 106115557105825)) (lf 1144045712428351662) (lf 105562176880704)) (node (node (lf 161635054706722) (lf 1116998268757917760) (lf 161635054706722) (lf 161635054706722)) (node (lf 15638077641) (lf 891813891624452122) (lf 15638077641) (lf 15638077641)) (lf 1153061708850118878) (lf 7822239228152575868956))) (node (node (node (lf 2483200005) (lf 9150449846254446313516) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 1117019159479058534) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3490133)) (node (node (lf 10537312389) (lf 98963563397172) (lf 10537312389) (lf 10537312389)) (node (lf 12953559221) (lf 107764488110088) (lf 12953559221) (lf 12953559221)) (lf 1605796) (lf 819754097288069172)) (node (node (lf 14966841503) (lf 864793388808405050) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8191075026037589147668) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 116557292945492)) (node (node (lf 1044936280432230564) (lf 1035937872303800392) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14832722061) (lf 7305793446681575456800) (lf 14832722061) (lf 14832722061)) (lf 3293443) (lf 7822320292945868685340))) (node (node (node (lf 1155085) (lf 9371900847131911159852) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 747678904554258440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832853149) (lf 3440993)) (node (node (lf 1237141) (lf 1144013269855240244) (lf 1237141) (lf 1237141)) (node (lf 140200686117051) (lf 936859778536783880) (lf 140200686117051) (lf 140200686117051)) (lf 131407143297191) (lf 1144013270459334708)) (node (node (lf 2617548835) (lf 9371900854828492554298) (lf 2617548835) (lf 2617548835)) (node (lf 1745093) (lf 828747003898052630) (lf 1745093) (lf 1745093)) (lf 16712130743) (lf 1008926172627337306)) (node (node (lf 3020251173) (lf 1144024264971518024) (lf 3020251173) (lf 3020251173)) (node (lf 16040714439) (lf 8191291208715307974694) (lf 16040714439) (lf 16040714439)) (lf 3391773) (lf 1008892084881113116))) (node (node (node (lf 270349) (lf 8043600170231632674868) (lf 270349) (lf 270349)) (node (lf 136902151184567) (lf 1044917583901540360) (lf 136902151184567) (lf 136902151184567)) (lf 123710025195679) (lf 3449251)) (node (node (lf 120407194820755) (lf 8265042165009354391606) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588751483038) (lf 6051225687487578062860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2040041) (lf 102263641784378)) (node (node (lf 12148056227) (lf 8043681241621995257920) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 909828289865531414) (lf 57729259987013) (lf 57729259987013)) (lf 17181671612) (lf 6641602571436743295004)) (node (node (lf 12819243183) (lf 9150621005030519259220) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 909835988728627270) (lf 6107586579) (lf 6107586579)) (lf 3424567) (lf 1144000075715706908)))) (node (node (node (node (lf 1597573) (lf 9371765739143089799212) (lf 1597573) (lf 1597573)) (node (lf 3557187603) (lf 9150593986731289870426) (lf 3557187603) (lf 3557187603)) (lf 12618104422856248672326) (lf 3342663)) (node (node (lf 14161240211) (lf 8043681235024925491252) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 936839987327189000) (lf 103916399583387) (lf 103916399583387)) (lf 123709890896033) (lf 1116978478555529244)) (node (node (lf 8117288054694580748428) (lf 981884781841825846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545776) (lf 7674521155976508391444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856913457) (lf 109960223178824)) (node (node (lf 12282355879) (lf 981890279399964736) (lf 12282355879) (lf 12282355879)) (node (lf 181425458995266) (lf 7674593220167616217120) (lf 181425458995266) (lf 181425458995266)) (lf 1148553160883421374) (lf 819740901605031964))) (node (node (node (lf 13221601413) (lf 8043681230626878980140) (lf 13221601413) (lf 13221601413)) (node (lf 169328347742228) (lf 666609712007053320) (lf 169328347742228) (lf 169328347742228)) (lf 1558297154224275482) (lf 3424599)) (node (node (lf 14295408773) (lf 8486484157588052852788) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 122058139484168) (lf 12685058205) (lf 12685058205)) (lf 57731273482279) (lf 900818890849321012)) (node (node (lf 6510092321) (lf 900822185827434554) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 891813891221798932) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 1008922874092453972)) (node (node (lf 127555698294948) (lf 8265123239698251857992) (lf 127555698294948) (lf 127555698294948)) (node (lf 120960239354052) (lf 8560181050895361425440) (lf 120960239354052) (lf 120960239354052)) (lf 3514795) (lf 8486403079600620503068))) (node (node (node (lf 774704907278172292) (lf 8265123224305089069100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802505339063) (lf 891794094777597960) (lf 135802505339063) (lf 135802505339063)) (lf 1810645) (lf 3457383)) (node (node (lf 1515669) (lf 837769592020877366) (lf 1515669) (lf 1515669)) (node (lf 140200686117039) (lf 1071978764487606280) (lf 140200686117039) (lf 140200686117039)) (lf 1108013067185733798) (lf 900819990360948790)) (node (node (lf 6644097059) (lf 1116994970223034426) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 7231844335302459260950) (lf 1630279) (lf 1630279)) (lf 1144050661371723958) (lf 1117012563684425818)) (node (node (lf 95119232770189) (lf 116555749441620) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 936849889374634032) (lf 6510223433) (lf 6510223433)) (lf 3309861) (lf 1144000075715493916))) (node (node (node (lf 401417) (lf 9371765743541136310324) (lf 401417) (lf 401417)) (node (lf 12953526453) (lf 738678302235164680) (lf 12953526453) (lf 12953526453)) (lf 1144037465621479630) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 9371846809433940754486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 7305604284502109274124) (lf 175926223028272) (lf 175926223028272)) (lf 1949866) (lf 1116994971229945914)) (node (node (lf 12148121765) (lf 9150485886046581620800) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 8560145016600784257046) (lf 57729259986953) (lf 57729259986953)) (lf 1720444884563640382) (lf 774704903586414620)) (node (node (lf 16040452267) (lf 1008926169741606998) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1071965575314260038) (lf 14698569923) (lf 14698569923)) (lf 3440955) (lf 7084360466799689891884)))) (node (node (node (node (lf 1335435) (lf 8043618180232095678508) (lf 1335435) (lf 1335435)) (node (lf 12148170915) (lf 9371981937213971415130) (lf 12148170915) (lf 12148170915)) (lf 16711852233) (lf 3195211)) (node (node (lf 29139004465157) (lf 9371846808334429126708) (lf 29139004465157) (lf 29139004465157)) (node (lf 855787295844221082) (lf 855780690384781320) (lf 855787295844221082) (lf 855787295844221082)) (lf 141302345375905) (lf 819749699241558060)) (node (node (lf 8117414157133615890572) (lf 1008906379606097974) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602263833815416992) (lf 7010456383720266088468) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13577312605488242360368) (lf 1008916276754251848)) (node (node (lf 11879637157) (lf 954873077937373256) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 7674638256163890004000) (lf 1663171) (lf 1663171)) (lf 17249018081) (lf 8264979100320919928860))) (node (node (node (lf 1237127) (lf 9150485875051465343020) (lf 1237127) (lf 1237127)) (node (lf 828761849185206420) (lf 792710503452475400) (lf 828761849185206420) (lf 828761849185206420)) (lf 122610245001371) (lf 3440987)) (node (node (lf 1237015) (lf 8486511179185817124916) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 936853181466918920) (lf 35738356244535) (lf 35738356244535)) (lf 56631493189671) (lf 981883684142137396)) (node (node (lf 12953329823) (lf 9150485882748046737466) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 7674728321559367811092) (lf 13490495683) (lf 13490495683)) (lf 8523800679) (lf 1144030862645379156)) (node (node (lf 11611234467) (lf 9371927884122838220872) (lf 11611234467) (lf 11611234467)) (node (lf 120960239304844) (lf 891813892429758502) (lf 120960239304844) (lf 120960239304844)) (lf 3211529) (lf 954848888681562140))) (node (node (node (lf 1302663) (lf 9371927868729675431980) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 1044916484389896200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690034775) (lf 3359091)) (node (node (lf 50031738724379) (lf 9371783759039157452854) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866551) (lf 6124985642184786214924) (lf 140200551866551) (lf 140200551866551)) (lf 62129454243913) (lf 981884783385329718)) (node (node (lf 11476983971) (lf 1008908578629353530) (lf 11476983971) (lf 11476983971)) (node (lf 1468220762355195970) (lf 8560009908611962896406) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 25233924214) (lf 123154362925152)) (node (node (lf 103915460010125) (lf 981901274516242516) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 8191291214212866113584) (lf 15101206735) (lf 15101206735)) (lf 3244331) (lf 9371927859933582409756))) (node (node (node (lf 663601) (lf 8043618184630142189620) (lf 663601) (lf 663601)) (node (lf 1581241) (lf 855771894291628040) (lf 1581241) (lf 1581241)) (lf 1144037465621381278) (lf 3383707)) (node (node (lf 1286173) (lf 8486457137089800208438) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 828750301761896460) (lf 106115691421881) (lf 106115691421881)) (lf 1957999) (lf 954868683179196480)) (node (node (lf 1482917) (lf 8265096213702441074752) (lf 1482917) (lf 1482917)) (node (lf 57729796874249) (lf 8781695096670051434518) (lf 57729796874249) (lf 57729796874249)) (lf 141304358953151) (lf 9150359765465805717532)) (node (node (lf 4362477613) (lf 1144034160575987798) (lf 4362477613) (lf 4362477613)) (node (lf 186922681647172) (lf 1044957171689521246) (lf 186922681647172) (lf 186922681647172)) (lf 3350935) (lf 8043591158634331406380)))) (node (node (node (node (lf 1597603) (lf 7379562415175108132908) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 9150621011627589025888) (lf 12282388627) (lf 12282388627)) (lf 1843401) (lf 3375445)) (node (node (lf 12147925139) (lf 954862084565925940) (lf 12147925139) (lf 12147925139)) (node (lf 12953559227) (lf 936845484885409800) (lf 12953559227) (lf 12953559227)) (lf 15637979301) (lf 94567060389932)) (node (node (lf 10671579287) (lf 1116992771199991862) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 828750302298767380) (lf 5570617411) (lf 5570617411)) (lf 811059) (lf 1117002667811340360)) (node (node (lf 15637815461) (lf 9150539933640156676168) (lf 15637815461) (lf 15637815461)) (node (lf 14027415749) (lf 936849888300892192) (lf 14027415749) (lf 14027415749)) (lf 3162371) (lf 864776896133988380))) (node (node (node (lf 1155211) (lf 8265096202707324796972) (lf 1155211) (lf 1155211)) (node (lf 34638307680295) (lf 1044912086343319560) (lf 34638307680295) (lf 34638307680295)) (lf 990912328639266970) (lf 3277151)) (node (node (lf 10671546515) (lf 1035926877858742324) (lf 10671546515) (lf 10671546515)) (node (lf 1432213955031851066) (lf 1044942872669356040) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 108203214755541699262988326) (lf 98965107114036)) (node (node (lf 123708011454621) (lf 8265096210403906191418) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646789) (lf 8560181044298291658772) (lf 1646789) (lf 1646789)) (lf 7986798647) (lf 9060614230)) (node (node (lf 6862972516324592599178) (lf 1035937872975020104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1044936279760633894) (lf 16040730831) (lf 16040730831)) (lf 3326231) (lf 954848890426392604))) (node (node (node (lf 1695903) (lf 1116987273641852972) (lf 1695903) (lf 1695903)) (node (lf 12416639157) (lf 882787994900283400) (lf 12416639157) (lf 12416639157)) (lf 1576312652513886294) (lf 3252619)) (node (node (lf 120407194837147) (lf 8043645207327418089526) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833759) (lf 7305577262904345001996) (lf 140200551833759) (lf 140200551833759)) (lf 15638257865) (lf 1116992772206690358)) (node (node (lf 1351717) (lf 1144016568390123578) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 7674638250666331865110) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1153058410315186360) (lf 1117019160754192486)) (node (node (lf 846771849111306380) (lf 1008922872280514644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 891820490707484740) (lf 5839167571) (lf 5839167571)) (lf 3506485) (lf 9371954881531346681884))) (node (node (node (lf 1812127763) (lf 7379562419573154644020) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 936836688792256520) (lf 1531963) (lf 1531963)) (lf 193520556818512) (lf 3539327)) (node (node (lf 18143888187405) (lf 981884780365398070) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 828753600296828940) (lf 106115691323553) (lf 106115691323553)) (lf 16040911023) (lf 981890280943468608)) (node (node (lf 12148056197) (lf 9371900858127027437632) (lf 12148056197) (lf 12148056197)) (node (lf 13490512069) (lf 7010483408616565243930) (lf 13490512069) (lf 13490512069)) (lf 140204310388959) (lf 810733702350274588)) (node (node (lf 106114751783085) (lf 1144037459110920278) (lf 106114751783085) (lf 106114751783085)) (lf 14295916741) (lf 3506497) (lf 9371756731943835041836))))) (node (node (node (node (node (lf 1138821) (lf 819749695953223724) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 139646433362006) (lf 3691421747) (lf 3691421747)) (lf 52232641470487) (lf 3211591)) (node (node (lf 10403111059) (lf 864790092018352180) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 792724797103849480) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321377) (lf 981870490002604060)) (node (node (lf 103914386186381) (lf 1144014369366655030) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695665) (lf 999900281742016524) (lf 141300197695665) (lf 141300197695665)) (lf 7584211049) (lf 1116998269764829248)) (node (node (lf 11745419427) (lf 1144019866924793920) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747652) (lf 936849887898239002) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1153061708850118846) (lf 8043600157037493141532))) (node (node (node (lf 4630683653) (lf 9371810775139363586092) (lf 4630683653) (lf 4630683653)) (node (lf 169328347856932) (lf 1144040757645934694) (lf 169328347856932) (lf 169328347856932)) (lf 52232909905995) (lf 3539285)) (node (node (lf 12147990677) (lf 1116991671688151092) (lf 12147990677) (lf 12147990677)) (node (lf 12953559213) (lf 108863999754248) (lf 12953559213) (lf 12953559213)) (lf 15570862244) (lf 837768495797583924)) (node (node (lf 8191210140627843104918) (lf 8043645209526441345082) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 828753600833699860) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 981901276059746388)) (node (node (lf 127555161342116) (lf 109958679674952) (lf 127555161342116) (lf 127555161342116)) (node (lf 14832771269) (lf 8560172043696106668064) (lf 14832771269) (lf 14832771269)) (lf 3326211) (lf 900805693153017884))) (node (node (node (lf 10537246853) (lf 981879282807259180) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503578646) (lf 792714901499052040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305045) (lf 3490145)) (node (node (lf 1319063) (lf 9372062981116543303732) (lf 1319063) (lf 1319063)) (node (lf 106115691372719) (lf 999913472794427400) (lf 106115691372719) (lf 106115691372719)) (lf 1108016365787996358) (lf 837769595309211702)) (node (node (lf 2885984291) (lf 981886979388653626) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 6125039690877872898070) (lf 14295801989) (lf 14295801989)) (lf 17114783975) (lf 1035947770123173978)) (node (node (lf 3288703013) (lf 9372062992111659581512) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 8560289140584953397286) (lf 16040845519) (lf 16040845519)) (lf 3440925) (lf 1035913683047989276))) (node (node (node (lf 401421) (lf 8264961099116549947444) (lf 401421) (lf 401421)) (node (lf 1515703) (lf 720660604922314760) (lf 1515703) (lf 1515703)) (lf 140202833862863) (lf 3473785)) (node (node (lf 120409073901723) (lf 8486403093894271664182) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588483047582) (lf 6125012663782550487052) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1908937) (lf 981886982408585274)) (node (node (lf 1351843) (lf 8265042170506912530496) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 936849887629803542) (lf 40136939708425) (lf 40136939708425)) (lf 2089087) (lf 6715389547731715719196)) (node (node (lf 16040468655) (lf 1117009263874408532) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 936857586492899398) (lf 14698586323) (lf 14698586323)) (lf 3522871) (lf 9372062967922403770396)))) (node (node (node (node (lf 1138823) (lf 7084387488397454164012) (lf 1138823) (lf 1138823)) (node (lf 3959873587) (lf 9371954915616207143002) (lf 3959873587) (lf 3959873587)) (lf 12618104422856248672278) (lf 3408201)) (node (node (lf 1220629) (lf 8486403092794760036404) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 999890383049900040) (lf 105015911211163) (lf 105015911211163)) (lf 17248821457) (lf 1116978478823964700)) (node (node (lf 8117414157133615939732) (lf 9150566945342316298294) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 6051225691885624573972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7584161873) (lf 109960491614280)) (node (node (lf 15503581351) (lf 9150566950839874437184) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 8191102054232423186464) (lf 14698537163) (lf 14698537163)) (lf 17249067257) (lf 9150404801462079504412))) (node (node (node (lf 11074183301) (lf 8265042159511796252716) (lf 11074183301) (lf 11074183301)) (node (lf 103915996995733) (lf 675616911396012040) (lf 103915996995733) (lf 103915996995733)) (lf 1558295504352788506) (lf 3490135)) (node (node (lf 14295670933) (lf 981883682330198068) (lf 14295670933) (lf 14295670933)) (node (lf 12684992669) (lf 127555697704968) (lf 12684992669) (lf 12684992669)) (lf 61029942616135) (lf 954862086109429812)) (node (node (lf 10805829789) (lf 8043681238323460374586) (lf 10805829789) (lf 10805829789)) (node (lf 46734143692867) (lf 936849887495585812) (lf 46734143692867) (lf 46734143692867)) (lf 8121147495) (lf 1035944471588290644)) (node (node (lf 1400875) (lf 8486484168583169130568) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 8560226086891635212320) (lf 114362766885004) (lf 114362766885004)) (lf 3547567) (lf 900805694897848348))) (node (node (node (lf 1302667) (lf 8486484153190006341676) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 909808493555515400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 3285391)) (node (node (lf 1515681) (lf 8043618185729653817398) (lf 1515681) (lf 1515681)) (node (lf 140200686117023) (lf 5534689831825006821388) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365720617126) (lf 954863185621057590)) (node (node (lf 11208532131) (lf 1144016568389910586) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 7305631311597431685142) (lf 47833655337027) (lf 47833655337027)) (lf 2039929) (lf 1144034161180262490)) (node (node (lf 103915460059277) (lf 1117009263874195540) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965257) (lf 999900284157935664) (lf 7583965257) (lf 7583965257)) (lf 3211559) (lf 8265123215508996046876))) (node (node (node (lf 663561) (lf 7379535397975390371892) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 747685501624123400) (lf 12953526453) (lf 12953526453)) (lf 1008928926708908190) (lf 3219847)) (node (node (lf 8043618172539944263818) (lf 954863182332723254) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 6051252709085342334988) (lf 175926223028256) (lf 175926223028256)) (lf 15973564586) (lf 1144016568994218042)) (node (node (lf 11611185285) (lf 9371846814931498893376) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 8191246163922941165590) (lf 57729796874309) (lf 57729796874309)) (lf 1720444884563509310) (lf 8043555121041219354652)) (node (node (lf 16040452263) (lf 1035947767908483158) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 936859785516154954) (lf 14698569875) (lf 14698569875)) (lf 3506491) (lf 7379508371979579588652)))) (node (node (node (node (lf 1597579) (lf 8264979109117012951084) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 1117012562409291866) (lf 12148170899) (lf 12148170899)) (lf 1745097) (lf 3244363)) (node (node (lf 46732801187861) (lf 954862082821095476) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844155546) (lf 882802288551657480) (lf 855787295844155546) (lf 855787295844155546)) (lf 9445746397716005126304) (lf 864785695515344940)) (node (node (lf 10805829787) (lf 1035927977370370102) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7305604288900155785236) (lf 4765294659) (lf 4765294659)) (lf 974931) (lf 1035937874518523976)) (node (node (lf 15637733541) (lf 8043735289215570313288) (lf 15637733541) (lf 15637733541)) (node (lf 1794251) (lf 8191147090228696973344) (lf 1794251) (lf 1794251)) (lf 17249018049) (lf 9150422815860589019164))) (node (node (node (lf 1368199) (lf 9371846803936382615596) (lf 1368199) (lf 1368199)) (node (lf 846776247694688404) (lf 101164465094664) (lf 846776247694688404) (lf 846776247694688404)) (lf 999920078253867210) (lf 3490139)) (node (node (lf 47832446984211) (lf 1008905280094470196) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956091) (lf 999903577189629960) (lf 69823350956091) (lf 69823350956091)) (lf 61029808136231) (lf 1008905281637974068)) (node (node (lf 15100813471) (lf 9371846811632964010042) (lf 15100813471) (lf 15100813471)) (node (lf 14295802051) (lf 8560172037099036901396) (lf 14295802051) (lf 14295802051)) (lf 8523800663) (lf 119855827861590)) (node (node (lf 12550774955) (lf 1008916275210747976) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 909828290939273254) (lf 14027448523) (lf 14027448523)) (lf 3227913) (lf 8043735265026314502172))) (node (node (node (lf 1433735) (lf 8486511174787770613804) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 693636807732150280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825498701915) (lf 3391859)) (node (node (lf 1270046982634954770) (lf 7379562420672666271798) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 140200551866543) (lf 6493920523659648335884) (lf 140200551866543) (lf 140200551866543)) (lf 66527500755017) (lf 1008906381149601846)) (node (node (lf 12013854883) (lf 9150593969139103825978) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558448218178) (lf 828753600967917590) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 25233924200) (lf 1117015861950873696)) (node (node (lf 846773498580123812) (lf 9150566961834990714964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206729) (lf 891817192172601406) (lf 15101206729) (lf 15101206729)) (lf 3375413) (lf 8486511165991677591580))) (node (node (node (lf 1204243) (lf 8264979113515059462196) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 882793492458504200) (lf 16711688377) (lf 16711688377)) (lf 1144036915530023070) (lf 3408255)) (node (node (lf 18143888236565) (lf 954863184077553718) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 7010483400919983849484) (lf 106115691421873) (lf 106115691421873)) (lf 69826572574823) (lf 954868683447631936)) (node (node (lf 1351813) (lf 8486457142587358347328) (lf 1351813) (lf 1351813)) (node (lf 12101532530700077023300) (lf 6051252716781923729434) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 141304358887647) (lf 9371720694350722990108)) (node (node (lf 62126769446957) (lf 1035951066443415638) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647124) (lf 8560181070686570725444) (lf 186922681647124) (lf 186922681647124)) (lf 3375425) (lf 8264952087519248678956)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822284272944942678060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 9371981940512506298464) (lf 12550824099) (lf 12550824099)) (lf 2040033) (lf 3391829)) (node (node (lf 14295408787) (lf 9371900851529957670964) (lf 14295408787) (lf 14295408787)) (node (lf 12685107381) (lf 999895880608120840) (lf 12685107381) (lf 12685107381)) (lf 1900740) (lf 981879286095626284)) (node (node (lf 12819095707) (lf 1144014369366868022) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 7010483405318030360596) (lf 6644359235) (lf 6644359235)) (lf 679987) (lf 1117002668079775816)) (node (node (lf 15637880997) (lf 9371900862525073948744) (lf 15637880997) (lf 15637880997)) (node (lf 14027415693) (lf 999900283084193824) (lf 14027415693) (lf 14027415693)) (lf 3195139) (lf 8043645193033766928412))) (node (node (node (lf 1269899) (lf 8486457131592242069548) (lf 1269899) (lf 1269899)) (node (lf 30239992635415) (lf 675621309442588680) (lf 30239992635415) (lf 30239992635415)) (lf 15101305051) (lf 3318163)) (node (node (lf 12282159251) (lf 9150620987438333214772) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 936857579513495560) (lf 106115691405495) (lf 106115691405495)) (lf 135805726957799) (lf 98965375549492)) (node (node (lf 15101075617) (lf 8486457139288823463994) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 8191291198819703324692) (lf 13490495621) (lf 13490495621)) (lf 7986667575) (lf 136348502523990)) (node (node (lf 1417261) (lf 9150620998433449492552) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7305766428382346068006) (lf 13893198023) (lf 13893198023)) (lf 3195163) (lf 9150539909450900865052))) (node (node (node (lf 1695919) (lf 9372062976718496792620) (lf 1695919) (lf 1695919)) (node (lf 12416639157) (lf 909809593067159560) (lf 12416639157) (lf 12416639157)) (lf 1576329145188302934) (lf 3375481)) (node (node (lf 102814874558611) (lf 7822320307239519846454) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084410014100092207262) (lf 8559955859918876213260) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1908967) (lf 1144014369970962486)) (node (node (lf 29140078338053) (lf 9372062984415078187066) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177416278150) (lf 8560081966206000955414) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2105565) (lf 1144040758250029158)) (node (node (lf 846773498580074636) (lf 9150593983432754987092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 936856486981271620) (lf 6107603027) (lf 6107603027)) (lf 3522869) (lf 1035913683719208988))) (node (node (node (lf 5570224147) (lf 7822284277342989189172) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 999887084514967560) (lf 34638576050203) (lf 34638576050203)) (lf 193520556818464) (lf 819740903148535836)) (node (node (lf 1279039888305635348) (lf 1008906378532274230) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744817) (lf 828759097855049740) (lf 141300197744817) (lf 141300197744817)) (lf 17114718415) (lf 981890281211904064)) (node (node (lf 1368103) (lf 981890277923536960) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7305631313796454940698) (lf 128106595147973) (lf 128106595147973)) (lf 140204310388927) (lf 9150395794262824747036)) (node (node (lf 12953460911) (lf 126451354222678) (lf 12953460911) (lf 12953460911)) (lf 14832803989) (lf 3522881) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 1204357) (lf 8043600165833586163756) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 8486511200076538052698) (lf 3959857203) (lf 3959857203)) (lf 47834326425623) (lf 3260743)) (node (node (lf 14161207443) (lf 9150449850652492824628) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 101166210138120) (lf 105016045559979) (lf 105016045559979)) (lf 123710025113761) (lf 1035913685262712860)) (node (node (lf 103914386137229) (lf 8265123229802647207990) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197630113) (lf 5903633724897170210836) (lf 141300197630113) (lf 141300197630113)) (lf 7584211025) (lf 1144019867529101376)) (node (node (lf 12282290339) (lf 8265123235300205346880) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 828753601639006240) (lf 1663051) (lf 1663051)) (lf 1153061708849987774) (lf 8264961085922410414108))) (node (node (node (lf 10000375941) (lf 7822320301741961707564) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856916) (lf 9372063008604333998182) (lf 169328347856916) (lf 169328347856916)) (lf 52232909840411) (lf 3359063)) (node (node (lf 14295474325) (lf 1144013269855027252) (lf 14295474325) (lf 14295474325)) (node (lf 12953559197) (lf 111063023042568) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 864790093561856052)) (node (node (lf 1318945) (lf 9150449853951027707962) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 7231916391796985692180) (lf 14161600707) (lf 14161600707)) (lf 16510501042) (lf 981901276328181844)) (node (node (lf 127555698213028) (lf 1117002666804428872) (lf 127555698213028) (lf 127555698213028)) (node (lf 14027366541) (lf 7674737335355692335136) (lf 14027366541) (lf 14027366541)) (lf 3449251) (lf 8043681221830785957916))) (node (node (node (lf 11610988677) (lf 1035922479141011500) (lf 11610988677) (lf 11610988677)) (node (lf 11437512780695877238806) (lf 101165002031112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1843421) (lf 3514795)) (node (node (lf 12416458901) (lf 7379535399074901999670) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372703) (lf 1044949469739221000) (lf 106115691372703) (lf 106115691372703)) (lf 1108016365787996326) (lf 864791193073483830)) (node (node (lf 2886000675) (lf 1035930175722405946) (lf 2886000675) (lf 2886000675)) (node (lf 1613957) (lf 6493974572352735019030) (lf 1613957) (lf 1613957)) (lf 17114783927) (lf 119856096477274)) (node (node (lf 103915728511147) (lf 981901273039814740) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 882806693846089776) (lf 1712209) (lf 1712209)) (lf 3178789) (lf 85769423863836))) (node (node (node (lf 663565) (lf 8486322028001467220020) (lf 663565) (lf 663565)) (node (lf 16711622839) (lf 101165404733448) (lf 16711622839) (lf 16711622839)) (lf 140202833862815) (lf 3506553)) (node (node (lf 120409073868947) (lf 900819988549009462) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371806279240076607646) (lf 828747003226963980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16040681643) (lf 1008908580172857402)) (node (node (lf 11611185315) (lf 8486403099391829803072) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 999900282413105174) (lf 57729796874311) (lf 57729796874311)) (lf 69826438225983) (lf 7379472334386467536924)) (node (node (lf 11745452199) (lf 1144030862041284692) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 999907981276201030) (lf 14295916739) (lf 14295916739)) (lf 3359035) (lf 6715425585324827770924)))) (node (node (node (node (lf 1204359) (lf 7379535393577343860780) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 1035947768579670106) (lf 12282405043) (lf 12282405043)) (lf 12618104419007622332438) (lf 3457353)) (node (node (lf 29139004465171) (lf 900818889037381684) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 936842186350477320) (lf 102816351084699) (lf 102816351084699)) (lf 15101206689) (lf 1144000076319801372)) (node (node (lf 8117414157133615939724) (lf 9371927874227233570870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595480224) (lf 6125012668180596998164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7584161841) (lf 981894678989979720)) (node (node (lf 15503646887) (lf 9150620994035402981440) (lf 15503646887) (lf 15503646887)) (node (lf 1695947) (lf 7231916398394055458848) (lf 1695947) (lf 1695947)) (lf 17249067233) (lf 7379535384781250838556))) (node (node (node (lf 13221666949) (lf 8486403088396713525292) (lf 13221666949) (lf 13221666949)) (node (lf 846777897163571364) (lf 693631310173929480) (lf 846777897163571364) (lf 846777897163571364)) (lf 12765570287405265141786) (lf 3359067)) (node (node (lf 99516339626117) (lf 9150566944242804670516) (lf 99516339626117) (lf 99516339626117)) (node (lf 7084401006900703232156) (lf 130854232637448) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57731273252903) (lf 98965106901044)) (node (node (lf 106113677910173) (lf 8265042167208377647162) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459205866317692932) (lf 1044936278552674324) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121147479) (lf 116557293158484)) (node (node (lf 163830185680930) (lf 981894677446475848) (lf 163830185680930) (lf 163830185680930)) (node (lf 120960239353996) (lf 855785095410728998) (lf 120960239353996) (lf 120960239353996)) (lf 3383707) (lf 9150485866255372320796))) (node (node (node (lf 1433739) (lf 981879284283686956) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 936830091722391560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810589) (lf 3457393)) (node (node (lf 101165808402580) (lf 837769593765707830) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015911309487) (lf 5903624713299868942348) (lf 105015911309487) (lf 105015911309487)) (lf 1908841) (lf 954863185889493046)) (node (node (lf 11476967587) (lf 981886980865081402) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 7674566193072293806102) (lf 56630687899719) (lf 56630687899719)) (lf 206716307161192) (lf 1144034161448697946)) (node (node (lf 97318390243469) (lf 8265123246295321624660) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 7674737344151785357360) (lf 7584096337) (lf 7584096337)) (lf 3260711) (lf 981870488190664732))) (node (node (node (lf 401441) (lf 7822257255745224917044) (lf 401441) (lf 401441)) (node (lf 1515701) (lf 792721498568917000) (lf 1515701) (lf 1515701)) (lf 1144037465621479582) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 8043735279319965663286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 6125039685380314759180) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1654954) (lf 900825487650652224)) (node (node (lf 1417381) (lf 954868679890862144) (lf 1417381) (lf 1417381)) (node (lf 44535120437257) (lf 8560181045397803286550) (lf 44535120437257) (lf 44535120437257)) (lf 1720444884026638398) (lf 8264916049926136627228)) (node (node (lf 16040583343) (lf 119854284357718) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 999913478834339920) (lf 981901281160872082) (lf 981901281160872082)) (lf 3522875) (lf 7822230229749414133804)))) (node (node (node (node (lf 1335443) (lf 9150422824656682041388) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 1144034160576168026) (lf 12550856883) (lf 12550856883)) (lf 2040021) (lf 3260747)) (node (node (lf 46732801122309) (lf 8265096207105371308084) (lf 46732801122309) (lf 46732801122309)) (node (lf 846779546229620890) (lf 891809487940616200) (lf 846779546229620890) (lf 846779546229620890)) (lf 6913024067) (lf 900814492534374444)) (node (node (lf 12819112095) (lf 9150620988537844842550) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 6051252713483388846100) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 109960223391816)) (node (node (lf 15637815463) (lf 8486457146985404858440) (lf 15637815463) (lf 15637815463)) (node (lf 14698537163) (lf 882806692772347936) (lf 14698537163) (lf 14698537163)) (lf 17248821441) (lf 7379562406379015110684))) (node (node (node (lf 1630343) (lf 954857684774584364) (lf 1630343) (lf 1630343)) (node (lf 846777897163456660) (lf 891789696731021320) (lf 846777897163456660) (lf 846777897163456660)) (lf 999920078253867162) (lf 3539291)) (node (node (lf 152835740327954) (lf 9150593965840568942644) (lf 152835740327954) (lf 152835740327954)) (node (lf 69823350956087) (lf 891820483057057800) (lf 69823350956087) (lf 69823350956087)) (lf 108203214782563847118798918) (lf 1008905281906409524)) (node (node (lf 12953329821) (lf 954865381355978810) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 7674737328758622568468) (lf 1614019) (lf 1614019)) (lf 8523800631) (lf 123154362794070)) (node (node (lf 12550791339) (lf 9150593976835685220424) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 936849888703545382) (lf 14027448519) (lf 14027448519)) (lf 3211543) (lf 8265096193911231774748))) (node (node (node (lf 1695879) (lf 9150593961442522431532) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 720658405899026440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825498701911) (lf 3424627)) (node (node (lf 1270064574820999186) (lf 7822284278442500816950) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 140200551866527) (lf 828743704692031500) (lf 140200551866527) (lf 140200551866527)) (lf 66528037642313) (lf 1035927978913873974)) (node (node (lf 12013887651) (lf 9150620990736868098106) (lf 12013887651) (lf 12013887651)) (node (lf 1468229559387742274) (lf 8191102048734865047574) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 17249018089) (lf 1144037459715145824)) (node (node (lf 792728653582860428) (lf 9371927890719907987540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329751240) (lf 999903583229689918) (lf 123159329751240) (lf 123159329751240)) (lf 3391797) (lf 1008892085954936860))) (node (node (node (lf 1543675923) (lf 837768494254080052) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 891800691847462920) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 3441023)) (node (node (lf 18143888236557) (lf 9150539923744552026166) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 7305631306099873546252) (lf 106115691421857) (lf 106115691421857)) (lf 17114718439) (lf 105562176667712)) (node (node (lf 12148121765) (lf 954868681635692608) (lf 12148121765) (lf 12148121765)) (node (lf 12101532526851584983048) (lf 6125039693076896153626) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 141304358887615) (lf 8043591149838238384156)) (node (node (lf 7583834161) (lf 123152819290198) (lf 7583834161) (lf 7583834161)) (node (lf 1531270608053633044) (lf 8560226107782356140102) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408193) (lf 8486313016404165951532)))) (node (node (node (node (lf 872488965) (lf 864785692227010604) (lf 872488965) (lf 872488965)) (node (lf 12550824083) (lf 1117015860944175200) (lf 12550824083) (lf 12550824083)) (lf 2040009) (lf 3424597)) (node (node (lf 99516339626131) (lf 981883680853770292) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107373) (lf 1044931877552914440) (lf 12685107373) (lf 12685107373)) (lf 1900708) (lf 1116987274648551468)) (node (node (lf 14966579355) (lf 7379562422871689527354) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7305631310497920057364) (lf 13356277955) (lf 13356277955)) (lf 1666396739890462770) (lf 1144024265575612488)) (node (node (lf 15637881009) (lf 981894675970048072) (lf 15637881009) (lf 15637881009)) (node (lf 14832722117) (lf 7305766425083811184672) (lf 14832722117) (lf 14832722117)) (lf 3227907) (lf 8265006121918684200988))) (node (node (node (lf 1400971) (lf 954857686519414828) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 693635708220506120) (lf 34638307581975) (lf 34638307581975)) (lf 14832853205) (lf 3375457)) (node (node (lf 12282224791) (lf 9371981916323250487348) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405487) (lf 999907975236206600) (lf 106115691405487) (lf 106115691405487)) (lf 131407277777095) (lf 1116991672695062580)) (node (node (lf 1008911880453079196) (lf 954865383100809274) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14295834821) (lf 8560226080294565445652) (lf 14295834821) (lf 14295834821)) (lf 17114800375) (lf 139647037456470)) (node (node (lf 26941055131685) (lf 9371981927318366765128) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 8191210143922015158310) (lf 14966972619) (lf 14966972619)) (lf 3244315) (lf 9371900838335818137628))) (node (node (node (lf 927837191354269830) (lf 6863008549512073887796) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953526455) (lf 936831191234035720) (lf 12953526455) (lf 12953526455)) (lf 123710025195727) (lf 3408249)) (node (node (lf 120407060603027) (lf 900819986804178998) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588751548590) (lf 5903633720499123699724) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16712016103) (lf 900822189115768890)) (node (node (lf 1315075282931302404) (lf 7822320312737077985344) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1646665) (lf 855785094336987158) (lf 1646665) (lf 1646665)) (lf 2105533) (lf 136348502524016)) (node (node (lf 11879702699) (lf 9371954912317672259668) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 999906881764573252) (lf 6107619411) (lf 6107619411)) (lf 3359031) (lf 9150620974244193681436))) (node (node (node (lf 10403094675) (lf 864790090273521716) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1044923081459761160) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 193520556703776) (lf 900805696441352220)) (node (node (lf 1279039888305635340) (lf 1035927976699150390) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744801) (lf 7453277316283856453644) (lf 141300197744801) (lf 141300197744801)) (lf 17114718383) (lf 1008911878707740736)) (node (node (lf 56628540137507) (lf 1035933474257289280) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 7674566195271317061658) (lf 14027399367) (lf 14027399367)) (lf 140204310257855) (lf 6863008536317934354460)) (node (node (lf 12953460909) (lf 1117019159478976598) (lf 12953460909) (lf 12953460909)) (lf 14295802005) (lf 3547567) (lf 7084369473998944649260))))))
set_option maxRecDepth 524288 in
private def p24635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349a697c4571a5b3274695c47d1a53191433c4d27993a0fd430f86769a4b07fc1894d2380fe03a2690c49d1a3f0cac1f94d1d83d20b9268dc1eb0391346602481dc9a2f138c24f4d158c4a08142ee82249a27115423e4d1187b618741f94d0f84da08da682c4410a560e5421a8d0509d134361a184009a1705cc1194d0988ae11f2683c2a302e608da682c4f308a215a2681c205056e0912680c2a30ac533fe107823299fb0d0c2514cfb8bd6313c6514cf9836a30d267bc61f0bd533d609d830c99d311046744cf1888633c2679c64108f533c6070843699df133c24e4ced8656311a675c1e905c533a61ca843499cf0a7c2b14ce58a5e154c671ccab05d904c6098805e99c306d42754cdf836a0a4266ec2070509336e0ff830a99b332cc66bc63319ab19842a94cd387ba10b2173c1e9051a0b9a668c44f054e017c01d810e999f110421d437b863e0dec1ac40b7847e02da666c0e901da022c21a4ccb889a158a193c3270a4d0d56155822e80f708fc03d85b90301060e1aa8182828f08fc03b81470b7202da181c3070606158a661c3dd0851312e107822e985f0c042b14c2b83ca0802614c1d1040119ce17182e5054219ca612c44b0ac519ce10b82968cdb0b0402f45c983c6048c66141af824619b20a2c145035e17240af466f862a0d4a336c1ef185119ae103827e8cc708942eb85f705d5168661785a08cb717b431a84288cb3074c2b142f985f2158a32bc1ef0a05194e24083d68ca312442b1464d83de15dc171464b86761272323c5fd05d9174e19185268ba307bc2bb82e48b9317242e942558c8a11ea126c24d0a4609521aac5d106a918ae33186568bff198c31545e38cc6178a2e1c66f0b85167e32d859e8b93196c2e4459b8cd6166a2fec5ff0bf917be2ff85ee8bbb17fc2ee46458c8e191231ac6470c6918b6323862c8c47191c31146118c8e184231ec6510c95183e328860e8b4b19cc2d245cb8c7a172a31dc64d0c751676336859c8c0319b4300451f8cb2147a2d2c6530a3d00062d280008b47168c00045a18b4200022cfc59f000116762ce80008b37166c0004c19807e312a0e4c03f0391064601a8190837700fc0dd4c09807e3062060c0330181012e01d804a980300f460440eb807a03aa074c03d01d103be01e80ee86b700dc1ad435d806e0d72192c3251855186601a8c008217163c2b140d580f203d406a410982161584084407b847e01ea243c48718490c462ae856106150c26188855f061117ce2f9861899930eec1d74cc780ee02da662c03d023e330e1dc805e998307f402f4cbf86320e2a309c66d0c2532f601f81df00bd32ee24783d68cab19bc32a851e9973032c08645f18c9a17c265bc05d07ad180e32d86028c1717cc3054cb599560bc203dc07b016d32ce1ef8453085532c60f182e2995f0ad41754cad8cea17a633785e88c2f14ac22a85e4839f00ec0e78616995719842fc45ab8b56188a654cc4108f9329e295855098cf19d4318c66f0c61179e63385e68cc3198c3304ca58c5a191c33c461d8cde1872651c207044d3286132824e8beb0bac2fa85e6993f31f41124c9d8a6a115c2b64c9b840e0892173c11d05cd32662958c978bba17fc33485529903083415c82808ce319cc3388c80992b0eec02f4c93840e324a2dac65b0b69324e1128c5f0501324633985e6991f31f42a84c7f840e193e63f85508c2f00a4025460982760c4a2e8c5d10c7a18222e7c31908120d5a1dac041076a017a2dec66d0b7917062e0864d0c2d03b601e80ec8b7316e432685ce828f051c0c045a98b52193a61bcc0f0a9d304e0b98c3681e300f407842e18a56304a16fc2e100b20b7a2f2c3c909ae31122d6c5ad0bc9317e62f85e6991b0fd4645c6230aa616ae2d58666991314ac64085af8b5e19c2643c2810a3a10aa642c0d301f9320e31182070b56176c1134c818a5615b262acc550bcd31fe1138c7d8cbe175e33785d698f7197c2a945a78cc2169c2fc82ea8b5f16bc32e855298f30f6c1fa4c778a720d3c2054c758a3a089a639c52b0aa531c6094847c8beb16bc2fa4c6f8bf616ac322847c98db19142d585fb05d931ae1ee842a98d314dc2b64c678b5e17d417645df8ce6177a138c2710461319623d8c638c3a19bc32045d98bb20bb42d385f898c319c462fc6730ba93176102822698b711042b146578cae147a2e2c5c50c3f198c30f4c598c6a191c2f64c578c3618be339862e98ab19cc32e4c538816186c313c6730c4d31462e28c4f8cc61762626c2a70ac5312e0f481ba9893112c1a183aa988f11041ca83aa988b153c621c47b188319843318642987f16342ad4c3d8a6e0adc1214c3b87b60fca0e4c14f039206ea61cc2c3052530de13582a3045d30d614f829698671644618c2a50ac50d6601b8358985f19342dc4c2d853a0844117415182a2149a615c037077a0d62614c3c500bd309e22383ae984b0ee4611c11908d9308622383b28927014c09f448b87720f5a237c1e50a0511ae249848b0ac505ee237805b08d505a60bd81690039307e1568562983b0a9c60dc44f0ac530660a981ba982f111c2b14c158106022c0864c138aa230462b58c0f8cba30363398670981714bc2a94c09811603aa603c5310aa530161f383e90039300e10682b304fd30060a981e703212ffe2298bfd87be10a25fdc34f06e9) (q (ReplayFast.packedGroup 6 0x194c6f78b3909ba2d04138875501962cf45564b4186be015c1b4836b09ba032c1eb8bf094a329442aa4b399682194c59c835f00ae00dc0658dad07ae37b25a0c653006e032c5524b3d89ae1d4a59cc65307fe3762522c65f0bae3172329c653006e292c522806d166d294632f861d07f1291601b8653167212045be465386be015c528836906d6291459f865316812916528835f148a36a41b48b2d1653067c590c06b165129165288369148a120424280691641291659e848f00d22c8a0a5c19f148905260a581490b4929465238a51019a2902528ca511bfa12046fb4dff8b56153a6fec35f1b5237de0388a4e9bdf0d7c02b8477079637bc6fb8dfb87ae293a6fbc4771bed2ae61b18ab89bef37bc1af805707ae37da308c6110ccd37e634581290e0937de1e58df181962aa26f7cdf1019637ba6fac3d7167d37ce2eb822a9be30f2c1af8057006e37c41eb8b369be30f2c1af83651b522ccc1a18dd89bdf0f2c1af80571bde0f5c5964def86be09c421083ff006e0d7c1e58da91bdb2f946f5c36517b92df61af8da8963b041c025410380a6003c0018103163a0a740584aeb95d62df407c8af695d703ec07a8aea9bd315546f3c5ab1875379628e85170815378e2258d0c9bc314ac2b44ddf872a13a26eec0490765376e01980ce9bb30d7c13884209baf014c00780eb1b3a03c26b7c0b1019d29966b78554947f28bc5208a2b01ee28fa517ca2f146203e45324a2f81f603d45174dd59b5a2a92138c4e304e1371e01b8aa506ce2ab25fccc3f1b8d2fce01b8a7f06ce29da138c27904e22fcc5fc805700a630fc2394bf397e6015c02a805304f230fc6e382e5083e1c7c6eb86ef056e11cc5eb4c3f8a7e30fa6e6c127019d37061508dc097e709d42ca827109c6156c2a0855917f237545f98dcc9baf107c3644bf3806a2fcc5dc4dd5883e1c526e9c3db18ed374638480950cfd373e01b8dcf06d20dbc5984dcf806e292c1b08a489b5b0da41b78bda97e712bc5f94dab8a86098c6c04bf9806e36ac5fc8373157d36ae1b483671591198e10286628ab3015c02985588ebb0adc5df45598a7e11ca138c2710ab236cc02b8053083e11cc6d5427184f2105c20f8db31b8e37441388dad0dad09c66d98dd11b8e014c02b8473083e01546e6827105ca2f5c3ae8dd30a760d3c6e74dd38e3e0adc377475d8e020adc3ae4dd1806e00d46e5c541099509c60298db300ae11cc6e68417083e16546c085230a5215046e58bd71b9e37441a7875d0ea21cb415c86e908f60a6c320830d0c3a04dc0648c790d0e09c404a86b89ba3014c6d9805708e62f5c2ca8417083e1c7c384871305721b7c23d829b0c820c3430e8137019231e433f8271012a1aa26e7c05300ae11cc01a873f0e6e1ce423d863f181a15a425a84ad1789372e1588dcf1ba20d3c39f8dcb0e6d37463ae8dcb0ea1373e38f8dcb0e25373601b8be69b9714a46e4c56d04ab095433c4dc780aa014c01a8033049a150c1298d81042e0b8a6e2c2eb1b8717f433d4d31855a34c26e0c44301c204326dfc5d7044d36f614e85629b7700d401982d31b73085c12b4db782ee128a6dac0350066083c1294db384f236ba6d6c6c90daa1b446d686cc9b6300dc01a84ca9b5f14fc2718c3e9b5b0f6c63b847b0c4e18fa6d5cbef1b53015c1eb4da7806a00cc164824c9b4b180c30a4da389f213126d0c5470b09367e0258d9d8542306a6cdc349005a128a691cce30aa92c760818d229293187c2fc465b8b1e14b4297852913fa196c4f784611639196e296852f13fa14c44808d9b05620b4c4a48d9d08a2160428b85150cb536762c785291639196e27484eb070e06b432d827e9b3714bc294852d13fa163c27b85849a670a6c6994d998536158a6cbc5450b053656296854e9863165c6184d5f8a2a145c6af4d938892125269cc25d1a712bd62a382c915e9364613a8d809a3713bc68d84e89b1f0e541d84d8d836213aa6c5c55d071e0eba6c4c4550851361e156804903b10d061998341003936165438bb106ca2eca6c1c5411b0316542ad4ae9807600fc5744d7f8c4e10326bec4db093935ee22782a71af316542b14d77808200f422184389ab30144020803b1ab135d62d08cc69ae704f4189451f8a3e188c1f94d71889e0eba588cb1b162203dc56b4d67887a359a6b7c65f0bae328a6b6cc97044d3596153803b007a3592568cb1701ee2b426b5c2b905c135a632f85d71935359e020803d08c210e26b2c4490276043a6b1c3dd07e935862ed862318f1357e1fa8d5d844e2dee2ee8624963b13dc2c14af58b22161a574c16b03b52b6656c8ae8848b14c41224ad995b22c7407c8af495d32ba45bd4245848a16b62a985ad0cd1356e020803f09dd35661eb83ae9aaf11542154d55826e0c32315c62b0ced34961528d24962715841894ae9962603ec5744ad981ea03dc56c4d5382ae149a032c06500de28c26a8c5330ad5353e08b805e9a9b046402f4d4b87860d726a4c14f0375078e08b81e305f60b72338c6710cb9351e6a1805f007a0a5a6a2cce3180d0926633842a8483090428b82489a8700fc0f4805e9a83022407845b38b3a16ca69fc031003934f62c785829a77152429340c1823602140604d39841e0aac1184d37823a0a340f482dc9a6b313c2fc4d33857a085c1484d31889e01240894d2787b6) (ReplayFast.packedGroup 6 0xddc51c8367033e28ea329c10707362a9c0a580cd0ca629ec0398a6e8ca7041c1d0839b154e018c0388a38891b10cc0754107954e052c24681070ca6033451e839d00de018c5194a3d94de0e74032465386ee2a9c246814b019a031c3298a3d063229cc53a806f152929ce03b8035004a0d8c5408a6d14fe29cc05b85b70b3a050c0ce8a6a95030d8c0128077006a01bc5498a85153e02dc2db859d028606745404a3d94f201bc54c41c9850e0722329c14b00aa014c51e82f3157a194c564c55f00060a7c6cf4abd8ac20ec251ec10706be28be02b861307ad041e1bb8aa7091a041c0a580cd00de28f2329c26505b91236553814b06ee031c244819f0ca512261af819f019a015c1eb84890902123420e8a2e957301541398200945f0154029800f060a158c10082ad03a20a7c0748a2f0d161a0c344840909ae2b22553c14b019a0ddc1b2836b150601a455383a7174a01ac0cf8b8e954f01a41bb814b154e0dac066819f00c22be2553c06902960334030806b15e12a0e1bb8a8302952a862aa83dd1c112a0e1b480cd00d62a0c1b4836b033e01a45d64a978d5e0d3c35c4a8380d22e4a521c3ef0a4d1946322847e890b0bc423f86450bf5052e063814b152e2aa46e38073152219440a580c70066296403b8a9715520ddc1b08aa3090a16dc6e38035150e126c54181430b3a0c6455383a100ce28d2242ca4302960ddc54b8aa906ce031c0198a5900ee00d45438037016e2a845248aab090a0f2c13887550ce21d5c2c0857f155e12d426687508ca3008c0cd8a82829701ac030837706d20d940a58bcb178e0e9c57e414b80d201841bb836506be015c32883d715720e9c0a54ab9891e2bca328c03706ee0da46f6806116060ea40348b4100aa0c0c100804903a2194424945cb8b96057a54bca971485292620480b886ef00dc55c837714920d7c525806d17c92ae60668a48952f0d7c525c057197529261bb803714922e6454b8b91157200dc525819f17552ae601b806115ed2a5e035837694970dcc1b88ba7074e2e8a524c06906ed291e22083ae9487031c0468dda9483014c0078003020a37bc0254613888e2b521bbc03700aa2a940668a7706ee01c455e848900c601bc51b8a9715aa0c146144377806e2a940668a7706be36a41bb46118396012a1bbc0711579040e2a7861106ed031e1af8057018e0f5c3098103006e29045528aa306c22aa2520c1030c26290a51ec03714ea29ec1b08a768ca700dc3298ab7157a0db4560465395722aec1b08ac6820f2a541b08a9a818f184c0818037020e194c51e8a77018e292a51eca3d1492031c53a4a3d947a123c0658a40947b0d8451e80c714f5194e0838613020600dc5528aa314e20d842478aa8820f184c08180370ca6291c5528aa306c22aa42448063146a2b5458e810705522932329c613006e194c0658a4a95ab12342b14acd8066296c1b08a5e95730d9c55c46538206184c3294a43819628f66e78a4e8ca728f41b18652947b128c0ce80cb14a5194e0658a488c27184c3298a3d091e01a45214a4d801e000c20880b0948700dc58f80cb173128f65be86538ca60dbc309803717ca032c59b4653806e040c3098bdb01962cc2309c36906ca040c1af8057006e184c6f683d7091e01a45cb461382060d941b580cb166a067c0358b268297123c5cb41038206032c0a545cf806a2a2c0388a6c8297194c58d814b147a2b342e7836b167e0e9c0308adc8b9f00d45278a4314a60e6c2578a4d0b9e0c64302861307112b360a58b29159a293c1d3848f1456018c5204acd8206052c0cf8061159a0e9c5904acd80d62b5251ec03316160e9c566803300c228f2594c14b1636040c1af8b2d06d62d0c6d48b28860b0c146174b4380ae37d2596c0571bf5052e58d810306d20d9c529807302952c6e01b8b1b165a2cdc01b806d14952cb606581029637040c5be80cb006e123c58f803700d2292a528c61106e9040e01b8b2d074e040c580803700c22a92081cb2d06be2c6c1cd8b650ca611440198a51148e296455384091b5212342b1810314ce10e47054a518ca62cb41af8b1b00ae00cc1b58b4316d2102452883d696872e141b58b2d06be2c6c1cd8b650ca611440198da9091a29442b1834f0812040c5b18b430872109c26e874494a30cac20e872314a21cf25c2cb2d06be015c01983d7091e033a58dcb2d06be015c1ff8b8519762c6a5c2c0331b992cb65c28b2d155203240348b9a970b2e141b48a47019237c25c2c0371656032401b8aa500d22e625b2c653006e157422383a508820e7c6eb8b8516ca2cac5f28be31706109c064874108f22e625c2c55d0882375c1cf83a5088e2aa45238aa714ce109c064874108f229c25b2c55d0882375c1cf83a50ca600cc1b48b6517da2e142048e0b884e1cd2704c5ab07e5381e094847e9c0b13c434d4e0398ba1b42700c6f303ea1cba6fec75f03ea1c126fbc1ad180519c63388ca69bdf0a7c0744b1d80062c7259ec5311673323c62e46539672194c59e8def090237da6f7cb3d0ca637bc6fbc0cb155537be3298b39167a12146f780cb1be301c45384def8ca62cf46f84dbb81c2085c1494b9d8a8e36ea59ecb390ca62cf4240848500d22e726eccc9719452e7601b80cb16832e6c1b48b98967b01a406580c917392ce66f78b39167a1d441a78736967b))) (q (ReplayFast.packedGroup 6 0x10a4731842c9cf311442144e778a62322c1824c439886154a6abc3dd1aad39d619b84a291e714c429688f29ce70cec7294e71826e0c22737c5370ad5003601e800d1cc939b672f82909cd71a4427886ba923314ac298852d123139a60b284a29ccf32cc2298cf29cc703447314117822e04326c7cca71b1d39961498295007e397a731c4511c19398601e803f0529397e10e821f0039397601e803b022138367068e569cb70b0c1864e59814e100272bc5910586161a72ac5250a420b4c1284e5389ca1272728c45319e62ffa727c19b0945393622b82551bc1392e2a4818f09ba131a724c203044937166e2856a94bb0af452e4a5b88b2296a723c4591bc10f0e26584c707860d62722cd2d056e3712721c4570b8135f619f8d7c9bdf11642b4455b87be37ba177c12705dd137e26f855a9b07137c6c14e41842e0b4c1494e2b842e0b4c1484b4387ba2d0a54cc29b153216447154e3f856e32721a2c44b008a0d141d94e3d9952154a71dc165093d38e6018802d080138de10b85430a4d38d61ef88368b4f169c2a84e339886329a718c2b70cc538860f88e2093e30f6c4f84df39be6153a620c387188138be102865518f538660c78e189c5b06b40ed4e2b858629aa6aecd5d07f138a622b85689c4f150c131824e9c4b0d3c26a85530cca18f425b48678a5a219a5a5c12905e118b6322862d0c4614d41ed84571695388e0ad849e97db0f6c5f68c5c993f327c6034a5d84be2972710c12705e1387e133855a9c3b08141124a7388860a845394d79853635e270dc29b042e0af41494e198a92297270bc09517e538561028e1097e7357c5f94e13812a357c5b24e1182b60892707c3ed01ce10da706c52315052be604a8af89c170b4c2a385868c8f191c33d4e0982de0752535ca6b0b0d37ee0008712993f081464f4df5808e07622e2c5c518f137ce32f863117fd2d965b285529be314241754c7d98fa15526f7c459085137b61528d789bbb04a41e4847e952b163454a4dd780021c6a377c0010ddd373e0698cdc9b8f07a408e82e299e718c46794da981a233726c7cd95117d35461568049157932d665a85529a7314741124d2d8a6e0adc2b54d07825a017a649c2d31925335e31a86790ad1324e2a3858a98bf317c3354c8d856a329c62a866a98eb328c63e8ca698af151c1274c418a56335c5b14af189a22e14578867698730cac5664c3789a23652617cc610ad530a626b854e98130cec6be411b89ea13441704085823602140754bf38aa62a4e32f85d70c3a2a4a5f6cb7b07e92f8e0ad8bcb8656128a5d6c3d707652e9e26e84c4974b056c5d1cc9f0aa92e4e26e849c95330b0c54c4b7d89b22df25c7c4d909392af60ff8abc970b14cc27a856896fb15042624b659be6197a5b1c3dd1b112d2e1f9840b06c211ea5a1cd8918ae0fca5a0c4550ce12cd6627863296070f6c5814b3199160fe254cc59115312cb623f8c410aa92ca62ff840a964f115c15a81291a592c8604a8c78963b02cc2064b1b8676128a585c4dd093d2c0e2978c8c867b0cf41d94949929231e2522ca45180d2be62ee8c5c95ef0d1c0bc84a295e319846534ae98fc202544f24adf89ea354256ec11500bd2b5625785c0959b05bc2514ac984c20932563c2b519252b1600086a8958705bc24f4abd82de0772559c0010cfd2a9e0008708953f04a407e4a9b89c2132254cc4e70b112a5629f8586952731d41fa46538a5e194a547c4411b1d29d62218a74891b047c2464a8b889e3772032c06b00c92a1615b8c6884d709ac6834a83853630e251ec591147907260f481c895030aa45744a7b814a34e253cc1e7181129d6070843894e7038421b8525052d29be1e281eb00bd29ae291829094bf16ac6054a5589c6295252ec217049d296e29a856894ab09d461f4a418586161251ec2c91b4128ee2a484ca947314941294a3384220a741494a318b1e161a516c02d0161194e1ed840e8be714e42978535144d173e04a8d268b9b0f9421b45c18a5630dc2b445af872613a21c5c14d03210dde0da81d4829704dc15385910619031e015804a80f3113c089400180f200041bb835f00ae031c195836507ae2b32063c14b00f20334019800106ee031c52b8a5b00e2297c1d380631459031e066803306d22df42d7407980020ddc2e6807906ca123c019806916960e9c0308ade80f31734240848f006600041bb80c714ae298430980790b9e28b203cc033074e290452d839d14aa0c5452e807901ea109c1c585c101ad173e01980010b9a123c0318a568b9b00cc0008a8314be052c01980cd00e2295a2d7c069169d12262258400860b0f741f941478ca2199a083c5af0ad1019e2e6818080030ddc063814b154e041c0338147078e03342e780c706ee052c553810700ce051c066830500010d5e2d38554800301dc53c8bf30632126c5358023028600042f98388860b0ddc063814b154e041c0338071028f03340a38a3d028e0334244804300c601945374147819a051c1d38a31091201bc519414786be033403b803515862a2c53d8a39063201bc54d8147017216ec3058357095e067c563414788122b140a3827103a30d0c2104147875200d4545805500a600442418563060a0744564826503760b7454781471565019e083839b154e052c06683a10ca628ec0338a3d80c629ea51dcaa70296) (q (ReplayFast.packedGroup 6 0xc0a5868b016202545844d038826156439e85ad0eae151c36d87311a061904102847d1bf618942ee8227024e00cc6d84dfb824e00cc63c8db1811a2daa681c0330c3a31e404680950d1604dc5b5c273019d1d5e20985590e7a1cc41ed85ad0a52015c029803508e61d8437f87570e92108437383831a0628ec32185ff081a102c5b58a8d178701b45e14d03806619d433c861d0c62191463c8d5708fa023404a80d1024e1a2c06782a7089e32e25b5c5290ada15a411f84b50db615243ac47578b5a104c2ac87610dfe015c02984730e7a1cc4294852100661d5c2b68a3b0c82187463c808d012a1a2c09b8cf10dd6033c15c82610db528ee23d807108f91d5e01986750cf217a430e864518f211f40468095024e033c3458261054e110c678810d0db61bac0688c808dcf00dc37386750cf2187432283f31e3a11ea373c529006e00d4019856d0ad20ac427984c91592152a2acc2710a7e15642ca87530a42110437347538b5a3b7422b84550e69104e2d680010e2609c429f84130ea31c2c22b871e8e6f10fc373c6e7086d1c4e00084150e351bfe3b084570e791b9e029800f1b32158c15380e88dab1b4422b86dc8d6b02541fc45ad8e6e00d437387510b5a1ad4000871309c22daa2d6c6e70ea216b436a80010e26138451d45ad8dce1d442d6805700a600dc01a820500021c4c27084c909e6340c3ab84730ea608fc37f4d03806a1b9c3a8803700021c4c270875589ee13223a9c0350dce1d4401b80010e26138426484f31bf63c7c3aa46ff8b5a1ca413986ff1a5a020c61e4729806e00d45d9840917711b9e6fd87550a5e1d4c37380010aa21c4c32f861d093a0cac19f8c3b0e512dae1378ae182e6069a373cdfb0dce1d52531c2bd15911d4e0008b6a8dcf13443a945ad9bf61d5429785530cba189c2ef8a63099e000438985ad082a1ca432984af0ea228ec36a86e704e609bc37f86b51a061d5c3a0c5451b611b9e53184cf0b5a37ec3aa852f0aa6197431380010e2610543948653095e1d4451d86d5006a00dc26484f307b610342288c0d0066000c52c81a916a614842a287571a5a304422c82b90dfe1d0437381ff19e2012c0308ae096a7133c6d84a3b806e00d451d4a6394c600040198b6b16d203340348b5296d713943894a6380021c4c01984e514c508ee5b9857d0af62dac5b8823b0806195278fcc110ead3bbe01b803500662d8412684b51ddd16b601a803316aa37ec3aa852f04ca09bc36a86b5040a16b41234dfb883e37ea66fc29f19bd372e01b80351b953c7619583c707092af61528abc9cb7164472d4ed380923b4a76dc2ab1db50dde14f837681bf110c06f4eeb853a3baa0fdc1fb00bd3c462c7843d1e2114062a285010b093c6e24e8e3b06813c6604a8ca29e2f14bc63d4f1588ce1252642cc8518a331446514ce399c615426a6c1e51a993c4e16682cb00bd3c4623084949cb70a6c72d4e8f9d1e3ba2787c45518d13c362758a7909993c2e01d804107613c2601e8041087519ce1a1849c801b0a8401e803f009a013c339800c9e0f05940c3821902b13c160c381588be714ac2f94f03803a037473248a9912e0c144544f01856a30bc64d4eff837e0baa77ec1bf0cd53bee01e803f052d3be62af81129d6f010475b4ef782460a4a77ac2b7056a1ff2779c3b908e53b1e29083c281bf037c7634ef188e610e20efc1df03ca13aa777c2b105c13bb6018849c9dd708441184eb78642007205cc077017117662ec82248be717cc75b4ee9856a0bb24f8cea313e22752773c0db086d3b962a48bd10a4d3b8e15a88c6810f094c04385269dc30d9c1b98aa4813f027c00e4edf8426085400e4bd184322f42762cec509d52f4610d801c96bb2d742048bd0982314ac60841078a56041a28ac51507e53b763ab874d08a61cfa096c3df08b231da078c113022204b40784e498bae39226b8c0491ae13b6e0528236849f149412748cb856a0adc4654ed9856a09fa76bc9210572235a76ac8f91286300c4bd4cad8886036c21d456f856a09fc656856e926f24dc22c89388107178c33b40818102020c2934dcb89b2372a769c44f07613b4664d82b518bd3b3e37384570dc53b366b48ca69d8b13bc1e0816f1d893b2e15a8ade9d9300cc02982e304993b1e1f684369d8b0ab424f81d509ba11ba761c4b30b493b060da8ebf855a01240b781da9d7b15f4293466d857e19b275dc44918613ae6295853112391a5e00086969d6f14cc4ff4eb582b60682759c4490542042a758c31f06b5246648c854e9d5f0f741ed89ee9a03165c6804ead82d208ba755c2b705d53aa61ee83db12f93a9e29a8ca50ad1370e6e1856a9d4b0a8416b80d9052538d61ee8e349d470f741ef89cc9d430f4c02f4e9f8c360fd274ec33508013296652840c9aff35fc32e4c6788aa355c6338c689d37023463c4e2f8a6238ba74ccb7b07ed3a0e74185d4849314d41ef8459049215b203cc04500f13a5e068810c9a5734ac2b64e9584ea360a749c45508ae27ba748ca8518c23872747cd35044d3a361df846c9d17006c1f74e898c5e2ffa743c45308f93046608855299b314bc66c4e858a8a1612250c17309413a0e317842a9d0331941824e7f88ae2e12015c02b0221347614b8d1d052539f629989a29b23138c6c84cb9819a32e20c4c189099539ee22885869cc7) (ReplayFast.packedGroup 6 0x24c2f886a7057616b429486f708ae1c1c2a386c70dde327c0ad85530cbe187418e84b08c0f2f2c18245f18b5a04ac2f846058d0633c437145f18a5216b42f0c5530cd217f417886670c8a01cc23f45df856a3b3a2d8c03700662d7c2048bd48b4b01cc17843e180ee0f8420642bb8b5a14a415d85530a33199c32284b9825611f225bc4e5034912a60f881a085770aec2d680930a521bbc25484b1882a1bca254c6ef0aa6199c322865f0c3a00dc61d847b06560f1c2728384882719743138035082a1bcc1ed840d047e2a2454642bb8b5a024c20985290aa619a42fe86670c8a197c31885230dee1b44638868305761c8c23e84a9095701bc17544a985620acc37182a1052603440708c6b0e69104e29485ad0aa6199c32280010126148402b80530a8e104c37b84730e16322408382b518e213cc3718683082a33c439184e918821cd222ec6f7056e1b42209c5470e7d10161508292880717a412243cf80a600cc0078261079e0af40748137014e033a1f1c441086d0f3e01a8033159108f61ca8cce8127104c2d6809304790ce60698cb2863701c423d423d8a52154c11dc6670c8a28ea0c1c037157e12d456540b984e6396a049c23b0b5a104c0c180b9063614a42a285530cbe18742eb84530b221144049874506721ba411e8c9b0e5a0d4e0ad831c8673151c2a286d70a420f3c678843f0d0e1cb405ac09518b9024e29485470aa6197c2eb84050812114c2c8845106a6024c1f1823d0d9a1b8410280b51946326c011833887c700041f140938002024c1f1c70f082a1c92049c5d70a8e14a42908cf1079e10fc3668681040a02d462e809306710f3e2c88d9886a7187463c807d012a0d4c369867d088631321a9c0970a52081419cc001006e09cc3948aa502fe00e432a85b1092e166a18dc5ad0a5200cc2a9865f0cce175c32282730e760f3c23f8127019e396c0468ca30dc501f603e807707e90aee00084150e15091610382808173060c11d85ad08261d4c122873f00021d4415d8ecf040e108c29480330aa635b432f808d00ee02e412085e90b6e1a0c2de813701ae033c64082610da10aee2d680010ea209143a984510476104c294852119e21a0c15d86d5040a09046b642bb806a00cc53142458b5a115c2098753047614840008c0b0ea2197c2eb861d05761bb464d8ca302b6023418d868f08860914399831d979630ea15dc4130b5a302c32f861d00021d4422b875308a208ec2908cf10d1e0c6c63c82ba8637025415dc4150e65060e1398182848b0ce42004183848a104c2d68c0b0cbe18740c180010ea2115c11d8247882a00cc3998c79011a025406781370d1d0916209823b0306091436885490e721cfc1308037006a00cc5b08b55095e3bba122c73f0ea611442d685290a42081400087510aa6091432f82b90bae3b3c678868318ba090604a84150e45060e11d84130306151c36880010e1608142a287390b22159422882e90a5200dc0198553048a197c332865d0562175c31e85df0b12091c279817f057612c412084ab09ca2dba15dc0010a32090418d83530c0a181c2f8863b057611746518c9b07c6008c2ce42418a5212dc268873a8307151c2a28451047616b4209852908a6100c36b8745040a302c32e85df048e060c1ed82410e59060e3138001081e05242d2831d0305100e2d684530826114411d85290806154c32e85df0c4e103c2548205048e12c62598e2e895314a42a385530cba189c207834f0cbe187436986c9096212a42948ec2895300d401984a90b4912c62c885470a42081c362829b19e219f42b1843f16421b32201c0370066100c1398b608483164411ec5210e6d08ee2d685210d5e17842c88a9708a2114c358823b07b61cdc356423b8d5e2a5c2f08413158a11442c885290aa6197c332865d0c7a177c11e823b0a8e1a8c2a286b90a52091c120851b0562162427984b909a21aea11dc6270a52103c2a386a30a8a1ae401984b5096612bc11d423d8a52151435c85470d46154c32e8451006e10245ab823d04e61b9c2be85a509622faa5abc2730e512a5e20986af0a522a5c5628c0b082a1974356862707b6102a54bc529082616b435785e10a8a2a5c35485530cce191432f861d006610543568c7908fa02340938b6a9513199c322806908f908ee272823a8dcf00dc11f827317a9178620985ad0d5e015c02984730d86115c2f08035006e2f040198b6d19122f9c11f82610d4517862d686af0d86115c02b805308e6104c01a80330bc22a345ab86e7178a00d45468ac507062f0a373c6af080e1534267836b0d521abc3618457082a1b9c35645e18a5200dc01a87570d72152435185e1080e2a2426784c915ab13cc0834a8980662dc42708ac48eaf12d456a45e1991208fc6bf8c0a8ab300cc11f8b66882716b420986bf0d5e09c429f84570d85104e2f084130ab21d5c2a386db0e7a1cc42948037006a2d645448bb296b30f6c01b8273161231e430d86250c4e1774207823f17aa328c16186ea961300cc0468095019e04dc3454a89806e00d454480cd00d22e222f0c4130ab21cf42d68d0308a61d243ab85470db615143ac87310a5200d40198409069e1c6c58485e1095312a45ac83830702311a2f0c20507b619542f08246961315143ac834f0e3600cc25a84af04e62c242be84e516e52c263988033001e)))) (q (q (ReplayFast.packedGroup 6 0x56c0b9840284b31e7c1fe865f0bae0ae43c382590ef2326c0ad87d7096212a427882a50edd12c627a8b0b0fa912a63cf83fd0cbe175c15c878704b21de464d815b0fae081c3ec825f05621974606861d0bd2378422884f10ede07fc55e831103aa06b414280d1094633f419583a10f6e10e418287cc84b30a8c0b9825888bb0e6421a44138fb21f5c26884d70faa30243d443fd8fae0ff4203c4f10edd100e64d877887fb07fc152816f03aa0f843ec8ca707c7133c24f43e19d2a09d42718dab0c32068a1e7c2611ce1096612c8c4a806300c475b42ff9bce31ca0f3c03f03ce017a17bc2ff05ee158a1a9cb95172210245a3431d89ca2b0a18dc2611b4d0c5620185f685c710fc2e642bb83e23ad212bc12705f639ec23e42478c3a1832120cd611945060e1588e7a82ff32a460540b78a5e3762049c0930b5a02dc0bf86c31816115c33386450a5e0c6c71e409382fe02dc02b805308e601f42d680930482091c06682650daa060c36e42478b5a099400086d50dba1b2436b810709e6091a0c1cad5006a115c0838183171a01a45464183806e12d40c180691751090603e80b702fe024c2d68c0b0cba303402b805308e6090422b8c9d1c7e14bc13984130ddd091e01b80351535090603e80b702fe024c605865f0c3a17a42eb80010e3e032c20a80cd0e6631e404b82730e0e387412086ed1806070c0a242418b5a302c32f861d18f20254347809718760f6c32e8627000214bc13d8dc10ea61d342058e3d19b20c5406a85bf0c060cba049c5ad18161974606865f0c3a000402b805308e6090412b8093048d095e12085ad1816197c30e800100ae014c2398257048f091c38f4257981619746068001006e00d40198457193a041c5f38bb9056213cc3ab824d0dae2a6c36442418b5a302c02b805308e6090412b86d50a321b1a12bc5ad18161974606865f0bae14bc01a8033040a024c3838e1d1ada056c04680cf024e12a465a4093806a115c0498c9c8483015401a8033063a3b2211dc15b099e069a0bfc0b700fa1abc0bf808d04761cfc295803518e6376432f86e30bae2974701417f80fa02dc357817f04771cfc37b8c730cd217f4000870b0b5a015c0298473082a1c8c70b823b0482095c09582ec84af1bdc01a8033056211746dc85de848331cc32e8c0d006a00cc5428c890da20ac415a82570a4a181211dc73f0b5a31cc3a9851882ff01f405b86af0e7e16b40bf823b18e505fe000870b0e7e015c02984730ea614ac20a872304820aec0bf8c7285770f642a9865f0c3a3482120c52b0066133c2a7865f0bd2187415d83d907ea09043418443026e0a9c067810d04c2034407086d119021b8a15dc52b099e153c0bfc65f0bd20f8c068817f0da232045f982410c0905fe02980350066003c1308a5d019e04dc07440b7816e05fc39e40b780ae014c239807d0b5a015401a8033016e023406583e104e21d8435f82bb0db6093412982b10a4a085c64e8d270dd60b8c33a8731079e17a405383fd086e091434580d30e910aee065808d06a61d8415d8d27080e08fc39443e18b5a17c437f40b780ae014c23985ad07c2000405b84b104e102de0668037006a00cc3b086ff0d7e375c20a8731016e09cc0958704880f00cc0348a60816f29f45918b8d17522d440108091016d0f8602b805308e616b401980cf024e05fc37f86bf05760d4e3898730863b085c12942bb8ec214d401a803307b611f432086430c7e18742ff8c0d187631e4206840b193a009458483e105621c1405b824d0c7505fe2d685f104e102de203853508ae11f4320863f0c3a30340a48c3b193a0c542d080b6812715645dc407d812616b415d817f04e21afc2d8807d0a8e375c36d84150e620c74093847d06a6190218ec2710a5216b418e85471bae1b6c20a8731006a04ac25c43538bae18741a98e1c89730f6c23e86430c9217fc2fe840d05e20bb411f806b14d901f62d8809305760c740bf82710b5a14a403e85b30e620f6c205824b8bfe190c25c407d857605fc1388dd7082a16c40bf82710576024c18e805700a611cc03e863b006a00cc3b085ad0e62092c158824d019a04ac5c6424b9a5e349c5df8127011a092c067463b8ec2015402980350db60b943ae407d80ae16c4029847302fe09c415d876101260c7435f85ad00aa16cc398807d0db60b9415b8ab500d234ba03ec3db0a5208e42a4875906a212d425985691d4e19d430e865518f201f410480971ae916ce15d817f04e21c4a2d8c2bb02fe09c439e417f857616b40bf863b0e7905fe35382bb0b5a1bfc2a386bf01260c742a2875908a61d2422885210b621b4c20483511bae16b401a8033082a0334065873102fe04ac5a2417f9bae0d7c36d803302fe04ac52b8b070122025c2d980388da70aec35f8093063a14842d6803700661b4c37380cd02562d32369cdd7082a1cc436d85ad00aa014c01b8035019a032c3698cf10dd60b741598bbc8dcf0aec6eb84150db608fc04982bb0d7e148439885ad00aa014c01b80cd01961b4c67882dd173e01a455846d3806e37e43458095163d16c636d8dd70b5a114c3a4845100aa014c01b803500661b4c5b08bb3047e16c416e8cf11bf2124c5cc46d3806a00cc2048b55095e13945b446a78b5a18ee29f85f1800212c620f8750863b16b438282710a7e1c1c22b86f68577) (q (ReplayFast.packedGroup 6 0x151c2308a30864f0c9c2664b7b96f6358a6e1c11f01d9354e2f5861f1ac5179e15985e718a1074e19b839b1aa600720e6c1cd03a6128c1d084ee9b7f034c66e8d7f085936e628b8dbe9b632b2c49a4dab8b0e19146d2c45118e135fe1c38d75835a13ba6b6c4cf1585181e2aa86070cbd35ae6b485549aab0ad46554d53836613ba303c61d0c0d353e0ad83e2862b0c541764b2d8792135c5964d4d9a3e128a69fc03b03ad32ae1768cab194d34ee00c800b016103f604a80fc9a4313ec274485f81a63a0c651477f90be1dfc04a88c882db05840b6801c9907320c6b14c5185660a0207ecc5101f9343e2718ac286fb128c1be849e9a0718640c881ed09d52b1e0ad8ac699f703d4774422996f608a267ac47f18c61ad266dc2b5048924161ef845908150ff6298852b120902ae26b83fc813b0274055801c999713c44254cb38a6a38a23b7c3910edd123614f848c9953112c74e4779887a0e322f9c26f0ef1079e01a81e6802b15942f94005802a0012258c4e3096132961508f02810f086c0434c8f8a5e3892006c3eb1d8d0016002800c96af086469d49ab933e26cc22b89aa87170e2c0d4443388662d5a17ec13306110bd617a82fd0ac528e62908a38990f37545f243d5888e0f5419d83aa98c311ec21483c7070e2b52242c1290909291e22b8dc8820b04145234c558a0e38ca5a8c25f16a12e7e2208c3296a316445cf428f851e37d472f4b1d87b22c745a84261854e0982629c4e51e35312e223810a988b0f746b1842b1883023474b4c35831e2b22610c1391b25304e159828101ea35125f5cdff06092f6615281ff1c112f2e26c8daa81fb025407e4bc589ee13a25e1c4ef09d207ac2814bc1837205625dfc20704512ef62718daa973f2e7c2c34bbb85862e7c72b46ff8b220a6c37f4baf9ad231ca5d4cb1109462a3c308c0290c212e7e2c8830d06161bb42c24b958cea2e462f48631190d2e3607480ef023e10d2193c32706b1145628a85529713165c6cc426184c235525bcc2b3057225b2013c10f004e043246cc8cb11b12dd627783a103b52b6e2318ada96e7006c0dd81eb0b5d2dc61378eda96df06d414f81da81d703ac0854b6d9c3a3184696423585523b7c11a48fb8546343a12ec20f04ba02a411946c38a6214bc36188fb0a5a392c4f646c396da14ac29789f282d70aa40b586c296db14bc29684f713d92dae1ea8c2096d3114c5024b6794123a4c50b4b6185360c325acc56106192d5e08f8e8c96a314842928250969b165c1538cf4968f16546d58e27032e0c2a5a2c09519060fe2591c603164313cc58fc1ad09d52c662268e58962f056c67e4b15836a13ba588c39509dd2c3e1508cca961b05bc5854b0983de353a583c2a7061d2bbe2ae8ef8959f140c1e084ee88b7084422d4a2b959e28aa56bc26506112b3e0348acf019a2b5a576c3b9090211b2575c57b0a4d10c623a8431086608f2573c1e519292b962e98d3e904b33ec122480d897a149a2f8c5f116211ffe57287ff101a0ae44124ae59dea202c159881887170e2c0d54ad1853e2b4256dc4431dcd2b5622783aa95a700bc0584ad1986a04741484a7d88e229f402f4acb856e3b8a4c2c8f912860acc4bd494d929a24141598984957f0f7c2054abd8a6a39f255ac0a51cb92ac60b98b0a8533010401f803d052a0a642b0852508752a6e0fa85f4952f301c62a8c02951b112c1a18f0a951311240854a7d80a20134020803d1de129d601d803f0abe076a536c29b1df5298e62c842c94c3081c7474a5f95a22c3252ecaed16ea03e458b4a579ab20cec7854a51807e00f410b8c34947703e457747d7809e0802315caeb0c551f562c686e88f5300fc01e87868f3f0a9466d478785360a523bcc16b1db51dbe00c83eb0b43333c2d084348ebb00740738e64871b0e3422f84348eb3059c67e475782de33f23a9c2b51b863ba2047c20b011e089a3a8c4e106491d360f784ea8caf0f0432b4745871e13a239cc0c504a11cde2988c8f1c391cd60da8d3284b309643ed47298a62338a392c7d9012a277211fcbbb16d208fc5ec411982320454706471389ee13aa37fc2c306151bb61e28d4c8dd3150c70f46e7872a29d236ec3c5077e13a236bc11f1ded1b562a284f7098d004e1ba82470609004600d8013002200241508e6c8da711546f046c78a5e114c62243898a6a32942b640eb887a11240754317862e0e246d2832e8d4f30ec1ed8c528c070ae4106827e891b06d414a82910112123427745f18d4e17c430146c384b6312a353c0fb0c051a3e07d80f515c918fe5ea84af175d093e290824e8c770edc1ae45f598060acc2fa46398b223c4c2c3462b8c562b6a302c60515a518ae58f80f71629181658780f71631180e57980f515cd17c607c8b788bbf0a9c08745cd9aa606ea2dec11d051a33322d9c83309e227022d8c5310a5e237a140c20d0501168608f80e88ab3136424f4519887a118421b44b994be30ea25ac15b193d12c60b9849e89533b7c00e809b0461116e14e8234882718ac2b640d788b6035c2de8638880f13d42688d6a88070f5c1c783b087fb29442a742598f3e0ff432f85d704b209d42718dab1b021e1c2918c13093e38543bc425984b21f5c3cf8793080613c43b781ff06ed100e0b7840684b31e7c20987d907fa197c2eb825905c2100c25887d68807) (ReplayFast.packedGroup 6 0x1a1a15dc055063a2ae211fc05504de07c4052813f006a13940d2815b193e1abc25c832b1ca504fe02a82790d16015413786bf012a04fa11dc58f1d09029e1378054814b0154052841f082a032c36d86cd014e19f436c84f11a621a4a053c0551c2e09bc35140a5819a015602a8419047e0ffc2d680a70e4614bc052868102521782052c7231816197c2eb852f006608ec067808d014a1ab40498dd918ba1b845ce86cc84771c8c60586690bfa049c064823b0d5a29ec77586cd0c7e1b8211dc723181619a42fe803504460bc403e81f104761b3475a8c9e814f1054053423f80aa029c11f8253882a1cc202ac0a70836106411f82bb04a61afc270805500a600dc01985ad0b8a29ec05280cf1dd6049c16e873d16be2f54176840918dd171611f85ad08320aec12986bf09c200cc2498df9019e0bb439e808d1291138601a80330562093436d82b705661d843758eeb053a28cc04680a501a21a2c39e84e10b5a171454f44e180a6003c07542bb857616b41ffc41b014d0aee20c825300660aec0938129019e0ffc0468b02857700cc01a82bb049a0ac423b82530832138453d8db50a521782270cce50d5d0aee23b841904a60aec27086af15c61b442a986690bfa17840528eeb0dc618fe15982ec8bc310642498a7100d632d2270c2bb0832094c093812907ff00cc3578683014a033a15dc03318160f6c32f861d07ea02346e68c0b0cce1914270847f00da0ffa129c0a7083200cc11182bb011a106c2d6807d019e049c31f823b15c6178211dc0350066093412982b10406176411d8d228c7f106411f80a70576106c019808d0b5a033c093863f0e7a114c3a483ff0c9217ec322847f078e17dc30e8ced1875192603582f08c7f00d4019847d0c8219242eb85fd05da0bc415881f1049a138436d8eb51c3913865718e3c87ff00dc0198a5908122a9215dc0a7047e2fcc09fc2230e7a106c0498c790482189437585dd173a317436d40a7847e04fc6ed80a7015a2a9c6eb8ddb011a0004581870a814f04fc6ed808d047e375c56280a717e62a9a053c419027e08fc6eb84110b5a376c00080370066029c559870b025205fc5a48409173104fe0198035027e09341588127083208fc31f413f827e2a9c093823f1bae000420c86c90002301c15d8d450cbe2b14159861d0dbe3bac74d870a827f049c09f832b047e375c00084e10d92104460385ad0e160ffc33383e50c8a3a1c38744e1827e0cac01a8033147210441ffc05309c104fe20c823f027e0ffc0938033006a0934158863f9bae0004672870a87ff375c6ed863f154e10441ff80a70b5a2e5c0948ab28c7f023431f8bf3158918fe0008db50a8e1c2c17f871e827f000411f8dd70d9214c402985530cce191431f812701921a5420885ad027e1c2c743844d0e1e0f946864695847e375c00086c90a62154c32f861d154e30ec385463f847e375c00086c90a62154c32f85d71bb6023462e8ac50c7e02b4553463f9bb6023411f8dd700021b242988b30857714c42a9865f0bae00d41028225057632d2270cb19027d08fe11f84e317f108fe271841f00aa014c61f82e50832000461f8037006a1b2438f82b71b9608fc31f871488331bbc272841900aa00d427081a902de0802270c419006a069a11fc035006608fa20cc70309c21bbc20c86950e09106620c82708d2b1bbc717854d09c211dc34a826f09a201f45a987008d2b1c1437b85ad0a5e1bbc20a86951c7a1bec03886c68d2b16b438286f70a5e154432f861d0de630ec621832b078e311a270c4e104f21c12270c6ef0d2a1c0427086950e0238cc3a087069c5f106c2d646958dee14b426885510cbe187434a8e2f0b591a5622884530df633a41ca83e509de1bcc61d832b151e13c434a81cb094538ce3818e2f0dee16b429a845704e21c14283c1070a0e310a717c41b0ddd38a62928dff1c4f06e414b402b805e00aa712c5d119c12eee14d82c31cc22eea571c52f0a621b4256ec0d31ccd297e27484ef03d617323edc32509d105360a6849e81f703ec52f47c38f9a1f0c22c87da94bb385c4cc4601807a2b7207dca5d01f603d457145b78d6a0254114424981a60922197c5b70c020cba1fec52f07f9387e60284009c130f7c4b8447588ea11b2701c5271bff0fb41f5801c9bf7246c4c882b312b111d623a858f0b0937d66908bc2945b28b456984a29ad3138c3744bd3962a0f046704bcf97a610245e74d1d836613aa613c29f036a0762537c03f14dd238e4718911069e23f2607c05b07ad2dae22a845313511e366b4854e8ddb301c6078d2c8cb30e5c32c468d85be397c68e4659887a117c21c46478b0a1bb42c343af8c8e2b7a177c3af018e0eaa009c2ad0f92004c29c8b0d0fbd004e00982ee8a2330ec123837485df1d5c32c842080270ab43e487570f7a19643d782a50f420a7c3ca855f00260ac415982b50f1a1f942a38da11462114427b87df069e30e43534013961a0ab43ab87bd0d1a1f443f086590f5e0a943d087c90fbe30e41a784d30ac2157c18286a70026189422883c70a2217f417784948d1b0ab4345868d15ee0ab42b0829f0ede07341ca8b11184e06cc0d8801d1d420fb4071823c8cb30aa4156877d06760a7c3ca87c90ac2157c251815b0cb2346c5d48c9b16d60e1c3e885d51d121f626f3c15b193537560d98f04899b))) (q (q (ReplayFast.packedGroup 6 0x23a20fdc0d903f519fe6ad867e8d5b0234354cd311c420d4a352ca790e2509c61568270864f14941934117823a045a03ec46100f900060008e288d47000470f469f800229ba300c0010c011a6e0008e028d3300046ff469780022eea323c0010c8d05b6000816c813b000404e41d38002074a346c0010d190a3e000828e846b000411a43b580020ed234ac00115c900c600080308d270004573469180022c22345c0011dc91a26000875c8d0f000453e46838002330231cc0010c711a060008e6c83f700040fd467f80023c4a33ec001192912a600084a88cdb0004629466380023292324c0011a0d18fe0008eb68c13000433645e180023b7a2e4c0011d4117160008bd08b7b000472f45ad800239921a0c001068113860008cbc899300046a144b78002351a098c0010261124e0008cd0835f00040d7447980021722236c001198905a6000816880bf000402f401d8002007222ec001180910660948e8688033a1c321852f19a90fc62308ce8870b13c44194349812a090218dcccd08710aee2a382ba850333dc14042fb8566198a16ec4f110550aee00082c916a109c602481da84db005c745426b8692366c200425784de30b2129cb11051a08f211fc3c508e507562208395162216f421c40eb800237fc22e801c81d313dc67040e788c234f204fc0011d59024e16a84ff0b0901f614d8e0d01ce0394075405789ee365a029c273061100de220839519d210e460e83ed01d100ce636847e80070004057809e8003014c001827500a6000c019841d04e2114401b80930002105c54a82c3083e2b14553870b0dbe09040468dd1026e033a01bc4b10007094c2d680570006133c13580530066067c0ff819b04ae08fc333864503aa033c47d807d006e024a0eac08d047e197c2eb805303aa02b4049831b15c60aec16e826c857731fc735426d8d8a317435242578006094c1f884e50841094e00184cf00ae106411f826b08da023420d8411154e197c30e805303fe31e4702873a847f014c1298ca70a9e0c6c297873e83ab1cbc27886988007000c02bc26b00a61d7c0ff823e806b05dc24f400380a6000c136803515c1003e2cb813d0619000e0298003001e106412b859708da04f45268d93169a114402b82b103a9015e20c846d011a014c09e84110636118472d8ae3154e31ec2eb861d1ac6015a12bc00f0832014c01a809300022b1418d86c9096a069a0eac00105f5015e3588ca30dc900de2c88256801f000c1358053006e0e1420d841501260cac18d8ae30aa6197c33385d70c3a191413980530066003c09b80cf1cb602341fc86ad19461b82007c0530b2201f42d6825703a9000e135805300660f1c007800308f2106c04985ad00fa164418d8ae30832310c15d80ce801f014c153864b145d000e0078003019202c420a805688f3292c02bc41900ae00cc0678a4d07ad0ffe2238d0084d709ac0298273006a13940d4426b87fe104402982731bae124c029803500020684135815b08f109ae13580528927375c1ff8053006a00040d0815b015a11e604986a91b4e327c36443ff87fe1066139805287ff10846eb8053006a0ffc00087090cfe068420c815b1c261aa2236c053006604f4067441980a6165c1518d7287ff165c153860885f7322438f42dd8192396a15dc45105f6161a129cae30a9d0756019800f000635ba0d2c4551889029e1508dba80ab0acc77f8c0280a701541328052814b0ab40ea405380aa000402980a504f21c6a052c0a700a62b1400087170d92106401b8035014a069438a84cb0992151427986ed0e3d06962688e230e6d029602a800100a61b240538ac5040a029438b8531099e067c0ce864f1ba20d4c2788696814b014c02a80010e2e1b2420c8037006a09bc5628cfd02b606740b787370d2e13440fa87151c62132c2a2871e80a7069402980a500aa09bc13c819d02b605bc20a8419006e00d439787310d5a0b7439b8e3109a21ccc3aa872c834b094c02980a500aa00d413c83ff099e06940f884150d020aec39843ff80aa09e41298053014a106420a841b0d020ffc09485ac87ff1cc429884190e52154415986690dc217f417881f106ee0b72129c05504f2014c12983ff00a6029423680a7082a14c4356872f08f215442688b0d0e5911e620c865f0cd2175c2fe8c5d05e202340938d3088db015455c8035096d0ffe029813f082a0b767008698827f07c41a94053806a04fc0f884b700aa09bc0ad8053083204fc35d81f502de1a42029c053193e0292029c05504f204fc16e81f100a601546fe869f033a0d4e1568d1885bb04fc02a827903e200d46fe869f02de069209fc05504de014c02a82790196033409f875f1a6208fe278869e827f015409f8053083603342d683db083200dc605865f0c3a0fcc195823f070a067c1a9812b02fd08fe02a85ad1816197c2eb80cd0196029429e8037006a00cc1e38383188634c455c81a516ba056c70e8c090d76134435c413f80a6015406580cd0e7613c4698869a80a7029409f823f00a61a0c15dc4190a6232d40948e2e80a708fc20c813f014a301c33485fd083616b45a58493180e197c30e85ad18760cac33386450a62015c02982bb05ba0e0c1a98c4307fe311c23643ff80da2a721a9c037006611441a98479179e2d6a16ec6890b5a00dc0198385078e11ec5ae84d11812) (ReplayFast.packedGroup 6 0x754383863f045a13ac30c821384260682116c5610abe13fc2bd857d045a125231fc5d314850ca634c8328898f2c2400e42ab878a2f0a0b1c547041e1a242308a9d1ace10f418d869b09ce058c78240038556113c55a800287e3151427b84e9098e1d4478641d588c20fc40ea8a3882b3056431f47539dd21d4c2fb84f30bd237dc2754b5b89e221625a4c2e115cf13cc6ef4ae595b6017a263c4eb14f2131a172c29105ca2b3e148811d052d02a613780a8832301740c844e189e22792119c481045b123c09285c88427077c10040a982e602a4154829d045a084c119422d81520aa414e82a3045a13a42778c2b14f20682116c0a9045a2ac4154829d05460e3c5728acf09d6054c0d08b3109c12b3e2738acf030a0562109c213093e1374572cd0310ce077c0d0494d8d3210da491ca7116922e5a46cc0e108860fac1cc843a80072c2400148cb929a236415c88cb12452b2e4e58a2f89e220da4c2ca2f13cd13060db8b068153095c054432987320ca2054c235015106ae26081aa846f030c09241e1930a3b5c15a82b7119105c60d581e1034d02a6054817115cd08be2778acb09d102a611b80a9045e14942918ae514bd2d4e21e8e0e96a3289c50d845713fd2d2e3098aa696930d945cc4b4780ba08022d0c019087e0e642d04b3180b2080258cc39f0ac52b9e57284e909de07ac57345df9a422b9a183c55d060e177a433c1bb15890a8e6ad82a310ce027c0b98e7496132dcc583c39309dd2c0e1db83d695cf352427744c189820682572c0410726027a571c3251a9613a231fc63f09452b861928aa68c7f18fc27744bf864a12fc2744acb83d606ea562cacf09d52ae62be854a8987130c6a54ab397922f1c1b28a909443352c19449ab8a9a108236cc6d913562dac4dc401f8042007c515475d8eba2882553cc87154e37ac5544a21955a2fc41b48be893ef2acc4fb8a2108b22d9a559ce9316d22d9a553cdad06c22a8a288c34f0a212a7e0988026953b151c0734a9599b633ec6514a7d99362332525c173094508d61548235150205dc6db822f0152292a0b4ca8d015a05a253dcc0303820baa537c5091d551d6621e810a82f333f41a1875902f21a8a526cd63115908d60bb8e7502ee2a0457b82348faf09bc685425782e6095a08bc663022e0072272c4f10fdd0f9e3d987b9069e1e8a10ac2b318a203d4394403582e609bc2728215035600d43eb43419d520d020b4c34319fa0f9c0b4848894970cdc2f0498185f22c2a40fc81f09e2260251ec167094528ee0d68602822f037408b868c947314845184a33951618fc6b84a2f89e2210a398c73111712686278880483c307840c84905902213c449f48fb908e233e27889fc8ffb233c27887fc8edf13c43b5421589ca085238fc53512091c3e220876e8d13163c38f43e787ce32a2147c263168d0a26144828e85330a6434446819cc21a0225bc4dd0ce512a630e870e864f148419344a18b92125216ac2d705aa12da1a0ce0912dd027e13785e10952005c04f421582e608541378233013619b210ac213042a0d04250486782e202a447d46e588a21a9a36bc2a503fe1b92347ceaf07e5174608e85d08c0b03640db805e81cb039430284390a4a1b5a302c0e508750d56302868f14762dda118c53110cd02be29689a0800702bc0b88163000502be1558355046e02bc2f040038556000c2f08230934314bc29888fe932f02546ae47ab8f5613443d648e5817a239426888e687d3265c268899882d30fa40b4476181a60a123afc65b1d711d767708aa906d62f9239dc52b0ad50ef618288ac843702546b040bd877a356c267849f093a2b0c71d85470e76086c293808104ca02f41288e551832033c27584fd0d21044e24a85610752076a016c029005a044a1e1c4cb063e0f0a377c87711861bbc44243bd899e12741a183bc8eab0f9c3a4c3e905f11d0627887fa8e7f13c441e43bd8e7e0ef4267849d15860cec26b84d109e220ba39fc4cf093a0ef439f89e109aa0cec4cc473f899e12743a084d50e7e133c24e833b099e127419582ff13491d061de84cf093a0cac51282ff13f91cfe19d89c2877b133c24e8549031e0ef41bd84ca8e7b11242cb8c4c8e770be401886950646085c52f42f982ea059400e42f385e60be2181c30309291cce09a80ce8e6321d415a888285a302fc168824c8e5f322c1f943fb87f6149a396c33709391c8e26786728e3f151c16d84670b0d1c6e63986690bfa197c2f482b5175e3bf4657438988ae0f6c1c48d271a5602340598dcc8e2f0f9429347159a2219d2387c32b18751c2e16c805e859f0b3c168805e88e711cc08f843a8e1314ac22a8c428e0f01fc077470595ea0f1451e4703857a2d82380cc9b1a6a32ba36ac2b50da91bee16980a68def0ac405346f381421a8a377c2b518211b5663986690bfa304428582ea8a1b0af412f8e188a0b14342828e4c84530f6c04a822907e909760b8825c8d4b1a9436a46eb82b638b2372c2730d7d1b8e28785051c891b8601380008dbf0ae4787845501a62e5236dc3dd1d32328a029c13d00a51b664d5845508b22682368c2ad0d9b0124227810e8d9317f435446c58b2e04ec58346bf8b2e35ca35dc4f909f6017a35cc6b911aa1ae45bc891e877b13e46d183bd09d11ae66d882b3159623aa358c1f900bd1abe499896b0566)) (q (ReplayFast.packedGroup 6 0x115c65987151d4e19d433b861d0bfe31e42058025198e0d44197463b864a18ec75883aa83df0a7c55c8ce1036a2bdc58386810b7a07bc67c8ad115d6300475e4cbd8b2e305a658cacd066e2c345888ddf072a31f426381b1194a35c2654c65f0cba18c46068ad6979f2f3c5d44b9b80da2e6a0a8c26d02a12bce538806115e532961dd8502894b0d0c2524b138aba2c4a64ac0bd05c11f0622a87c098cb11546328d6298ab31547214c8f888237b2631cd1318c6358a644c34f1121321e34c8d0498ff05846748af70d3131f657b84b098df0efc24a4c6d8b2635a2629c25d1e21313625183950239311e3fc84f1118131163ac89c2988712dc19ac343089633f4734817508ba1a8c19a809c98832c2400e82f90459063e2a484dd031e0f0c24e45a188ae168238bc32b0e2918b6758849c8b4311ec6948b84899718b433c443f8a8613645c7849f031e132c043831f05f109ae1f2843f0e2e168413585c483b30cdc1a385c4820304040ec4c2d93c602543ef4c2b908202543b94c2789ee3c3260cc0d304890c5e1c7831709d13016043801c851f085c15e829b051d086600a856c82c308640b04bf9871e0f4c177473987263b4a381c217057a1ce43814079854e04dc03c45cf934a223c4e185cf0f592f561e488d88e2b1c546594bd1842e337a5e7cb6707ae311a014c0290095147e1ed85390a3d2d662ae8b58978f085c1698cde82c305846ea4bbb99d2377c588823d023e1a7a382cce9072a0aaa344c2c90e0a1a245d7c68300a52a3e1ca8a8f045e00240254b9d871e0b3a346c2170d190976344854704b9288634c8ce88e6702fc3994335866a16bc1c98a209733112c58383350726072e0e583b08ef3111c784877900bd2e5e01f8d3e868b0a841a28b95159d0cc61c9833115a92dc65b881b70c930e3c3244b718542113c5b84b95866a0e4c56a433d889e011419e4b79836609c2570cae115a92dde274869f09dd0aae15584e896e70e4c00e423f96d60a8411f4b6b889e0a845b5856296e301e45b08b5e96d703840ac4b698886037c0754b67871e2a2c2744b6181ba02640864a8b871e0eec56a41fb83f6309a1c0c38107062a2a5afc5af09d606e400e40a38d762d7203cc0a300f12d7627584e9166306dc11a423f889e0e546ef86e701ca08fa58cc44f072a036c21c4ae59946310412246e181c2110c3708cf0959f2b9433142d59472014a023c29f036a2dbc0238b07007616f43408acf05aa083c1c784ec95d706d41724ae583721a0256dce1d0fd92b5e369829d1b112ae61ca8b14956b337c5e98608956324e405a879089f706d467084fb05c91f0622b87c0953308745e04a938cbe19a42eb85e90bfa2a52540c58f0e171a242a3820f0b063684232870a949b06b46464a4b89e21fca523cd3b06b5290e27a8c8e947307f46ad805e945b163c78a45a187ca16821c4c53507110c0e2cb830283a70d1c0e940eb8fae03aa02ec05d1be9240e04a8d5291b314d45234289807a0a2217ec27305f9232e0da848d14d508ee27b823a871b3594224838d15c91e1e29888f883f706d458a878719c20f040fd47d7807a010421c47b5878e30823acc4f110691d46414870789e22692346c187178118fe04282928be7020451645e7827a2b5a2d6c2ff120100ae278881480031cf422482a101c223643ac802b0b5a000456d868c8bc3285c18289e6877b0ef444d4573812a357c549854e8a7b025474c80b48a030d3c58044db949a226a137cc7d016904ce099826e898f0e546ef8441162a2f0c1e2805b063512fe14f81b516e912c61ca8ddf162206cc00e8699199e33a40448aea88eb04d424a445b9876232a219c767100202d43f64329872a377c5e1831787760bba16cc38108410aa64f089cb069e266214ec38709e613a2140c1b316e909be6ad820e84bb12042e482d91461096e1dd83b90b11095e2198a98846b0e3c02f4213804a0c5a107c4ff09fa017a0b9c591059614020b5c2851afe334a0b4c0c30f660f7c3da416389b612fa0acc395088210e42ba8dde81870f741ed87c0815b04a42f340a98152240c29c8916815314ec29e89fe81373694171402f872a346a001cab10962095c01785f3005e09bc001402f805e02b4054820f04b605ac151817314960d1c0c5809b02b2062c0618b310341030e67580c2815b00bc0b480a8805f09bc11a802f04ba09bc056844102c60a042a382a302e6295c10984a2815b00bc2a38281013602b410781730c7e128a140c02f02d3083c3eb4035939a275419c89dc805f0a8c0b48035005e0754210402f82d200bc1518a4b06560a7427887e1140625646fd89e512360a0450a429d9012205c3b988231082212442882b3050330ec0698280845b0d1c25141bb939a278c1a7899a8317061c0c5886683330ca400e411d89de13a427f8d4881db15c427440598376306402c805d09fe11d42c5409f81da047408f8586805f00bc54082a914960cdc1a3809e805f2ac40b9819904b633fc61682a31ab6292c01782130a8e026c263818703422cc465880c381860932109c02f0102131c0c38212833305cc2a680a91ab6292c24f8337068e1784116829d185a116c0cc8bc1003a01fc0408293157215cc58c84e8845b05cc5b882a314960d1c6ad83370bc21f5c04d809f04de05cc67e8b1b0152153421080c90186) (ReplayFast.packedGroup 6 0x9cc09b8041077e1a0c091811f054e0c34183839d14e209360388aa8849700f40288492835739cc5de800f031e356c19a8420817f1a0c0d0400f9ab604f436b800f058e0b14164859704be021405f824b162613a41268495078a13bc2818d490355093633e84e88497003c1638683017e04f42cb84e9088e0aea05fc00f058e02fc09e825f1626165c16282c90b9212541df8430817f003c163824a801f165c12f879f001e04f42f3856103fa356c344824d017e1a0c15d84e9076a31ba15dc693078a1252126c085159230d40c5408585360af412f800f010a093414d821714da0aec2868d33036e06e415e828f00f2198c2748ca5068a0cc4210408584be0af40428311049a0a6c10b8a6d0576143469981b70e6a13a465282ee810b386c15e8303010a2b240cb8193093d0c0e14d821714da0aec28683d085a330ac3fc424d85a20c0c18983030616097c10b8a6d1c360af41264313832e127a181ce1b04be34cc0db82bd06050c2e70d80d9042e29b45988d3285a334cc0dc8e1b05a20374018830b03361272185c2d1057a0f3a168ce1b04be34cc0db82bd05a20c0e184838f0c010b4612f821714da386c15e8193049b09341688085072e1a0a125c38f0d0507162cb825b08ca0c0a053c1230991020e05380830006223c26789c1017a127c0ad8c9f11cd029e04189c10006223c1858931040e2e9418589310106000c1898969111e092c3d689c11ad6029c67e899917e6155404686c90cd1029e41880831382000c447830b12620c4c4b48b0b137614b42a8865f0cd217a42fe8cfd081a337406880a7024e071417840a78106000c44789c1061624c4103852d0c9e02341bb88e704961eb4227810d0abe108405389c30e321c2a206c1c310610dde18589310106000c1898969111e092c3d689c10a621cdc1598b3d0aa21ca4046865f0cd2049c2f485fd1a620154418430b814e270c12587ad0106270438c82a106ee312c18588e7094608fc67e832b135e39dc4cc430b85420b4c1858e2a86ef092c3d682a1014e270c54480a71386092c3d680830006223c4e0815b0e6e239c37d89af0542390406889b519b2011a189c0a71386092c3d682618b223072053c0a712d20a8c44780831382329c32f85d704c2056c64d893104961eb42278b89136a197c2eb8c9b1262092c3d68083138208fc4d78d391951098605389690546223c12587ad054e020c4e08ca70cbe17a42eb8565089e09844988c75011a04dc0868ae501a20ac415c8cdd11ce06b41e7818f03fa2b12130c0831382029c4b48ca70cbe187412587ad19fa128c4cc832b07f20c1404689af026e3702053c0831382329c32e8c0d0cbe18c40538260861708b40dc8e750cc5029e158824b0f5a0ad449882b711ce085c20280d1014e26bc04189c1008e0f7c72384f30ace13a41c3842e84c3020c4e08ca70cd217f42558caa84970ddc04189c114ba1c6462141a798be328a0d1c7550a4d05f657b829f157206d46708b15160e1a042de865719f22ad456884fb18021a2a041c2790106150c0be82b1008e068c4b482a30b2a098420b888f0f5a1c0c4cc8095048224c20d1c083083a26d46d989c3008e115c29a817d0562150c13c82b51262085c12880b3082e26641ed824b081905f6041817d177a25a20becdb3138610744da8047025634ba041c377008e36cc4e188e702fa24c415c81a312d2083420e8083136a26ec22b84d91c463a420d1cdb31386239c0be89310572083413c8595097e011c4dd80839b66270c29b8417083a26644da83db08ae327404184130cee12cc594417d91ce069c6d989c303e20c2c4b48003111e05f4023841d08ae26d20becdb313860adc102827901063a440be815b09c6068a185c00304f236cc2ca829b06161afc18982b1136a04dc2e784171331069e4738003111e08140d38595008e345c0ad8d991b3a112c3d682291331137e0b78242897f150426f4243897e128a0d3c003111e08146d989c312d20adc71882eb02b617e42f18c3d02fa09e427181a6810714dc121808318d10dde001888e808f011c44440a59d82232a023c0a5134a011c4b084f11aa220a2052c0a513261d5c3a840a58f4a2694023896109e220a45ec81ff02de0f8470b89a6808f269457589a3157a269c268852d0aa213c441486690bfa197c2eb80a513521c34566816f065633f465880471326267c49586db1e3202341bb4abd934a13c45cc48df978e07ba383c58d1ad10dde35487a4814b2bac4d18b35014a24ac5758abd06ee2db446f89a516ee269c38382b11b8a07d45cccd0f10511c1e1bb8b6d0e0e237a5bbcc95056213c45bb4377814a24ac5758abd02b62e646e289a503e207d41bb882897330adc46f82b10e0f0294495870716ef2f4441440a595d62af410382b516ee3c042b5815b0cea19ec2f485fd152a3b6465787a5035a07c40df80a510512dde57589a3166b13d44d2488980062222575c9a5161a13c441447db8fb62df254ac5fd0bba17bc54a49bf8aa2329c29689be8dcf01b40348ba08c230164389440b96d60e547698c4c87a31104263832886a3081c069835112060e1c6ba8284813b059c2258b99013a05e2072c2a108860e5437380e516ed0eb6277805d1a910d4604a80d3177e2cd4669432f8676128c6048bc309de13a41e88a8b0c220eb2012c3db0a66))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c34c400d8a862e3c604834703b2149c34d814d0019007e0b7849f02de128c05680ed039a05bc0568b97196205f4001811509c605bc25180ad01da0a9407e809d019a002c06581d7035a2c3418e8eb1053e2e5c1958cfd099e007c2288dc3032e15540d8865f00be17a430e846702460194182845b15b219c43e9406583c219c476a401f82fa05bc2518b0d063a02b40768eb10006045427182a5013a033400580cb03ae06b414f8561172e0cac67e84cf092a0f1c1cd81d309d201d4279801f01a205b40328015002627c4055899b03760dd2055c3f30c3632440558bfb0d5e0a0c49940ab92962d1445240658aaa197c33285e90c3a16a403283f318760c1428e80c3132e227a032c0ab00ca0aa41ba406580ca144a055c8dd1252300c4af401f83ae18640de8197015e155432f861d003e05a41f987bb0f460f9c055401f947e03ec315835500c2007c0a1815f0b8e166c18c806b15fd065e00a8013147e18ac03081bb1456025464488a482fb2c340b780ad03ae045430c81a082db183430785e90c3a19942aa89f107e625e447b8c511281045604e816f015a075c07e84a3161a2e5c132816d01920454579839b02fa01845488073155105f60378afc82db09940d0873303cd04565408bc2813b05bc2518cfd013903f60b784a3015a03b42b080fd02270e3c66484e881fb05bc25180ad039a03b2078cae9118103b62b183a903b902b60b784a3015a33f427184ef038e305c16c40ad832e067c0b784a303f20cdc67e8af709c62c34020839f0736339c2b181c7158a13ac10780ad01e203b42bd847505b103c60f181af02260b62076c647145a0b62056c2db0b8a315a04ec4e305b1002e156800b0d9a34c403f809c80170324005409d813a2bdc6ad816d16f2007204ec3370e71002e04e800b055a113c0248111022a356c04e8af70ac63b046a88d0f0b3212c40788d410116149c2b880ed1b1a192204ecd5b089e0ab42b18049151211ac7628d8b036204c2005c049089e006c00c800b0e5a0cdc51983810805026e760817c80bb3c642ea862f1922334c6bf8cdc802b093404d801512ae01743ad88df049a026c00a89570eb605f204dc01512ae288c2788ec110b10056126801500ba263c04e89170566000c07e88bc802b01744c7809d122e0acc00188bd0fbe005450d8129015a0bb406880d30bee17ec50885d70c8a328c04d8c2c802b1f7c02e898f013a245c00a8a27000622f40e08c5101a2034c508846105c60a244f1409d84960274158824d000622f402e898f01fb03f40d6866b0bd617a462785f702de1ab4651424b813a0ac43ef8003117a092c0e08c191421027604e827d163e09aa13ec015144e02746d0858f0abe15742a3858b049a34743ad8af709d216bc1c78ddf0b8a00742938c231829027600a8a27049a13f404e826b055a03f42738c4b1ae23b4c19d83d684d7000c45e87df038233740698a110497093400a8a2704f61d6c10cc70f18f9070600188bd0bd6313c6518c9b162e30b204ec05d131e000c45e81ad013a03f43ef81c1143604a418a80d3162228420e0c015144e151c00188bd099a28c44ff8a1108a20f7c06982bb085502760d6827d013a03f675f824c813b01744c78015144e151c00188bd04f61d6c3ef809d143604a407e89e3038209ac50841c1800622f402e898f02523214046824d0eb605e62258178813b1f7c00a8a27049a000c45e875b038228c450889ff08a20f7c42f8c2d013a33f20e0c015144e01744c782b10566133448b4015802a092a09fc45501a62e4200ac05d131e088c09f8c9b1da2175c2fb81c1002904fe10c805d131e0af409f885903ea288a09fc21902b604fa15ec2230029086602e898f056a0bac38085f702b617a433581ad0386216411182710029070602e898f195e070442c82ad0579005602e898f056a22f43ef8a950cf6086465185d70bee32bc00a856b0a12288a10cc565185a08642088b50857b3ba4657812703e21b341a980d1158d0a2604a8f190bb6188c63c89fe84ab0a9466f81b519c22c542468b070a460a541e0863908de0a2202ec25500ba255c126875b15ee337c0da8b070b79095602e8957049a0afc16181b51589017602e87df049a0a9412a80030b2222f462d8c251422278c0698351120633740ad81ad16ea128a15dcc590489097e51d84ea84ab289c02e87df049a0a940d58917098e284436f8cbd1435017602e8261144d01760d589170572288c39e805d137a286c1e488d913fd017602e841513c501761268255142215941ca8d711bbe017465242558356245c15c873d14363c3c33a85e90c62180c6bf8b62849b2d6c511424b800622f20c4cd5b0d7506160f68619158905564ca888b012a1e9a0a5ca6f0dd9050622b850518a9048622b8255196502660c2815505c900ee04c813704e60a9c0fe812108da0ee40a08b4d02960c34245830700f2124c01d837f070605ec65685210d32062465284e88283048c125847882430504090813704e629c20a0c273049a048609b827300d22e6a04cc13704e60a9c02083bf0d06048c08f8121169a052c186855d060e0434013839d0132097c15d819702f60e4400e8141057a0b1403486e700da01ec5bf42c580d201b45c542bd80d201b45a742bb826e09cc02083bf0d060a9c08f8123061a0c1c1d0849c84bf) (q (ReplayFast.packedGroup 6 0x21a41068043032e22b4050889b00f6034c130877a80f718cc2f5816a80af164427b817300ae15140914073808616441528563088e010c0168877032e22b445a82610ef6034c66c88a2808700b403988c310ee02840cb807b01560ae415a8869110a1cf40218387088e2fe41178bc304da2d5a055c8c3032e22b406d88690156116445140db918600b443b8c731822197c27985e904bd01ce0cb80a1159a05bc586832b07c622ec6ca85ab0779010e461852b005a21dc0cb88ad0142226c3bd80d319a618cc31b86610bde154464080da805b010c150802d00e6306a016c0430542230c03d84490ac6028444d8197115a1af4639865f0c3a18c41de84db065602342518491054200b408680d101ba03646698b5f03120e1c5458bc280f7065c45680a1113622d40a18c72808705640cb80a1008602f4677875f0656322c1de404382b202840cb85550cbe1974334861d0bfa0ef419581bb110a010c461817f1145010e19584a3093a189c050889b032e22b41ee865b02da0bb4451841b0562010c447823b033a065445d8021069e052403d8652837705640d8c5970536305a0acc77b0142226c0cb88ad07ba22d40be865f0cce050c30e86310c8a230c1de8073065612742518159110a0a6c1618e63070e13a4099819b061d05660cb88ad02b231c20d7c591003d067e1958cee832f028444d8441072a06c40cb8073186606bc6cc88a3023a067a0cbc0a1032e22d41ca8ddf09e6226c461832f179e0cac38a88a28363065c6ef84f3088206ec46186ef020e08fc0d841bb8142226c4518c0b0cbe187461d832b035f102c5d441979bbe2c440f586bd035e22140cb88690376075462984fd026106ee45181af181619746068ddf09e6110446186ef1bc203940d8c451013906be4518ddf162207ac22080a111362e2439e8c31151e35240cfc32b07c637a20cbcb11035a377c27986ed152e230c43b8b6b03a9050e1ee8ca88143050c20888b5068633bc35e85550cba30340cb88c3014222b41f28d0481430d0c67785550cba303432f863119fa002c56b870908aa1b4c1ec83c70ce213cc24482b109d602841a2814f1881065e1a18411116a102c45688a30a5e0d0c67786c71be60f1c1c38c4882870d0c677877b175222b420888b50aaa199c32288a31d0e050c094888482870d0c0bf8143118505fe32e8c0d0cbe18c45d488ad01ff11641ef8e47053a10a2021c77b1136187461d832b088e18c42e180ff00860ec41c38cd303aa22b20b6c16d11361dec03986bd024e04a445a84470cb6106c451888f07b612e42a9832b0cbe17a430e8631182e31e403180f502fe12541e9825d10d2304c02b849d094621dc45d835d033a05d414f8d9f0a0105fe2288461085622b20b6c16d082222d20b6c77b0252228c200817f115a11441f28ce880e705b4039865f02fb155460380db817a21a2039c89b01b622b41ee80730b1e22d430e8631077a0cac24e84cf0aaa199c3228c6102b3114c45140db80e61af41ca815901b6083c27440738b1e164445a88850ef604a403980bd0aaa199c33486450bfa16947034073910a1dec09488690a62301c65a86670c8a01cc703416d8b2222142c788b5068605b43bd8ba9025222b420088a282db19cc267858f116a228c2aa86670c8a197c3188343081622b422983df18c1057e0948d230aaa0ac46d586668287105c46088a30a5e112c2c88261184a1c8c67e8d990ef6153c43b865f0c620ce401788ac82471c4c78686dd14f217346a4837d064d03f6295850681f71b8c65540ad889e0ab402480ad04e103b605e8ca70cd217f46f88c9480ef01dc0768d0f107501de4ee807711e203b441d8003112e03ec4ef85310e56002c07e87b70aa2197c32e87370bd230340ad824300ca24ec4e7810581a6320207dc9dd00ee23c429880ed1076000c44b80fb1276002c3db80fd0e6e2ce42a8815b0cbe17a410a8973054a30cc22089cf01a633740d681db074613ba07ec0ed1ada20ea07dc0ed107605bc0768243107501de03b89dd017a06ac4b980fd12760414279811113be13dc4ec852d0aa219a42fe865f0c6217a42eb80ed10761cac103864f011a326c0ad81230d5206b465887b701f60a12091c4f30222277c2a380ed10761cac277838700162c1c63e8af70f6e273c2e280d30a4e0f642164111856a3252082c9dd035625cc07e893b020a277c00188970a8e13a41c384eb035a03b441d872b0016377c2d78af70f6e273c2e280d30a4e33741ec8a62820b02f407e893b1aaa0ad465386690bfa12aa07ec0ed10761cac5e381b517a2277c1588c9509e62e7427640fb81a6273a076c4f113b501de001889680731644520402180722a1c010837f024500e607e8bb7007203b465d8b8680732a1c01083b7024500860768b87018a008454381110245008607d8b25150e00845aa8077020a2ed45d980ed170e2ec46c28143177201b45db8487084632fc30a85b500710456239817a820b045457d839d0209050e52484090b76182c337412380da2eda08ac061150d04461d3806115f504165db80fd80da2a1a07dc0c9170e03b60348a8681970e546ef82ab178610e41dd81050ac5030e061849e801b136400640c3872a0eb2056c111035a36a2055c0bd0ce102767078ba9162206e41a380ea80eb1cb417c849e80cb2ea458881b31a0a) (ReplayFast.packedGroup 6 0xa5408f820e850713c40cf427d8486056c061822a84e313cc275426d8882165c02d80ca82ef05dc2ac426b836a0a5416b815880632c541d0803116dd01162278ad50766011413540f581ea05aa135c04116e500d63e184570069098e0d6876083230d6c1ae801b0321091600188a08383228c09fc4f10fe103e6001819e81eb328c015403588a61f4a012c19d0939003673980f5056a0ae40a084570aca11dc00683c903ae048423d84f30c82175c2f486310672009415180351bbe13ac27487db02f606b448488ab19ba098c65180f917de0e7458240358c62175c00a827b1bbe13a4457890d064a3c6465185491e1a00d4061c08d015d009627980251bbe2632012c4f31bbe1f6c4c4400d81ea0ad415c814101e609ec22b85350aca11dc00686751cfe15a4279802503821f6c4b3402589e60a8c6ef84eb09d206b4192802501a60ce431b85ef19ba22445be888c804b23844d88bcb1359003607a82b50282175c3188339001a3c6464d84f102b633f44af89951336323c413400d8c620ce407a814101e60ad415c827b0aca11dc06181c112c61bc435c800d082e259c4af84f5004903d60a084570a6a159464e86750cf2175c2f4813f0c8a31c446c8d2b079203d4061800310f5030e13d82a31122222c2ca8441191e030a07ac24501ea328a12fc4f1104d09765838d9d0d02174427540c381861364065424d9a2a0fca125c00b00c908562988c4f0cc238746a78550814b026c052817283ff0ae473741e783e232ba0ebc3c90b4107565bd8c5c814b1644052418f9812063a0e9c44717f105e61508b60815f2a340bc40a9815e02a20cfc0431181064e27c8744830714dc3a9417d812a0f74069885f03062092055c5311c620adc0ad819e810f065c043817d1ab6064c04180ab01360e12055c047010a356c04d80bd010614bc0c785510cbe1874055832b0686074c61d899c83a702f429785510cba303432f861d09e2209c4178e17060a2b7c3b386f7105502ae29785510cba303457180831ab639a425181750eb213c405584f5105d064e6ad80870842011c0c980bd0a5e154467e865f02b605d40b285d708ba08ac0468de28327074c041408782fa085c63684e30a8635a4133855f1c763bec24f849d02121a6c34a86d902f6021c0c98aab00d62f320bec17d038f138c71d82670a86356c687849f093a042421f818b075a0c84602417d838e075c10a817d0f6224d40ea899d0692011a0eaccfd02de079c0fc417d83ae08540ea816f19fa007c2cb816f02fa128c195804705fe1e8c4948a9312bd07560be81ab0cbe175c04181ff03aa379c5854215817a020c005873d03fe2c2c0ad87591d9a07520ffc08303aa1d6405e808303fe0444278881a83ff020c27984f509d629344b341f9817a15520f3c0830cbe175c0ea81e5962e326a0ebc93303ae1ebc0f1c08303b713c4005883283af1c7404181d3133613c4419805d196226c20e9c4f10eae20ca0e3c083035616640e980bd003e07540e3815b161626fc32e8c0d09e220d440d8ecb105d0756278880e83a706ac2cc8083003e0e120e6cb0d0029071e7668758838326dc4e289330f5e2c9c4b541bb938a1ec470b899c833f0f8c2d341978106065c2788ac31001065e47586cb099e138c04188e9194e197c32e85d7181a067c3c0819702b613c4400824300ca33f446388e100ba23720cfc00b0311065e3c086cb0456023404a88dd02f20626278880082fb02f4653416b916a06ec0158197031222cc0be88b7033e21940b5801f0b22101c45c41bb82fa05ac0da8bd8833f06ac0be40a5854a0b0c052419983fe2f640b783e082fb05f44598189961a05aa0bec17d0312065c45b418989a222d20bec4a7110605f445c8197116e363c32e8669181a17f40c488651a5a13cc0cc802b1dd201bc657419999c205aa0c4c8b5094e065c0be88b71b1e19746068188832f343c0b5418991722b7c0b582b117a21cc20bec17d116905fe2288dd282fb05ac0be817f0eae22dc0b5800b0d6e30dc32f861d15ee04ec61c88a882ff05ac2c6801e82fb05ac35b81738016237a0b5c16b0fe905b6133843e80af0cac5f5403989ee151401c805682d713c445a413b8e1e12c2015ce73005601dc497813b12aa254c26b800310ea15cc3c984f10016205209dc95309e2343c40a40e79c2a33f2015c95319fa05bc015407d94520ad44c8405b88c2016c58c81d480b7016c6b3820e80b7118402d858f153a039c2c485210a3234dc275407b89a21354041405b83aa11842c7805b0d8a28c42c481e500f5016e33f805b07a63c4202dc58f00b6118403e843d02760c6c1e082f70b1105661078ce082930cfc67740cb81960f42095c77f0455048e001889082133bb424f40db8a663712055c81b106a0b842e08e47056a1144415880f16a6066202ec0d300b9028640b885d056a208a03dc521071901ce2658e3e808701cc4428043116a05f433386690c8a17f409585a508fd010e021865b0b1e00b4039888510ee02840cb86bd0aa6197c2f4861d077a136c1958cef00f61dec10a870b10d101ee0cb80a10086196c2a9865f0c3a0ef419584a309b6023431888ad005a226c2c78a890272346c451838717fa334c22880d118420e74084407380f6187c330802d008601cc02b88bb032e02841de819f1b2901ee01688770356))) (q (ReplayFast.packedGroup 6 0x16c2a3822103be06dc0f480530b12114412b890d142a21444c68a9b12a1095e66186330bfe095a110c4e9071e356c05c822104b704d402f422189d20e1c05c858f003e111c29f805b0a8a0054081849508a2088412bcdd30b6508c62788082844318a43188cc303a30aec50a41038a7e040c4f280ef09e221020e2c13d0aa219a42fe865f0bd2071447a883f00aa24fa0e2c1250aa2197c2eb84f10fde204462e8a9700460512081c53f0a5215140cb85510cca183c00180ef0a8e04f40ad8b1b09460cac036825f0e7e056c251832b0aa2199430784f1106e0f345fd406d93962784154808317f601b40814197899e192c1f4807b09ae278209ec13d05061fba09ec737026723d4092c4f1100503be08f80b8819b112460f40c78bae18741f98be31c3902fe04a8e9e817314fc04fce730841016629f800b05b1012e0fa8484806f164400f81ab018e00dc34b80cd017100de0638059094616446ad80370b0a160c27484eb059a0efc1cf8a7905e602fa01bc00304c200e402c83e319fa0204251832b045a03bc001804304c2031c2f98591006e027c2a7865f0c3a09cc099811900961eea08cc573060a1f3a077c05907c6000c130803919fa02042a8865f0c3a128c195822d006e03bc278876d060a1da2077c2610006031c2f98591006e027c13981330097012c2f840818a6214b447982310ae61e2202cc1651612356c040874900b1020606380030a4e08840408de300b304740778037018e016427585811ce60e3c6ad89ab08ce2eba077c0c7023a0e3c6ad8638818f046409e81191ab6065c063849d0946067409240c78232356c0cb80530232031c2c88c171ab6065c22381c506020cdc17c8a3908ce01fa063c59106860cac08c8c171ab6065c14d844704c214a401b800307c607442338a2d018e16241e3839b045e13cc00b827305fa03bc56981f10a9e17c432f866502d218742d4851307e61eea0e8c1190b22356c0cb81d104b60b520e8c4470b22125423282d4832f111c2c882cb059a15fc25041198a9a04640e882cb0afa13ac6a48b1b032d074608c82611ce6074424e84a30336067408e802906220e3c5d641d19ce615340e8419b9c9e127208ccd5b0a462a0c12b811909d100de01b803f162100de01b8469041e377a01bc591033609f42c382cd006d09f62908ce883370a6c2c88c5a823313f4139819b0232396a0cdc2730d061bfa092c19b061103de53480f7146d01fe05d812500fe033a01ac0350f861f043e542458fae25320dec1f91231065e67e842081cf065c43040a9848a02a44bf88fb00161f1407389c9012a06f470b80150b1a164c50089f50252318c53089ed1572251a0dec01f11f5039e47d80e70bba19a413e84a5037a007a13ec16f11f506f626785570aaa0052073c8fb015e023458b822a815b0adc2fe82eb00de0bb2054c0e70f8a02b400188a10152138c339849d093e2724195815b0b6d039e6bd80a8815b000c45080a9040a081c47f828f128d02a600a80ad037a23fc0548245192e039a0dec0ad002a27f40de84f1108d06f60fc865f0bae000c45080af011a328c13e8946815b091400a89c9119e211c70b800b0f89019617b8065161a25d2032c97705de25dc03284f512f6000c43e82ff178e2484056897903f202f432f86650bae183c64d815b1636128c4af832b060e2fec4b740ad92ee019427a830b12f5019605682ff00ca25e418781c6815b25dc17786f501490196187897b05fe25dc64a82b100ca085c2788cdf10390196187897705de248417f81f90cba303432f85e912f60bfc05e800310fa3b340ad8c75011a02b43cc8023040e06f437a806512e205143b0430f85fe25dc37a800310fa13c440e800b15ee2f1c3cc813b124225c4185897903f219741a082da86171c1c17f430792ee0c7400f895f0b1e0f2403b42ff92ee0bbc1318d0f12f1098e46b82ff12ea14ec739895f12ee134c37a85510cbe17a417b800310fa08141838af70e6e056c005801f159a137c3cc855f124204ec5ba826312e10c1e17b897705fe25d446b86f512f6101c04d892086070a8456742ff92ee2c3417742f792ee0bbe278881c82e71e6437a841f12be25bc1e484f1103a2bdc0b9813b12422b744b842e582ea08b2033c59d00cd0b8e5c18b8106ca299a16ecca507760e6c6fa42db992218bc6df42d9940613c4424421b843602d2126cdb3022502de05b824c8593327c45642c78f9e385c4e942c59c2e1cdc58b89d2857b20e470b876c849b39cc04140b7857a0b1418e80b70e22029205bc24d00160c7449687a71c2e26540578047011a02da161ce1d14f909562a8865f0bae326c3c88e171271047e2c7801e81d30b0c08f80e904a90b160898db313620c7415e42bf867633ba15ece7305b90aee2788850855b13c440342ab99361cdc466429d900e1db459e8095082a20e2126c0031ce6222a089c2ab1432044c20f89b282270d7c1558a19049a138c20e89f3142e28341e4829d14260d3c24e8ae317ee0e9c1cd83a502262f0a14ecb0d053909361558a19099e27cc00188b10e9e285c2698a13082e05b44eb890f093e12741ed832b02b60932155ca1705560a7400188b10fa6385c3ab89d6855713c40058852853b13c4429423385160a1c1194289812a090463c88d115f2189208fc2c3054e16440da8a6b19c2) (q (ReplayFast.packedGroup 6 0xc08180e7026b1d5c02a4103816a0ba405c80830006040c02a8599003e13c462287ed0dda1424055410399fa19cc0ad816f099e1cdc27887ec816b020c27880b90006040c29885530172000c081865f0bae02d40ad816f15b502d632e8c0d0cbe17a42eb80b905ca000c08180831ab62c2c2518cfd066e015409180b5106a209c417843315be101c1588303101d02d667e84a30cbe175c00581350f2e02d40324135865602e467e80370cbe18742f482a50486002c0dd8b75035a180c3c786b51251048e3f6889309be21b459181fe8207039c01b88d48173048c04180b903b61eba074c44f19fa0d0c0ba81650de60be205cc08301d2040c4e280b912d62a5433d8ecb002a13c45868832820703a408189b700b626c402e899b008e0f7c16d85d503c9040e074827b01e6020c38e84f11066086405c808312d613c4419812901d226c402e8c850186266a074c9330106040c1c240b981060e1405c86d7136d02e638e8135138a03a4499859108ee0a94151889103c61ebc5cf8c25136202e40be899a826b078c3d78083008e003449981038e3a029205dc325174d0156739805481270874713405580aa26aa01ec0d9007a083c5ae408f807a0a84251825d066e06e4146866280f70a8403d8b15008209aa03dc03d01b20562036cb6700bd0166278881080af13f43a2405580aa015c2c780cc80af0154036805700f6023c04980bb00b2016c063c003149502ee02d80570102023a049c05b0559016602d8eb3006e1b0c2a8865f0bae0aac33485fd0bd22cf404b84f110260164410408f80aa01b402b807b006e000c02d80431216262c4278737180e3acc0ae865f0cd2253c2f485fd00b101ee02d8565016e0d7c26784d700f6283c75986a480af01b402d80530006023c049865b008602ec063805702b60544739861102d1015e32d80570945031e05d806d099e1a9400180430cb6016c1f1815b1ce605a205dc0370006010c0368263127e23d441f82b3042a17ac2fc8a7a8127024c01b8003011e01b42a680bb04c613c440188110fde0acc10a85f905d6143c0e240bb811e13c405d84cf09ae1344352864b105d02ee0368093006e000c047805b00a6153c32f861d060a0cac251815b02a2184409a80ba812701b429785311341023e759805480db356c54040559ce601542c78037023e000c60b82af1c1611440c781f90cba189c05e806d09e2023c04987ed0fee374c3f840938ae61dc43b58dd30ecd023e03684f100aa163c01b811f0006305c1578e0b08a2063c0fc865d0c4e016c41c883d106e39cc71a8c7704bd01b602a858f006e047c0018c17055e382c228818f03f21974313805b00da274c4f089cb1ce60f7c63b808280db000c02a858f006e047c60b82af1c1611440c781f90cba189c03687dd0f8e106c6e9808280db000c0218055017a15ca02ac58f182e00dc08f8003055e040c73980530126356c223805b00aa196c021808f0b0e114423385c90aa6197c03689d312163abc063406d8aa61994307865f0c62187409e838707560cac182819700d904f66618bfd1395023e2c78c17006e047c00182af00a6024c0e98d5b05ae017a02ac58f182e00dc08f8003055e040c02a808e82071c4c143823a811f047c02d80030aca02dc26b808f09e21fcc2b9876c811f016c08f808189e220e202ace730006047c02a825f07ba020467784d10f562394195853d1119020604085510cbe13c42eb843280ab00dc08f80030b1e305c1578d5b00a6135c04085510cbe187402a84a3045a0cac19b85bd0a4e0f6418285510cbe175c001811f0a9a1394092813d09e2317410280230ed220f432a808f01df126424b85cb0b45015600184d7023e15340ad813d02b6135c00180810aa2197c30e85d7006e047c02d80bb1c3a01fa029c0530172015429f858f0006007c62340558a5231ec30e80030a7e151401b80b90b1e040c029819f00b6015400f80bb817613c43f540bb94960c1419584f1093a39cc0cd819d15c61fb40fb8ab280ab000c251832b060a12e444f4053820602e42c7805b0a8e1514294856500a600dc07780bb1b3a39cc0b4815b07c6128c195854f0cbe199432e86690bd2187430786270bfa0c1405b8055034226244be8dd317f611443da41a1855a291404b805909e2204a02ac84f129e242c02a898a82d304d4677807b065602a478b85d70c3a0c141614135993e1e343fe40bb8a8e02e402d810300a603bc294807f193e29142a9815b012a197c25181690c3a347a03fcbf3012a1d94278878a80b32a5c02a814480a739cc05c84471ab6163c029857b09fa13fc02c825b0929016602984ff0af615f46ad80b90b9204d402c8b0709de0e6c24e84a3033a01fc17c40598172014c27f8d5b0b1e007c62584e700b2127c39681090176047202cc05309ce151c2a286190172111c27f8d5b078e163c00f8c4b0a7e00540818003099e077c251832b068e0cdc05d81a104e60abc02c851103c50166625800300b20aba0d0c0b900b614fc2518053078e13cc2a2801502060cac4f881a103e20fcc310860f0b52144c5018bfb010502ee2e481b9046602ec00e41df803e05d408e849b1b3e0ec2029c0b91896163c02d84eb09d2014c1cd84a3039216242338aec80a702e42c7801f0a7e0b64274838709d606b405c858f003e14fc2a280150206) (ReplayFast.packedGroup 6 0x105c4c640af810e000c440805509ae13c453280c3104100d60258033010e00b4492879d001a25f2019c04b000600d43bb8129005a21cc0578113016e2cb41e488af0b1a00cc1598d6910c500ce0018777025200ca057c03500061ddc0168873009604a415a83af015b22ac5868a4a806b012c0168087015a1e44057856501f61f440a082df056a159401a817b04f22f5a0a0c02d009602b407d87d1015e15940e340fb805a012c0568791015e0ad460886d50a120d5a057c02d009602b43c88207022602dc12687d100aa135c58b8ba2815b04a40568113016e2cb46d9895109e2214405783c90252328c32885da815b04a427880ad01f625440a0894481f7081c15a8a610bb2056c1f18cab015e2142056c4f1025202b410382b5017229842ec809502b6156467e89d0815b343c409404b800605ac043802d0056261c50487cd0096044c6658db302de282c67e8054809728240258907040e02e45498a0703f2282c2ac8b8f082e056c19585b700ed012e0258113152a19ec69684f309d606b428485f48097159405b817d1b66282a016c02d1412332c0b4802d82be02b40168087000603ec44088ad00960adc20f804717aa227a025c003115a021c44080b70792137c02587f281f700b412680ad02be00b404384e301f6262c26f812389e2208207dc20502520adc71185d8816b105c4e940ad82920684485402d8006057c0a480ad12162854091802c815b021c00180fb1102263446d8e1705fe02b405a40fb828e06840c4800301f605ac05584df03ea212a07dc2b7025203ea0d0c4f109be201a0a3c0b7028e241c48681291659051e05b81a1000622bc0b5853109ae154409483c9028d068605b811302fa062626f82ba82fb015426b80b482bf057c3e74149829205f40afc15f0d0a02920a4c17d010e13c40a486fd014a20820a4c17d09e2052442581698e8602920a4c14902d205f4278811302ba04a4428869d03120ac41d7819782da21320c4c543042e35a4133855f0c7e09420bec087131628243e78129029228540b4811313ee27bc29a847d1a56190c15885ff1c6e099c58e4177883e011a0b4c1490aca05a41268a1482d30524169870717a20aea0afc4f10ed905260a48bc70292151c02a81f90cce191404380bd02d2262c50487cf025211f423f815f08a20f1c2af8c931892139c71541698aca02dc0fc86670c8a021c2788821109637743b641498292057652880a48293044c0a4884b109e050442241498226021c0a4815989e21f3a0a4c14903f2199c32284f1131604a468489ee829313c450441359ac23c62081cbdf15560d945f340878356040c09a808702920aea0a8c0530d2d05260438135121a1f4400188af015e054429b814882a306bc08940af811a025405789d48293021c0018135115e2434102874b014a254415c8149035a13ac2798c2f044d052615c81a7115d04d609a80370226000c0a486b310c6029463988730cbe083415c85e918222c8413f4149829204d415280370226040c0a8815589ae33bc19d804682a314ac6ad80a502a2056c12a4151994e197c2f485d7094602945ba81ad02a2180c55841518f0a15cc47741498eae04d2056c4d7015904d608181350292011c26b80c709e2201c3b6826f1071052615f80c709e20a7209ac103000605440238149026a0ab20a8c4d7018e02d41564135816a292a081c087142a040c48587cf02470b14088c4b507c5040e00188ac815b05240234087883a107c023800304ee021c056889f115a360c45580e783ae0932056c087083e011c05680e713de242c10d87ce81cf093420f8047010e09dc6c1819901ce13c442240e783ae13c442640ad84ee105c4e38d8313a6274452a81d70225021e20b800302d61f344838077043627aa011c52b18ea3b342d38023037e0512041c2b101a2319a023c0ad083a044404180470006223411c80ad1b66021a041c0ad008e020c0018239015a05b404386aa810713643ea4047815a04d474a80e712ca048c3cb810312da020c0a8891f001a011a044c0890479054604180e702461bc427881ef1035048e073808309e2002c40d40e78006020c0738103112626e409a81230f62002c622412391d6081439082e9015a04a427888350ab202940ad86b90bb1039e09a81030246020c05684f101ce05dc4004123826a02b4091808309e215640ad815100061fb20a8cb6d0a1238c209ac111015a020c2788d0f105d044608881239a1e02b2088c0ad020608c441a8417083a011c413882d015a138c04184f50e2e1272081cdb3015902e67658a950cf502d658b8736815b08c405682391ab602d404380b903f2197c2eb80550a8e33f40ad82250406068a05ac0b9010602b400187ed09be04d444980b5035621ea05ac86d017207e432e8c0d02223b2c2798e4b111902b604184f10172000c05a810302a214c4041815900aa05741f185510cd2048c0568834824702e40018083016a040c0a8815900aa05741f185310aa2197c2f4865d181a048c39b8b3d0046023433485fd0c3a128c1958d5b04861aa40a28cb118060554182892882bb056c0b787ed106a1cdc5b6850b1c61056605c8cfd02b6000c081815102de1fb4391873682a3020c43080e700aa163c22285b102a213c42a888010cbe339c2eb81e5118d054639180548207020c08181890172)))) (q (q (ReplayFast.packedGroup 6 0x22404780ab00ed023e295822d19fa128c22783e30e7a098c69682b7150a13cc671845109d613a409381ad07360e8424a860315de157c046810f18ba023c43740ed87c633f4251832b013600b455080890016046205ac055194e1e1c2a8409b99fa01541fe83e30aa233f402a8b110112002c0728ddf09e606b41f180470cbe17a404d80b50e7a01dc07689e71c86272a076c07700aa13c41e48985024220da05ac05503c20b8476a409b8cbe187467e8055093e2c441ca808900160394117815701360f646a6409b9bbe20343824089808e03b40448d5b093e08b467e805509460cdc2de80fb005a026c1f1832b0aaa197c334861d0bfa13c41828803108602d40a580770362019207dc3d11622377c0dc86991019022607683e319fa0154251832b0112155432f85e90c3a03ec0168305024a13c408d884281f733f402a80fb093d046e3b481051021046602a89848113356c24f822d09460cdc67e8055011200b4023800301da0f8c19585550cbe17a430e8305003e157c5ba81ad0226185c03b86d704c607840254113913a1efc6e7894281130f445888ddf036612f400e869901121a6a076c04707c633f42a68003033e015475c85510cba189c32f861d19fa0154251832b093e0f8c07687bb023203ee26e83d081db0f8c24f857309ba33f402a89e707a2278401680e7825a272a063c4410059030e28b852b0a62089443540b780aa227470e88f8816b01540558842815f14ac2a7865d181a0b946ad8d0516222d2412583ed07d61a644c081b909e209b43ff40ad81fe00b2055c3cb0e1101ce0a68d02806b00b401a8072810f118c071824480e7042424f8d5b072a377c588814f0d3233a41e28575178500d60168b0d0abe00ce084849f1ab61cb41ca85df1c760a6434c8252805b00b401a803300e610744c3407380e6011c01680350066262c4be808701ce2622043c02d006a262c5868122805b00cc6bd802c80e7107c0194035806a105c0194035806600d4043802d083e107402380ab00e62824278800b109501ce15b807317aa274a055c02d13de13c40058844810f09340194035806a242c01684f10016201a01bc4d3008d00d60198c6d006a00dc04380ab1a1e00ca055c03302ee00cc425869d022621140eb8196810f1c1c019403789e200d601984e3006e00d4089803304ce38ec0e38a090e8e00cc2a1802d042e127408485d307f627bc33189d305620e2201bc41d006500d601985650499008e15a8023191900ce01a802d001600cc091898a806700cc1728d5b005a002c0018037010e242c456884f03f219a42fe80ab19fa128c19b805502261c6c4a78303056207cc17540ab806600dc043890b03f2197c2eb802d000622b41728d5b02b6326c115894f011a0a840c780ab13a609940568e53008e2b8c5a58420815b07e432f861d06561a3a055c16508ba378a043c03700660b946ad802d0016021c055815b02ca02b402a845d09e2201c0fc85470cbe392429340ad8156056c01b8087022613c401982e51ab600b4005880703f202f432f8ecd0bae204c112851b031e2114426811b14860ac402383030666394a055c03305ca356c016800b07c62c2c67e84a3066e015408981bd0cba3034278884d02363b2c15883031025021e016800b018d00de019802d0016000c01b8113016e015467e815b010e135c27887370fe5021e0198cfd02b60b2201bc23900660b940168003006a0adc01b88ad042a17ac2fc867705da34b409384f309d613a40d68603129e0a8464f815b0946023c22783a1021d00de019802d0016000c01b80ab149500de01982b7023600b4005800303ea1fcc4268215161619dc0ad8d2d0a161cda01ac087006600b40d58d51006e044c2958035015a02bc1f1815b192e0b0a057c033194e197c2eb85e90586253c427890b0386180a01ac035015b02b401980370226329c33386450cca183c32f85d7005a1cf40d58d5109e2212c4038e731c3a011c0ad83c9094611fc195806906f102b60aa8032806b00cc0d5890b022200cc01b802d0356242c1728d5b0e6e056c58584a3089e00d40c28337026e05e454c801c810f000c456802d1aa2292a040c2a1042e0b3c1488605080900d62748b7109d500ce50a802d00160aea016c02d006a107401981d0806b00cc01680870006007c2c7859302261f444c688af0e962854052895101720732019c0ad006a1f3c05781f90066015408980810eda012c15882b517a21e42040c159006b02bc0fc8035006601540898a93016a1c9c4e98939014a020205ace17006902be05e80350066021c3ce857300c902b601a8033010e02b43ce82631316236c04a8b3d09e2133c5618820815b02b40578035006613c415e40af806a00cc16340ad806a00cc163803300aa044c36180ad056e0ad426f88cc815b012c6b68550809719743348c0d0bfa37c439d4035806601540898003010e2204456803510c60adc08d80ac806b000c4568033010e22043598055022613c407687f3056a02944394033882200b60438003005a012c019898b115a1f3c4a78129006a285470b89d3162e081c64d85d90bba0acc33481f9121500d600188ad129e021c4c587cf025209345308095016900ce025802d010e000c01988810f3a249401a8113016e02bc4c680c302e60254120897c8187021c08980b7015e) (q (ReplayFast.packedGroup 6 0x40b780ed161a08b449e8af102c2003c49b4023863a000600082390045003e6ad8c86800300041f1817502ca056c0078055017a356c021802500ee23e4295802f044a14742a9865d19523034643802c805f000405e8055193223e2012c00119de0cac01285db0bba188c3348514804b00041f1815b19de0cac02a80bd0086000c06182250a3a1cba000c001004a07e432f861d0bae003c021854d005e056c112851d07e60cac7298420805f00940fc865f0c3a04c4251402580aa2614007807703f2197431380551ab606ac06a8e73031e0b9417b82b1056a011c057815b0946127c0ec8337005e185c0128058805f24fc06b8025860603ec016400182660154000880b09e22472000c0430096056c766800f008600943fe8001047e00b2012c07f0085008e025815b193e010a007c023008600bc653865f0bae003c11c8e1d02b6012a007c023005e329c32f85d7001e010c044802d0c0e056c112822b0412082c04b8e73008e2a84196832b093a06740ca8067004100060258e731542000419580248113008c0178ca70cbe175c1728d5b00860154001843d0112114406580ad013a012c0ad82f91c1e048a056c01b003203aa04ec0550196063c1e84089804600bc57385c0805f008c0078043017a33bc1958155022216b2011ce7300aa010c011800f0112056c7098c9f005d02261f184a3011200ce1958aa1005900be223804705ca00bc01680330fc62474150818f04ca18ec04e4033888e011c26b84f115421dd4405832b0542063c132863b169500be01780b50abe13740194089961602d2011c04300aa008c025815b0112327c46940898046012c0ad804300aa326c2ee866907fa154a011c055001e010c0fc865f0cba175c30e86270046256c78c8c9b0fc6056c58d8b0b008e2894251832b0bc228140bf80ca8047015401184f11031008e0fc865f0bae010c64d815b1616003c651809700aa081c2f480bd094613c40c5832b028a2a84335828504ca00b415880d1049e08f2007c055130a008c03281b10086000c0118065001e012c0ad873d1932048a011c04318e6197431380ad017a39cc02380af02b62c2c04480e7045e0e5401680d70046039449e40e7815e056c5858e73008e31cc32e862700aa02d401680d70e7e03960968a2e81af039c4f040b581ca0f42057c0ad1ce6011c639865f0bae010c2958b65044a146c28e8209015e063c565810f13c102be739804709e2063c5658a43107902b6021804b02b6327c092811a811302f40218f070d1a06b4646890480972c6c044404381fa035c02a800300960c740b78b0d01da02dc02180ad03560f4405a802c815b137c025c0af035607e407e8003008613c43f5804b056a1fa405681b91e0d02b600187ef008639cc02382e51ab607e432e8c0d0cbe18c407e80d700aa0464223818f0fe20ca405640af85ca356c07e80d700aa000c7398043008e022426b8165194e197c33484f10bd217f43f787e70ec604640a58447015e1fac0168b89020a1fa207ec0030a9a067c02a800301fa07e4278865f0ff61874566832b025503f600184f10ff603b618e80ec81af000c02a80d70086000c005874081af002c001804309ca035c016852b0016000c0218e73008e30a432f865d0c62303407f813e81af2b9c07e80550196114408340cb81be35dc224800b0e7a035c33682e516d2006c0b28e69130202240ec80cb0e0a062c6ef8b190a42193465040fd8006010c0b58c730cbe18740a0802d01fa11441728b691cd204c6195813081fb000c02180fd02d50506639865f0c62187430b8d6316c6084c18240b58cba303432f863101fe02d443882b5009504c618283f3005a0f645dd412b913a30ec45341239c3a326c0954121867a0cc4181410f83f2197431386650c7a02f411c834f0976103c0c085b9198d04260d98b10810f001c34c80870ef1035605e8c95168213cc06a4103886a00b206bc0e10cb20a8453986e1036e04c206acddf0059030609c86d0816f07e404440b5816a343c40f40b5816e02d437c8c42816f000c43f80b70f36260c70b8064816f002c40f40b5863a207a02dc05b005902ae0b5877d10f20ce4452400181d202240ad8003008e030405a865f0bae00040558077193602dc64f88f5119213c430b8803157200b2055c15b016a197c2eb8c9b013a327c47a88c9053e049204ec6131696126c3ae40018112056c07480c1016a197c2eb8c9b0cba189c1a58121013a1cdc074805511f21b3c3c188c911da0a8438f8613005a0004055409d80aa02d432f85d71936197431380f31c3a23e446488ed044a1c7c6f2802d08a2110404e40c18212023c04481090936056c2aa865f021e024404b808d0bae15cc0238aa7024211dc240848f01aa040c067832d01822a845ed82e3069a035a090c54d01d2108206acaa7011a326c24780cf12460894060820905c6167c2df80d48213022424e810906562a840168035005f356c62d8b11005e0a2c0a786990479046e64f88f4823314ac0b581430bca00b42288a20821f36e45b240ed82de0222074ca8d188502ae24e8089008e023c0ce8aa681370d0c5468b6701d22e541c985af181e083c5e1408f82c62b8a044c09b005a128c1958cfd0112002c1f18aa1026603b41f18cfd008e128c195809b005a2a8405a865d181a197c2f485d70006) (ReplayFast.packedGroup 6 0xc46ad8005005e005c0038019015e02340ea402f854201d401d84dd07260cdc02640279616005200dc2a10036386c0028011006200f46ad800f09e2035c60d8599025a020422c8535071e064c5b383d5002a0cac012c15f0d4d006e00d80dd0022356c19b8e750e5a00b4336819d01560f4c040401b807a356c04282a101ba00ea008cd5b089a004439e8025009203640514011961e00f4017400f8022006c007802701ba010415080e500770be42518347003a16f404c8bc080373acc01d400f8036009c06e80d90022010401d82a101ca312c2608b070b92003c01f8044804f00ec09c82a10076312c01383930e5a0cdc26e804d96ce2f0a013c2a100761124013801101ca024c0bc801c80831cf401dc04d078e004401e80e7000a010407e803b010a02b407680e501f60584227812101060092026c01101da001401e80e708aa00ec02080fd089e00940688cf318d5010625b804880630044018402d889e00b4012803b9b3a00f42cc402d9b3a00f42cc8011005a037c27880ec805b004401e819f010a0374068800508aa00b4019809d1aae14dc31a867900f215a42798086805b004401684f101f900b6002845501b203446ad8d570c6a19e45c280a3002900160708004804b386c1508093004a04dc013802d032600f46ad854b02f20074293832316cd00b66ad85bd066e2d9a012c2a1007a356c03d806d000a00940a982c1197200ec184402580f60a846ad806d021a356c03d806d00be182411b4005807a03cc0128041009a013c028800502861cf43434025854203cc2b180250136024c02a802d0a4a04141498297003a07a454f402d81e6120c016409b8212048c0a14025854203cc2b1803d00f600940918143078a13a203dc2a1036e1d3414a402581e60154150809300f6009c33185bd003a0a5c053802480f71664036c12f00bd01560838117027500f66ad8d9d007a15dc2bc84eb00aa13a201ec2a1007a3a9414881b7037200fc036403d843a00f401fc337068e198a01ec21d043e011401e82a115122d9c14a83d7007e19b202ac05500a606dc01f84e70b160b5c11a405580aa15145e284f71afa02ea02ac2a11512012620a809a8063052c07e401180f6015475d80c101b20044066815d1c49004602a8ebb01fe030406e80d9000a112415081b5052200442928bd3009200c471c86a30d62040207fccdf00aa030410b80e101a23aec0d086330cee2c54670838709e6334c06580651a5a03fa0d0cc4f042200341018e11009301245b740c1818201560da8049089e36746c3859905ea01520a1c0e101e6050a0cfc0e709e2035a0cbc0c309e202f205bc0b7044d0656001800c83171074208873d00061b5c0a284f101e106260c4817b02fe29fa0c4ca7702ea2eaa0c3c17b17e1061606381330285011e1ba804683030d84023417f86ce011a0bec365008d05ee1b4804682ef0dbc023417586e6011a0b9c36b008d05a61b6804682cb0d8c023416386e2011a0b0c3c9008d057e1a7804682b3108c1f74153884611c2016c4370059050e21c802c827710ec0164133872a00b2091c3970059045e1cc802c81c7038c016410988be00b2070c0e10059041e1f5802c820b0fb401640f3888600b204cc153013102be150811681572b840234099830e0262052c545184d021e6ad8b5e80ab1ea40fd40238a92008a006c13300aa03cc0a180a515ee02ac057800d020a021c0b540ab826601540798143014a2bdc09d802d020e047c055410780aa03cc0a18133014a2bdc09d802d0c621904083811f02d5041e0918109020e106402a410982861b5c0b5800d035e02ba02ac0550016050a082c02d020a050c006800b02d6015436b8107056a09240914087888e0e541e8870f1a42021a006c1430266067c0528105001601540068122810f0424043801c82ab043c09480ea816f081c10280b6829f17a42eb8c9b0dd619aa0a6cb0d00290006000872481570004055414b800213820a4c0010511051e00082d880fb000403e40a1800202820a2c00105a103c600080f0802b000400a41438002311a0a0c0011855004e0008012827f0004751413380021b02098c001139904b60008a02825700044a54125800227e2091c0011149046e0008926823300044c8411380021f62088c0010fc1043e0008772820f00044434105800221e207fc00111ed03f6000884081f7000442d40ed8002215a075c0011045039e000885c81cb000435040df8002287a06bc00114510356000895c819700044f440c38002205a05ec00112b102de00088d0816b00044a040af80022312056c00110110276000891a811300043d0407f80021e52033c0010fc90166000884880ab00043be404b80021f22021c0010f7900ce00089e4801f0a346e3400180022a340078c42805f10442cc402581be00b2011c2170a4d003e20a8001800205bc00783e3008615cc00f8a75001603b4586805500461f2c05487c715e2114463f80331599008e000816f063a02dc32f861d001e30e461d400f80021534011800f0dae1082007c023000205bc05b865f0bd2007c2af8a7500160154001800f09be2b34658802d16ea06b4089400f80ca000400f855f02de0f8c076852b001e32542d384f303e213a456683a103b9003e000806502de0ad40078243127d003e011800102de02dc32e8c0d0486))) (q (q (ReplayFast.packedGroup 6 0x7600084e3093900160018019000a05aa00cc41d000100160028003114e230c45f8161004d001600180050e2a0702002c4f3000a13a200ac4570049004e009817502d205fc55b401380262aec0c08ac0802705dc0bd8bf4801b00645528019001a2fa2008c0010a8213641e18b8e801b05d45f240018002002e20a80e8800f057c55f4005870e2d0c09940018002001c019812d07b6027c2238011001a128c009819f08b200142798a5b0cea18c421483870762002c1d640058002001c019812d013e0044009819f08b214d42d784e9070e04f431986350bfe19e42b682b1000a157c2cb811900fa2a1405e809d042e0a4c00e8023002a106c0af871e803b022c0ac40058002001c019812d013e0044009819f08b214d431a86790ada18cc30f844707b60fd4000818b00fa02f40028dbd01e1004e00684a3013e111c029858f0216004c27581c90b09004e00684a3093a0004096809f09ee005420d815f011e066c0ce8bc900d62a92006c001000e00cc096809f0022111c6ad832b1876186c317800d070e0e3c1cd813d0ab6114406b80530b1e0084518869109290036000812d065600cc19d8c3b0c363034003809f0022111c27484ef09e6004c0028a5b01ae000c029810b178a00340788287002a357c518815f0dc9004e27484ef03d60004096832b00660cec61d861b0c4e0cdc003809f00223524117849f002e055c0ac880d14be0054029815f0e3e067a008c4471ab6016c0998011033e13a4277832b066e0d1c29a84f3035a30ec30d8c0d192215a42b58451030a040c0688105003a06e405e807d19ba0ffc0064011826613a427781eb018e128c1d88d490017001401440078016356c000803309be000c08880bd00620032000c011000211dc6ad8af70056004c00380c70266158c27484ef007a00740828103078a15d408a40078022000c006800b09be000401a801f016a001c03f803918ca189430e80d50bba190423d8e0708a2046c57a80b6803f000401a801f1ca204c40088001006a007c7288003001a002c1ee804b05b602fa00fc0350022000c006800b09be00041c384ef035a007c2f685db19ba034c21380431d020cac251815b005d007e01a801100160004311864508f611fc22a8425003e2b342ae832b07e6032c0218c330252019201cc0b5000e358a01ac0011ce60582017cc9b000e08aa009c013002100ae02080138abe007a008c19509e2000423b8e730022004c0d580fd0056005401780e704c209cc087815102920162017c5a100b100ae2788013035602b41028001044603f401c8b0b09ba2e4c0cf815b065638746ae85d50bb605143178623089e30741538137034a00d2009c01309e207dc0754013832a13c407580fd0002004c0cb800502aa05040a3894905e1004e13d801300560fc400a402b84f60004278802b02b6047464d8387026617543178bff00b100ae27880fd000211dc2518b1b0656004402c80279876091c016400189e20004002800b01da03f40618b090e7a03ac001800d040e004c02d8057028e106c1ac8c83014a024404b801503ee009c0ad84a3065603bc28f4027800a1cf4001800d002613c407580c31ab60bec54080ac802713c407580c3033e004c2f585ef189e19ec64d8ecb02b6009a009c4f10142067c07580c30cd606b41388013033e06b413884f1014203ac056802b031e0052015c3af00de036a009c18300de3912000cd5b0002004c1528003001a137c65e802b00ed004e00084f101da0ffc223818b171213c4061800d01fa043c09a8058800313c40008195028203f40a3801317da063c056401389e20004076801509e2074c0ca8141044603f40a3801301ce014c02d85f308362b8c0af81d51656099405640138a72159427a8bc3070e04cc2ad845919ad00060ca8d5b0002137c01780130057044c01580318076017406340139ab6137c018802f088e00fc03f80890026019c103816f008a13a427784f3035a15bc22c804a808b0ad425183a1029e07742fb81e6808328f40b38280807f137c6ad803b01aa356c01d809507ba00fc1c3804502b6128c19583f70082186a022c22b0baa0106317855b025500fe6ad803b09d213cc61c809507ba0fdc30d8625181a1774113812b0a2e37ba01ec337039639d2018c44715ee04cc27484ef036600c401e8b8d020e007201ec447020a038c34f810280772bdc78c805d0baa04cc64884ef035a06cc66e80d10063015409d8105003900be26f80cb00ca010c05a80b90299000608f84df044601dc0928001005e0f6c2ed862318720fda017c00101e900b60af8037008d00862c780530b0604fc73c401b84d230fc00d8aad00422fa40be801917c20e6c01682dd09d100b6374841d0aba35640b6402184d210745818bf102ee2f841bd8eb100a205b200dc2691ab6006c00c802d154a2aa40b48021154500b66ad826902c605d45ee8be500430c7c0b6835a80371074134801b16062a940b18bdb074e0184580401b883a09a461f8c0f1de605940b98aa315560e9c51a801b004202a42048a59018a018c5384021895a12bc557802103da329200dc543069613141dd83d6803300640b9817f155100660c38aac802303ec0b080ec801f293c59f8173166d001e03f809501690016002873d002200b2002c00f09e203e401e800f003613c404e844f0022) (ReplayFast.packedGroup 5 0x6441ae80070351000e001838a8003006c000400f897e0002005cb7d0001000e0018200800f000c5a3400584f20002001c00104ea000420f80010032002c00280770056000c09381ab00463644294800f11ea272c4f089e708ae34bc23e82b90c8624fc6bc85ff000e031a007c00103320064005800500ee00ac00740058002000c064802309c6001400a80a9006e004c0178b2e80270004002819909c600e400940158002138c00b8003024e007c00080050332138c00180c90032008c01780350c5a0052002c00109c6000c0128017024e06ac00c802b000a0ba400e801f04b2244c1028e230451007e22b847d0c8212a424e401d8002138c0d58025000a1f1c4808205003a0cac0184017800206ac0158025000a138c00e832b002e1f8c019891c802f0004011801d1d620cac0cc84e30006032400c802b002600bc50e89fb002b00dc0af8b3a8027000c093800502c233d4009400f930a002c00b8a2e80070084000801f0016003c01585951a4a009401180031396009c15480150356138c571849f1c7601cc0c481a903fa073c562886705360c34173806901ed009e000800b0056279c22b802313c206ac47a853b1b920ac415c8b591af224fa00fc00100161654692800f145e0004001800f00161654692802b130a005e0058023003e1cfa00ac00b004600ac01287bb0f7e1ee400f87b2801f000400185951a4a008c015802500523604294800f00261f743e380150fc5004e01281610ede008c012802709e21dc2007c0010006003c0148d810a52165469281ab004600ac00286b50b6e1874102864100260584278847b100a115c4054013923a245400a8900801f056c004c029093d000e000800b003200ac012800505d200bc03b825909c636442948009001e0fe430d86270006033c05980310356006401180050a3a081447e88e3081d000e000800b09c600240128023000634ec1ad80710311003e01180250006002c195816902ee004c5238a5280130004271802f0356008c012800f001205c40ad802100560094174801904b2002c03b802f0356008c00283f90b6e1884102860f11fa24440168912801f008c00b800f167e293c7588163166500e6195849c806b13c442a4033840a00c671185b6805f062c0158025000a002c1748077012a096200bc001003a0e6c01580171b062f0a00bc001004a00741d28ded062d0026001800b0012005c058402b9b5e0002014c4e3000100966bd8000800b39cc00240239d2a0002002c0011d2a00140cc8000800b000c0058005112a226444d8023113a007c00c816a8047295400040058002295400280218656007200fc1610b41)) (q (ReplayFast.packedGroup 1 0x15740c68007181e2c0c52b867d0015001e0018007064a004426184e8800f00a400640038052001c006800902de00a400c8cb70005001e004816f0052) (ReplayFast.packedGroup 0 0x280031ce600a400040039ce60064001800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24635 : (runProg 6 (evenMask 217) (s24635,get4 s24635 0) p24635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h102 h107 h108 h114 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24635 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5210,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5810 u107 107),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R Z2187 u122 122),Z3633⟩,⟨⟨(R u65 Z421 65),Z5344,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6795 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u108 Z2485 108),Z4082⟩,⟨⟨Z683,(R (R Z5478 u107 107) u120 120),Z683,Z683⟩,⟨Z1643,(R Z6994 u28 28),Z1643,Z1643⟩,Z2869,Z4450⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5622 u107 107) u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1858 108),(R Z7354 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3257,Z4954⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1282,(R Z5851 u120 120),Z1282,Z1282⟩,(R u108 (R Z2289 u107 107) 108),Z3712⟩,⟨⟨Z473,(R Z5385 u107 107),Z473,Z473⟩,⟨(R u126 Z1536 126),(R (R Z6839 u28 28) u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z4248⟩,⟨⟨(R u71 Z749 71),Z5511,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z7077,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),Z4512⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z5673 u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u102 Z1957 102),Z7456,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3323,Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5275,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1362 u28 28),(R Z6733 u68 68),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u126 (R u102 Z2382 102) 126),Z3759⟩,⟨⟨(R Z545 u107 107),(R Z5415 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1582,(R Z6867 u68 68),Z1582,Z1582⟩,Z2646,Z4308⟩,⟨⟨Z811,Z5549,Z811,Z811⟩,⟨(R u114 Z1754 114),Z7170,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u121 Z3046 121),Z4622⟩,⟨⟨(R u54 Z1080 54),(R Z5705 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2019 71),Z7615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3446,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5315,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u76 Z1426 76),(R Z6761 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2430,Z3860⟩,⟨⟨Z635,Z5446,Z635,Z635⟩,⟨Z1602,(R Z6907 u28 28),Z1602,Z1602⟩,(R u84 Z2702 84),Z4382⟩,⟨⟨(R u84 Z891 84),(R Z5589 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,(R Z7250 u28 28),Z1819,Z1819⟩,(R u126 Z3209 126),Z4730⟩,⟨⟨(R u71 Z1161 71),(R Z5780 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z7746 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3574,(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1244 57),(R Z5820 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2207,Z3649⟩,⟨⟨(R u65 Z430 65),(R Z5354 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z6811 u68 68),Z1479,Z1479⟩,(R u108 Z2491 108),(R Z4110 u120 120)⟩,⟨⟨Z699,Z5483,Z699,Z699⟩,⟨Z1653,(R Z7043 u28 28),Z1653,Z1653⟩,(R u54 Z2882 54),Z4474⟩,⟨⟨(R u84 Z947 84),Z5627,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53),Z7416,(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53),(R (R (R (R Z1894 u5 5) u38 38) u39 39) u53 53)⟩,(R Z3261 u125 125),Z4961⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5249 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5872 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2316 u46 46) u61 61),Z3718⟩,⟨⟨(R u76 Z480 76),Z5390,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1544 126),(R (R Z6843 u28 28) u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2616,Z4266⟩,⟨⟨Z774,Z5522,Z774,Z774⟩,⟨(R Z1706 u113 113),Z7123,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z3018,Z4562⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),(R Z5679 u107 107),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u102 Z1968 102),Z7471,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3335,Z4995⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5283 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1366 u28 28),(R Z6740 u68 68),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u126 Z2390 126),Z3764⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5421,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1586,(R Z6881 u68 68),Z1586,Z1586⟩,(R Z2662 u113 113),Z4322⟩,⟨⟨(R u1 Z825 1),(R (R Z5556 u107 107) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1758 114),(R Z7192 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u121 Z3059 121),Z4642⟩,⟨⟨Z1107,(R Z5756 u107 107),Z1107,Z1107⟩,⟨Z2047,(R Z7690 u28 28),Z2047,Z2047⟩,Z3491,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5324 u120 120),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u76 Z1430 76),(R Z6772 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2443,Z3864⟩,⟨⟨Z646,Z5452,Z646,Z646⟩,⟨Z1606,Z6923,Z1606,Z1606⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4402⟩,⟨⟨(R u114 Z899 114),(R Z5595 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1825,(R Z7255 u28 28),Z1825,Z1825⟩,(R (R Z3232 u61 61) u64 64),Z4927⟩,⟨⟨(R u71 Z1169 71),Z5788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z7752 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3591,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5225,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1268 121),Z5830,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u108 (R u76 Z2281 76) 108),Z3658⟩,⟨⟨Z450,Z5361,Z450,Z450⟩,⟨(R Z1495 u125 125),(R (R Z6829 u28 28) u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2499 108),Z4190⟩,⟨⟨Z703,Z5489,Z703,Z703⟩,⟨Z1657,(R Z7058 u28 28),Z1657,Z1657⟩,(R u54 Z2894 54),Z4484⟩,⟨⟨Z969,(R Z5650 u120 120),Z969,Z969⟩,⟨(R u102 Z1902 102),Z7437,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 Z3294 126),Z4971⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5255 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1337 u122 122),(R Z6716 u68 68),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2332,Z3735⟩,⟨⟨Z491,Z5396,Z491,Z491⟩,⟨Z1553,(R Z6849 u68 68),Z1553,Z1553⟩,Z2626,Z4282⟩,⟨⟨Z788,(R Z5529 u120 120),Z788,Z788⟩,⟨(R u102 Z1739 102),Z7145,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z3022 57),Z4582⟩,⟨⟨(R u117 Z1053 117),Z5685,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7589 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3351,Z5001⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5290,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z6745 u68 68),Z1390,Z1390⟩,Z2401,Z3830⟩,⟨⟨Z599,Z5429,Z599,Z599⟩,⟨Z1591,Z6887,Z1591,Z1591⟩,Z2671,(R Z4334 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5564,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z7199,Z1779,Z1779⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4654⟩,⟨⟨Z1116,Z5763,Z1116,Z1116⟩,⟨(R u102 Z2057 102),Z7716,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3505,Z5034⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5331 u107 107),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u76 Z1436 76),(R (R Z6783 u28 28) u68 68),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2451,Z3880⟩,⟨⟨Z651,Z5466,Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6935,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2787 54) 62),Z4424⟩,⟨⟨(R u84 Z904 84),Z5609,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z7290,Z1834,Z1834⟩,Z3242,Z4932⟩,⟨⟨Z1182,(R Z5794 u107 107),Z1182,Z1182⟩,⟨Z2136,(R Z7761 u28 28),Z2136,Z2136⟩,Z3610,(R Z5199 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5234,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z5837,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2285 108),Z3670⟩,⟨⟨(R u76 Z467 76),Z5377,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1499 u125 125),(R Z6833 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2522 57),Z4214⟩,⟨⟨(R u71 Z740 71),Z5502,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z7069,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2945 57),(R Z4504 u120 120)⟩,⟨⟨(R u84 Z1005 84),(R Z5669 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 Z1914 117),(R Z7446 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3315 u120 120),Z4981⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5269,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1341,(R Z6726 u68 68),Z1341,Z1341⟩,(R Z2345 u125 125),Z3752⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5402,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1566,(R Z6858 u68 68),Z1566,Z1566⟩,Z2635,Z4294⟩,⟨⟨(R u76 Z797 76),Z5543,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1749 102),Z7155,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u57 Z3032 57),(R Z4602 u107 107)⟩,⟨⟨(R u117 Z1067 117),Z5692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),(R Z7594 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3427,Z5016⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5305,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1421,(R (R Z6754 u28 28) u68 68),Z1421,Z1421⟩,Z2413,Z3840⟩,⟨⟨Z628,(R Z5434 u107 107),Z628,Z628⟩,⟨Z1597,Z6892,Z1597,Z1597⟩,(R u114 Z2694 114),(R Z4358 u120 120)⟩,⟨⟨(R Z859 u113 113),(R Z5584 u120 120),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1813 u107 107),Z7225,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u108 Z3117 108),Z4702⟩,⟨⟨(R Z1126 u118 118),Z5769,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,(R Z7739 u28 28),Z2083,Z2083⟩,Z3566,Z5040⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6787 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2463,Z3885⟩,⟨⟨Z657,Z5472,Z657,Z657⟩,⟨Z1639,Z6944,Z1639,Z1639⟩,(R u117 Z2863 117),(R Z4436 u107 107)⟩,⟨⟨(R u114 Z909 114),Z5615,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1844 u44 44),(R Z7297 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3247,Z4945⟩,⟨⟨(R u84 Z1209 84),(R Z5800 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7830,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3616,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R (R Z5814 u107 107) u120 120),Z1235,Z1235⟩,Z2200,Z3635⟩,⟨⟨(R u65 Z422 65),Z5345,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6796 u28 28) u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u108 Z2486 108),(R Z4086 u107 107)⟩,⟨⟨Z684,(R Z5479 u107 107),Z684,Z684⟩,⟨Z1646,(R Z6996 u28 28),Z1646,Z1646⟩,(R Z2876 u120 120),(R Z4458 u120 120)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5623 u107 107),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1861 108),(R Z7355 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z3258 u125 125),Z4956⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5245,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1288,(R Z5866 u120 120),Z1288,Z1288⟩,Z2295,Z3713⟩,⟨⟨(R u76 Z477 76),(R (R Z5387 u107 107) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1539 126),(R (R Z6840 u28 28) u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z4254⟩,⟨⟨(R u71 Z751 71),(R Z5512 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z7079,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R Z4554 u107 107)⟩,⟨⟨(R u84 Z1018 84),(R Z5675 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1959 102),Z7461,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3325,Z4992⟩⟩,⟨⟨⟨Z247,Z5276,Z247,Z247⟩,⟨(R Z1363 u28 28),(R Z6735 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2384 126),Z3760⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5416 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1583,(R Z6869 u68 68),Z1583,Z1583⟩,Z2658,Z4310⟩,⟨⟨(R u1 Z814 1),Z5550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 (R u102 Z1755 102) 114),(R Z7178 u28 28),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,(R u121 Z3048 121),Z4624⟩,⟨⟨(R u54 Z1083 54),(R Z5706 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2022 71),Z7624,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3452,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5319,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1427,(R Z6762 u68 68),Z1427,Z1427⟩,Z2431,Z3861⟩,⟨⟨Z638,Z5447,Z638,Z638⟩,⟨Z1603,Z6918,Z1603,Z1603⟩,(R u114 (R u84 Z2707 84) 114),(R Z4386 u107 107)⟩,⟨⟨(R u84 Z892 84),Z5590,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,(R Z7251 u28 28),Z1821,Z1821⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4921⟩,⟨⟨(R u71 Z1163 71),Z5781,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),(R Z7748 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3575,(R Z5055 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1245 57),Z5821,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2210 u44 44),Z3651⟩,⟨⟨(R u65 Z431 65),Z5355,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z6813 u68 68),Z1481,Z1481⟩,Z2495,Z4114⟩,⟨⟨Z700,(R Z5485 u120 120),Z700,Z700⟩,⟨Z1654,Z7048,Z1654,Z1654⟩,Z2885,(R Z4478 u107 107)⟩,⟨⟨(R u84 Z948 84),(R Z5629 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),Z7418,(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,(R Z3263 u125 125),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5250,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6713 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3719⟩,⟨⟨(R u76 Z481 76),Z5392,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1545 126),(R (R Z6845 u28 28) u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2617,Z4268⟩,⟨⟨(R u8 Z778 8),(R Z5523 u107 107),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1712,(R Z7130 u28 28),Z1712,Z1712⟩,(R u57 Z3019 57),Z4564⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),Z5680,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7472,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3337,Z4997⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5285,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1374,(R Z6741 u68 68),Z1374,Z1374⟩,(R u126 (R u102 Z2391 102) 126),Z3789⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5422 u107 107),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1588,(R Z6882 u68 68),Z1588,Z1588⟩,(R Z2663 u113 113),Z4324⟩,⟨⟨(R u1 Z827 1),(R Z5557 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z7194,Z1765,Z1765⟩,(R Z3069 u107 107),Z4644⟩,⟨⟨Z1108,(R (R Z5758 u107 107) u120 120),Z1108,Z1108⟩,⟨(R u8 Z2048 8),(R Z7692 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3495,(R Z5028 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5326,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u84 Z1431 84),(R Z6779 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2448 u107 107),Z3866⟩,⟨⟨Z647,Z5453,Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4414⟩,⟨⟨(R u84 Z901 84),Z5596,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z7263,Z1828,Z1828⟩,(R (R Z3233 u61 61) u64 64),(R Z4928 u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z5789 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z7753 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3593,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5227,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1270 121),Z5831,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 Z2282 108),Z3663⟩,⟨⟨Z457,Z5362,Z457,Z457⟩,⟨(R Z1496 u125 125),(R Z6830 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2500,Z4194⟩,⟨⟨Z704,(R Z5491 u120 120),Z704,Z704⟩,⟨Z1658,Z7059,Z1658,Z1658⟩,(R Z2903 u64 64),Z4486⟩,⟨⟨(R u84 Z997 84),(R Z5663 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7439,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u126 Z3302 126),Z4972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5256,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1338 u122 122),(R Z6720 u68 68),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2336,Z3737⟩,⟨⟨Z493,Z5398,Z493,Z493⟩,⟨Z1554,(R Z6851 u68 68),Z1554,Z1554⟩,Z2629,Z4284⟩,⟨⟨(R u76 Z790 76),Z5530,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u114 Z1741 114),Z7147,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u57 Z3029 57),Z4586⟩,⟨⟨(R u117 Z1056 117),Z5686,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z7590 u28 28),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3352,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5291,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,(R Z6746 u68 68),Z1391,Z1391⟩,Z2402,Z3833⟩,⟨⟨Z609,Z5430,Z609,Z609⟩,⟨Z1592,Z6888,Z1592,Z1592⟩,Z2672,Z4338⟩,⟨⟨(R u65 Z849 65),(R Z5569 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7200,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4662 u120 120)⟩,⟨⟨Z1119,(R Z5765 u120 120),Z1119,Z1119⟩,⟨(R u102 Z2058 102),Z7724,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3521,Z5035⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5332,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6784 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2452 u107 107),Z3881⟩,⟨⟨Z652,Z5468,Z652,Z652⟩,⟨Z1633,(R Z6936 u28 28),Z1633,Z1633⟩,Z2825,Z4430⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z5610,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1837,Z7292,Z1837,Z1837⟩,Z3244,Z4935⟩,⟨⟨(R u8 Z1196 8),(R Z5795 u107 107),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7766 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3613,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5235,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z5845,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u76 Z2286 76) 108),Z3707⟩,⟨⟨(R u76 Z469 76),(R Z5379 u120 120),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 Z1530 126),(R Z6834 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u114 Z2602 114),(R Z4218 u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5506 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z7072 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2946 57),Z4506⟩,⟨⟨(R u84 Z1009 84),Z5670,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1951 102),(R Z7448 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3317,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5270,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1352,(R Z6729 u68 68),Z1352,Z1352⟩,(R Z2346 u125 125),Z3754⟩,⟨⟨(R u76 Z520 76),(R Z5409 u120 120),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z6861 u68 68),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,Z2637,(R Z4302 u120 120)⟩,⟨⟨Z800,Z5544,Z800,Z800⟩,⟨(R u114 (R u102 Z1750 102) 114),Z7156,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,(R u57 Z3033 57),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨Z1070,(R Z5699 u120 120),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z7595 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3430,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5310 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1422 84),(R Z6756 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2423 u15 15) u39 39),Z3854⟩,⟨⟨Z629,Z5435,Z629,Z629⟩,⟨Z1598,Z6894,Z1598,Z1598⟩,(R u114 Z2695 114),Z4362⟩,⟨⟨Z864,(R Z5585 u120 120),Z864,Z864⟩,⟨(R Z1815 u107 107),Z7243,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z3119 u122 122),Z4704⟩,⟨⟨(R Z1127 u118 118),(R Z5771 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),(R Z7741 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3569,Z5041⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6788 u68 68),Z1447,Z1447⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3886⟩,⟨⟨Z663,(R Z5473 u107 107),Z663,Z663⟩,⟨Z1640,(R Z6961 u28 28),Z1640,Z1640⟩,(R u117 Z2864 117),Z4438⟩,⟨⟨(R u114 Z910 114),Z5616,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u108 Z1846 108),Z7298,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3254,(R Z4949 u120 120)⟩,⟨⟨Z1210,(R Z5801 u107 107),Z1210,Z1210⟩,(R u108 Z2164 108),Z3618,Z5207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5213 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R (R Z5815 u107 107) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2202,Z3644⟩,⟨⟨(R u65 Z424 65),(R Z5349 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6807 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u108 Z2487 108),Z4092⟩,⟨⟨Z686,(R Z5480 u107 107),Z686,Z686⟩,⟨Z1650,(R Z6998 u28 28),Z1650,Z1650⟩,(R u54 Z2879 54),Z4462⟩,⟨⟨(R u84 Z944 84),(R Z5624 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1867 u68 68),(R Z7357 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z3259 u125 125),Z4958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5246,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5867 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2306,Z3715⟩,⟨⟨(R u76 Z478 76),(R Z5388 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 Z1541 126),(R (R Z6841 u28 28) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z4258⟩,⟨⟨Z754,Z5513,Z754,Z754⟩,⟨(R u65 Z1698 65),(R Z7097 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),Z4558⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5677 u107 107) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u102 Z1961 102),Z7466,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3327,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5277 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1364 u28 28),(R Z6737 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2386 126),Z3762⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5417,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1584,(R Z6875 u68 68),Z1584,Z1584⟩,(R Z2660 u113 113),Z4314⟩,⟨⟨(R u1 Z817 1),(R Z5551 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1756 102),Z7189,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z3055 121),Z4630⟩,⟨⟨(R u54 Z1089 54),Z5707,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2023 71),Z7630,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3454,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5320,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6764 u68 68),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2435,Z3862⟩,⟨⟨Z641,Z5449,Z641,Z641⟩,⟨Z1604,Z6919,Z1604,Z1604⟩,(R u114 (R u84 Z2708 84) 114),Z4390⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5591,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1822,(R Z7252 u28 28),Z1822,Z1822⟩,Z3211,Z4922⟩,⟨⟨(R u71 Z1165 71),(R Z5786 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z7749 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3579,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5222,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1248 57),Z5822,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2212 u44 44),Z3653⟩,⟨⟨Z440,Z5358,Z440,Z440⟩,⟨Z1487,(R Z6815 u68 68),Z1487,Z1487⟩,(R u108 Z2497 108),Z4116⟩,⟨⟨Z701,Z5486,Z701,Z701⟩,⟨Z1655,Z7054,Z1655,Z1655⟩,(R u54 Z2890 54),(R Z4480 u107 107)⟩,⟨⟨(R u84 Z950 84),Z5630,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1899 102),Z7420,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 Z3291 126),Z4964⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5251,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1320,(R Z6714 u68 68),Z1320,Z1320⟩,(R (R Z2320 u46 46) u61 61),Z3722⟩,⟨⟨(R u76 Z482 76),(R Z5394 u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1546 126),(R (R Z6846 u28 28) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2619,Z4274⟩,⟨⟨(R u76 Z785 76),Z5524,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1714,(R Z7132 u28 28),Z1714,Z1714⟩,(R u57 Z3020 57),Z4570⟩,⟨⟨Z1023,Z5682,Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u118 118),Z7481,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3339,(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5287,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z6742 u68 68),Z1388,Z1388⟩,(R u126 Z2393 126),Z3823⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5423,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1589,Z6884,Z1589,Z1589⟩,(R Z2665 u113 113),Z4330⟩,⟨⟨(R u65 Z840 65),(R Z5558 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z7195,Z1767,Z1767⟩,Z3071,Z4646⟩,⟨⟨Z1110,(R Z5759 u107 107),Z1110,Z1110⟩,⟨(R u8 Z2049 8),(R Z7694 u28 28),(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z3500,Z5029⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5328,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u76 Z1432 76),(R Z6780 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2449 u107 107),Z3868⟩,⟨⟨Z649,(R Z5464 u107 107),Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6932,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4418⟩,⟨⟨(R u84 Z902 84),Z5597,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,Z7275,Z1830,Z1830⟩,(R (R Z3234 u61 61) u64 64),Z4929⟩,⟨⟨(R u71 Z1174 71),(R Z5791 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3595,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1271 121),(R Z5835 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 (R u76 Z2283 76) 108),Z3665⟩,⟨⟨Z459,(R Z5373 u107 107),Z459,Z459⟩,⟨(R Z1497 u125 125),(R Z6831 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2504,Z4202⟩,⟨⟨(R u71 Z733 71),(R Z5500 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z7061,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2940 57),Z4494⟩,⟨⟨(R u84 Z1000 84),Z5664,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7441,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u126 Z3303 126),Z4977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1339 u122 122),(R (R Z6721 u28 28) u68 68),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2342 u125 125),Z3739⟩,⟨⟨Z509,(R Z5400 u120 120),Z509,Z509⟩,⟨Z1557,(R Z6853 u68 68),Z1557,Z1557⟩,Z2632,Z4286⟩,⟨⟨(R u76 Z791 76),Z5531,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1743 102),Z7150,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z3030 57),(R Z4590 u107 107)⟩,⟨⟨(R u117 Z1058 117),(R Z5690 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R Z7591 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353,Z5013⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5293,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,(R Z6748 u68 68),Z1392,Z1392⟩,Z2404,Z3835⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5431,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1594,Z6890,Z1594,Z1594⟩,Z2674,Z4342⟩,⟨⟨(R u65 Z851 65),Z5570,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z7217 u28 28),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4666⟩,⟨⟨(R Z1124 u118 118),Z5766,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z2067 102),(R Z7734 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3563,Z5037⟩⟩,⟨⟨⟨Z387,Z5333,Z387,Z387⟩,⟨(R u84 Z1438 84),(R Z6785 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2453 u107 107),Z3882⟩,⟨⟨Z653,(R Z5470 u120 120),Z653,Z653⟩,⟨Z1634,Z6937,Z1634,Z1634⟩,Z2830,Z4432⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z5612,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1839 u44 44),Z7293,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3245,Z4936⟩,⟨⟨Z1197,(R Z5797 u107 107),Z1197,Z1197⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7801,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3614,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5237,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),Z5846,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 (R u76 Z2287 76) 108),Z3708⟩,⟨⟨(R u76 Z470 76),Z5381,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1533 126),(R Z6836 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z4224⟩,⟨⟨(R u71 Z745 71),(R Z5507 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z7073,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2947 57),Z4508⟩,⟨⟨(R u84 Z1011 84),Z5671,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1954 102),(R Z7450 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3319,Z4983⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5272,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,(R Z6731 u68 68),Z1355,Z1355⟩,(R u126 Z2377 126),Z3756⟩,⟨⟨(R u76 Z522 76),Z5410,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1580,(R Z6864 u68 68),Z1580,Z1580⟩,Z2644,(R Z4304 u120 120)⟩,⟨⟨(R u76 Z803 76),Z5546,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1751 102),Z7164,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z3034 57),(R Z4614 u107 107)⟩,⟨⟨Z1076,Z5700,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z7598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3443,Z5019⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5312,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1423 76),(R Z6758 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R Z2427 u15 15) u39 39),Z3858⟩,⟨⟨Z631,Z5444,Z631,Z631⟩,⟨Z1600,Z6899,Z1600,Z1600⟩,(R u114 (R u84 Z2696 84) 114),Z4366⟩,⟨⟨Z881,Z5586,Z881,Z881⟩,⟨(R Z1816 u107 107),Z7246,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3202 126),Z4706⟩,⟨⟨(R Z1128 u118 118),Z5772,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),(R Z7743 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570,(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5342,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,(R Z6790 u68 68),Z1461,Z1461⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4062⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5474 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1641,(R Z6982 u28 28),Z1641,Z1641⟩,(R u117 Z2865 117),Z4440⟩,⟨⟨Z917,(R Z5617 u107 107),Z917,Z917⟩,⟨Z1847,Z7300,Z1847,Z1847⟩,Z3255,Z4950⟩,⟨⟨(R u84 Z1213 84),(R (R Z5808 u107 107) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 Z2175 108),Z3619,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5214,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),Z5818,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2204,Z3647⟩,⟨⟨(R u65 Z428 65),Z5350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R (R Z6808 u28 28) u68 68),Z1475,Z1475⟩,Z2489,Z4102⟩,⟨⟨Z695,Z5481,Z695,Z695⟩,⟨Z1652,Z7038,Z1652,Z1652⟩,(R u54 Z2881 54),Z4466⟩,⟨⟨(R u84 Z945 84),Z5625,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z7413 u28 28),Z1871,Z1871⟩,(R Z3260 u125 125),Z4959⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5868,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2310,Z3716⟩,⟨⟨(R u76 Z479 76),(R Z5389 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1542 126),(R (R Z6842 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2613,Z4262⟩,⟨⟨Z758,Z5519,Z758,Z758⟩,⟨(R u65 Z1700 65),Z7120,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4560⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R Z5678 u107 107),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u102 Z1963 102),Z7469,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3333,Z4994⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5280 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1365 u28 28),(R (R Z6738 u28 28) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 (R u102 Z2388 102) 126),Z3763⟩,⟨⟨(R u76 Z584 76),Z5419,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1585,(R Z6876 u68 68),Z1585,Z1585⟩,(R Z2661 u113 113),Z4318⟩,⟨⟨(R u1 Z823 1),(R Z5554 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z7191,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,(R u121 Z3057 121),(R Z4640 u120 120)⟩,⟨⟨Z1104,(R Z5753 u107 107),Z1104,Z1104⟩,⟨Z2030,(R Z7689 u28 28),Z2030,Z2030⟩,Z3488,(R (R Z5026 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5322,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u84 Z1429 84),(R (R Z6769 u28 28) u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2437,Z3863⟩,⟨⟨Z644,(R Z5451 u120 120),Z644,Z644⟩,⟨Z1605,(R Z6922 u28 28),Z1605,Z1605⟩,(R u117 Z2761 117),Z4394⟩,⟨⟨(R u114 Z897 114),Z5593,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1824,(R Z7254 u28 28),Z1824,Z1824⟩,Z3231,Z4925⟩,⟨⟨(R u71 Z1167 71),(R Z5787 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z7751 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3589,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5223,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1265 121),(R Z5829 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2213 u44 44),Z3656⟩,⟨⟨Z446,(R Z5360 u120 120),Z446,Z446⟩,⟨Z1490,(R Z6824 u68 68),Z1490,Z1490⟩,(R u108 Z2498 108),Z4118⟩,⟨⟨Z702,Z5487,Z702,Z702⟩,⟨Z1656,Z7055,Z1656,Z1656⟩,(R u54 Z2891 54),Z4482⟩,⟨⟨(R u84 Z952 84),Z5645,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7436,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u126 Z3293 126),Z4967⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5253,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1336 u122 122),(R Z6715 u68 68),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2321 u61 61),Z3733⟩,⟨⟨Z483,Z5395,Z483,Z483⟩,⟨Z1547,(R (R Z6847 u28 28) u68 68),Z1547,Z1547⟩,Z2623,(R Z4278 u107 107)⟩,⟨⟨Z787,Z5525,Z787,Z787⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7135 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u57 Z3021 57),(R Z4578 u120 120)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z5684 u120 120),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z7588 u28 28),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3341,Z5000⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5289 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R Z6743 u68 68),Z1389,Z1389⟩,(R u126 (R u102 Z2394 102) 126),Z3829⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5428 u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1590,Z6886,Z1590,Z1590⟩,Z2666,Z4332⟩,⟨⟨(R u65 Z843 65),(R Z5563 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z7197,Z1773,Z1773⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4648⟩,⟨⟨Z1114,Z5761,Z1114,Z1114⟩,⟨(R u8 Z2050 8),Z7713,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z3503,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z5330,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6782 u68 68),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2450 u107 107),Z3875⟩,⟨⟨Z650,Z5465,Z650,Z650⟩,⟨(R (R Z1630 u30 30) u64 64),Z6933,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4422⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R Z5608 u107 107),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1831,Z7276,Z1831,Z1831⟩,(R (R Z3235 u61 61) u64 64),Z4930⟩,⟨⟨(R u71 Z1175 71),(R (R Z5793 u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z7760 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3596,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5233,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),(R Z5836 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u76 Z2284 76) 108),Z3666⟩,⟨⟨Z460,Z5375,Z460,Z460⟩,⟨(R Z1498 u125 125),(R Z6832 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2521 57),Z4206⟩,⟨⟨(R u71 Z739 71),Z5501,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z7068,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R Z4502 u120 120)⟩,⟨⟨(R u84 Z1003 84),Z5667,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 Z1911 117),(R Z7445 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3306 126),Z4979⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5268 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1340 u122 122),(R Z6724 u68 68),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2344 u125 125),Z3741⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5401,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1560,(R Z6856 u68 68),Z1560,Z1560⟩,Z2634,Z4288⟩,⟨⟨(R u76 Z796 76),(R Z5542 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z7153,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,(R u57 Z3031 57),(R Z4594 u107 107)⟩,⟨⟨(R u117 Z1064 117),Z5691,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),(R Z7592 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424,Z5014⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5296,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z6749 u68 68),Z1393,Z1393⟩,Z2407,Z3837⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5433,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1595,(R Z6891 u28 28),Z1595,Z1595⟩,Z2683,Z4350⟩,⟨⟨(R u65 Z854 65),Z5579,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1791 u3 3) u39 39),Z7224,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u108 Z3114 108),Z4670⟩,⟨⟨(R Z1125 u118 118),Z5767,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7738 u28 28),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3564,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5337 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1439 76),(R Z6786 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2454,Z3883⟩,⟨⟨Z654,Z5471,Z654,Z654⟩,⟨Z1635,Z6939,Z1635,Z1635⟩,(R u117 Z2862 117),(R Z4434 u107 107)⟩,⟨⟨(R u114 Z908 114),(R Z5614 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1842 u44 44),Z7294,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3246,Z4944⟩,⟨⟨(R u8 Z1202 8),(R (R Z5799 u107 107) u120 120),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7825,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3615,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5238 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1280 121),(R Z5850 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u76 Z2288 76) 108),Z3710⟩,⟨⟨Z472,(R Z5382 u107 107),Z472,Z472⟩,⟨(R u126 Z1535 126),(R Z6837 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z4246⟩,⟨⟨(R u71 Z746 71),Z5509,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z7075,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4510⟩,⟨⟨(R u84 Z1014 84),(R Z5672 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1955 102),Z7454,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3321,Z4984⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,(R Z6732 u68 68),Z1358,Z1358⟩,(R u126 Z2380 126),Z3758⟩,⟨⟨(R u76 Z525 76),Z5411,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1581,(R Z6866 u68 68),Z1581,Z1581⟩,Z2645,Z4306⟩,⟨⟨(R Z808 u72 72),(R Z5548 u120 120),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u114 Z1752 114),Z7165,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u121 Z3045 121),(R Z4618 u107 107)⟩,⟨⟨Z1077,Z5701,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z7602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3445,Z5020⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5313,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u84 Z1425 84),(R Z6759 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2429,Z3859⟩,⟨⟨Z632,(R Z5445 u107 107),Z632,Z632⟩,⟨Z1601,Z6902,Z1601,Z1601⟩,(R u84 Z2701 84),Z4374⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5588,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1818,(R Z7248 u28 28),Z1818,Z1818⟩,(R u126 Z3203 126),(R Z4722 u120 120)⟩,⟨⟨(R u71 Z1158 71),Z5773,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z7745 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572,Z5049⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5343 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6791 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4074⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5476 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1642,Z6986,Z1642,Z1642⟩,(R u117 Z2866 117),Z4442⟩,⟨⟨Z932,(R Z5620 u107 107),Z932,Z932⟩,⟨(R u108 Z1849 108),Z7302,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3256,Z4952⟩,⟨⟨(R u84 Z1219 84),(R Z5809 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 Z2177 108),Z3620,Z5209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24635 ok24635)
