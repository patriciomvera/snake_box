import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s26702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008923970718318616) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 963886874261880896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558295504352788506) (lf 999887088139354132) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 94568470126724) (lf 8043735265026314502172) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925158) (lf 9150611997831264501844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859747) (lf 101166479573034) (lf 1859747) (lf 1859747)) (lf 3211615)) (node (node (lf 153933305774088) (lf 8486457131592242069548) (lf 153933305774088) (lf 153933305774088)) (node (lf 125908377247941) (lf 134702523793446) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023669) (lf 7231916403891613597738) (lf 2023669) (lf 2023669)) (lf 819749693805658123)) (node (node (lf 55528894275619) (lf 8412697181293080428596) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (lf 1153061708313116862) (lf 918820090991050776))) (node (node (node (lf 106663500726404) (lf 1117019159478976536) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 1144034160575987776) (lf 7449600047) (lf 7449600047)) (node (lf 15101305037) (lf 87970997403670) (lf 15101305037) (lf 15101305037)) (lf 3522869)) (node (node (lf 5436219409) (lf 9150593952646429409308) (lf 5436219409) (lf 5436219409)) (node (lf 12685058221) (lf 9150621006130030886998) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616135) (lf 936853186835775550) (lf 61029942616135) (lf 61029942616135)) (lf 3342703)) (node (node (lf 88521223397517) (lf 9150593961442522431532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630405) (lf 1103490773510832196) (lf 1630405) (lf 1630405)) (node (lf 8523817079) (lf 8191291210914331230250) (lf 8523817079) (lf 8523817079)) (lf 100059853537291)) (node (node (lf 125906229436549) (lf 981884780365217846) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134467) (lf 6272568601973985820684) (lf 14430134467) (lf 14430134467)) (lf 3547567) (lf 1026915279751708696))) (node (node (node (lf 10000375941) (lf 7822230220953321111580) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 8043744298613848326220) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 7674755344256643710998) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 46731190542357) (lf 9371756731943835041836) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369008) (lf 9150621011627589025888) (lf 21475369008) (lf 21475369008)) (node (lf 66527500755045) (lf 828753601907441700) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 9371765743541136310324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119860459299010) (lf 6493947543058389352456) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114783927) (lf 104465953521726) (lf 17114783927) (lf 17114783927)) (lf 954875276826345483)) (node (node (lf 12416589989) (lf 8412670160794827784246) (lf 12416589989) (lf 12416589989)) (node (lf 52232641372183) (lf 999887087602483212) (lf 52232641372183) (lf 52232641372183)) (lf 3260687) (lf 954863182198259736))) (node (node (node (lf 1188963496369373188) (lf 9371765730346996776988) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 7674638252865355120666) (lf 15101304993) (lf 15101304993)) (lf 3244369)) (node (node (lf 1237015) (lf 1026915279751872556) (lf 1237015) (lf 1237015)) (node (lf 11953868503918561476612) (lf 134702523662358) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2089199) (lf 7453250308979743342630) (lf 2089199) (lf 2089199)) (lf 126450682494987)) (node (node (lf 2617548835) (lf 9150503893848021368884) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 7453223270889304653832) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007261) (lf 8191264200311683235902) (lf 2007261) (lf 2007261)) (lf 1008926169741606923)) (node (node (lf 26941055131661) (lf 8486511180285328752694) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761493) (lf 855760901994168332) (lf 1761493) (lf 1761493)) (lf 3293467) (lf 139646432968728)))) (node (node (node (node (lf 286731) (lf 1144031961552699416) (lf 286731) (lf 286731)) (node (lf 846773498580123788) (lf 1035944469373550656) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245066955) (lf 855785094202769428) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 918828892453707908) (lf 9150539909450900865052) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 9372062998708729348180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806341) (lf 936845490254381104) (lf 6778806341) (lf 6778806341)) (lf 3408225)) (node (node (lf 14698127515) (lf 8265105209906579554348) (lf 14698127515) (lf 14698127515)) (node (lf 8412670172895966150788) (lf 1103490771766001706) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 909828291207708714) (lf 2023651) (lf 2023651)) (lf 819754091852234763)) (node (node (lf 12148056227) (lf 8412724202890844700724) (lf 12148056227) (lf 12148056227)) (node (lf 1712333) (lf 6272559594774731063308) (lf 1712333) (lf 1712333)) (lf 17249067233) (lf 1026906483658555416))) (node (node (node (lf 2483101701) (lf 6715389547731715719196) (lf 2483101701) (lf 2483101701)) (node (lf 1369121227842879504) (lf 1144037459110920256) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832738461) (lf 7453250300183650320406) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 5570207763) (lf 9150620974244193681436) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 8486511200076538052698) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 999906880153960516) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 121506572230797) (lf 9150620983040286703660) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630345) (lf 134706147213416) (lf 1630345) (lf 1630345)) (node (lf 8523800679) (lf 7453340386469849055280) (lf 8523800679) (lf 8523800679)) (lf 1035927976698888203)) (node (node (lf 10846928735012479320070) (lf 1116992771199598646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1744981) (lf 8781325796003048243212) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 98960341893144))) (node (node (node (lf 13221666949) (lf 8412526031313100505116) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 9371909871923351961676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202699612375) (lf 101165808435226) (lf 140202699612375) (lf 140202699612375)) (lf 3342661)) (node (node (lf 99516339626131) (lf 7896026213243641315372) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033746499) (lf 9371981942711529554020) (lf 5033746499) (lf 5033746499)) (node (lf 15235375275) (lf 7453250307880231714852) (lf 15235375275) (lf 15235375275)) (lf 3408255)) (node (node (lf 1564833) (lf 981883680853590068) (lf 1564833) (lf 1564833)) (node (lf 44535388921869) (lf 101165808287752) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372063017957162926262) (lf 999907981276201030) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1144026463994478599)) (node (node (lf 101166882275492) (lf 8043744286519220420662) (lf 101166882275492) (lf 101166882275492)) (node (lf 14430134471) (lf 7010528436916257636364) (lf 14430134471) (lf 14430134471)) (lf 3211543) (lf 1026920777309929496))) (node (node (node (lf 221195) (lf 981870486714056732) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 8486466160781729382484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821409) (lf 7674755346455666966554) (lf 17248821409) (lf 17248821409)) (lf 3424597)) (node (node (lf 10256632912558071889926) (lf 7822338316140471222316) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13758931139) (lf 134701584220202) (lf 13758931139) (lf 13758931139)) (node (lf 17248936113) (lf 891813892429758502) (lf 17248936113) (lf 17248936113)) (lf 819740897712504843)) (node (node (lf 87650737709102135901454371) (lf 8265096207105371308084) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 990906280989769868) (lf 828755799051681800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2089087) (lf 8781650087062056714310) (lf 2089087) (lf 2089087)) (lf 1144034160575987723)) (node (node (lf 26941055082509) (lf 9371972910223507357750) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040023) (lf 8191264172823892541452) (lf 2040023) (lf 2040023)) (lf 3490077) (lf 1008918473160097816)))) (node (node (node (node (lf 548899) (lf 1144034160575987736) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1008923970718318656) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253801626) (lf 7453178242589612261398) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 385035) (lf 8412679153700431380508) (lf 385035) (lf 385035)) (node (lf 16711622837) (lf 9371927891819419615318) (lf 16711622837) (lf 16711622837)) (node (lf 7047258149) (lf 108864000491590) (lf 7047258149) (lf 7047258149)) (lf 3539297)) (node (node (lf 1286173) (lf 9371909854331165917228) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 134703463465030) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859763) (lf 7674701312056231444522) (lf 1859763) (lf 1859763)) (lf 963869282075574283)) (node (node (lf 12148121765) (lf 9150611980239078457396) (lf 12148121765) (lf 12148121765)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 810742494416699416))) (node (node (node (lf 4630618117) (lf 8043555121041219354652) (lf 4630618117) (lf 4630618117)) (node (lf 434227) (lf 1117019159478976576) (lf 434227) (lf 434227)) (node (lf 69825498701915) (lf 855785094336987158) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 12013707411) (lf 810742495222071340) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 9150612001129799385178) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941383) (lf 1071965573703647302) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 103914654638221) (lf 7527091336166825705524) (lf 103914654638221) (lf 103914654638221)) (node (lf 1712265) (lf 828739306377019400) (lf 1712265) (lf 1712265)) (node (lf 7986798647) (lf 7674728336952530599984) (lf 7986798647) (lf 7986798647)) (lf 116553870213131)) (node (node (lf 12282290339) (lf 8265060179407863906358) (lf 12282290339) (lf 12282290339)) (node (lf 186922681532436) (lf 7010456379322219577356) (lf 186922681532436) (lf 186922681532436)) (lf 3178765) (lf 981883680853491736))) (node (node (node (lf 188423) (lf 819740898383806492) (lf 188423) (lf 188423)) (node (lf 103916265447573) (lf 9371927886321861476428) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144037465621479638) (lf 7453223280784909303834) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260743)) (node (node (lf 117108525670533) (lf 8486322023603420708908) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 134702523547656) (lf 14161600707) (lf 14161600707)) (node (lf 15168258218) (lf 7305766427282834440228) (lf 15168258218) (lf 15168258218)) (lf 85763786211339)) (node (node (lf 1826971) (lf 1116991671687970868) (lf 1826971) (lf 1826971)) (node (lf 44535388872717) (lf 909815094786473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 122058139566174) (lf 25233924214) (lf 25233924214)) (lf 1026937269984591883)) (node (node (lf 101166882259080) (lf 9150548930943806783542) (lf 101166882259080) (lf 101166882259080)) (node (lf 14967038103) (lf 7010555458514021908492) (lf 14967038103) (lf 14967038103)) (lf 3326231) (lf 112155286831128))) (node (node (node (lf 42334217805837) (lf 1144000075715313692) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 8412697198885266473044) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 855774099891798052) (lf 6913040483) (lf 6913040483)) (lf 3408215)) (node (node (lf 14429642899) (lf 8412634126500250615852) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311491) (lf 134703731703882) (lf 125907840311491) (lf 125907840311491)) (node (lf 17181819056) (lf 101166210678822) (lf 17181819056) (lf 17181819056)) (lf 963856087935844363)) (node (node (lf 15235063971) (lf 9371900851529957670964) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 765686710423339016) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640382) (lf 1117018059967332363)) (node (node (lf 11068262641749675245580) (lf 954875276826345536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 2040033) (lf 7453178241490100633620) (lf 2040033) (lf 2040033)) (lf 3195173) (lf 1144026463994478616)))) (node (node (node (node (lf 1597573) (lf 1144037459110920216) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 1144031961552699456) (lf 4228243499) (lf 4228243499)) (node (lf 14832853205) (lf 891800697216483350) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 3288473613) (lf 8412697168098940895260) (lf 3288473613) (lf 3288473613)) (node (lf 172627486720042) (lf 9371954913417183887446) (lf 172627486720042) (lf 172627486720042)) (node (lf 134155788370084) (lf 12349341800) (lf 134155788370084) (lf 134155788370084)) (lf 3211625)) (node (node (lf 156132597514252) (lf 9150566939844758159404) (lf 156132597514252) (lf 156132597514252)) (node (lf 14430036163) (lf 1103489673596534846) (lf 14430036163) (lf 14430036163)) (node (lf 2007269) (lf 7674755355251759988778) (lf 2007269) (lf 2007269)) (lf 1035926877187244043)) (node (node (lf 15369412773) (lf 9372062981116543303732) (lf 15369412773) (lf 15369412773)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 954857684640038936))) (node (node (node (lf 9463472261) (lf 9150359765465805717532) (lf 9463472261) (lf 9463472261)) (node (lf 12148170915) (lf 8265096220299510841420) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451415) (lf 7674701301061115166742) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 12013756563) (lf 8043591158634331406380) (lf 12013756563) (lf 12013756563)) (node (lf 17047216310) (lf 9372063002007264231514) (lf 17047216310) (lf 17047216310)) (node (lf 1071983720075411622) (lf 1071967772726902858) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785)) (node (node (lf 6936696433977169445004) (lf 8264961099116549947444) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175202411205714526218) (lf 6272568599774962565128) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130775) (lf 891817192172601406) (lf 16712130775) (lf 16712130775)) (lf 125351036977163)) (node (node (lf 12416508069) (lf 9371864823832450269238) (lf 12416508069) (lf 12416508069)) (node (lf 14295802005) (lf 8781343810401557757964) (lf 14295802005) (lf 14295802005)) (lf 3326221) (lf 1116991671687872536))) (node (node (node (lf 13745036271621) (lf 8264961085922410414108) (lf 13745036271621) (lf 13745036271621)) (node (lf 9002857885867424759956) (lf 9150611993433217990732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556818512) (lf 7453250302382673575962) (lf 193520556818512) (lf 193520556818512)) (lf 3195211)) (node (node (lf 954848892909928580) (lf 954857684640202796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 1103492968776024076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 7453367401470543560740) (lf 1957999) (lf 1957999)) (lf 116553869885451)) (node (node (lf 999903581619568790) (lf 8043699249423435006004) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 114912724082829) (lf 6272631650169745866760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410315284664) (lf 882809987549134910) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008923970718318603)) (node (node (lf 11611234467) (lf 8486484158687564480566) (lf 11611234467) (lf 11611234467)) (node (lf 118211661586583) (lf 909828289194442764) (lf 118211661586583) (lf 118211661586583)) (lf 3162395) (lf 123151745286168))) (node (node (node (lf 95118293049477) (lf 8486421093999130017820) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 8412724220483030745172) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789635) (lf 855775199403425830) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 13745439023113) (lf 7896161321232462676012) (lf 13745439023113) (lf 13745439023113)) (node (lf 13758931077) (lf 134706147623022) (lf 13758931077) (lf 13758931077)) (node (lf 974931) (lf 7453340380972290916390) (lf 974931) (lf 974931)) (lf 1035913683047514123)) (node (node (lf 12013887651) (lf 8486466143189543338036) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 909828288926007304) (lf 6375989323) (lf 6375989323)) (lf 140203773386943) (lf 1144040757645852683)) (node (node (lf 103915460059301) (lf 1026932871938015296) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232909840411) (lf 882793497827508244) (lf 52232909840411) (lf 52232909840411)) (lf 3227943) (lf 1035944469373550616))))) (node (node (node (node (node (lf 155653) (lf 1026938369496236056) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 981901273039798336) (lf 103915728511117) (lf 103915728511117)) (node (lf 12765570287405265141786) (lf 87970863185940) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179)) (node (node (lf 112160656171140) (lf 8265096193911231774748) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361651925142) (lf 9371972926716181774420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 909820593955225642) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 1103486373450989606) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007267) (lf 7453277332776530870314) (lf 2007267) (lf 2007267)) (lf 1035922479140667403)) (node (node (lf 55528894341157) (lf 8486484157588052852788) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502292496) (lf 720657313635139596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1148553160883421374) (lf 954848888546885656))) (node (node (node (lf 1089541) (lf 1144040757645852696) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 1026943867054456896) (lf 1450033) (lf 1450033)) (node (lf 15101304989) (lf 7305649325995941199894) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 1204243) (lf 9371954881531346681884) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 9371981935014948159574) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616103) (lf 999903581619077182) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 86322065875085) (lf 9371954890327439704108) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277897) (lf 134703462809670) (lf 13356277897) (lf 13356277897)) (node (lf 8121147495) (lf 891813893100847152) (lf 8121147495) (lf 8121147495)) (lf 918834384642424843)) (node (node (lf 8412526040113556504708) (lf 1008906378532094006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134419) (lf 7010438364923710062604) (lf 14430134419) (lf 14430134419)) (lf 3383707) (lf 1116987273641295896))) (node (node (node (lf 11074117765) (lf 7896017197248293535772) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 8265105227498765598796) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321435) (lf 8191264178321450680342) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 46732801155093) (lf 819749694476828716) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 9371981940512506298464) (lf 1597507) (lf 1597507)) (node (lf 197919140266084) (lf 7010510435711887654948) (lf 197919140266084) (lf 197919140266084)) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 918833285130879028) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1679437) (lf 7453178234893030866952) (lf 1679437) (lf 1679437)) (node (lf 16577781975) (lf 909834889216999492) (lf 16577781975) (lf 16577781975)) (lf 981896874993221643)) (node (node (lf 11879620745) (lf 8486457137089800208438) (lf 11879620745) (lf 11879620745)) (node (lf 12618104422856248672278) (lf 828753600296828940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293455) (lf 963870381587218456))) (node (node (node (lf 1188963496839159814) (lf 918820090991345692) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 34638307581975) (lf 8043744303011894837332) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890896033) (lf 909828290133966874) (lf 123709890896033) (lf 123709890896033)) (lf 3342673)) (node (node (lf 30238247673875) (lf 1035922479140831276) (lf 30238247673875) (lf 30238247673875)) (node (lf 11953940561512599404548) (lf 1103492969715548186) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114718439) (lf 828759099599880230) (lf 17114718439) (lf 17114718439)) (lf 774704900767711243)) (node (node (lf 2885984291) (lf 9371864822732938641460) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 7674584199774221926408) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007229) (lf 909831585313407038) (lf 2007229) (lf 2007229)) (lf 1026940568519524363)) (node (node (lf 3288703019) (lf 9150593966940080570422) (lf 3288703019) (lf 3288703019)) (node (lf 16711868629) (lf 7453376395475658784780) (lf 16711868629) (lf 16711868629)) (lf 3375389) (lf 954875276826345496)))) (node (node (node (node (lf 548875) (lf 1008926169741606936) (lf 548875) (lf 548875)) (node (lf 846771849111306380) (lf 1117009263874179136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245001371) (lf 909828289731313684) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 139275) (lf 9371900838335818137628) (lf 139275) (lf 139275)) (node (lf 12416639157) (lf 8412697199984778100822) (lf 12416639157) (lf 12416639157)) (node (lf 6778806309) (lf 96767761514544) (lf 6778806309) (lf 6778806309)) (lf 3440993)) (node (node (lf 120407060603027) (lf 8412679162496524402732) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1103492970789290026) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 936849888971980842) (lf 2023635) (lf 2023635)) (lf 98960341893131)) (node (node (lf 15369281699) (lf 8486511179185817124916) (lf 15369281699) (lf 15369281699)) (node (lf 15101206733) (lf 6493920523659648335884) (lf 15101206733) (lf 15101206733)) (lf 2105593) (lf 1035913683047514136))) (node (node (node (lf 4630585349) (lf 774704902110019612) (lf 4630585349) (lf 4630585349)) (node (lf 1450157) (lf 1035953265466703936) (lf 1450157) (lf 1450157)) (node (lf 1826911) (lf 7674611229068567592982) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1812127763) (lf 9371981903129110954012) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 9150593986731289870426) (lf 4362592311) (lf 4362592311)) (node (lf 108203214782563847118798886) (lf 909835987118014534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506547)) (node (node (lf 88521223348365) (lf 9371981911925203976236) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712325) (lf 5460866824533992112136) (lf 1712325) (lf 1712325)) (node (lf 8523800663) (lf 7674701315354766327856) (lf 8523800663) (lf 8523800663)) (lf 1144014369366392839)) (node (node (lf 10847144907794593103878) (lf 1144014369366474806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647172) (lf 6125012663782550487052) (lf 186922681647172) (lf 186922681647172)) (lf 3260681) (lf 918833285130780696))) (node (node (node (lf 13221798021) (lf 8486313007608072929308) (lf 13221798021) (lf 13221798021)) (node (lf 169328347742228) (lf 8265123241897275113548) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967070935) (lf 855771900465889306) (lf 14967070935) (lf 14967070935)) (lf 3162439)) (node (node (lf 117108525670547) (lf 8043600165833586163756) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 9372063007504822370404) (lf 13624713411) (lf 13624713411)) (node (lf 15973761226) (lf 7010555471708161441828) (lf 15973761226) (lf 15973761226)) (lf 3441023)) (node (node (lf 1826977) (lf 1008905279020466228) (lf 1826977) (lf 1826977)) (node (lf 42336231399437) (lf 855771899257929736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 108864000032838) (lf 2039929) (lf 2039929)) (lf 1144026463994478603)) (node (node (lf 96768164659336) (lf 8265105215404137693238) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134423) (lf 7305676342096147333132) (lf 14430134423) (lf 14430134423)) (lf 3227927) (lf 1035927976698888216))) (node (node (node (lf 352267) (lf 1008892084880932892) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 9150548947436481200212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345375905) (lf 8191264180520473935898) (lf 141302345375905) (lf 141302345375905)) (lf 3490133)) (node (node (lf 10256777027746147745798) (lf 7896125292435443646508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14295802051) (lf 134701986873392) (lf 14295802051) (lf 14295802051)) (node (lf 16040730801) (lf 909828290939273254) (lf 16040730801) (lf 16040730801)) (lf 85766202163211)) (node (node (lf 11208532131) (lf 8412670159695316156468) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 7231889363602151653384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826975227999) (lf 1071978764487688286) (lf 69826975227999) (lf 69826975227999)) (lf 1035951066443415563)) (node (node (lf 3288703013) (lf 9150620988537844842550) (lf 3288703013) (lf 3288703013)) (node (lf 1843413) (lf 8781650055176219508748) (lf 1843413) (lf 1843413)) (lf 3522845) (lf 1026932871938015256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 1026938369496236096) (lf 4228259887) (lf 4228259887)) (node (lf 990912328639266970) (lf 7674539171474529533974) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 647215) (lf 8486466129995403804700) (lf 647215) (lf 647215)) (node (lf 136351858475188) (lf 8412724221582542372950) (lf 136351858475188) (lf 136351858475188)) (node (lf 57731139018789) (lf 111063023747146) (lf 57731139018789) (lf 57731139018789)) (lf 3424615)) (node (node (lf 15944730714125) (lf 8265123224305089069100) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 134704134553680) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1728691) (lf 855777394668585002) (lf 1728691) (lf 1728691)) (lf 981883680853491723)) (node (node (lf 11611185285) (lf 9371972909123995729972) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 7305577262904345001996) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 819749693805658136))) (node (node (node (lf 2483200005) (lf 8264916049926136627228) (lf 2483200005) (lf 2483200005)) (node (lf 450611) (lf 1144040757645852736) (lf 450611) (lf 450611)) (node (lf 69825498701911) (lf 909828289865531414) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 14161191059) (lf 7527082324569524437036) (lf 14161191059) (lf 14161191059)) (node (lf 4228309039) (lf 9371972930014716657754) (lf 4228309039) (lf 4228309039)) (node (lf 131407143297191) (lf 936859783905542218) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 121506840682637) (lf 7822239241346715402292) (lf 121506840682637) (lf 121506840682637)) (node (lf 114362498449544) (lf 7453115184498247565320) (lf 114362498449544) (lf 114362498449544)) (node (lf 7986667575) (lf 7674755358550294872112) (lf 7986667575) (lf 7986667575)) (lf 117653516058635)) (node (node (lf 15503646887) (lf 8412634131997808754742) (lf 15503646887) (lf 15503646887)) (node (lf 14832804051) (lf 7453178237092054122508) (lf 14832804051) (lf 14832804051)) (lf 3195149) (lf 1008905279020367896))) (node (node (node (lf 319495) (lf 7527091322972686172188) (lf 319495) (lf 319495)) (node (lf 101716973625493) (lf 8486511192379956658252) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 828753601236353050) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 117110136348821) (lf 9150404810258172526636) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235342531) (lf 134699302060040) (lf 15235342531) (lf 15235342531)) (node (lf 827469) (lf 7453340379872779288612) (lf 827469) (lf 827469)) (lf 94560952975371)) (node (node (lf 1564823) (lf 1144013269854847028) (lf 1564823) (lf 1564823)) (node (lf 5436448781) (lf 936836692550746120) (lf 5436448781) (lf 5436448781)) (node (lf 25233924200) (lf 130854232637544) (lf 25233924200) (lf 25233924200)) (lf 1035944469373550603)) (node (node (lf 1400875) (lf 9371909859828724056118) (lf 1400875) (lf 1400875)) (node (lf 16577650887) (lf 7674638245168773726220) (lf 16577650887) (lf 16577650887)) (lf 3408153) (lf 116553870213144))) (node (node (node (lf 80999653353768227677749252) (lf 7822338307344378200092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 8486484175180238897236) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806307) (lf 909817295420342308) (lf 6778806307) (lf 6778806307)) (lf 3424599)) (node (node (lf 118209782145171) (lf 8486421102795223040044) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182403) (lf 134704134357072) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973613744) (lf 1071957877524906022) (lf 15973613744) (lf 15973613744)) (lf 981870486713761803)) (node (node (lf 11476983971) (lf 8043744285419708792884) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 7010555456314998652936) (lf 6376005711) (lf 6376005711)) (lf 1720444884563509310) (lf 1144039658134208519)) (node (node (lf 97318390292645) (lf 963882476215304256) (lf 97318390292645) (lf 97318390292645)) (node (lf 136354475983060) (lf 765699907515662356) (lf 136354475983060) (lf 136354475983060)) (lf 3227941) (lf 981901273039798296)))) (node (node (node (node (lf 1335443) (lf 1035953265466703896) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1008926169741606976) (lf 7449468971) (lf 7449468971)) (node (lf 14832853197) (lf 909815095725998102) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 5435957261) (lf 9150566931048665137180) (lf 5435957261) (lf 5435957261)) (node (lf 172627486720026) (lf 8486529212276024311894) (lf 172627486720026) (lf 172627486720026)) (node (lf 1099004218327990436) (lf 882809991307231294) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3228009)) (node (node (lf 1279038238836817932) (lf 9371927868729675431980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503777987) (lf 1103490773108179006) (lf 15503777987) (lf 15503777987)) (node (lf 2007253) (lf 8191264189316566958122) (lf 2007253) (lf 2007253)) (lf 1116991671687872523)) (node (node (lf 15369281669) (lf 918834384642506806) (lf 15369281669) (lf 15369281669)) (node (lf 14295916739) (lf 666609717644263436) (lf 14295916739) (lf 14295916739)) (lf 3326211) (lf 963864884028997656))) (node (node (node (lf 10000343173) (lf 9371720694350722990108) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 8412670172889455689804) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451407) (lf 7453376400973216923670) (lf 69825364451407) (lf 69825364451407)) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 8264952087519248678956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 8486529217773582450784) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 999913477223727184) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506553)) (node (node (lf 8117288054694580748428) (lf 8412535051706494795828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758980291) (lf 6493929528659879837704) (lf 13758980291) (lf 13758980291)) (node (lf 16712130743) (lf 909831590682116158) (lf 16712130743) (lf 16712130743)) (lf 126450682822667)) (node (node (lf 12416589991) (lf 7896161326730020814902) (lf 12416589991) (lf 12416589991)) (node (lf 9003002017000365523092) (lf 101165808320524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162383) (lf 1144013269854748696))) (node (node (node (lf 9739988966106397196292) (lf 8412535038512355262492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002839869819446395028) (lf 9371972922318135263308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 23623114832) (lf 765696606027989018) (lf 23623114832) (lf 23623114832)) (lf 3244363)) (node (node (lf 954862087519248530) (lf 963864884029161516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1613893) (lf 134700913033236) (lf 1613893) (lf 1613893)) (node (lf 1648378493358686254) (lf 7674728330355460833316) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 119852807421963)) (node (node (lf 15100813469) (lf 8265060178308352278580) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849541) (lf 6493992579054663139336) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105589) (lf 7453376422963449479230) (lf 2105589) (lf 2105589)) (lf 1026938369496236043)) (node (node (lf 11544125602) (lf 9150566945342316298294) (lf 11544125602) (lf 11544125602)) (node (lf 135804116066455) (lf 7305766414088694906892) (lf 135804116066455) (lf 135804116066455)) (lf 3195163) (lf 125351036977176))) (node (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841255) (lf 8486511196778003169364) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 909818394931970086) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 153933305790484) (lf 8043735273822407524396) (lf 153933305790484) (lf 153933305790484)) (node (lf 15369674949) (lf 134702523777060) (lf 15369674949) (lf 15369674949)) (node (lf 974899) (lf 8191246172719034187814) (lf 974899) (lf 974899)) (lf 1116978477548142603)) (node (node (lf 15235113123) (lf 9150548929844295155764) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 101164197412872) (lf 6375989319) (lf 6375989319)) (lf 1153061708850118878) (lf 774704900767711256)) (node (node (lf 95119232770189) (lf 1035940071326974016) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275530) (lf 891800697082265620) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711) (lf 1117009263874179096))))) (node (node (node (node (node (lf 286725) (lf 1035945568885194776) (lf 286725) (lf 286725)) (node (lf 846773498580123812) (lf 1008922871206674496) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610379350219) (lf 828753600833699860) (lf 122610379350219) (lf 122610379350219)) (lf 3244331)) (node (node (lf 112161729912964) (lf 8412670146501176623132) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076626847213796245654) (lf 9150621005030519259220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139264581) (lf 855780696961564720) (lf 57731139264581) (lf 57731139264581)) (lf 3342687)) (node (node (lf 6107144219) (lf 9371900847131911159852) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 134701315325990) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007251) (lf 7674638261661448142890) (lf 2007251) (lf 2007251)) (lf 1116987273641295883)) (node (node (lf 10773348923200854310916) (lf 9150566944242804670516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1513254010252525584) (lf 6051198665889813790732) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 17249067257) (lf 981870486713761816))) (node (node (node (lf 872488965) (lf 1144050653250650136) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 1035951066443415616) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804045) (lf 828753600967917590) (lf 14832804045) (lf 14832804045)) (lf 3408183)) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 9372062999808240975958) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 104464342908990) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 121506572230805) (lf 9150611975841031946284) (lf 121506572230805) (lf 121506572230805)) (node (lf 1712327) (lf 1103496271471706186) (lf 1712327) (lf 1712327)) (node (lf 8121147479) (lf 101166881767472) (lf 8121147479) (lf 8121147479)) (lf 981884780365135883)) (node (node (lf 1368103) (lf 1026920777310011446) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 7305586270103599759372) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 1144008871808172056))) (node (node (node (lf 13221601413) (lf 8043591149838238384156) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 8486466156383682871372) (lf 169328347856932) (lf 169328347856932)) (node (lf 140202833862871) (lf 8781587010278994346006) (lf 140202833862871) (lf 140202833862871)) (lf 3195205)) (node (node (lf 46732801187861) (lf 7527091331768779194412) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 16040878283) (lf 6494019616045590200356) (lf 16040878283) (lf 16040878283)) (lf 3359103)) (node (node (lf 1319067) (lf 954862082686713908) (lf 1319067) (lf 1319067)) (node (lf 44535388921925) (lf 7674539163777948139528) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 936856486981271620) (lf 16577781943) (lf 16577781943)) (lf 1035940071326973963)) (node (node (lf 12416491657) (lf 9150539923744552026166) (lf 12416491657) (lf 12416491657)) (node (lf 12618104419007622332438) (lf 8191102043237306908684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157) (lf 981884780365135896))) (node (node (node (lf 1122437) (lf 954848888547180572) (lf 1122437) (lf 1122437)) (node (lf 65425170161687) (lf 8265105231896812109908) (lf 65425170161687) (lf 65425170161687)) (node (lf 17248821457) (lf 7453340374375221149722) (lf 17248821457) (lf 17248821457)) (lf 3375445)) (node (node (lf 47832447000599) (lf 1116987273641459756) (lf 47832447000599) (lf 47832447000599)) (node (lf 11953940565910645915652) (lf 134701181567012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718439) (lf 855785095410728998) (lf 17114718439) (lf 17114718439)) (lf 810733698323546119)) (node (node (lf 2886000675) (lf 7896161325630509187124) (lf 2886000675) (lf 2886000675)) (node (lf 990906280989769924) (lf 8191093033839028895752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1810621) (lf 936853183077679166) (lf 1810621) (lf 1810621)) (lf 1035947767908483083)) (node (node (lf 24741897609229) (lf 9371954895824997842998) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843415) (lf 8191246158425383026700) (lf 1843415) (lf 1843415)) (lf 3391773) (lf 963882476215304216)))) (node (node (node (node (lf 286739) (lf 1026940568519524376) (lf 286739) (lf 286739)) (node (lf 846773498580074636) (lf 1144030862041055296) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999920078253867210) (lf 101165002719252) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457325)) (node (node (lf 385041) (lf 8043744272225569259548) (lf 385041) (lf 385041)) (node (lf 136901614297269) (lf 8486484176279750525014) (lf 136901614297269) (lf 136901614297269)) (node (lf 55531981545509) (lf 104465953980478) (lf 55531981545509) (lf 55531981545509)) (lf 3490145)) (node (node (lf 14698111123) (lf 8486466138791496826924) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990211) (lf 1103490772168654896) (lf 47834057990211) (lf 47834057990211)) (node (lf 2023603) (lf 7231979454286396899370) (lf 2023603) (lf 2023603)) (lf 918833285130780683)) (node (node (lf 125905692565667) (lf 9150593965840568942644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1843409) (lf 828743704692031500) (lf 1843409) (lf 1843409)) (lf 17249018081) (lf 1116978477548142616))) (node (node (node (lf 1409392645) (lf 7822194192156302082076) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1117018059967332416) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 7305703369191469744150) (lf 53332690034775) (lf 53332690034775)) (lf 3391803)) (node (node (lf 10134659219) (lf 9372062967922403770396) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 9371954915616207143002) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563297027211302) (lf 936857584882286662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539315)) (node (node (lf 103914654638229) (lf 9372062976718496792620) (lf 103914654638229) (lf 103914654638229)) (node (lf 14027366537) (lf 6051162634893771505672) (lf 14027366537) (lf 14027366537)) (node (lf 8523800631) (lf 855780693203468336) (lf 8523800631) (lf 8523800631)) (lf 1144014369366392843)) (node (node (lf 10847144912192639614982) (lf 7822338321638029361206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 186922681647124) (lf 6272586616372495335436) (lf 186922681647124) (lf 186922681647124)) (lf 3293449) (lf 954862082686615576))) (node (node (node (lf 7231862348606289805445) (lf 9150395794262824747036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915996995733) (lf 8412697194487219961932) (lf 103915996995733) (lf 103915996995733)) (node (lf 17114587355) (lf 909815095994433562) (lf 17114587355) (lf 17114587355)) (lf 3211591)) (node (node (lf 117110136283283) (lf 8264961094718503436332) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 9372063008604333998182) (lf 15235326147) (lf 15235326147)) (node (lf 15973761194) (lf 7674638258362913259556) (lf 15973761194) (lf 15973761194)) (lf 3506559)) (node (node (lf 1269911) (lf 1026919677798383668) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 882793497022201864) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161192) (lf 1071965575314260038) (lf 206716307161192) (lf 206716307161192)) (lf 963886874261880843)) (node (node (lf 101166211170440) (lf 8412679167994082541622) (lf 101166211170440) (lf 101166211170440)) (node (lf 14967038151) (lf 7453250294686092181516) (lf 14967038151) (lf 14967038151)) (lf 3277079) (lf 1116992771199516696))) (node (node (node (lf 614411) (lf 1026906483658850332) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 9371909876321398472788) (lf 105015777091763) (lf 105015777091763)) (node (lf 9445746397716005126304) (lf 909811794104107034) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539285)) (node (node (lf 10256777044238822162438) (lf 8043699245025388494892) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15369543875) (lf 16443179168) (lf 15369543875) (lf 15369543875)) (node (lf 17248690353) (lf 936849888703545382) (lf 17248690353) (lf 17248690353)) (lf 918820090991050763)) (node (node (lf 11476967587) (lf 8486457135990288580660) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989720716) (lf 7453250292487068925960) (lf 990906280989720716) (lf 990906280989720716)) (lf 69826438225983) (lf 1144037459110920203)) (node (node (lf 3288702989) (lf 9371981917422762115126) (lf 3288702989) (lf 3288702989)) (node (lf 16711950549) (lf 7453160227091591118868) (lf 16711950549) (lf 16711950549)) (lf 3522851) (lf 1035940071326973976)))) (node (node (node (node (lf 1204357) (lf 1035951066443415576) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 1035945568885194816) (lf 7449485359) (lf 7449485359)) (node (lf 999919527894007962) (lf 101165808402454) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 9961593105863934033926) (lf 9150548916650155622428) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228276251) (lf 8486511197877514797142) (lf 4228276251) (lf 4228276251)) (node (lf 6778560549) (lf 114361558630480) (lf 6778560549) (lf 6778560549)) (lf 3457383)) (node (node (lf 1279038238836817932) (lf 8412697176895033917484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12027736546106338197510) (lf 134705074077790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108019663920054450) (lf 7453367404769078444074) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026919677798285319)) (node (node (lf 15369347237) (lf 9150620987438333214772) (lf 15369347237) (lf 15369347237)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 94562295316504))) (node (node (node (lf 4630683653) (lf 8412490002516081475612) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 1144050653250650176) (lf 417827) (lf 417827)) (node (lf 69825498701903) (lf 101165136936982) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 12013723795) (lf 7822230229749414133804) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 9150621008329054142554) (lf 8523341879) (lf 8523341879)) (node (lf 1108016365720846534) (lf 999910178688843850) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633)) (node (node (lf 103914386137229) (lf 7896026217641687826484) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 720657313366704136) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 8191291214212866113584) (lf 17114800375) (lf 17114800375)) (lf 119852807749643)) (node (node (lf 126456052375714) (lf 8486421108292781178934) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916693) (lf 8191048000041778364428) (lf 14295916693) (lf 14295916693)) (lf 3244301) (lf 1026919677798285336))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 103915996881045) (lf 9150593979034708475980) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556818512) (lf 7453232287984164061210) (lf 193520556818512) (lf 193520556818512)) (lf 3342663)) (node (node (lf 117110136283269) (lf 9371765739143089799212) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161633475) (lf 134700912967692) (lf 14161633475) (lf 14161633475)) (node (lf 827437) (lf 7674701308757696561188) (lf 827437) (lf 827437)) (lf 100059182202891)) (node (node (lf 1826967) (lf 7822338320538517733428) (lf 1826967) (lf 1826967)) (node (lf 114912724082885) (lf 999887087334047752) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018103) (lf 7305793463174249873470) (lf 17249018103) (lf 17249018103)) (lf 1144030862041055243)) (node (node (lf 3020251171) (lf 8265123229802647207990) (lf 3020251171) (lf 3020251171)) (node (lf 14430036119) (lf 882806691430170636) (lf 14430036119) (lf 14430036119)) (lf 3424537) (lf 117653516058648))) (node (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 9150566961834990714964) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 999889287967916068) (lf 15504023779) (lf 15504023779)) (lf 3490135)) (node (node (lf 14429905047) (lf 9150503889449974857772) (lf 14429905047) (lf 14429905047)) (node (lf 14295867589) (lf 134705073881182) (lf 14295867589) (lf 14295867589)) (node (lf 140753461969072) (lf 7231979452087373643814) (lf 140753461969072) (lf 140753461969072)) (lf 1008892084880637963)) (node (node (lf 12013854883) (lf 8265105214304626065460) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 855785093397463048) (lf 7449747535) (lf 7449747535)) (lf 1720444884026638398) (lf 1144039658134208523)) (node (node (lf 103915728511147) (lf 981896874993221696) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794139) (lf 101165808386068) (lf 1794139) (lf 1794139)) (lf 3162407) (lf 1008922871206674456)))) (node (node (node (node (lf 1597587) (lf 1117018059967332376) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1026940568519524416) (lf 4228243495) (lf 4228243495)) (node (lf 14832853149) (lf 936836693490270230) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 3288473609) (lf 9371927859933582409756) (lf 3288473609) (lf 3288473609)) (node (lf 172627486654490) (lf 9150611998930776129622) (lf 172627486654490) (lf 172627486654490)) (node (lf 134155788124324) (lf 891817190561988670) (lf 134155788124324) (lf 134155788124324)) (lf 3285391)) (node (node (lf 156132597465100) (lf 8412724198492798189612) (lf 156132597465100) (lf 156132597465100)) (node (lf 15503909063) (lf 1103492972131467326) (lf 15503909063) (lf 15503909063)) (node (lf 2007221) (lf 909820590197129258) (lf 2007221) (lf 2007221)) (lf 1144013269854748679)) (node (node (lf 99517413499013) (lf 954863182198341686) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (lf 3449251) (lf 981879282806915096))) (node (node (node (lf 11074084997) (lf 6715425576528734748700) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 9150539935839179931724) (lf 12282388643) (lf 12282388643)) (node (lf 12913153249393756520526) (lf 8191246163922941165590) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506497)) (node (node (lf 1220629) (lf 8412526040109193527340) (lf 1220629) (lf 1220629)) (node (lf 21475369022) (lf 9150612004428334268512) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365720617126) (lf 1071971071261786192) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539321)) (node (node (lf 8117414157133615939732) (lf 8486322028001467220020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698520779) (lf 7453160220494521352200) (lf 14698520779) (lf 14698520779)) (node (lf 17114783975) (lf 936853188446388286) (lf 17114783975) (lf 17114783975)) (lf 136347495432203)) (node (node (lf 11879637129) (lf 8043735279319965663286) (lf 11879637129) (lf 11879637129)) (node (lf 1761367) (lf 855771899526365196) (lf 1761367) (lf 1761367)) (lf 3211535) (lf 100059853537304))) (node (node (node (lf 9739988966106397196292) (lf 8486322014807327686684) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002857884217955877012) (lf 9150621000632472748108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321377) (lf 8781415875692177211418) (lf 15101321377) (lf 15101321377)) (lf 3178833)) (node (node (lf 954862087049461892) (lf 981879282807078956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042086981) (lf 134702523645972) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503584176538181550126) (lf 8191291207615796346916) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123151744958475)) (node (node (lf 15033704604) (lf 8412634130898297126964) (lf 15033704604) (lf 15033704604)) (node (lf 112713566560397) (lf 828752500516749320) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105565) (lf 891817186803892286) (lf 2105565) (lf 2105565)) (lf 1035945568885194763)) (node (node (lf 1417261) (lf 9371927874227233570870) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 7453340366678639755276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315) (lf 126450682822680))) (node (node (node (lf 112711552835717) (lf 9371864809538799108124) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 9150593983432754987092) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892579) (lf 999890387479543846) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 1261021641035644936) (lf 8265096202707324796972) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14295801989) (lf 1103490771363348516) (lf 14295801989) (lf 14295801989)) (node (lf 679987) (lf 999890383721447462) (lf 679987) (lf 679987)) (lf 1144000075715018763)) (node (node (lf 8338730055520019054755) (lf 9371909858729212428340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 7453340364479616499720) (lf 7449731143) (lf 7449731143)) (lf 1153061708850118846) (lf 810733698323546136)) (node (node (lf 103915460059277) (lf 1117004865827602496) (lf 103915460059277) (lf 103915460059277)) (node (lf 1558297154224275482) (lf 909815095591780372) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863) (lf 1144030862041055256))))) (node (node (node (node (node (lf 548869) (lf 1117010363385823256) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 1026937269984591936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510733373595) (lf 7453250299084138692628) (lf 121510733373595) (lf 121510733373595)) (lf 3260715)) (node (node (lf 112161730035853) (lf 8486457122796149047324) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651826838) (lf 9371981933915436531796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139264549) (lf 909823892490108976) (lf 57731139264549) (lf 57731139264549)) (lf 3375457)) (node (node (lf 10404368996933625331722) (lf 8043744281021662281772) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125908377182341) (lf 134702523826218) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007219) (lf 891813892698193962) (lf 2007219) (lf 2007219)) (lf 1144008871808172039)) (node (node (lf 11611185315) (lf 9371927873127721943092) (lf 11611185315) (lf 11611185315)) (node (lf 15101206733) (lf 6124985642184786214924) (lf 15101206733) (lf 15101206733)) (lf 2105599) (lf 1008892084880637976))) (node (node (node (lf 1409359877) (lf 6641602571436743295004) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 1117015860944044096) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832803997) (lf 7305676347593705472022) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 1812111379) (lf 9371972895929856196636) (lf 1812111379) (lf 1812111379)) (node (lf 103915929829532) (lf 8412724223781565628506) (lf 103915929829532) (lf 103915929829532)) (node (lf 56631493189671) (lf 909834887606386756) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 103914386186381) (lf 9371972904725949218860) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027382921) (lf 134704133898320) (lf 14027382921) (lf 14027382921)) (node (lf 8121147447) (lf 7231979457584931782704) (lf 8121147447) (lf 8121147447)) (lf 1026920777309929483)) (node (node (lf 56628540137507) (lf 1035927976698970166) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 7453160222693544607756) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 819754091852234776))) (node (node (node (lf 11074183301) (lf 8264952078723155656732) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856916) (lf 9150548943038434689100) (lf 169328347856916) (lf 169328347856916)) (node (lf 17114603743) (lf 765699907918315546) (lf 17114603743) (lf 17114603743)) (lf 3227973)) (node (node (lf 83418980732527781374738436) (lf 7822239236948668891180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 16040681643) (lf 7010528450110397169700) (lf 16040681643) (lf 16040681643)) (lf 3383707)) (node (node (lf 1319063) (lf 963869282075672628) (lf 1319063) (lf 1319063)) (node (lf 5436448843) (lf 792721504474628104) (lf 5436448843) (lf 5436448843)) (node (lf 16577650871) (lf 107764488405060) (lf 16577650871) (lf 16577650871)) (lf 1117004865827602443)) (node (node (lf 12416589961) (lf 9371900852629469298742) (lf 12416589961) (lf 12416589961)) (node (lf 103367511432038389123694614) (lf 6494019602851450667020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162391) (lf 1008906378532012056))) (node (node (node (lf 106507) (lf 963856087936139292) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 8412679184486756958292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206689) (lf 7453376403172240179226) (lf 15101206689) (lf 15101206689)) (lf 3391829)) (node (node (lf 47832446984211) (lf 1144008871808335916) (lf 47832446984211) (lf 47832446984211)) (node (lf 11953940565911115702276) (lf 134701315784742) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17248936145) (lf 882806693175001126) (lf 17248936145) (lf 17248936145)) (lf 810733698323546123)) (node (node (lf 3422871587) (lf 8043735278220454035508) (lf 3422871587) (lf 3422871587)) (node (lf 936861435992506508) (lf 828753600028393480) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140753864720572) (lf 999907975907491910) (lf 140753864720572) (lf 140753864720572)) (lf 1144034160575987719)) (node (node (lf 3020251173) (lf 9150611981338590085174) (lf 3020251173) (lf 3020251173)) (node (lf 16711950551) (lf 8781541968785162420236) (lf 16711950551) (lf 16711950551)) (lf 3440925) (lf 981896874993221656)))) (node (node (node (node (lf 548883) (lf 1117012562409111576) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 981902372551442496) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253867162) (lf 7453340371076686266388) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 647185) (lf 8265105201110486532124) (lf 647185) (lf 647185)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 107764488863812) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 119857237680274) (lf 9150548925446248644652) (lf 119857237680274) (lf 119857237680274)) (node (lf 56630687883331) (lf 134702926594110) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859795) (lf 7453340383171314171946) (lf 1859795) (lf 1859795)) (lf 954862082686615563)) (node (node (lf 125906229436579) (lf 9371954894725486215220) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (lf 2105569) (lf 1144000075715018776))) (node (node (node (lf 2483134469) (lf 7895981168451274506268) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 1144039658134208576) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034767) (lf 7674638250666331865110) (lf 53332690034767) (lf 53332690034767)) (lf 3440955)) (node (node (lf 10403094675) (lf 6715425585324827770924) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 8486529214475047567450) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 999907979665588294) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 121506840682645) (lf 819754092523339828) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613961) (lf 6493884492663606050824) (lf 1613961) (lf 1613961)) (node (lf 7986798679) (lf 7453367408067613327408) (lf 7986798679) (lf 7986798679)) (lf 112155286831115)) (node (node (lf 10847144912193109417990) (lf 7896125297933001785398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1531270608053633044) (lf 828747003226963980) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326217) (lf 963869282075574296))) (node (node (node (lf 73735) (lf 9371756723147742019612) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 9150566957436944203852) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 999887088542007322) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 99516339626117) (lf 8412535047308448284716) (lf 99516339626117) (lf 99516339626117)) (node (lf 13624729795) (lf 134700912934920) (lf 13624729795) (lf 13624729795)) (node (lf 15973564586) (lf 891813892295540772) (lf 15973564586) (lf 15973564586)) (lf 3539327)) (node (node (lf 1564827) (lf 1035926877187342388) (lf 1564827) (lf 1564827)) (node (lf 5436448837) (lf 891800696276959240) (lf 5436448837) (lf 5436448837)) (node (lf 206716307161192) (lf 936859785516154954) (lf 206716307161192) (lf 206716307161192)) (lf 981901273039798283)) (node (node (lf 101166882275464) (lf 8486466144289054965814) (lf 101166882275464) (lf 101166882275464)) (node (lf 16577716439) (lf 8191120057635816423436) (lf 16577716439) (lf 16577716439)) (lf 3293463) (lf 1144014369366392856))) (node (node (node (lf 1155085) (lf 1116978477548437532) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8265123246295321624660) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 8781559990880253329434) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 12282159251) (lf 8265060173910305767468) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289283) (lf 134703329050692) (lf 117111747289283) (lf 117111747289283)) (node (lf 17181819088) (lf 999900283486847014) (lf 17181819088) (lf 17181819088)) (lf 954848888546885643)) (node (node (lf 12013838499) (lf 9150539922645040398388) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 7674611221371986198536) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414) (lf 1035953265466703883)) (node (node (lf 3020201997) (lf 9372062982216054931510) (lf 3020201997) (lf 3020201997)) (node (lf 2040021) (lf 720660612706942996) (lf 2040021) (lf 2040021)) (lf 3178789) (lf 1117004865827602456)))) (node (node (node (node (lf 1335429) (lf 1117015860944044056) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 1117010363385823296) (lf 3154468903) (lf 3154468903)) (node (lf 15101305051) (lf 855771900197453846) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 1140957193) (lf 8265123215508996046876) (lf 1140957193) (lf 1140957193)) (node (lf 4228210715) (lf 9150593984532266614870) (lf 4228210715) (lf 4228210715)) (node (lf 134155788370116) (lf 122058140024926) (lf 134155788370116) (lf 134155788370116)) (lf 3178857)) (node (node (lf 156132597514260) (lf 8486484153190006341676) (lf 156132597514260) (lf 156132597514260)) (node (lf 12027736550504854511622) (lf 16443179112) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2040053) (lf 7453376411968333201450) (lf 2040053) (lf 2040053)) (lf 1026919677798285323)) (node (node (lf 12148056197) (lf 9371981916323250487348) (lf 12148056197) (lf 12148056197)) (node (lf 14430150867) (lf 7674512144379207122956) (lf 14430150867) (lf 14430150867)) (lf 3260675) (lf 918828887084204056))) (node (node (node (lf 4630814725) (lf 8486276978811053899804) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 7896161338824648720460) (lf 12282405043) (lf 12282405043)) (node (lf 52232909938767) (lf 7453340372176197894166) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 14161207443) (lf 7896017206044386557996) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 9371981937213971415130) (lf 17114325175) (lf 17114325175)) (node (lf 1108016365720846502) (lf 111061412675658) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 121506572181645) (lf 8043600170231632674868) (lf 121506572181645) (lf 121506572181645)) (node (lf 99739700883462732043010058) (lf 6051207670890045292552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 882809992917844030) (lf 16712130791) (lf 16712130791)) (lf 123151745286155)) (node (node (lf 11879637157) (lf 9150503894947532996662) (lf 11879637157) (lf 11879637157)) (node (lf 14832803989) (lf 693631315408535564) (lf 14832803989) (lf 14832803989)) (lf 3293453) (lf 1035926877187244056))) (node (node (node (lf 1122313) (lf 8043600157037493141532) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 9371954907919625748556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 23623114846) (lf 7305676349792728727578) (lf 23623114846) (lf 23623114846)) (lf 3162443)) (node (node (lf 810733704834072708) (lf 918828887084367916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15235375299) (lf 1103490769752735756) (lf 15235375299) (lf 15235375299)) (node (lf 630829) (lf 855774096133701668) (lf 630829) (lf 630829)) (lf 4295163915)) (node (node (lf 1827007) (lf 7896125296833490157620) (lf 1827007) (lf 1827007)) (node (lf 121510062301387) (lf 87970057879560) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130745) (lf 7453367415764194721854) (lf 16712130745) (lf 16712130745)) (lf 981902372551442443)) (node (node (lf 10994466657705893576714) (lf 8412697182392592056374) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16577650839) (lf 891813890684928012) (lf 16577650839) (lf 16577650839)) (lf 3490073) (lf 119852807749656))) (node (node (node (lf 81000834017446539126980612) (lf 8412634117704157593628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 9371927890719907987540) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876195) (lf 101166211137574) (lf 1876195) (lf 1876195)) (lf 3359067)) (node (node (lf 117659959222418) (lf 9371864818334892130348) (lf 117659959222418) (lf 117659959222418)) (node (lf 15369609413) (lf 16442982504) (lf 15369609413) (lf 15369609413)) (node (lf 17181573296) (lf 7305766428382346068006) (lf 17181573296) (lf 17181573296)) (lf 1026906483658555403)) (node (node (lf 15235080355) (lf 8412679166894570913844) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 140204310388959) (lf 1117019159478976523)) (node (node (lf 97318390292621) (lf 1008918473160097856) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909905947) (lf 855771900063236116) (lf 52232909905947) (lf 52232909905947)) (lf 3211559) (lf 1026937269984591896)))) (node (node (node (node (lf 1597603) (lf 1144039658134208536) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 1117012562409111616) (lf 7449468967) (lf 7449468967)) (node (lf 15101305045) (lf 999887088273571862) (lf 15101305045) (lf 15101305045)) (lf 3506485)) (node (node (lf 5435957257) (lf 8412724189696705167388) (lf 5435957257) (lf 5435957257)) (node (lf 172626681348122) (lf 9371972927815693402198) (lf 172626681348122) (lf 172626681348122)) (node (lf 1892455) (lf 909831589071503422) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 88521223397525) (lf 8486511174787770613804) (lf 88521223397525) (lf 88521223397525)) (node (lf 126458200121538) (lf 134702925938750) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023543) (lf 8781559999676346351658) (lf 2023543) (lf 2023543)) (lf 1144013269854748683)) (node (node (lf 125906229502117) (lf 963870381587300406) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698602707) (lf 6051207673089068548108) (lf 14698602707) (lf 14698602707)) (lf 3514795) (lf 1008900880973791256))) (node (node (node (lf 13221568645) (lf 810733699129049116) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 9371900864724097204300) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195735) (lf 8781541974282720559126) (lf 123710025195735) (lf 123710025195735)) (lf 3522881)) (node (node (lf 29139004497941) (lf 9150395803058917769260) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 9371972933313251541088) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 122056528953438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 9150404814656219037748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698504387) (lf 7674521149379438624776) (lf 14698504387) (lf 14698504387)) (node (lf 17114783959) (lf 999903583229689918) (lf 17114783959) (lf 17114783959)) (lf 139646432968715)) (node (node (lf 12416508041) (lf 8265096208204882935862) (lf 12416508041) (lf 12416508041)) (node (lf 52232641470487) (lf 909815095054909452) (lf 52232641470487) (lf 52232641470487)) (lf 3244303) (lf 918834384642424856))) (node (node (node (lf 1188959098322862084) (lf 9150404801462079504412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857885867424645268) (lf 9371981929517390020684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305041) (lf 7453277323980437848090) (lf 15101305041) (lf 15101305041)) (lf 3211601)) (node (node (lf 954862087519248516) (lf 1008900880973955116) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 46734412128261) (lf 134700913049622) (lf 46734412128261) (lf 46734412128261)) (node (lf 1958119) (lf 828755801064947750) (lf 1958119) (lf 1958119)) (lf 125351036649483)) (node (node (lf 1335331) (lf 8486421107193269551156) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 7231862342004387381256) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105533) (lf 7674755366246876266558) (lf 2105533) (lf 2105533)) (lf 1144031961552699403)) (node (node (lf 26941055131685) (lf 8412724203990356328502) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101255893) (lf 8191210129628363997196) (lf 15101255893) (lf 15101255893)) (lf 3277083) (lf 136347495432216))) (node (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 9371954912317672259668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859779) (lf 91270203375654) (lf 1859779) (lf 1859779)) (lf 3539291)) (node (node (lf 153933305790472) (lf 8412670155297269645356) (lf 153933305790472) (lf 153933305790472)) (node (lf 15369543813) (lf 134701181108260) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 8781650069469870669862) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810742494416699403)) (node (node (lf 1351717) (lf 8265123228703135580212) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (lf 1153061708849987774) (lf 85766202163224)) (node (node (lf 103915728511141) (lf 1144026463994478656) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558297154224209946) (lf 936836693356052500) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326247) (lf 981902372551442456))))))
set_option maxRecDepth 524288 in
private def p26702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327c2de8c0e80c702740b2821100a6018c03485a50d7e180472145bd825638740a581dd1ac2075c30186c10b7a3a6c7318d5e88bb3a2c21d845d043a014c6818b4318be3164608809d00d605947098e1b189a17e407c86af17e2181470e81dd03ad340e14b821d1a0630a45b68b0b013a320c70d8d0901f2301c095804101060574230846708d2159c1b282510772037a21dce3d1d5a10ea745cce1052e3152731c46702b911761318eab182110ee71e8e631c7a117430385a9052e30a45b68bcd1906052c0128d1b0b02027410e8c8300a601a421d84671a323a2c74d443b843a3a9c724843b085e2792753c439085a279271eccf91a5231946878b7d17ba08440348165013a078471e445d9d5a1174731cc5518be2ecc62c8053043a019c0f08e6288bb3ab4303845d0b530a5c681445d9d4e014c0348ea901560a5c5b68bcd19060274012845d02ba044408385dd0d5e16a402f4eaf873e104a753cea70b0313842c385809d5b3ab462a826318213ab67558607852e33822efc6070bbd3aae1318ea9852e30a2753c4d10a1e10544d082af13b93a96675826318653a8e21989069d430e241b245d98d7e176274fc01d06113a7602981aa9d3702841b980948b83170404a45b18b6201da74cc16103513a5e19284f69bef17ec2d245bb812a37dc2dd4e95812a19642de4e93842e384a748c64d0cb31b0432c4e1f809e02542dd86bf0b4a017c0028e148c9f025470f80ea8b7f02542dd85bf0d7e1abc2d2864f1d220c4a724c0691c913a46003805e9d1f098c70d4e498156098c724469f812a170c341869f09b93a3604a8e8b8b761afc2d2805e9d13392c3304e8787823922742c5bb01293a0e0ee82289c2b38540d546a78d861a9c27f405b809e016a740c04f00c5016e014805a9cff013c015805c9c37013c71186830bfa06a400680051c35388e02785ad0b9e388a304c6830c110a060a982808c8f1abc32346558c6a19522d8c5b1012939f673782c09cf7013c04b807300ba39e672585b49cef02ac0744e75872a10b41fe4e73885a2afa738c2af05751a76364862d8d8618b2303c69d0c0d16e633186350b7116de30486830b6d38d61008e349cdf1ad431d4e6d872638222cfc59f0cd539ae6d184569cd314842a74dd38d9219e636186788c57374c31546b58d6e1ad2733c5c3012919d633a868f0d99199e36186669ccb08c41234e6382ca38ce7198e129cc30aec6f1cde30c55397e6fe82449cbb14ac21985729cb708c41224e598c42190435e8d769caf188432086bd0aa1395611982b505351b1636386c51c01394e118829b0c561b1c358854e9ca3246421c890e9c8f08c47234e4f8d7e180230ac0950c2a384a726c6af0bf1392e35785a89c93014404a8e1f01d9391e1228dc905353916363862a9c87078c0eb4e41848a38866fe854e8b6738842d94e3f83be38f60eb8e3b8c06388671082289c7308c46ffcdff0a9d38de36085b29c6b010c0404215842a164a712c06b00a605947128e3383ae17dc718c6c10c05185630a85f89c5f014c71245b18b761afc2d84e2d80720202715c5bf012938a6357864e9c4f17f434186528b3316641144e2582ca06aa2c9c0950b76164c30782289c47016c00180e89c431b0430845cb8d5e172a70fc5cb0c2b1abc2df45998b32185270ec12b1c21171e35f85c69c3338642fa464b8d7e17d22edc6c10bb517ee35f864a8b9b173434e85fa9c3703a402d85c71c331afc2d245c58d82171270bc5990bf938562fe80950b32170a709c1650351384602080809c1f35f42a64d818a423602314c58709c615f22d0c5a10c5137266e4862a9c1b05d40bb85149c1706941334e09875a37e633585510b3f167c35d4dd18a42380433bcdf90d89168e6e885a30c5619dc703c29b09fa0ff2702c105022d380e33582310b3e187c1234e018a4215ca6dacdb50c5537fe1238dfd8d66186636186189bf71acc2a84df18a3a37c22cec6b50b3a18ec15d4df98b461ac42a84df78b2619741c24df587220eb26f9c2a30acd37c611b82589bdf02f41234ded8a2e162c2ac4deb9b9a115a6f4c4fd048d379e29085509bcb05bc0104de38b4618da6f0c45707221a2c6efc669075937762158ddb88ae3766346859f0c7a0af26ebc39307f9375629685729ba7168c6e8c6370579373e31b86238d8e188a6e6c6670d861a2230dc61b057a167431d4dcb8d8a372636386169b8f08bc1234dc58836159a6e1c0e504d11aa635484fe9b83179c334c6b70cd136fe33b86c70bc536f629a857c8baf167c2eb4dbb8cfa1a3c3184db98cca36de36386769b6b1b1c3584db38b3a189c1344db187fa13fc33d86b70d5136be332866f8d8e19ba6d6c5e71b571adc30d4da98a6603941e14da788360cf41b24da588aa368e35a86b70d15125e28c84969b4316142ac4d9f8a5a0ac41334d9d87220eaa6cdc16d03f2076a6ccc2cf0681365e05680d69b2b08a42fa86bf0c1d05c634e85cc82df05bc0b885149b2710c422c4d9184a6037a6c7c0ad01b111ae210836c88c711ac23185669b1b0b2c1aa8340831f06840c780209b1710a46c4c2a50acd361e21485669b0b05cc0ed4d838842159a6c0c54f1aff15c46bec6b11af71b1c3624d798a4a15426bbc5270aa135d61cd839d004135ce11982ab053135c60b981b49adf10b46b6c39507f5) (q (ReplayFast.packedGroup 6 0x55468d837309d63462724c23704ad390e186806316da38fe0e38d08861b36545a8830d02923a042d2864b0bfa098410b8e2f057232dc25184e119710c365a8830d1b2a313463282171d1e38f60a38c10888b14fc2c484450afd389e012835100ba173e73c8074861b018c6ca8b510b9e0c3270dc4e90acd173e14b85ce861b0c3414b8c36861b085c70d82631a7602ac1868e238382334a186c2171c36098c0b2806b00a600a402d85a50b8e192c32b859101d638bc16183bd061a356e24f831f1ab52d460318b511c4531be1bf837318de13ac6344b519c4e05245a84e3b88ee125a713c1491c4d38ce27084ce9c4f071c6494e2380c6388c5a181c718c5327e14b8c9e9c47388c03181c71c4b0a5c69d4e23852e2df2276c4ed0acd3856012805c9b2b365463d4e13884a159a6d0c5a500c1365662a8ce119f30a5c0a48cf883d3058c0eb81e90309364606c80df0162095a694c2c5062516b610b86851c5e077470b80810b5a008c0304d1788ee1342017c1e5005d340e11882988d8f0d4403a4363848a186431c82ba826f04dc1b180828d87157c27b43279b2a3a72031c063064e052464346c1878203b2193c063064e1afe0a48c828d6f006c0d146a381920624010459989a211dc24081a2864f1664193809d03c61a8a2dec16f034516a602f8e190bf9117628e851705250cb62cd8616864f1664107845d16a216a404780a119660cb41938ca7196e32ac16284a50b7a38ba357c2c506291ab629f857a8d570e3427b46a9871213da2d4c5a918e6071464945a982ca083c0ef85a88d4b17f42e685f88d4705942dbc20f0b51166622e8c7a80e716642d6402f805e058c03985b703ad1a8631f82bc8d070dd41c246078c46185a2d9c20f03be058c2d4ce3b03ad11760a4806283d317cc302406380c611720d5c2971a51018e03181ab19050256324845480c7018c30381ab012a2f340a3827f1852098404c821103d22db470d80f9180e00942e18161199207b401280990b5204442d980728b5305741f5868283d308440e281e9199106ae303816504220254031826103562ecc0f081d704a3181472685fc8357059410885a903ae0a5c0f08bdc812b117404a860700c606ac62c8b6d1906084404e814704a1170e0d482539c2e16b402f425180d2098413f8c290156386c07c8c070256052c68d8251003a08fc14485450a8e0c7c68b837b1d0d06ae303809500c606ac1298c9e83570594108826103562df404e85fd0bee385c71885ad03ae077470e8c0f004e017a0d5c261028e059410885fd0bee385c71881d7052e07745a18c111c3a027471180f917e1025622e80950c0e018c1308c830b8606ac63245c382ca08442fe85f71c62075c14b85c2812b025422ec45d1a5116a630282879c9a06a213fc27f0a1a0a1a04ac5a91a1e051c04a45bd9c4e0c522d4c6070422018c13081650bfa17dc71881d703be16a414b85bc8b5301ac2d4460798aa181c67c469b9c96017a2d8c0670b611a560298e148d27149c729468f843a3922346c0671cf51a1610b8e248d07011c6c8405f809e017a030c04f00c10176027805c8353014c0d4407780ce01da0ebc06b03ad041e0348106862b015418a407380ce01ca19cc06d06710c4e02a8312862f015418b41ad80a606b20d7c053035d03b602880ec81d70144075433780da0cda03ac06700e919f635b86a88ce71adc349466b8d6e19ca313c6b70c4d175635b85d48bcb1b0c2f246638d5e1a6a2f9c6af0be5195e35f8e848b231afc2c846418d7e195a0b4c64102d118fe320863e8c67190431946218c8218822f5c6410bd51926347868c8c8b1a3c33e46358d1e19aa2f4c68f0bd1187635186948b371b1c2cd46118c6a1a82307c6350d09183631a86628c0718d432445958d821652300c6c10c8917c636085f089ff1ab427f45ed8d5613fa2cdc6a509fd05a62f681688027166c00945978b2e004a2cac595002516462c880128bfb014c74945f9815603a602880e88ab3145c6d044998a32126212dc51d04b5097628e825c893b146424e449b8a32126a1ddc51b0775096628e825884bf147412f42578a3a095a09dc5170ab1018e031813b0b9f051c64f45c38b9e34ea09dc0630b8604ea2fac47f0041178630e86a30c19170e2e18253852e3132128c04101ae384412982510409170e0a380628277051c64141398276159409c4437866213da0d5cc6302ca01ac10981c518a2077c0eb86030d82184430286af0bf2014c10981ab086e02846598cb7064e12946554437842608a2031c063086e33e46948d0f0b8631922e7c1df038a334a2e1c0690b53084469d81c50b52334c6b180a103be357c7128327094a356a2d4c1650422071471f8cd2886f10dc22ec5a918bd10de10980951d1610dc6148bcd04c607a466481c51a1107a604c805302c207a46ca81a8886f10dc14b8c10886f098c0b2806b00a6084c14b8bb303c238ca04ac2131d16180462c8c2904c6320c684809501420cc468c4095815601a40298d030bfa17d434186bf0b86173c2f0860f012a03b422e8111020e10dc0a58d1a9a07014c0e28e991991180610982971822098c0b2806b00a6384c2fc86af0c0a075c0ef85bd98a20714631445d9d0638b221dc05304c639da031c43b08ba33e46948c651a1e2df461b8053042201a40b2806301f2) (ReplayFast.packedGroup 6 0x1dac3ae843308ae04642f286888ecb0b6c1d5473b87d21d72381c7030eca1cec63787770c0a1de4034806d0ede1dac1f383ed0eba1d4c29584390b62191436682af0ae51dbe302877900d201b42188cb90e8b19e434484568e073a1c152870309aa135c3b78745067a2c746cd8d169d0f107463787771d0b145c73d4e8380fe0832740c195163939ee2c585669cf310c422b405b867a016a73bc6b31bcd100e21c84029ac30e4433383aa98df31bc359862d1ac1399e1cc83ba9cc70abc14e4e5385b638ea726c54707b9390e2a382829c7f10cc22b4e3d845e0ac41344e25846e096a711c301093538663178dab1cc9377e215840e9b43163c2b34d958cd218ba6b1c47709953586302877900d201ac14e82af0e75357e20d833d0819356e34484549aaf154469dc6b31a3f18647324d1988b6368c2a84d0f88ee342617d849699c3157c2774cb988620ffa65bc06900da16c4659c393194f377c33d4c9f89fa0a7a637c6051bce1de2635c6890d16199c35a83ad09f21542302c5870c0931a606883ba989b11ec23c8020986f0e0422a4c3387560b6c1b6838108b5303e1cc840c981714642b34c07871613ba5f8c55117a739bc15e4bbf81a60972585c62f0d6a35da38cc0c50235181638c86050c6219145858bbf0df12c2e034806d084e10745e946058c0a01a403584e1161615f25e9c7650b621d4a5e6c4e10af91c66302806900d61c6437c84e10afa0aa414e8631177f17a430a4ad99c8a178a38cc60500d201b4033806b0e321dbc26984d50e8a1c0c27082a500fe15ec2be856715b210ac154833d053a1d943188b518c8a0ffa38ccb510ea601a4036806b0a32159c15182a50e321c0c11884d7053e1d14318847709c2191426585b1067a1d925a8c51b0ace0a9438184d709aa1d143b7830108ee138424d8d9b09992c7623b849896170aa414e472984620a7a30ac06900ce0462302c5350eee150428f86048c1339d42e1867a8c0b1ca4034806b04660a7c2e5c62f0b871ad42a845b1872610022d6c0530ca638a470b8e2b00123a72231c41b082510ee0228082861f38dc3264251813e025c04e8bd283d300ac04e805e826f11f4265409981320d2c01885b080c700e4041405b873e105c21f840c80b3026c018835100ed00be031805b005e33846418d091c7e2db402c81371616027c04b8d190b5a2f3209bc43b1c7e2db402c81e9179a009412881370292343a09bc21d026d09460b081c1199107a670e81490402051c6878cc9185208740b08029026f098c2e140599c7e2db460380f9087500be02d80630c0a00bc5a8809f00b2025c1288cb3177e324c1878041026e2bc410b81c1196e31cc2e58081010607741b081e90926329a187c615189909466198251061e2f64101ce1d02560104101820102ba364428d8462861f09440a38c0a84a30c3c5d982510c122fc2187cc0f061e094610b81651c3a04ac0ee820303ae094458e4c3398d2052468f4c118262159a017c02f189a00bc5a8860500c630446198157042e05940358cb5196e13ac65c837f09461a52619c02f193d17d624085f49823085c0298c9f02ae01ac6088c931c56392c0e08c73183700a402f44af803a02c4059831f095e12c428a46158c2a054c64f4c1199660dcc65a4615983603e45fe402f8c0a018c0178149028e052c6328c1118d631bc10b805300d6098c30a460981f238f2017c14900c6016c3028b51181e18247128217052e119c0ae8111025600ba304c06300b618145a88c0f0292389410b816500a601ac0a582971abe35841b98e670c12075c0ee8e1d17ba07040f28cd2981730cc07c8c0a981f0524607402f838200ba607c297181e03e40a38c3699f3109c2b34c7b89c213ba017cbdd005e334a302c60518f52fb6138827915c70b4c16885148c0b33e462a430d8546095a074c42106c9016e0318d9500b602340748c8318b20c3466481c11a110c360a4830c8bfb386474e430d82c2343c186843b828e30a2186c263087617340d440e980b636540318b51013e025c1868ae3189a31a45d980e917e216b670e812b0406118c0ae40e98292319471e8263014a17f42e680e8861b016c5a88097061a2efc187c29702922f72186c05b16a2027c0458d9500c60c3418781491966324c020813715e2054c0e08c1b18e602ac01485cb0b590c3e186805b16a2027c6ca808d00c60c3c64f45cb826a13b2187c1651c3a04ac0ee820303ae18142e58e4d0bfa09840a3830f163a3a9469d4b1d82ba1174231430f9abe10ec620430d80b62d446ca830d011602340a48bfd004e029c0a98c1b1b42059402985c70c9616440758e2f05860ef4187849f163916b62d68153183516b60b2805300c216b42d2849f0b8e164407582c3077a0c3c58ec31f19550c3664f805b16a236540318e25028e027c68f830d014e009c14b8c371c460594045808d00a6358c58e8019008a355c03085a50b8e192c2c880eb1c5e0b141de8d5a963b2c745f68133026213b25f6c08d0102020c0ee836103d2124c6ab430d981e0c345f64d1f852e357a35fc203026a38b2352c67d0cf60fea128c26104a10c3613186a480b70c3435f805a9a3b0e4c1fd405b861a34241868d951c86016c0314d1b87aa03da02dcd0f18b208747478c2900d2014c0e08cc91a3a058402d85a50c96195c74e84a31a3e))) (q (q (ReplayFast.packedGroup 6 0x8ac27b4de1886637827f2c54309691a8635086ce9fc714842948ac69fc308bc72f4fdf8e323f7656c8f709fb7031465b4fd98d6619e46b741f583ea13d27d3cfa70aa13f5e06580209fab10e41fd4fd3845613ca7e8c43315150c0e212830318d13f3e29085c29f9b0aac7524f818b0a3e027e5c2b11d493f2608287289eaf3d5c1604d5b8cf2356a7e3c1030e513f1600e801901b9092611782489d17145c7454fc38742008273ece7d0aa13f06115820c9f7f14b41588570986710a435986bb0cce19246194dc99b92340a7dec2af1cd236d46814fbb9b7616c26fece651bfa39a27dcc2d70596125a7dbc22f065a371a7dacdcb0ae13ece17b8ef69f6315447d7c6b30c32199c7bd4ec99d920eb27d6ce5f0aa53eae30d8dc69f4b0e1c2364cb399663e920f9c1cf03e60732531c4310866298a7d4c0c501861e3a7d3c4bd0d653e961c98ef29f470e8c28a4fa187263bcc6dc83aa9f3f10e454a4f9d874603cc7264f9b818a030c3bf4f9988621b127cbc76f05813e5605085ba9f1f0e447c74f939b6e1a1a736c0c11cd938261c88e089b47368c2a94f918e52372472d4f8f818a38262928e089f1b0be41b64f8b8a42172a7c4c0c3018a1e1a7c3c19509393e160ca84989e933d241d84f83864a12e27c0c5350afd3dfe1b985929efb1a742b84f7b9bd20eb27bcc5210a4e2502351c1970d4516ae04f85aa9df3106c77c43978a360e5a18bc37d062d1b1e04d86c688070e5420146ab8b1e1aaa713c09b1c4d1a36012868c9e6710a47994f77856237527bac5871e0536f62c28dbc9ee7010c0d14f7180d201ac394459f8b3e35e27b7c51305093db61558bf69ed7112406f4f698a5e14942958acc9d3b2a1416e8a5c9c1f058410e81a88d330e6420746978a42383c2b74663806e124c17145f188fe0cec26544c388460a946d0408d82d606d2003c371094a12440b084c30d321a5c33185f10bf6192c33083151d3a001c046818509ae0e127b3c04501013d9621283ba9ec7141428083dc9ec304840414f5f87260eaa7accf590d7519de33b856e8bef17dc0d44f5d89be12e27adc5870af53d66324845a9eaf192431e4f55878203aa7a9c2af0d89119622f84649ea3151c1444f4f8a1e0eea232c4650acd3d362c7846c8c1f10f430785d08cb3196419c4f4b82c206a27a4c66d0c42092a7a3c5130a1a0f72717c2171c5d3d160e98d728d8b1b147344f4388ea12626c3c51d1b0d3d0604a856e897b186412544b9897a142425c44ed89da073a79fcd0703c2348a79ec59f1b393cee2c385669e73161c6054f378a4215ba79ac33d09953cce03f836c9e630abc700433785920cda69dcd3b0aa53cbe30d8e649ad70e0463d4d6985c6359e30085a686c708bc1b14cff85520a2267ecbf501f2305267dcd6719fa33ec2508cfe9acf35ac6b384a31ad135ae25284a91ad51d763ae86869e5b14dc6f64095812a1b32795c2b11baa3ca615d8f278c7e1b3a3b5c2a50ed53c9630c82469e4736ac3454d878546361a790c41d0acd156629a85589b5f0e4478f8daf1b513c7e0618df48b5716ac3288313000e0172264c4c7099212d278ecdcf05791a6e34d86608cb7191c32d4f1b88fa12d278cc35d1e2f0b2c1a0457d8a8215f278ac0ab01d93c4e1d08f1185ae1452787c04907720c22786cbd30aa53c2e0ad8efa9ddb3bb431844858c2e18842cd86bd090a1532783cf071e121e2406188849e1302fc06287f69e0f1ed442480c112d53c163e584c10f9136c611981051b613bb632283fc9b7f36fc08c407180e23bb2781c4e31e0314f42bd4eff8a4615321cbc3971dfb151c28a4ecd89f213ec7664efb884611b277cc33d06d53bde23a84969deb08ec066825c9de710c41fd4ef1854a01fc1044eef85da0bfc0104eed823a37041d74e9f802a3a7a775c2b105793ba60c8825e8bfb17f402f4ee7818237d2772c2a90c5314f43144ee38bda18d41d54ee188520da276fc4d90ae13b7626f84f09db7030c72bce57048d3b6611780bf048d396672c82469daf2f840f28cd69dab1acc30c8e5a9da70e4c1d64dc38a66370a768c61f0c6a37d2767c39301863b361d68ecb848e3b26310866c9d8309a4760854e9d8f3b1c6254ec38a4e3b0a763cbf702262ef26d9cdb30d953b1676082689d8709a42a88ec18b421af275fc43107f93af633e86ca9d77138427a4eb98a7e15fa75bc04501093ad60bc817b0a291d166b7842d0e890c5e25483169d67106c06f43d980da0de432b42d187b20b4418f4ccd813a027c6664c398292051c61c4eb183ee0212756c5290ae13aae0f98ea982da076a753c4d512511b1636286b09d4b2f4c6bb4dd39ba60ff274dc025069201d274cc3f9066d182e308860a9d27011c06e4e8f896606d2745c58d0acd3a2674483849d0f18e415e464f80a2193a6cdc5890af531be2a285148ef3083c0b181df03ad1dde11b82a304b11dbe6d5863a8ed710a403f81428ebb35ec2b747538866397439dc4570c921b32381c19104ad1be620f856681bf0e7c20740db81be005406d46058ede18143a946e185ee125a302c7030df231bc3bb806900ce18143b583e70dc21d740608391023637041d646058e061be403480670c0a046c06086e08c0b17ac3488c6f0eee18143bc845708661cea3b7c7030df231bc3bb86050ef201a403383ed07c6) (ReplayFast.packedGroup 6 0x455611982ab04cd16ae1b885aaa1a301fc8684ea1884a3a82840c2a32101454e2c586a8887f105c21f50c9883a43227cbcf971cc94546115819103a13b2e78f82311d95435e15290d6a29f02fc732470385421c0a851d0a30c51453624b90411ddd452e0628e64a2930a842b351479c0a36b66d68e64a28b2f4c2a75143817e395a6e0c39301820eb46e08e04a127424c88751418862375225fc4cd1b0a12fa89fc2a500fe06547e0513d850606e41444fa387ae3e8a182c30520dd11e623c82f3092d0c1e183906ea27709fc0db8499227314442848282a26f06c40be513582a2104a888c2930399063623d818d0931412602480dc94df41245378aaaa18f444451a50838a8e420a7b4cf69218d43fe4b48f5f12fd06860d090fea2670a8c87b81429f6b0abc7da8e5a887f10fc06f4cfd99fa2d22898c4df099944be27d8572a25b077c681512b855e0a6a894c3d71df9449e1558940a193042c8644efd873e3bf2892c4771e86137c891ceab0999448602584968d8f00c4363511f8596008288ec0a501d5416e82d89d4a2370b541a0428185020a1288cc61b0489445e31686a707ee0a6a88ac2a91c8543fe15190fea22714b471e5111855627ba887c2af057944366e58e5aa21711dc884c4d102da43ea883c2371df9441619f8d62a167268421889a2a06b42cc81a8a74a20704242074ec58a423b146f350ff831e35fc87f51018a8a0f5c28a4a8f855e2a3a87fc0c904b143f61578a0a9f47151c7d150fb83b6134287cc4990a2211e423d825d21ef03240104d7f847208ec01043d7847a35fa1e5c3d707961452867c39f219d35fe11f80208aeb14846bf456f8ade15d429482af146119de2908676951f0ad44d44a6f88662a3a531ca6314dd43d60858412a1e70abc2b9869d053943c67778547074608fc28a50ef855e15c2876c4231b4143ae21586969ea3055c22881551ea143a62ba8ead156a10c456050e79cb625c2872c07f1dc13df61578f7d0539438e157829894df299421c8a6ea12f425c405843910014386408842d1011437e2a48514a1bb0ad44ce50db81ea393286cc6270d95435e2118e8a816302c405985149bc3030c6f050d59d260502869c14b02794346214836aa19f10742064dc99cb60abc6e450cd9daa39a2865cd2b052e3182864c3a7081d431e2918aa2a18b0ad4497424384860eba67fc52b19fd430e835854c9dbf14843648edea1830ac415d4f1387423c4c16c50bf87260e4450750bd8d963efa85dcf270ae142e615890b78d423efa85ac4d5117d42ce1c9839514d542c626a8918a15f12547af50ad89a623b24acc4d312b142ae26988f69d430bd475044858a4e121267fc66f1af60e5421c83c30ae6038467f42ef85de0eea33ac52b01ca3ddc33a83c2a153199c8064fcf9cba3f3c365432d830608bc19650a78312065c010467d845e14b433e50a58b720e0a850c5872141428e0ab8f74842b028410a4485845e166c77184850d620914249854ca05b149c81650a189c6404a84fc533045e17b2303c607048d414e1ca905307f9374e29583950872374c2b9432d8a660cb4803509d845e030c123509b8e7615ca3aec75d08ad3a8e2188ea2a1333ddc6e59006a12f10c421987fea12b0af4849c76f048d424630c85d2a0a7414c1e1508f85221562846c42d08ad19ae1ca842d0cd639d2845c4f703860cca571cae3063d3b2e0618ecaa11304f409f804101b935fe6bf85508c1314943045087816e03da842c3a106320b62806c6890d9240326adcd5b07f5420e1d08514a103033c0d0825ca01b14ac219900c9b530e542168da8a0ff1074742507d9dde125a80ac0c3202941ee2148e84a0f30e042158454a0ef0c747f2507587fa41ce215857ea0e310ac7ba4da59b4a1542637c51908ea31ba75fc3931d7d41be0cd849ca0db08bc2938266a0d71484293852313d941a60cc825ca0cf149c2928934a0cb41944c3842d12f94196219843112e5418e0a4813ca0c3154482fc5270a4a267a82ec2a90afd416e1ca89caa0b3148472b4def871e13f46f74f299e5215c26f7cdef0775415e0818400a0ab38b4199467b817e092a335c67b0cd636a2829c66b0cf5403e2c2900ea0a30c0424b4fd188623f42827c2b11cb9413605f8feea09735bc44a5049887210c454b504791be23746b788daa08b10e454950439cd61542820c47b0316126281fc5210a46297a81ec04106d940ee02383ba8b3b16742a7503989b2088c27a436385620d8a81bc223058140d61c88a8e9fb33f642a6503381860eb2818c0c31f4d40362b7900d08a940be11586aaa05b08bc3538dfaa0570e24799502981863ec2813c0c10f75409626c84f2a0473b2c1d85021886615ba80fc22f0a62166a80eca072037135446c4ec987223b246e34ff18a8a3fc280cc1831fc33f846bb50178b16404280acecb1e3d404e1c484eea02314ec147813aa01f14d42bd500d87021364277408980860222805c22309e540260c19007845e0912788c2d51e2140162b280dea007157427750018b1613ba7ffc17f1e853ff609d81bb09e13b7e76f84ee9ff7088c1c084f69ff3010c0414fed845e3fb27fbc22b04093fd611182049dff130477f4ff3818a3ec27f8c1b309753ec67668fb09fdf0ac47d54fed82fe09127f5c1d100c608327f4c2231cf937a66f483ae9fcf)) (q (ReplayFast.packedGroup 6 0xdc5a08b7116de124c1b783450cb52d060b18b3b01562cfc0a291c5168d2cfe5a08b450b652cee59d9229167d06ae639814518a200dc0d58b6d16fa0a5c5a141ab98be017c0d585a5185231642e38f1498bf027404f8d32835716cc0d58c5e98a33144664829719a531ce6398c83190e47168e285b2a45302842d95227896613442888177036a03d4721859783763a5a055c06d00a202ac78a81710b2d3a7674e8ac6a44b005c041522387aa03e4570505d868a417270fc21f1c3d48862dc8384a43f08642dd521d8a6e465626f9194801f003c18950278f16221c061884a8f7b0abc3de4fa99f52409c427521b927223340c189dea43346242674ca78726329c1fd47818f12134c3c05217938e0aac506521593a60aac50c4f579eae115a909c0bb004148461c890a9a1520eaa907c39301820eb2906cd771b6a35ca905c2a3241314748765207a35e3dda902c5872025480e11584f0a40336ec20051ff804a37dc8d850938a1a144425a4f3f81f230225ebc23121252cbe30c9006965b3cfc5eb41e583ca2cb40ef8b2e83cb07840f28b5a9e3714f42718f1aa3fb0e7c20a4f4f8abe3f9a0fac55f09c207d48c14e23884a0c047a78e22a3f70a840c88204a3f3112435651f7855e42ee85d910ea3eb0abc8b4910ea3e710ac6af51f18ab613da8f7c161035938862938e21200d47b626987eea3d708ac35451e9857a39bc77f51e78bf6190a1b0c3610875407e238901e9cff027c73f51e58a4e45128f1c889018621328f0c4d314b9477e26989b6a3bb134c43d51db89a62a72870c5170a3a20840618994a12f425c8708818a3b311f426651c389c2470a8ebc47d09ca13328eac2ab1ae60aec7fac1d31fe933e628d82a519f1474e058802088c7118c8e8c15108193e8e7d18020a39f14fc227857ea39b0a4c0e451cb8a7a139425b51c9873e446a8e3c251004a3a328e2c09d01422d4a644c09f1911456628d9158a387403c8e0c1571b7946fe2188f368cb70b1c19c865b05c546f601c8084a3770ad41198298a26311f48984c4998922eea8dcc0af0166103a8dbc427077539261458e4881d30e2c07451b589be04da69ccd39094a339262dc06b00d2316a6b4ca33056a269a1a5c02b058e0d2c6b491b0a36707941a583c2a363025c02f4e619ae60aac73043c589fa0f128d7cf271dd531260898c48a35b006c06b40eb815603aa8d3c0ab020d468e1fa8f169aab3ad40ed4cf584660a6a668c06b00d22eb2661ccc3094a33442498d549987330c2498cf48d2b1ecc3d784330f7516b60a3813c80230b3c18f400b8b5a0c5400580110d293c96028805304d538f619e846299ff105c220840e91e702b407b48f181863c921e1c3c311ea38f447588d71af21af431f903711e21aac47748f191e633fc1e188f51c7a23ac3cb88d71af21af431f86bb0c92175c3598667234622cc78f82bd058223a410988f1211a23b420c83bb017a04040149073813a01cc02f48f191e633fc2878497092223c267fc3c311ea38f44758d790d6618648d18e5b116523ce1e188f519fe23cc26088f105f623a416d8e3d11d6167e2cf8d9c99ff468c4599073078623d467f88c505f623c48bbc4911fc133fe83982eb05fa15140d983d722ee23b467f91aca34b055c3144cff9c7a23ac1e188f519fe1ac46bc517785d60bf41eb85450a360e648d3507385b641cc4744487872240b42438fe0a0e738f447583c311ea428c79e88f6a0bb0dbc1c24e3d878623d48d188b307c21e5c81488e88c0f012c0d143c3878623ac8bb91a311660a3c3cb88c511ae08bc30388f70562425406183e311d1181e8d188b322ee235c14788c5045e1e5c1e188eb0a7216141f188e91d9e030c4769095089241721e1d177234622cc1f788e907220a3c3cb88c50186039411785330c0e091c47b86170a6a1614311866f04d241cc1e14607845e1e5c46b80e50c0e38f28bbd1a31166156447b858b027614ec29c88c511d608bc8d288e907da1e5c8bb88eea34b46941f888eea34b162c09d853911d6468c459853b118a156447b84331b5e1e5a8d1d1a311ea162c8d188f50522156447b91a5118a04ec29c88eb07e20fbc477879711d210cc1c8867511ad468e8d191a5118a235c7e591ada14623da8d5c38d0b1e13ba8d4c0c1076146968d488f50a7646928d4d1a92347468c47951a9851608dc2a281b30501469e23e8514a34b0a346f651a3898223c48d0c1991639467e06987769d7b3af42b9519d8cda199c31f86891ff5466e21e81070bb61a028ccc2b513bd465e212836ca32b11f425b5193867e10328c8c17f1cb5463e19881d0a31b012c88f4f3d9e7a379a5a2c09d01422d126a5c4a90946352a6d9c52d1b663752608c1331821165e16380370b2d3a360278e8ca3170ddc1648312a313076c0bd84caa30f11dc266518589c213c28b4d1690c71460e27084cc8d33106434c4ed19da239928c0c45720e70aa4839517f8afe45f62158456a2f7161c2bf51798a4a355a8bbc0e5056a45d62958db31cb941661189058a2e70ac43a951718d7a18fc35d86491ff70b047fd845aa2df0aac15e516d81420b02735ce6b1af145ae19a84caa2d318b48b14e75820a39d28b3c0c51b8d45961179142a2c708c414d5161820639528afc0c31cc9457607c8b56a2b708c42cd51598832159a8abc5870af9) (ReplayFast.packedGroup 6 0x87c251831916fe2e0c0a5814917322e3c2b68263035e17fc30884dc87932dfc18cc147170509ce1be837504e62e4a0d6c315035a0c640348b81028a2e0a18ccb2b171e08845c68b83037606e40a58b8b170a2e6404e802906fe3a3218ac14917050bfe259831e84f700340d6c1bf17190036006832917250036006814716fd00365c38b9b094a0cbc5c882c502962e641bd83150ca6385c3288171001a098c0a48b8e801b06b400686c084e70c945cb41ab813e017a0bbc21b03ae182c26d40018946000470f417586e62e64055c14b1705000600080090bf9000e2598003063e00440d5400387d20f941e480028047095c6f8804701b1000e259800302a6055c18c817507c20adc139827b029e052415484d9061606941908329064a38ec055802302d606dc27b91f10aba157c1e9846f098a0d940bb82d1032e37c40429133017a0bfc1ed836787b2207a17fc27d0d921b2c33983671fc612b42ba8ac682ef05fc0bb82091ff204f405e82ff0c32105413e86cb0d9e19cc31f859909a63f8c3de45998aea092c4b0441584de092c269896285ff18e435986c904fa09bc17f82bd14690bfe77f8551132e3b3454341778b323dcc00a804721aa33f40bb427d8ae2148487441778cb60bfc78340238006055c0a7817504f602ac194827300460742055c41501be13142b08efc8047000c0ba82b709660c8471d83250652054c1f0827304f6053c0a482a909b20c2c0d284e902ee0054115827d07a611bc2628023061a03b405580bd19fa23b617f878f8f42135c3f540ab8156196e17f87b50fee3ec440e40ab99fa010432d878f01560d9c7f185710d961b3c339863f0f7b12b415e8a2a8f1f09bc1edc4d5215509be4c98a831f622b2a011c26f1c4a010401143d9914e2a0c6e08ab286cf199c26a84d311d23b4c47642ff89aa134c3cb426f81b6013467e806f04de0bfc3de80ab0bca047217fc7bb0f1e20947f987fc84fb14742b185612112036c56d826f84de16ca0bbc00304e609ec13e814902ee2bb428a4177800609cc0a484c5045605dc01140ab8d923b7c874402386ce02ac5bc8b5d16f6008c5bb40ab8156323a168c22b23f505d6270817484df135478341758572000a043cc4917e9000e2598003059e004426282ff010e156c2ae858f09d2139c0ba80f505a20f6c7068e8e82eb12cc262801107b205d413783d296870abc5164b41855e281a0bac4b3098a0044747817507a52cee5988b3b09aa2cf259fcd69055627b259ec9e9055628ba59dc4d516730abc15a89a4966f0abc6b443d387a60f2428a4b319662230c15a88e696630abc15588d487b312cc00882cf1672052c0a280df1b320f6459b4b079662165a1ecce4307b22c1c0ba823705f20db40ae81d100f23dca59cc4b300220b3c59c83d9160e0f340e88043169232046468c95192e2eec035821906e6471a59cc4b3166f0ca42e04b3185561f82583c06507b11ef62ba878c8b8302340e840878966000c00883e1010d165e3de87ce810f12cc0018011010e165c00b81b5051603d411b8e428b2f12cc00182cf002213140438d7f0b823a3c046801b0b2e0c3406c825a905b2a3c863477b9aee27a23bcc2b51345170628e83c9220d0bfe24c849705fe02340dc85c08d37084c2dd40878966000c00883cd010d193e26988f486bf3ea43fe408780060b3c2598011077a021c6cc838923d61aa40db81bb037a0c841e983c907aa0d7c74780170036383406e8b0f160e2c4c56e8ad115c22c5410c806b013e029407c83730c9d0d7e721850707ae196c1af807b054e159a32dc36d009a10a406d45c181ea0f661eb8e42810f021c1158e96810f12cc0018011073e09446af808707b23a5a2d9c5b30b8220b406188268b8302fc06088b48b671e643bd80c50f210f66259800300220e7c12882cf036e06ec0de83d91d1e0f4c1f28e0d02ba2bb21ecc39f04a203d472183d70642036c0264251883a440a0f2c587239d000e2598003063e06ae16984d082ef13ac1158085010203b62148364815700ac649869b1929008e5b491b31661000e25992270abe13a427384d10a2214240bb81b504c203d4721913d037e081405580030046317c076832119b103b6014805f0b4a393c076877906423452076c3211a5d008e5b68b3d03562d82001c2d30a22143c1de8003004603b40d5832116d506ae1de81ab167e3c542e48e310ef20a5c5b941ab828a0c845a640ed96762ce2011c06d0052008c04f836f00be3a342d7860d070a0d0c1a480ed041e084c5e48eb71a1903b60768eb71a02086469340ed978e08645e84023804602741288d311912387402281452425008e014805f004616942e38b411856052c0a88f15188d008e01483d90b6605448654003877a06ac666802300060c8466d400380da0dbc0014023804633141098cc68047083c10c8cca8007013c2e08e8d0b7605c40118003004a0d0c04280ed173d06ae0368b5b16b22cdc5b18b5f041e01441b780a10b76164c1a18eb703c902ae1de83cd035601b4055865b16b62d945ac8b3716c6083c1bc8051068a3e5232dc06d00561a6c6668cdd168233541bc82191d1902ae01b865b0d362d040b183d9013a32246178145015631821ecc04f00be16cc2d28d351a5608641ec4b4180da34146908d11013a0de41098e8c8d37027c34d905c8cb7)))) (q (q (q (ReplayFast.packedGroup 6 0x15b434f4ccb81f232340e38b4a9993368c22b4cc7a21e39bc6f34cc588aa0fec1c0833501d932561558c8288f70abc3a94303860211e424b850f08f646dc1818fd69927039415a823322e932261528e84990f13641c08f40990708cc6e14c818a560abc7388f270ae531ce17b8f8698c30aa47864c5f81823822628d1550d0a35ca365c51b0d9531266bc8c2f9cde443a614c58f08423e92038c2dd072203040384bd1818a045a5e3ca0d018a21c2206c44d178e1044206814f0a16160a5e3c55d00152efe2258250973f139409b4b9d871a0fca5cdc4770dc12e6619e8463074e036402480411df12e5e14580da972b069411181c884d7039413540fb81ca03ea56cc1050556381456c8cf497270e541a3834f07f636e46ce4b919b9e099a5c7c2a919e92e3611986a6971711245c4c39f1abd090e33382430d4d2e1e1b88384970b0c542878e3c81ff014402780fe970718fc8874b819daa379a5bfc2af1cb92df62fa84d096f3144411f823d20f92dde05f80c310c92dce2c5920296e30e6419e846296df11dc18a849d1df2010c0fd808096db0bdc24e4b6b8982148c7204b699c022d963648b638c5a19e47034b61a3a2043a5afc017003603625aed02716ba030406287b696bb1fe405f896c80c3124c0308d6705c92d6e1bc8e98816702cc7e14b598082020a07dc0bf01f642446e3418f874e0e940c74b4d8a3a35fc28a4b47855e267a547ca8f13dd1d76218875c968b135c26989149657293c26b8918960f115c7c983fa955329bc5624a99803e076a4b3c33d1c651ef68d284508df3163c6c146cb8b1e1be2357c1931f811a3e8da91311b321322339d14d20823134777906e8cb7401c6e58fbe8ca70a846bf825c8c17033c12e45fd8c1617f42918aa90c52149c2fe89d5056e182a2fec60b0bfa147c2c484470af51846152813c8c1717f42908523156e149c4ee852515220c740d984b88bfb148c29084e109be2ada2f0c2a1032239222ccc01d0032035a2cbc0c10186211a235c46b110202fc4b3446b8182030c4224387870e11aa1e4ca8d08662aa20f8c1f10bc2091218cc51d2291039e26c918681c7038c1e483190a86147c0738233056a165c05e80d31aae25d22cbc51f0a1646dc1908de70aea1ac426c86231c1612e226dc2a3177d12ce19f84ca81cf0f2418c85430a7a12f407382b5212e3742073c0e30a16109c18c80e70791038e1e483190a16038c20e80e79bce1acc31684b281c7039c07183190a8a136c55384392332374226dc3191bce0f2428f86b11af61acc31682b50ae246ec26c81d3230d039e071854315262c740bf83c903323f844ba40e38a3e37ec1e483190222150c28f862d09aa136c11982b501c60e446f38ec51ba215d435386b101ce10e4239862304ce087c26ed1bb1caa075c2ef810681c70f2418c854309aa136c316890909ba150c1e48319056a08cc08888011d8a37442ba80e306fe466c72a44dd8cce3d7c16d82dd2056290a26dca650fea12f615a823301ca3b12259ce55056a040c6ef8dd0895b379c15886bd0aea18fc26c900b05750f262a2851f0a12142c1e484ad13be0bec8db849b017a034c0bf8fa7127112b62a284ad09a626c2256c3c90a8a150c4e5850b1f660e2417a91b71e6635e405e80d30d6624e490d84bc879315142a189cb063214244df83911bce1acc3338679095a26c41e491b513aa0cd47ea44ad87220eac16d82dd092e277a1e4c50b021238f218cc53d0792263c15183190a862a6428f850d0aa21acc3339069017a034c6fa8a7e879314f42a289e5045e147c18c85510d6618647ff8244863314f42a289e51aee14f455f83c906321acc2a1853d153229fc1c884ad157e0b6c16e8a570712369a256c667075629fa1e4c5430a7a15144f283c9131e034c26984b314ad0f2654c8d790d661af430c862d0c7e406449182a5200e05fc8ea8a28863314f42a18a990a8a279428f8aad072a0c6435986b10c32199c1e4898f045e166c2568ef7157e401c2468f5f14fe14f41e4898f0a16147c25691b7017a355a256c53d155a0c641e4898f0d66199c30c82db1ebe29fc29e84ad05f62afa256c53d0a8a279426f91b51b1a401c0c18fd312450f26285853d06321acc33383c9095a46dc2598a5705f6134c55f44b38a160bd48db44ad8a7a0c642a18a990d66199c53f8d9d05b63bdc55f82dd14ae0e24799841589aa248a1e4caad017a034c7698a7e8633150c29e8d7915310c5619e84d084f706547a142538b2e0ad458341af808a447a0d6c02b035505d68f7802904a500361b886ae801715ec28484ca8003002c5cb817500162e5c000809f063100060068b9300020ca45954001800206bc18a8b86800300345c981af170e0c845cd8b91000200ac5ce8e8d00d601b413d8b88815700ac746400d87922e0c0058b9706e206bc5c3800d028a052c0a48b2b17022e645c7809f07821a3a005c00b06622caa005cb9b001602745c581ad09d62e72005c0ab035e2e1c1928b93094a002c18ac21d062a2e3a000c21f00010f6623e84c7096d02ae0558415173109ee2638b94835f2e0c13d8145029605245958b8117322e3c0348b8d037606e45c58b85013a084c01481af07b110561bd832517250f665cb832517260dec7464319970609ec5954273813e06be1b98e8c835b09cc5cd81ad170e) (ReplayFast.packedGroup 6 0x1ec43d987a9020a045c2f585e90d2218f488782bd0f760aa429f917e81ff1df41f2826f05421d942af80ff129625fc56c81051c0a24e42f185e90a8e36dc722863d057a443c154898f0afe10ac1fe83ff09fa0cd414f81d31c6503fe3be826f05421d9407f8949198e261c13782a109f6116c34586b521461544291898289f7157c6b540ff820a38142f385e30bd61ad42ea8db71c8a1a442a880ff0202115c22d84f909f6027c217840105360a7c0368347243d1df615082a504de21141f28847107e1d942af877d07c221023bed19d1da51d961f0878904de0a9415087650efa1fcc422476585420a941f2878907c224cc3b28547128a331c4b88e151b06428c4b64d8385421304740896a8efb0a8415283e50f120f8449987650a8e09bc72087a90efa385c6c18e150542393c85187b69c9f0a842608e810f6939063c482a1054a0f941f089330eca151c060883f1c2e213c70a90a3109613047408848926725a42cb87b28ecb1e243b282a1054a20f41f0893301821e9a5bbd163053e0aa47208b7707fd390619a81d31a2d2dde21584310afe28323c4c789054a3e6c1f082a50f121f8e5bb87d28f131e241f080c5017e3a042af8f0909a647ac3f14e1f855e381a3c4ce1f0a7e0f9415283e10f12157c441878b1c2a186472d817f09222c74442478b8d1218e48c082bc8f13030c11882a51c9e0e4c720878b0a46154435986670d4e3d7c237847105b6125c3c44e4f84de0a943c24e419c3e0c7478d4e1f87ca0a9470f8cc71145387e152826f1c3e1d942af8e1710c239042a88523115611d445391eb09a621f223ac563031a3bdc23a90f09c83157c8b84e1f998e22722f7c5910bde061270bc431167938562a986bb0c92157c8c08f0c9c1b45a415e4db9858202847bf476584de0a947e68527054236e47068869107e0e4c7f0902d0aa205fc245846f0d6621b43338765093538360628949020a38325b4c43116d1383629385510d6618b467a8e55055207944a94db985420a941f28fcd0abe09bc29385510d7619241f08a051406251422b8e791b72382e270842b0d59085e10b816503ad382608291f496bb19fc32286330d9a2d72703c2bd1cde39a21afcfa906be222c05f89709c0703cc05d4dfb83a644c26f2c10517a303145e84ddf820a0e4c7768cf496d304145b44db9941a2f1c6b44dad830e064c01046e58dca21c415a88508fe711ac3f980c50f61360e4c38dc10f7535a67018ed29a6b10ac75c4ccb9996478c06080bf12dd332e3fd878d018a1ee2637ce55125d30861578b5da25e44aa547c2ab19e91b9615782ab10c117366bd8eac8993300c8ae8c2084df0fa460b8ccb08560a9437285cd07c209bc1cf82a1099206345478db91ad240fc2a886b30c3236b43e8914f12852a3e77b8c6f047e3bba264c6e50a8e2a3c18e91b5099244c2547cc17199610ac15285cd07c209bc1508db9151e35a481f8b5d1a6a36b43e88b771b052d7624884c116ba3e9c4af4dad9b5a2cf46d14dcf8a5247da6dcc86310fa2cf443d4dad967a258a6b4ca3d12c203146b44da390fa3fcc51f4d359286258c7a9896099971b941cf856501be053472683251e9d305e2af91ea98130e2c27b4a8f9e0e296451d8fb112b917362b2855f0b991b962b2855f0b9a0f841528d350dca302415582af10c2485c0628fb107d22a3a604c2a507c21b941188d35073e159415e86390c7a18643168649048e458c081843f081e10ac22b8c09018a228c9038858981329fc90389be8dcb34d415082a507c20ae43728941055e302441e893301b6368c3d34c09907a24cc1f380db052630243d346e59a6a0aac7528d3505420a941f082b90dca25c44cc83e701b63ea40ae8f6c8dcb34d415082a507c20aac15c80db0dca0f9c3dc884d1b5a25ba372c2a1054a0f8406d8d3505560ae40ae86e50f6625a42cb8bf68dcb0a8415283e101b634d40ee82b90aca34c47b686e5182e1ee469a8c858a5a372c8fb4c1781820fa44b746e59eda14b415586e70dca1df488791f7182e332c31e8c850c92085422d4d3585420a941f082b91a6a254c497883f128a0ad46dc895107ce036c3d48da382ba368a6dcc2a11a6a24bc4a9852d056a15946e8855108561acc06f862d22c136b61498c098182302269ac2a507c20e7c2b28d351b712f466d68bd09b9713645b94db984de157c1f491eb13f934d669a88511fe6267269ac5270aa2355c35986b1178e18b46bd82b51caa34d46ea4da381822fda6c1c9ff1bfa250a6b4c96113fa2f5c5304219843a086466f426f9d0209ba136c26d0571359e2948fb4967b0abc6e845cd88923dac29f814f0afd09be1f082a50542157c1f484d31e0e34cc13785cd20b22cf2698c3d1029a037a59ecd3113252ce659c8b3c9a6b040c6ef4d3389c247e2698ccc7129934be15791628b9b28b45a18f2f132103ae67a829901d617347174b6196c2104a05cc0b9021d34ae15a8e5c9a4f0ad46ea4d218a4e14844e94d1594de2ae2688c52b20410cde1bb83369a1b0dc46944bcd8b0e2f32177c42505dd341623e91ca9a03025c70a4cdd804a46c266cc54b19b1303e20c8c0e96b304ac5ac4cd180ce33422b7c2a321f10dd679b856e842b0dd410a4cdb8a3a441a66cc5211ed133562c590128c1f183c88e45c18b82073a669c0471bc933362858f6e8d3f)) (q (ReplayFast.packedGroup 6 0x39bc5e64eb9854a01fc8688141066a415a25fc47d097d03a619a80e89b2b04149078d9519e93a660e984cc841701fc1054d058366341274bc3811bb135568c4911b1aa938ce7198e4f23053a4627085870016132c0ab850917993a3611588449d0715042be8e6f82ae15ea735cf1b1b322e7a733c3a52326008272cc5f50a29366e2208d9a96eb0624853847f16e9393e23f83409bb3376422d4143828a050a720c0cf21ed1dae03f84290ed605140a04e15858a0b82709c0c31aad16ae0b885aa9c1710647334e05857a0dcc05082130b26135c2dd4dfb8a260eea6f2c22f2029375e15282049ba70a947414dcd855216026ddc58f0631368e06982a3236e360e28982589afb3cd42878d5e9ad710cc7354d699aaa13426adcabd09a6295269ac233046224e2690c2b703c9310e0ab8f01057130f62ad84ee96a341945a8897e98772ac42188abc982f0d4401882c5001a479c1714bb380ce01b45d944098a2a102488d45b9820a374a1c1c5251a410dbe1b78349070616e403b4bd19aea0eea5e5d0831f450c6e18d909297232e4461d837918792e461bd837718852dde1ca8a0296eb14541d2c3a7074a00823aec5290eb92d8e79f8b74861f0a8477440599a1a0c3c02c465780d2195a039c09d00e607a25a8c98f087225d256cd045157d29d66d390791abd292e28d8e1292db35dc6be8fbe926700ec8e9403f807e0c22451c14b0afd221e0a6813890eb01ac0338bca866f0cdc748918a90df10841c58840908b161c8c2477785161dda25bc50d0a2212da420c3691ece0d92327c64f14b2135c492464f89aa193a3e9c4d509a60f0a09bc2a5182e04da3c4c1d9090244da3c3c1031c191dfe2a08bcc8ecb0cd46ad434d83b209be240817c826f21ec2698e81114903fe152855f04de0f9407f834d07d204dc450889b0eca18f43248e7908ae382c4564765857a443c15481e5115904de13783e901fe04dc3b28e8115611d9607f826f07d204dc2af84d323d6293a09bc105026e2f4407f826f07d204dc1f08a7508b21d923bec529086215ca3b2c0ff07d21fea394d1df13cd1ad62698a4e8b472e4415e4459817e451a1a6c0ff07ca0d341f48a26869b09bc07f834d07d2287a1a6c0ff069a11641f08a0a869b11642af82a507c603fc1a68137045613dc3e98381017e3994791845a869b0d344374459854a04dc7cd8d68875f041454742bf9292041441f413787d20f9413782a1054a04dc07f855f109a25444c28105075e26144c685a316c618e434486c9057e1164111838109ea1364270827d1331168e15482af03ca26621d7c2a107ca10ac2af80ff04de26144c68431133214fc2bf82a912a23a1c15082a5109a0414316867905360a7427e81d308020cd4719413781fe0f9413782a107d204dc4c68985075e10ac2188f7513310ebe15080ff07d204dc1d7826f130a04144a885a312a20aa41578629133117f631786691da504de07f83e90bfa0ebc1378a1f020a0f9451386b5146a137c8ec813703a60cd43948dbb19711ad607f83e90bfa0ebc1378a1f020a150c2af86290552458c31884e50af604dc215833516a117f62fe80ff04de0fa43b28bd70d691d961d785fd228d1ad655c8e650c3218e477282bc8bfb0ebc05f826f01fe0fa4407810523ea3834772882489f73b4c6e68e7888eb0aac3158a8e88d70aac84a43af81fe09bc15282a10abe0ebc44d8869108a08c480888570f0a0f8c155846b21290ebe2af82a501fe0ebc1f48475114a134c27d887a875f0a8415283e501fe17f41d7815d0d6a217c14982ab057a323431e82b90c9241c422b46b589be2dca2fec84711421e1c1f188830bab030c6b443af907e21bc118883f0efe3b3c1a6c3e310c903fe1f080ff0eca0ebc732861f0bd20d3413785d51c0a17f22eac76501fe0ebc13782a51f62157c2ea8e81110917f62af8fb11cca186431c861f0c920af48878f97055229dc111853f0afe10ac22c83810d85175673286190c72188435e861f0bd2134c77f85d5057a443c70282a903ca29da2eac88709f621ca1d7c0ff0eca09bc15283af1cca3ec430b86211c8a1af41f08a0310ca281c0828eff0e5237ec50443ff934a134c4cd43af84de0a941a680ff0eca157c1f08fb11cca185c7228db70462280c43283af020a151c5bb43af9cca187c31a82311da639644ce434d81fe0f9413782a5069a286c43583e11bca28121a6c0ff04621d94137834d075e04141ff43af81fe1d94732861f0c6a17541f2826f054a225c1f0888307260ebc16d8f86869b03fc3b28e650c2e39146db823107ca0a942af829b151e34bc15485fd069a216445183e10a8e15fc441842b1bad17f607f8765046209bc1ffc5fd1cad0d3607f87651cca185c722823105360aa4697861f0bd236dc2ea83e50abe046c1f086b5069a16c41ff8d3514fd1ad607f87651cca185c722823105360aa46978db707ca0a942af83e1173628e46d183930a7e41d22eac0ff04621d941f2826f054a157c2ea8a23113e2a9c0828e650c2e36dc722829b151e34bc15489df157e151c2bf842b07fa0e4c1f08a788bab134c07f876507ca157c73286210d7a3bfc2ea91eb14a5175607f87651cca185c72284d307ca09bc152855f0baa1ad408284fb14951ad66fd87288bab21d427dc4df202503fe3be83e504de0a843b2855f01fe) (ReplayFast.packedGroup 6 0x8a44c745c186621702849c587063142462c384f4a11b066424e50838fb613543ca5081918613544d2507d8b0e33e283cc2a10d953c160118f048ed70a943b54d338b0e34ca2bfc5890afd2ece0348bb285df0e6c17745bf80aa16fa5ccc41b1731018601480609ddb149c8b24b7188362dc20d0c1a11dd941d617a902aa0e71f2405f885aa0e301246c8506f80fa1aba834c0490611419659d8d40a0c73dfc853825e878b03941e28dc296ef2ddc5004eb985b63ae2172ca131bea281a100c2010109004e009860305c94116292852713993e1e17d8f86a02b207c3e482b10fb5401619881ce9fa308448394b37857205660ae815895b3130459b46ad9fa22b62227c44f0d59400e31f91d49ff3134c4dc4fa3854a01e43574b3f9fe6270259bcb37167d3e7e26088029f2f0c841ee4e138a46384a1e4c3c908623e7a7c9c511047208ec83e4f7380463dca7bac02313d213044f64c6f857e31ba7b9c9e10982277a113c38907c2109417a82271d413bf606982a31b46096477dc2fd05d635fa76dceed032e062476d4eed85460c3412f80cf1afd3906720825c9db70a8c7208d7f04b11a7e1bf869e9d0708e47764e4d918e13544e0456f8ade126428890809c27149429389ce8ee71dcc1024e05934a331c4f44d69a192066a604c58f1811345e293822f1db533fe1528c0a96f30d0468b40b18162036251dc1991c91066e0cd818b0041008e01191a1004628ec355838d0ce62de42c783eb163a07040db80ef199a09fc0a7814902ae02ec77d80da98bf0a8c8764a5b854e1b2a51dca3b1a1e008a51dc54b07e6008c515c67310f3007400a90410a3211dc7d1461393e2135c46c4287865638ea114c2af129500161148005050e184a41bc83709ae21e23b9cff904110bc60108c4d05e2125a011c0b3004515fe2a082b7088e15fa011c02307d61dca3c7cde70d7a18fc359862d055e2e048968e708ee71dcc51d8a2b0f1d249e49384d714b51e3e011902f11fe008c211858f19fe1e3c62f902909ae22f262fd02912b928ae7d6802314760f9466c87731ad2317c5158f7298bf317c5034d698b1e361a62fc7db1c26253251dc773004640bc7d68d6914762dd480a8c5e906b21dc26b8834947733642c78c0910de088c19a833d1cfa28ea62fcc5f153d28ee5178a0710da1f6c5098a1d018210e465348ff91fe135c51d4b7591c227e626b89f88ee7008c8178fad16ea35a43e98cd90ee535a61f2802296eb1304011902f1f5a238a515c5210ee7163c7f48c088d470e242128ea105ea47ac113c01120aa0db2011c0230167161c2708e8280473e4c0598abf1446008c1f08c49152502ce51585231f2602cc51787750ee608962a886bd0c7e1aec324845708b6381473e40b3998e008c7c983e11ad6284a011c54b07e63e4c0118abf198e288a011ca2b0a463e4c0118a2f0eea1dcc7ba90430bc2154473e89270d76135c11382250c92116c1b985ba8047331c2a385230fb6281c709894d0a3a0a2c11b85e100461ddc18680bd019e03240c486a301662dd450e8431194e0cd423f8d6896eb08dc28e854716e9008e2f088e1046e0a2c50387db10da370450e839f004610ac84d84d7055227e4721814d1c79008e1cf851d046e3bf414580231c863934192814f23fa131480180de804708dc079814d200a008a515cf931f5a28ac6638ac89f2713047d690631f2e0f8466c85510d663e4c822502189a61fb27cbccc709823eb47cb9020a0c713047d6906310462a1c8149044a0c7331c29084c11f5a1f745048e13204141662698a5ea0af134c52248e389aa238a822c9970bc240b626a892a923f135448f50278866426a810c4d5129e178447150158a4239f4808c2230d55240626a89009fff0bf403283329fef152c5ce4ad995b22a9a5dfc39f177d3f8e19583ba9faf0e6420c8b61015e104a7eac4df09dd3f4e1f583bb07c210642284fc38a3635d48804d619ac21b227bfc0d51efd117e2c7845f09dd301e2c78c069f8315742784f73903e3dcc5414c5f903e2a0c62f88a69f5b15140d991949cbf08c40bf8e5e9f530e242794fa789aa239a7cbc49117013e56057810e98d3109c28983d705fa31a27c9c6190922396a7bfc0cd00413dd64c98a831c26207a3b7ce5b0ede39c27b9d02913253dbe05780d89edb088c8604b65856a4504218810516c93dae1cf8e3c9e8310c411791410d8a3d043644f69854a3fda7b3c42b240d3b1607291749caf039421c8db2890f481c23a842b02061a62075c2b5046614842a88e571d8a1acc35880c30c5a188c24380eb20d93d4e21083189d7310a475c4e39817e38e2719c7bd1ee935566df84009a873554719466b820a19aa19bc3f9066d2f566a18349068a2f526a1cd4306a22f62107c20f19bd050e0a181409e9f0aac78e8c829e831864248824488d708c42354f3fa06e374a105c2a5041516b60a685ac9e5f053c8314eed96be0972345c5090af5170e846868b0a4a170a206c4e1067a10324b3c4e1067a46244b34df389c2161c2c0857b0a16053c2074d9b84623bb267fc51d1be5110627084411b361604285814f19fd3c9e05f8f2e9e470aec0e982231de13c6e270900e9e13144411c8f0183b6460a777c33523693bb624a848f1f5933167af82db19893ba627085870a0239ba772c5871b16140476fc4e11cdf))) (q (q (ReplayFast.packedGroup 6 0x1554040807107e24234058cb3b1fc902061c486a906da38b471a8081002e2d82038c05905460ae41508555005e42340588b3b0abe437c35591ab071a0f9426c80b90666422c03281bd04b635046bf80fd067e0dbc0388d3686df1f4c8ae4071857201c474e8cc3226501c6835857522d234e403840b980220c7c00f82d321f502c601780590aca126a017c059054600bc12a85550a860ee4017c05904aa155415c82a10546147424e80b916be170422983f10d5646ac1c68b611c2206f40ed84d900ca0f9419483871ede152405884c5005e2cec1b7864f1a7a15d469c8bd514bd0dbe6ac8cd71aca2f84689803701363b5c1b745c180b20a8c05c8b5f04aa12742aa82b9054215945b08e2d06520cc41b681b51676350469e87d302ba326c5de8c79193a129460b40b980b2035412a80cd049a155428e83e10b8220641f780b89033157c19884ee81730f841da80b88b8307440e685f51ae2134489780111de9155602c855f0542137c8988fd51b0a3e0a2a1cb5f065e2d8225fc5650abe053407b8155003a02dc20781471f4a0d0224dc49b077606240cb8d74893737ec12d431b856a0abc4cd408989ae1e8a02cc08924120162166c4d3103901660448edb00b2006400e801f225e076c381819104560c6c0da81c881fb144c883405981123b6c044805901fa007c1698e8f21f6064411581c881fb0b3c76d40598112016421480fd1b0e139c1b480ed00f63b6c00f801d059a43ec0c890c709d6374a1d0cedb08fe0b6654c914681fb022402c833b1db50166044805901fa37b428685090e060c340c490fa85ab28a415589e481fb01640448edb01fa1c0c289851105b20cbc8a840fd81123bf41f983a100b2007c07e82cd21f503f623f82d880b3016426382d080b3022476d82cb1b46147407e830d1e22016400f82cb07e614dc2aa82d4845b08b490a42d5a11606d4275900480b3147426280891db603f4788830d0332126c2a183bd003e131c16581b500b213ac2e04059866646f40e184d90572016412f87d305aa34e4564405985722cec6ae8d591aca2f8456c805889370b2c78940fd8a1a022476d82cb1b46006407e81511df6126c1988085029613ac0e8824f0271126e07e80891db60b2c7c983e9066646f426f8bbf1b460544215833509b2052c09c80bd04b2097c16a88ff07b6329c55942d58aea193a07ec50d01123b6c1658da305aa006407e808509d6126c1ee8efa8937051c443824f231d03f628680891db60b2c6d180fd1df508b615a8b4681fb143411680891db60b2c6d182d50032131419a84d907ba2efc0708147010a221c05e824f09360fa425f833300ae03f41298819158615d476187ce81fb08b4327906b01fa097c2ba8ec31ee903f62a686bb0bae03f225fc50d097d2b0e3fd880f1966209240cc7d910321f1c4b6881687930f2456148ff91fe134c26a88e89e2714e47895063867e0b62741c4df2355368623f90fa9b23485c15790dc96c306d40e644618a1243ea22fcd8509710c765b0906281130c741f8831d0112117c0cc831d071a163c15c851d1b423f542308c8d04be326222fc38d0b1e147474190711b22019419981cd1d1e117c2b34071954622ac4958a5f00e22a1a539ca73150d45a62ba8a83156639b4453516189aa24b2471d06b0982154435e863f0576238a18ec2b902ba0c740c881991676323286fcb3b1fd541961298fea810f021c372431d8112095c7419071063a36427f5c2b91fcb0574646431d80ca14440e881cd036a0c742868efb9bda0fca18ec31d1fca3bd627583329b072074696c4d50f4502261f5808895b3344c69681e117c1097e59c8ad91059096615c9064817317d426f90de8113097c0cc81911dea0964044833106520cbc6c1855d211502261f0823b01ee144c0ae8cfd1df63d9470580b901113bd612f83e103123dfc7eb8b3791e63e542288b3681130ae412980889d1708ac7f5425f84ae08e412f8e8b04563fac7bf833b1d413a2e12f83b704ae08e406a8ef51d16095c11c851d0392076c70d912e9d17361489881b48f031084745408981123b1c3c043cf879e15228aec7db103a207c25687c8a29f134c3f44b61803a106419f8b60a29b135440e5149a3da20727ebc33f1fad39ce7398ab29bbf2ae44f79149151110e63c68439101e1f346ef87faa2933654456514786761342860c32f039d345656584d314c129ee26b8a5c94e7430453d914114e52ade197836c87930f2455b842d15452b0e1e48ac2955341ac2a84a6f94de2aa468a842d154944f626a8ab096c72d8c61851378f3e233447e89131b2a20ca899c8a51562370454044bf89be12fa72bc2b50466395a728ce51125910e6403880f087220926c1cd830775353689984a3094a3532899cce9094233ca897c5f5099944b602480b0a257007400c80d89b23364412f511f804e0094000511b953a2ac421c8acaa20f144416c510384ae09640238d8ea0e341c412f50f9883a302a87bc38b21e3111c7a650ed90da041450e50e98a8245ea86ac99d20be21442a680c50d66199c4ce8df5133d432e4ce8855137a271c082912a9da700441b24eb99da63d7c05e8eb8a17f05fc8ea4f9b855647925bbd0bf16ed36ee20b8dba8fc73e6c3f14c4d81a2032c62650c79e66447c87250c1937e270c4e3877d137942ae2c38d868453) (ReplayFast.packedGroup 6 0x37c168828b00b2138428e920509c20644172c5092306132c16ac1db003e0d02168c28b00b2106414ac44d1be5037e14580590a96147414a80df07e60a7e270853f1a66350a0c8c4e11a85037e14a828b00b242ac4b3829f05a2064406f42d19f9a1f2442d89c11b82275a14fc967053e0a6426a88df118620ac3ca88dd0cd6236a14fc96721460a6470985510d7a135431f829f22de231a14fc4d5053e232c4148dc10f250a7e2a886b10c461354119920d05563c940358225226d0a662708587089d0a56145805903af13848d5419190da281c06087da81bf21b44d28a070fb635dc2938e6d0d6628743338d3305c901668d080df205e016206fcb3b00b200bc148851d03220a540eb82a11b7641e490586f915b20a648f680df10be276c6e089c481bf037c8ee4299903a279c06f88a483af0a54017829103ae2b2c017829122c1075e02c851d18be00bc148829503ae279c26a88d283af0a640c8802f052a016414880df1072135445240df846614b422982bd08ea481c8fb85a30c7218ec081810508560dfc10f862d0c4e46ec6418165087a1a0471881d709aa2ac454e841701bd0a6601782911b060a5602c81911d060a5475289e923d227b214ac0591d0641ac0c880b123ed09f62608e06832301648178191005e0a442e0419180b2482c0c887e1145e26ac4388fa71b7641e45108d951419064602c858f03220b447a981d3096d064684080592416420c7c584bd19ea064413e84d5105509f602c920b21063e2c67a8105097a064408191bb03a609f426a8b8511b906460818a13087e43b2058c4d923550166017829100b2064411582d10162074c14c882d05aa09740ee8295055e0aac156872d0e560a7a16ac55120d60f341c1429f8d761af4324863f08ae36e422d429584ba094c59c806f052a12fc4d58d770d661aec2f2862d0c920a7c16a8dd30a850b56081825d04a621c422b811d020a10ac0608a210d32364214ac06f1bce1acc35d85e50c5a19241ec807f00fa1b9422b81191c7e04742158103052a08b405e80c1056a3acc86582ef0ca50a6602c82d103a600bc148829905aa278c4d48a2685ab0a6402c82d103a6172c16a920d13c90b5602c82d103a60a6416a85cb9452268c29085cb23750a6601782910532016416881d30ef21ca44f789a98c5635ca394c9a9057a18e431691bb0e5126a615e86390c6e18f43168d7b0c9246ec14e8b7f1cf2276c4e881031ed51de651689a9146a14b48dd86330d9e45042b98571143e10ac26c8d7d09a627f214cc05905a2074c115819101620a643bc82d51d4a3fe44f44779896e28bc2a1c4d313fd12de6f386b30c5a0f668dd83fe8533074c03f82b902ba0a6416a8f0d1d4a31c424889e885ab2f4c6f3429985aa12fc4d58b0b05310b566e885751bce10ac21884d90d6635f431691bb1341016659d805884bb0b54157877880b30164017829104ba193a1e6c4df08fa41da12ec05904ba0f3440c906b17e10f3683585510d7a18fc15e8b748617134c26a88ee84bb016489891b509be11f46c283d920ee12e428f830b0aa21ac435e86230cde18fc12e83c5857a206212ece051d4a1f6c1e28a1280b300bc14883cd00b220b412e84b70a86293456184d512412b0e8b08ea7057a18dc6bd877d2161293619e8ea10fa72efc1f944b7958e279c5658a2d157a14c490391f7085610c426c8d7d15610f3659d83cd005e016412e906b0aa21af431f82bd096d136e0e98103170912de83585510d6235ec26a88e711be230c6e88575228210ac26c8d7d11b90f36017805904ba41ac70285510d6235ec7528a23145e37442ba9141085613646be8a1c84bb0a4489884df08fa361483b84b71d52136a02cc02f052201643278b3b04ba09f63e98f0d103109767028ea516e901661c488e3005e0a4413e8b3b149a00bc148825d044e3a9c1c482b9079a2b0c56c805909b2128425184f3037633da56ccddf10490f36017829104ba089c1c4834302ba0ae41f98321079a0ca46508b4b1936328c015809f03560dcc7444ac382ba0ae4652427d84ba089c59d838904fa238e20d833d108109f683582b902ba09f42a886bd0c7e2b0c2ba84d909e6088c4718ca484fb38141b38ea5144621b45b48a1c80b33a9c2948471105a09f436484d500b2234c48c8233222d2b0e15e8fa684bb44c48da84df08fa404c6c2833d20ee157c25b8ea9166e0972526cabd13ce2b2c5168ab10862481a3cbc4d50f2d221e5a28a4c9033134c26a88d68d530bd48cb45c18a8628b226dc4db07e515563568ea309a623ba2a4d10f23ee18e426c862d1e8a461a2a1c4d511c912fe11989aa887310ac26c8d7c86df1354482419989a61fc207ecd91045a167c41640b985d63dfa058c2a1041901c6899881c80b3234c4729207125900fe27580b9066500be02c82b905420a8c2b2855f005e01c407e803f07121aa417c82e9108235fc12d90a7038606641f880b083330e24670833d09b20bd415c82a105462cec0cc83e5097e2d8c21c85750f9e3f343f0419985ea0fcc0ae80f119fa419207ec1990932144412d403f81fa01c474f805905420dbc01f801f059636821b7c05900e200bc2aa82a106de0624853849ba31a36821b7c25b04722d8207ec05905460fac7f580590542468459d40818172422a038c05905460ae42af82a10aca)) (q (ReplayFast.packedGroup 6 0x25022b7c56f0982134c2d9c5b31d06075c52f45b389823a0c00189fb12be26d481791ab078613640c1865a8b13000c0eb89968adf150c26981d70aab26e47cd89fe834f069c2db45438ad20ae4001854b0526134c18d8d408a1b0e0468c44e3914e38e440f44db89aa134c45944bd884243da25bc19f0add12ce23f91468937000c8e6446187c21a8a227c0030b7910f6110869e883303142fe440982221fca1eec8d5107623048b287a487b3135c4ae43b1910e135485643a1854a43e21cbc0f918310d9e26c916a863b443c4a3430f88ee3c5c268430d872a456a179cbc712a50b662878c4d236d0a462d98c0c8517266c4988fbd13710a160628ecd1f5e153212dc4e1230d095643e84d71075080646784d71365065e20b840e8313062428a40ab813a02aa0c4c17d1ae9033e0218200819b149c1198ec08173074c90640818a1a0932038ce75133d016622b842b1b9a0af201dd17d0d31000e01d80cd000500fe2c484471e0500ee001828b00b218a42c384e3188500be29e847d1e0610245cf40038006405c001908f00b1000e0178003054600ec02c85e10eee392406780c903120b5201dc003215600ba001c25500b200ec0cb828b0bc200bc00182d88077065c017851d010202e40cb8b1d04aa0164724856501021784017803b173201c405e803f066a13547288919194e240a040c02f04aa016414585e1010238920cbc25500b217840cb4255805e08e62709204844f161c63d4197844e00be11c82a3032e00ec12d802f0bc228ec12a425b84720a8c0cb851d0b0e3c847468f09089e0c3211cc197047200bc80b8197047200bc2f0828484ab405c327424f96862b2a126c5871dbd08ee1b380208473096c127823b047203640208255049a1aba12acf0904b5093e12d8197061e3c2211cc25b047608e42898197049e0c741508f08849f423c12d819704aa093c1268e8b04aa00ec12d824f163a193a12ac03b04b608e40cb830f03b6193c12a8b7884b7423c01d81970e06096a0cbc2910516065a148c291050b00ec12dd1a10c9d095e2709090836f06dc3ef425585e64232128c4cd1c9e133a0dbc2ab0f9900ee01d85e1032f016484984e104563f0206fc44d04a1035607c80008077468406f803b019b428c7d6802e807f0e24420403b807e00ec12b80df019a0f84001c0d5036e0e846c2851d032e08dc0c48bcb0a1e020412a8002819b00fc12b80df019a467c11340cd807e00ec12b80df0a96147404080b984aa1be41f940818712065c0c482371be21b0c0db82d501de333413f814f017500fe12b80df0102467c01d818904b6065c6ba839701aa008c01f86ab039e02e412a80cd063a0cc4812841881730cbc1ec403f8102037c12b825b00760e5c06a81970312070c7558285019a44bc05c803e850b0fac6ba80231be20f642b2832b19c2136425984188103037c12b803b072e020406ac197031208dc28e854717960a1423f80f3214d020601d8189032e03542a583f3173a163c040439780760e5c12b80df00460ec21eccdf10aca2f421d8c1b70d56467c0ae8c98872f00ec1d882550a3a065c12b823703120e5c5e5847f0a1e037c11b90a701e602ec0a78e428763147401d819704ae08dc0c48397179611fc2878d85036e037c76d80038a8e08dc8818e4302ae0f74192800309e50e5e01d81b70a961aac1f94367874a418a06ace9f09360c2201dc25701be00ec06a83e105b308dc1868e491c4a147416c838916be151c2b28367098a2f2c896903c85b30e2467040d58076095c724855f046e037c18686a30076095c7248565046e037c1868e2504b603541c481cd1c222ada06ac55f01aa0b64262838906cf1594708836885b3152c5ce8ce081ab2d7c0ed802321f6133400884d9071206945cc8cd9017a0b6416d854d0d7218743598667076203542ba8b4107b2240206ac36f06cd00ee12b80df1c4a08dc01d843d01aa03342fa8396887b095c01d85471c9208dc06f830d1c4a2d7c89581db08c210f425b84bd0a1e2d7c0ed84db01ea390a26dc1570006436a25ec341099d12de66d91c921f5118611b8280887b15941cf829f1a62390a01dc25701be389401d80cd01aa096c2fa82371c9215940118461003e06c4140850b096610f41a084ca89670a7c13f84ab82aa053434c446184ae037c712803b019a035412d8237061a008c01081db1fae44bc21ec4d907d610660e886970d5a13542aa41d187b6249a01dc2571c92159411b80df061a38945af912b03b641a420c803b039a10f40e884cd099e0d04287829f227205340aa840e887b157c18f82d88833037c12b8e25046e0c34724854b0a3a036420c8b9d015a44ac5af8461087a0a12230d12b20d2157c67084af05b110667fb82571c92159406f8e25046e0c3406c91b9015a10640ab827e8833095c06f8e25046e0c34724912b063e41a42af82d9866606f427b42d58bea0b6401041d189d6074214fc14f02ae103a14ac5f50966008212dc0b304af095c02c851d0831095e02c84e101be1474784825b061a095c2b2829f01aa033489785f509960a5490282d4853f13842309205053d11865af84e10a96118490281910a123c02230c44107e510662708419240a113e0c885091d52460a21ec34108c110662708587108a3aac226868b23050f6623884aa85a32a3c26d8d7281bf) (ReplayFast.packedGroup 6 0x1acc33c861904861094038822f1c42122c353822b1bde3aec1c0835508aa10ac0054071934201c442842bf9c2608c415f854f0d623e6c4f0905b08e2456a15fc9a310d6286c5128a11020a11c41ca85ed1b6219142158401066a002a145c0fd005e103414282991c66384c14582bf05a3153c35d86bd0c9218fc02c42bf929224bc15f85270c12153c4a386b303ca18b45c7428b92fe24e4423894b0a4e04142a78db5151d0a1625e84470292160207ec3dd01fa0a2c14282d1063a3e6c4ee84590f9d0c7637291e510c10b464d58871097e149c8a187e0850b148473486b10d7635ec32482d1063a0a14877431d9cd21aec32486b11af61acc30c831d06d23b6473c87d686d342cc664431d8dca21a48a0885085a339a435e863f04ba0af44d1886b14360414349428b9ef2153c35e863f0d6618b41b4910f130e213c1d78940850b381c2b6845681fb00bc5b8854b07ba00bc19e91b520d6153c35e863f0d66199c316829105e60e242d98da705b603f4168828505161b1428791f285a3152c07e831d12a60b444a0431d863a1b1479e843312d10bce19e841b073e3abc0a88d5e850b0bcc168828485e728341798df51431118e7df84391eed0f760178291062b163c8f542438a9e1ac43598b77062a435471084950916090a1b4cc6f12a50c56504901f133907f61c5858f08420cf42318da706d201140fe8b85021a2df2148c02f04720c541ee802f0a86109418a82910a9e1af431f86b30cf2186435884d50b7a172c17a8ea11bde0cd430e8e21045e122c2cd461d919a3bcc46545cb8c3a22ba2dec3991abe10ac59886c48a870c542de83150522153c35e863f0d7619243598619005e13542e585430c5218748b38eeb11b118a641588331062209c1588f408c3b3bac45845cb8712238a2e0c42b1af90c56290852706290a46148802f0b1e0a9c52545bd8a9e1acc30c84d5120a20ec460916711a90a462a584d50526036c148428590c20a144e3446388360cf46e2850508c50f7626a83dc862b135446a428b862a0a2c0ec83a48b6701f417c8ef886cf46fc1b38ef28aab054471e4543919a39e4465428b9e6a357c26c90ea807f136474c402f800608940bf84d30b7a00fc01784c11fc226d42a185c0805f08940bf8e21044a05fc429899b1fe626b428d85cb136a44c40e9802f1f7a155201fc4d3007e13042d9403f89a616f4112817f1c4218744da9131007e074c145461d844a05fc2e5c23116d516f62698931128618a42de84c10c3a0ac42e545bd8c52134c2de4629a05e136a2fec0470d6e035a271c42b055243a2112c003163a0894271895d0bfa138c58e8225004621dc1e187ea8bfb138c58e822510ee25744d98eed0fd5138e0018b1d044a17f4314866b00461a8c70f868b0d5e02cc27146af844a2c740598a9e8d17089458e868b0d5d1a8e4368a13129a14941188681a2861f6a335c6290cd617f40118225163a15fc4c98a9f09c71494271466b8a4218a4011854f0bfa30bc3354117817e045a335c023044a2c744368a13129a08c42928dff017e1f6a314c0030c5217f43358b1d044a411435186810aa11abe6bc89768d031aec35e86490c7e45bc340468b8d7a18fc35d86490d151a8e8228c2f0aa11a664e68fcf13bd1a2e4c9805913111a064ef805913d119ae34086290bfa19ac3458b1d14b608947468b3913263c9c40f468b963a089434c8c4913991a0658e82250c5217f4822868b0d02154435986b10d761af46bd86490c7e1a8c7f98b3f14ce29e4827805915051a8e822889f10b62244442904f045e0e4445386a709c211bc05c84cc8d33411415785510aea163c35e84d909e218fc7b6468b8bfa135c8178225163a20d447f88bd1f1e242a314cb1d044a21b41ff8003129a3bb43ed45fd800617f434c8d210bfa18a458e82250d321a2c011869f1a7602fc40f469f8046387a345c023044a2c7441a80ff1a421a2a34cc299044a2c7459c8cc71d4a27a2314c225163a17f434c80231a4218a234ccb1d044a3f3449d468b914e0abc2908fbd1fea1672340c9891276149c8218ea51f9610ac1548581132519ae1128b1d205e20d2314ce1f132517f60018b1d044a253443687db017e3bb44d285e1804634ea27ac0ff054d089600184f509a608942fe86290bc1194e6da8efe8c53089405984d30c52149481f83cd149118a611891430fe1178601188630bc221f22fec4d3044a008c4a185e112c513d626984f5044a008c73486bd0c7e443c4a18dfd017e1f4227ac225004613d22f0c54118c22f322b7c0c5049612546f444f59cd21af431f910f10c50f0e05f8d3a810311f4880402f8b0e000c4988081005e08c45b589b4844b15bc26984f509820f0c2f085270bfa08947f48844844b149c52b87490e96089230ec95f2146258a2fec9ff214627ea2f0c9b50b83428c4dc43c38982000c2a585430b820ac42e5822f09aa0f0c115849b034a367c31286190922401a2e5c95b12be3f3c1e689568b8313044fb89fb079a27cc18d8fce8a8726c44da83cd1ad626ba27ac56f09a613542a185c10aaa13d4293854f0d7a18fc81b88448b83235c74689fe89eb13544d8899b118a08ac70f89b909c2161c85184f5136a0e047ac8efe8b7b250c498895b0a4e153c8f286bb0d7a0ac4324863f00b2258a2dbc939127a0f3485189351ad6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c27e903281a7130470f40879f720d047dc8197050e146404384f309ee13142c584970932137c02580d302d606d4894810d07e5034e0698287010e13cc7dc84f70b16131424b84df01c603c40c782932181063e24c8497009613dc2c5855d031e2d341e7840e81c703c4143808709e6131424c849700960b6c7dc84df09ee162c2ae84c709b21b0c0cb80d3021a000c1eb8519225205fc14a80e2821b0a1c04384f3098a3422071c519081e1454215814b0a3e038c09f8e810109038e3b9810d0cee038a086c2fd09ae0972071c0e321ce396c4be859f1331038e30f86210c6a1af42a880e3154903c6143808709e63ee4262810d03361262043cb1d010e05447dc8d6901e10bf64878921120610e4496425d94c229543578a4681e308ac58e8087080e3aac28c8003054e03c212ac79109ae1eaa0acd11f00b903c670d918681df10cc64040e39b3a172a043c477093211dc7dc80870abe159407182fc819f0ad44694087850e09742748fb91faa456428c8f21032e038c26c849705b6033c11180d31f0a066c0e0815901de051c05680f1010e3b1c12a886710ca21c421c886a84ab0aec31b88370b9a095217ec40f052b0e9c0cd425d88ee448a071c40b080a2c741438c0b09de13140ff80d3032e125c16580030896055416d84d90296033c0bf82a70336070409c913b017a032c0718c8c832f0a1c2c784ef098a125c24c8f170096065c20b840b028a3d320cbc443032e062c1d241739d5613c2071c22d1b22097421c8f49224e254a069c5811c76113478b40d18156008c23e9131236a137c85180d1232a12d40b982cf01a6096434740d387320bf401082bf0642032c7e940d18156137c2a5802322620c8c06980d101960a4c071829502e60da2071c51f0156137c8d5802304b2038c8da91311b3212e46c2822b0a1a13ca191c50b236e137c898832106fa12e2055cfad0006137c898854b01560df425c8f83064613cc755911086fb3614115832b09e502ae85182b9079a0e0c7418003236a0cd426f91310a960a4c6a08d5304ba094c11682211fb20da40b98d85045613cc6928fa3064a351c26f8d53079a3a0c2138bd1019623cc14a8c3506621ef40728b7b06fa1c94055436989be44c425c8f8306520da427946938d261ab454f46c5863e0cca0b6c16d0006068a35cc4e10b0e1ae436291830a1239ba362c44d1be6107475482248d733a44270834115320942182c33d21a20c1235bc6cf16fd1abe21986a38e7634421b3c6b30d6219e46bd83668b7702842c985bb03ba0d0c8de400f8b8e17ec1e0837b001e3d52349c6ad1ce50d5e1ab85668d1705240a58f808cd73c441a0462997fe2d4c07c8c1c86fb0dfc1be8d488c3b0cbc5e842818a160a02304c01b002a068a303cce906f633ba2f6c0231b01172e5428a8914fa29ac87e8529204d0b6617d82d9092d16f628b85851b1508fe2168cae832708fc0c9430588ee127419e910885e3410418282f08b6f14a484d45998a4a148c54a458988ee3cd22bac1a30c0e40ea2aac8a71326031454145438d9e3972121c2af0862090c0828b5c897f2a1406288a8897b240c062883888bf3ccc87282db066a3e82223c2a520fd0bbe0828984847b16641774187847a061a17ec0d105fa46da137c2f900f63be20b7c23d036205bc75a826e8503144c140423b9c16034406585f5047510e66b08d108833041420c9162830f061c3c443dd8aaa357a1e4c54103210ba686384e70be10a2e0ec82be83270e8c701404d80f2064c03282fd01a20132142c23d03620a0212cc38904b2002c1158ef121ca131c27942598712096212fc33b05d203b212cc00b090609642c7825f0982301c1138fd509b23c2c21586771eea24ac80c858884bf0964001800b0a960a4c0ad8c9884b3000c2a5848304b20a2c260822707c22dc4149825f08fa44c426f82851d52361419481cc84bf114415c825f079234fa145c2590006152c11c83e116e23a842a9829308a20cd435986b11aa219e433784d50516411c75184ad119909662a5825900060fcc005854b090608e426083cd177e0f7412f906b0aa21af431f86b11af61acc30c8a730576088c27984d90aea3dd4411909d132d0f7626089a722ee253a12cc54b00060a4c241823904b10ebe214807b1f190da675581cc863b0cec01042d189aa1e7a15fc41d2192399a148c33b05d211fc842428b92221e9449188d51b52246a124c49304910a1622f84cc8487041475f40fd9b0210e4362400b800603f412191770015090e00584c1048600bc11c802f0982120c142838905220cf415f828b05a2137c1e684f307063fa2168c54b04be27b44ec8b691ee50a2e74183eb05150afe4d389a11d060f3408289a30c12267a148c4c1236a3a84145cff313850a16428886110ba137c23e8e831e6a216470b885681fb00bc11c802f0016130412180fd09060a14260838905160a4415f84df226213cc0e982231cc10afe2a5825f132e260c5b4898a8523254c4a58b6512910a2e26091ab1d0613644cb896d129d0a16260833d071246d44cb84ad129d090e49e8e830b6d03f641f883d109608e41e682ab1d06213c4218fcf108d01c60e991d6801700bc07e8291050a0a64145800b005e10347198e1309c2161c16882be801700bc2068285053238cc70984e10b0e0afc2a786bb0c92) (ReplayFast.packedGroup 6 0x34042d285a70bb238dc03a8e9b068633ac1658f0f03420da405191a3020d04c6006813116ce0ca4674800306e2036c088812b178600c403bc35100ed04c601b804f013e39fc2d285c7029633bc0a3814502920dcc6128c5319ca17e4159865680c31fac3f784c10fd900360308ced07522c041dc83b5076e339c1f08131068605a45b3832919d233c40f9800d1a9a0db409981c90d7e386a099c3a900c233b41da83b919ce0f84098834302d22d9c1948cf119d207cc686908b0b0e05c409941f3858a193471486010cc206b63318cc10386338c0508b8682d300dc580809f005639fc2d385af0c02183470a82e105ce33a416182c719d633c40088683092633cc66084af0962334a098c1310772339c0308ced006e0f841a787e482630184676803707de04c43f785250aa21acc30c803707de1fbc1dc8ce7017a33c400180230f5638ec3df82490fd504c61dc834f19cd018603083b5076e0f847488133226a303a030c3b919ce04c41d4803716020cc41db83e1064a0fbc5b38e3b19e233a41628061198205a41a08f5d00c605c479d84e1108a35340ff86b9007505c601b84ab184a0f04677815719ca09fc129416986622d9c01b83a90772339c678832519d20b140308cc11c760f841db83b505ae007c19f81330006460c0f98574826700dc228909719dd04c61a183a9006e0cc41dc8b6719ce00ac63b832519d2385430185af1a0201745e1809d0406338a031c8051f3e201a028c5a70c02385201bc0511786018c5b3803719da31dc0a5814719de3094192832b19d2181c67383c1062504861988b6680a331dc090812b180a018c028412180c62d9c027803719da0d846738c77028a052c0a4814718a633bc6728c2500d203e4602820316b2338c1a18359013a084c67582c706f23a545ad40638aca00de0988121006e31dc0a4814704fe04cc0318e2d07e20fac6398003080a036c602413398ee051c6128121006e2d9c07c8469180a2d6470e8f5307d6036a098c12102ba31da090c03718ee04ac602805103ee33a402a803718ee04ac60281ad184a0cbc67382c500720484629806906e2029c009803519e204c4099811121a605246778ce50782343432686510bb618042ca8171020e0a5c33182e308e608d436083f702d2099427f41f7865200dc63b81fb180a38740ee8b670642339c015809f009e052c6778373028a05246298ce500d207dc67182130b2507de0fb821904e507ee63b805196ce03e40f74037806e339c1908bc318ee0514629814b19de33a40d68c250782083c675814919ca014404d806719e207ec6728c53098e157a16fc32f19cd083e1a4833683f733cc6a6843c835b051c63b40778136488403a4037978600dc5b38351013631dc0fd8e89035900f630184e8806f2f0c01b803d198201dc67841ef828e309201bccf1006e2f0c0e18cc100ef0d4403b86470cc60b1423a407786a200c404d85b503de01da01bc003178631dc67181c9006e0514629403786a2026c63b8037070a07ee1b9816d829633ba01bc3510062026c330865f0c8e38dc36380770222044c0ee81e1180a337c06d816d0752120c173401399e20d0c04281dd006e070c75880131982337c16e82df02c617ba01bcce3039216ec0fd820e8027070c7588cc119be00dc2498163002515961988cec8abf0a5c66f451183ee076a286c00301b50c4e16291ff062513a62d78cdc897f131c67944b986a242943634475865233a2203c33d1e6a143c2038e3c828305040e98fc6887f000c4b54439855612d2145c3a521ea0082106c10b074e38f203cc2a5041a081403c828a881705fc58e440788524742187c393018a3eda178cb9b061e38ea01dc2f1097200ec21c841d156a109c54283931462102c5668003132a0bc420389eb055612d452e84d3158e0a642708aa11ac610b45c98764887328c42058acd00062654178803b080e27ac15584b514ba0a9479c8438807728c420389eb0556000c4ca88a9087e2b0423a82bd0206041431c863d156a18643248e65007612fa21fc43f05e112f611181d31bad12d625a80bd1cca185c30c8e450c723c8c68144b5885201fc15287870281101e20382a908162b342a082f1146210fc2c384e1158237742bd440788161dfc56642f19252101c4948a7b08162b34178801b03b6096a205c4b5081505de21a8176896b12d472d8619097912d651882af096a340c31684bd8c7212f225cc43f158112d60bf81d303ce24a425a8a5d09a612e225ac241041612d225ed10f146112e67408ac6896b28c415784b5132910fe25c843f14620abc2708acc897310fc154858f14620aac15789eb0afa2b3221fc4b90b1e10fc21184c3241633fc4ca8ac704562a148708e650c2e391468181d31de2478221fc4b9087e2a1225cc51b0006265426184b8887f22a40018995018a452c30b861f1c8a18d48b18103020a2ad421f8df5154112e651884b591523c9c410444d860238ea21cc4d3158d102e0018994880f135456344059e0e096466543d3905a096459c43cf8a6214a44f7409588660254688437d88160d0205dc50f0a2202ea1b4c3b920910c8e3da82fd89a61eaa14ac3d315c5099e00b91ac84bb12f445f419b9d5212620cbc17f1729063e0788e8682d714b413390d91ba90436061878b01c7186433380e281e3199c30c856e81c7)) (q (ReplayFast.packedGroup 6 0x35ec11c816880c700bc687802300c644c406881d30f9248343ed4063805e343c011815f07c20fbc7828e1300c605cc2a886b11af605a483e82390d7105ce017802309820964810402f9a1e00bc1f0880302be154c3588d7b0fb605cc5bf881e82e702cc017815f07c2154c68786b10d761af440187c90fb635ec324863f209e016440f41699a56207a017c15f07c205a412c802f0aa61ac46bd84d302e31f943e887bf209e1fc483e879682d3057c2a986b30cf205a40b880b3033105c61f08ea1066a0cf405988091ade20420b4c15f0aa60f840b48ea116e20cd40b887d51c2e1ffa0b8c6b11af61acc33c8d6f16fe1f5a0b4c15f0aa61ac46bd83e109a61f945bf87d082bf0fac1f088011af21acc33c815f1a1e204c28d8169084a3a841c48335067a0b4440588011ada425c0fa8f3a82d30fac687914f1025057e1f58d0f1026453c1f583e11002143c240847f05ea3d9405e8f7f22f2036208fc00301b3026c06c80b98f5605c458e819504a9026e3dd811f02be02e43da8133013605ca05cc09b02e605a405c87b882bf047c3dd815f064604cc1f4817282bf1eac3dc81690f6a2c7426b815e823f0fbc3dc81691a1e1ed204dc09b07c21eb204dc3e90f7205a43da81330f66146429087a90aa2026c23b8e3b023e1acc35887b702b20b6c17687b10cce188c1d5912909fa1e9c1498d9f12da0c846a541738f5a1ecc2b487af0d2a0e440b9858b031a1ed485482dd0f56335426c86a2831b1ebc80686671ca636720b9c7af0f7205a43da8e531e7905c626987b482d305a43dd80d905f905a63d482af1c0e13040b4416d9df20e6470581131c7905a604d87b682bf06543c84159a24212620a0c5291e5104ce23b86e10d5611dc0998497071a021c78b8149082e055c7a6413388ee2c7475584d0826305cc8c3412f925a0abc472412d800624d2095d16d08b502660828457023216c421782bd05820ab40f6809882430c145b740fd855e03f208fc39306cd044e02080af0246035a05cc0b9202e1e9a06cc0b301b2470c3dc40d984b21ed42708589018f089c7488d8d1c7502e61c5842101721eec34590f081730f9c3d785331812088c60384d9005a1ea2052c2b722ad026e3d48fad0f4e02e4898408389ee070c24b908b05a61b1203ac3931d71016e4bb838f05b6016c53a898880bb40a4541404988520a9403f81410415006600f8019034500de502804900ea00dc441805d000625a43fa815d01b602fc601407784563b7201bc03714ca0fa40244037806e162c024403780920ef401b88fd054a000c4b4822f0a2e1fd4072807714fe0ac46d98f2114c5017602e8a7f00ef470c024405d940a012402e8075a02e26fa02ec05d000625a401b88fd0cb612447408a7880bb012401b8dcb11f901260248a79006e3a0447e404994fa00e412c84d31471011615785ec807329f4502869f016629fa01bc4d514f211dc26b86e1147100b61588f28804f05340aa9087081d0096151860a801f148c1e7400d804a2d9c006800f19d600dc192832119da009c67340258652003663b814719d231dc612800d078205b2006c025001e33ac67482c906ee00b4612800d180a00dc88e402d8cb21722013ce7f013e16bc306905c804b00346028c25014a003c6758ce906ee31dc01b802519ce01240b64025984a00941958cec804b0d0c0078ceb18ee0d241a28bc319ce011421d8f610222314c0068c05014a31dc0078ceb004a17242ed810707f205b2012c00d180a02946748c77006e0092009d13508a1003e63b8013064a33a40078ce7001a301401b814b028a051c677860718a630941e080a7004e3d52009c00f19ce00dc676801316ce013c04f8e7f0b4a052c0a2814919de314c67283730cae088425f8218804b3d540b64013801e339c1948ce919e2004c03a80250b8e00dc0a3814b184a3d546774025858a190c32e81ac802700945e18039065233a41b8800f19ce0b1402a800d180a0d0c7b08c5300d2029c0094025801a003c602814518a6044c016833116ce00dc34681dd004901267aa83c1004f174432a8d28801f003401b802717860c84674832b19da026c63b832f16ce05642d28147184a003c0b6402785960034602803706ba01140418111065e2d9c013832b19da027c02e85a70b8a01dc18483a90092031a03bc04506ba020c78c841d06ba3adc0c681af008a020c78c90c9021600340a5861080eb00346028049814a029c612814d18a500b6024847519da0034602802d06e201d403b8ce680eb0cbc024cced001a3014016803716ce0d4c0244025801a3014629811316ce009c02780a700d200dc6738e2719da0c9467482c50d1a34042d2859102be07540ed8cde801b00341f5850d160200340128bc3008201d40128bc3001a04d458086f880eb130c042402598ee036403a8ce70222003408f8c5303de119c5b38ced004a00dc0248d0106860d242d28ceb0bb2468c8d340d985be01d603a809b012e0484676407582220034229807506620ca46768ce906e212e203ac111006e2d9c7138ced08ce31da024cd01012e173a006c049001a2c0463b812f025a0cc42764049809231da006c00d0a190126676800d006e04c46738049065e0c845b38ce900ea052c06c8d8f19de028c61283c10b563d5203acced16ce027c01b81110256047c5e18c53004a) (ReplayFast.packedGroup 6 0xb2c03384c7201e09b429c853b0a6e0ae430280111ae20a34149814d05a50a3616b900f088e0b2c034806d00ce2ed45dc8bb105c215b41f1873f0ed21d5415585b10e5a19fc3198baf1ee20a3438f426d898e09b4152907a85a70b9c171426d85ae403c22382cb0a2e3664335826d029a053c15982e305ce0bf4169873685fb0b1c343845505db0e0480042e785a2019c1708be707822ea2171c06717be2f6c5d183c10eb21d7c218875684db0b5c8078447059601a40338bb517720fa41708bb104da2eba170c56d05a21db4216876885af111c165806900ce01ac0a8815717662eb42638dbd07d21142169c2af0ed90b4639982af0ebd0b2e15285170596161479082cb0b0a000c03f82d119f20b5c16982df89a61d0a169c06900da0b4c2d842d789a61d02169c1a709a61c32168c2cb0b0a000c034806d1d021d8c38b8f710c6233e432285b10ea10b2e152907f0b1633e403f806900da0b2c3b4874b0eaa16c433f84d30c661dd47b884b70e3d0b2e152907f0b1633e403f82c9058e1a1c73c874309a63a043b142c980d201b403587370ec200dc7dd8e62858f01a40358e45058e1cd47318768858f39146db806900da01ac64f8400858718cc2a142b3829a366428b85391e8e19aa14cc4d30e5d0a4e5e28beb09522f9213fc70104fb14b4879427389aa04cc36f40eb81d6179c6d5866904e603147bd427381b23b9c38840eb80d2019c38c80ea82373dc408d421b834e16c210bce191ee1069e33f86331ee105960618cb68237000c38d40eb8236030406c40a9873a0e641cd81d9009a0082030c0a900c20594075905f20c21acc12c84d313e2266c1c8859f09122e320b8c0031289059603080a920c21ac46bd80eb04b2002c26a84d313ee235c4cd8d2b20fa27fa075c0a900c2034612c80cd89a627ca038c003128d018626980710152096403084c101d63bfc35886231af61acc26084710a46002c088825909aa033446289b119f22dfc2c389b8819b18b41558d73151e45545c680cd042e0e542ef91a680c302a412c806101a203ae7cd89ae81a30184292854f0d6235ec03880a904b2002c06889b514a63d3c0b8406180e202a412c800b0906152c07580d1136a3d3c03040eb81a22912038c0a904b201c426084d302ca28dc52289af0006428c4ab80eb149105966bc86b30cce186412c848f0922367472d800312a901c626980030152096426a85530d661ac435d86bd0c46192431f8165043604848338931034e4834038895e843702a410d82590aa61acc33389ad135e366c6ce421b8aa61acc35886230d76192435e863f04e6002c152862d0c32086a139c25909aa23bc4628527241a069c342915482cb09642a986b30d7a18fc26a86b11af6059400582a5070618b430c825904e60c6c8a242739372258c10dd0bf200d059647b88ef118a413c47540a989a60a6412c84d504e627fc4fb899b07c227c46f386b11af60c6c8a080a90006250a054cde70d62188c359862d001604440758d03170234ec6c0906d02ca086c245848501521372139c2730532096426a83cd20d6331c4dc8a5f1dfe1acc35886bb0d7a188c324863f034f18b415591551ae604ac0d382ba84e70a6412c8a57079a09644d882b104fa294a132c42901da0db403d831c84b7185437342559cca0362124ce65024108d62698ab083b3007c24081d904530d04268422795962af43ae8ab08443332c5fa420f841e064c2a383a301e605447cb421980462bda107c3b90a19082e0af820395ba159a0ffc91f157507ee45580c5150d07e60a488a28097012c22741f78b163f9a0fac58b1b1507ce001829283df3a0488541ed8046154a0b4cdab02d10756292854d0d76192471f41c98c6a427a0d7c0c109f506b62928fd881d7130407541a38a5a15220cccec509fa19d20c6c0231cd104c60988b1c82e704149008e6280eb199c33c8074824304844c5818d02e606644c68d05004604844c5818d033226344a58e1f131d066626f8cd482e70634090898b09be05cc13d898904b22dcc4c6418d92b606340b9408387d2020c5b64121824206640119017131906660b98e8d131e252c0cc89390a6247da0cccd35129624e44c785310242128c15885a282430664090898d131e14a44a582292289066609083ef01b20fa44ba8173131e252c01b839103320a9483f8b510cea405c49c419981b205740cc4121a38604820ccc03701b6165c601412182e604844ad818d89a63a044c44121931a05cc090913f131202cc12c4121931a05cc0c6898908ee138412d8121033207d426581f91b1a12720c6c0b3001505ce0c6898d238606344c690171272263c4a5818d131a22ec85c84d919aa05ca0d0c4df0a6e162c7fe921c824304845c582db060225d42cf8036833314642c384e104b63ce46b1835706b6095c755849c831b063445d84d51312096c7548b1c831b22ec0cc818d1c75066626a8988831b22ec0b982db131e1484180818d1bf243fa0c6c33d22162c720b9c4d712b505a67f68b1c8107162c17b8fb30712020a0afcccb00163c1a031c0bf114100be01783ef00c600bc1f7815f1f0e20720afc3ef005e000c1f0880707d6205c26987ef05ea3a840b683350e8a203a031c7a309aa343c40e402f82be0f8401780231a1e018c0058803208a1f2400180d91fc215440bf86b1044a))) (q (q (ReplayFast.packedGroup 6 0x85a036c57f00cf007c033840b0e720184001840b0e7201b400f40d5880e0cf42738ee080db3eb43028653042d019e03686b300061c2c00f8fe100cd01b63168003042d019e2a980230e41007e08b806d003e019c00186fe80cf007c03686d3003e01b408680d500d2019c05f81150bce36ac76c90170e01007e001810d01aa007c06c8615202e179c36a8dab09aa401c20586de803f03ac00180d5003e046c090825b0b1617ac2f486910c7a3fea08dc10d00d2019c05f81150bce17a46d5863d049607ac16040eb84e603ac08680d500d2019c05f84d5022a179c6d58ed9202e04cc39340eb8006043406a83e701d60fb438741199bc639c2086c01f021a1ba480b80d4821b007c00186e700da1b8c034806b021a07ac7c8410d803e01b437180030dce08bc033806b03e205fc0c18b1d0ded01b606a801f00da04940018119021a0f8c08d86f30dea1b9c37881a71add046e06a810d07c6000c092811b1fba185208dc06900da019c38981270e2104360018125003e01a40368067021a1c4c373817302f1043608c80d50236161429a8125029e04343a784590db104367ed87610e6a043436d414f824a007c034806d0de6086c377411981aa0fb406a806900da04642f18db71c8a053c2d88401072a0f9c3a6414f800604947b887128233000c092801f00d2019c08c86f30e261c643a74119803e01a4033811900061b9c37781650da1046e092801f00d201b4033811b0ed21bf40a7875502e70e4c6aa414f81aa046c00f86fd024a1da4034806d00ce0f8c3af8127872a355208dc127024a0354034806d029e1d840b980370236178c6db840307c61d6208dc615023505ce1d482c8829f3a0408d8125029e1cd43b1817305421c4c1578f270db505ce09280d50f020b7a0a7c0d50b1a046c28b806d00d605ec128814f09a61d6c07f8567083e1d441c9817284a301a4036839500ce355210bcf710e1505ee03480671b7e0354034806d0b62100c0bd80ff07da1d320bdc0d50b1a145c2b38781083e1d0208dc11b01aa049400f86f300d201b42d884030dde0f8c3784127824a007c034806d024e1bf43798cb9023719fc319811a824f049430a82c70bc5049600f8125022e049c37e80030dce3dc431684410dea03542c285350f15049e09280d5024e05ec10b83ed0ed9085e00184410242085c2208003024202fc36e417b824e01a4033817b000611040908fdf006d05ee092806900ce1d540bd86310bd21c64094417b824a3dc40944127824a0354034806b0c2a178c7228f71053a0aa4093417980061c3a093c1270253000c38f41278c2a17ac348917d1f01045e00f80690dd6000c08b4125803e04a43758125024e035428b806900ce162c8ac8dc50e621cbc2698739163a067c7ef870a829f134c39c412980d201ac094811b026b18b431c910e824f007c15080ff024e04d408d86f10c661ada09ac06900d604a630a85e31c8a398a093c01f00d21bac08bc70b1ee218c42f481170dad049606a801f00d2019c09286eb0e6e163420b83190e163dc431885e90e320fb4398412580d201ac1578e63024e04940018120824b18c42f48dbb0249049e00f81270dea04cc0fe86f709a61bb2093cf270dba0fc406a4125803e096a08dc01f00d201ac73186ea81ab007c37d86150bc6391408d401f803e1cf4001871b024a1c14034806b1ee23e44316817f0c723cfc3a384d301a9049600f806900d6000c38d8f9102fe060c06acb1d0ee1007e1f8801e8177030c7f7407b818600da00fc07b003e0a3c034806d00ce2f640928c6280f701ec00f80bb0572145c034806d00ce035439682ab18ca2f7409381291cf5035603d801f01760ae4034806d00ce0abc632812517b902ee034806d0e7e1cdc39082b51caa18c431986450d9e32e46ea8d2b0e6a10ac8678732803f01a400f842b0176405c06a87211caa1a7469340d58006405c05d801f085601a403580d504fa1c2206ac0d5003e10ac05d9017026a01a403590f31f2214a4296817f030618147a18726826b01a4035827e817701ec00f8151202e1cfc28b806900ce0ae439682ab1762162c6088c4a803f01ac00f81350176019c0928bce826b007c09a91310c0904d61f4801f017601ec24f8011026a04960948124826b019c0358875026a053c5e4413580ce01ac16883c1029a2e82092c1271d09007e05d812501aa076c00f810907120d02092c4c7200102ee05d84c7017603546c2806900ce40040ed8017034218140428bab1772128c5db408586b2021205dc58b19a2145c034806b1822311a03dcf1b0a6a2f3409280d502f205ec2bc806b00d2317403d84cd00d201ac23e86050022315c2508c5a80f705ec66885850a2e11242668251090210a42b3807b05aa04d41e880ba82f7131c8e0417982a20a4a092c5850a2e049413680d5243201b4034806b18b203540ed817b02f2361462a84e50c0a14d428b806900da0a5463384a518d909b609381290acd04965d9812502a23e02092c14f1765035616582d704da2ecc14983e90596019c036826d1766053c5ee8447029a2e9c16b8be905a20f045f18bb300ce01b41528e850652049484b80d5166509b616b8447059609b4668828d0527053c7c0428d854a3344033806b029e2f2483d806b00ce33440a68ba1179e3664159887507820b42136c2d7088e) (ReplayFast.packedGroup 6 0xa1c27b418d8572021c885417b89b2359a0bcc5871cdd05c60f690c2807f14a401f8fb482d3396c090416580461a5c0908431008a252204cc1ed0d7a18fc35d86490d6619e433386190bca010c8738e5b0242254c427871d01323d7a024c04915363a040b2404982d220140b8803b03da1acc30c8a15000625e40b28e5b1cca05fc05e80bf1126012482b41738426045a0b8d01702d3415c0b48aa302e2018401d8a15000625e44e781650b7a224c1558f27100905c60b48aa302e2002c8e1803a82e305a4551816502e605c452241738b7a096401d4169939e2854001897902ca05a40b98a450872224c826880482e705c454a4169939e415c0b491af142905a650a82b108c645045464165921a05cc0b48805121a000c4bc8a15202e05944e7417389aa2a6a0b4c03b000605a44bc417189a604cc54d4165845e05c41228247201242740bf80bd153629a4711816482e3186431c916e82d305a44e781ed0d6618648c88b1c82d3102c7f0416589ae291203bc169140e01dc0b28171141602cc0304171a38601da0b4c08900ef01dc46c901d08ee125c17b84d713e101de03b817f02d20654503407782ca00dc5068077086628042188a0302e2282c1798bbf044901de0b8822b141601dc5048a0d0a52059401b86771b4a13641c084f282e301dc5048a0d0a52059401b817302e207dc6438b7282e3000c80b899d02e205fc4a288d903062c745034173941a059401b843307d228020b8c165006e28341f48a010b162514597900c82d305940b480611416134c4f884d511b2162c8f5416982d2405c505416983da1acc30c8e5b02e105968178133203901de0b28133140e406c0b2858f00ed05960d091b509be282c0b28a071dee4494279835504f6184a0b2cfad00c1053e00189708273105455f4131832a240c26b8b9b147904a60ca890309ae28f2092c1250bed002600485be824f002410a41258012165208dc0091c55045e0048592822b0e442198ebc821b0b0c6814105a386010a063c04301ee031c8e18ab104721ad207bc2391d1a1ae2071c4d313e902de0018958809301246f18f3e8087000c4c3801d15720fbc1f48a7715223b2c408401d808602dc559801d1236135c5cd8a50816f007426a891a803b00740118e81156602168178060803b00747408ab2803b038c2a58a21003a29dc0bf80b70456021205bc0b7005d02166e9808481c73b542a940b7913a02fc77685e113b902d606180e2803b2ae400e808589a6294200ec3a90a960214001801c810b002404284d512362ab403f82590046154c61984f90d7619241a1876708b6115c7868e7d01420dcc34d40858b1e13548f5891a8087000c4c3401d94ee22744c380c51f622ae200ac01d021a0414275837906f6077408b8325098e00545848b0d024a077c0218afc802b0dec1bc8117064a046c042827104ee131c2628127002a14541e5814d028e02d4232828f07e60ecc2738566816b077402b8003054e02d409c8043039502d600183b51d26072a042c37b06f2045c192811b098e13140938015022a03da00ac1dd002a02d405b8085024a1452093c55704f207ca092cad716120784586411b898e348c0ee8d07165a077c0218cce822f0c940a38caa820b0dfc1bd810d020a051c658410d86f60dfc0868105187d043600e842b023600741bd8105022e13ac6164105864a007600e837306fe31141bc8c41020a051460e41059826131c6158c1d052e30e200ec37b06e60434092837906e6023c1ea8321003a353c6a282cf002200ac17f849f020a003200ec37306f20072092c37306fe051c65e411b864a2e4208bc117098e309a08bc1dd03c2077c5d28c230087010c042411587d207ca086c1471959041602f85a50c9638bc2638d0a803b137c1ea8011063e2c9400e8bed1a350196032861c81d7332c011815e812335442528d4881172b2c2208abc80d31f7c03487ef059a11dc03487ef09ae3e143d14069973601a2044c4e10b0e04c2034c81d0112209427080691dca34b2034c069101e1e34082800301b202940db8e0c811301a4407800301b20224704878c81130abc40e800301b212d46964069805e000c06c8069104a1fec0448ed11a66201a044c08b103a000c6658089227e01a44b3882481131fbc0448069104a022c40e85870741022e8f68069081a2092036c23122b63b8c30b84951cb501ae05e804880d301a43d1806b229a10748208673002a007408583a7051638f414f808680d701a43d1806b229a000c06c8b830d9e04cc1838817208211e45bf8bd723ea121c0108807017a040c0c987cc80d7000c03680d880d30abc00180d900d201ac036cccb17ad01ae00180d9096a1fbc2698e81103901a65c186cf00d2205c5bf83e1100d01a60fe81332291019e06d815d0441007e03a845f0d1230da004c01f00da1acc0f6810d00ce01ac0348e61044600244228128801301ac03380691ae618bc6d5801f1cc201b435985270c4a45540458009012203ac77f9009064d03ae035806700d235cc31781691cc2088c422877480d3000c384806b00d23e440bf8b1d01d61c9c2698722821b007c0368e7681d7007c12c872680db000c036862d00ce01a40358e63151e0a7438f870905521dfa036c62d1ee1019e00f806702661ce40368259053101b6001801f00da1cfc0c686b30c5a)) (q (ReplayFast.packedGroup 6 0x29680b80a1800602844a48869143e0294057802307861f5a052c003129202240218b1d02fe2e02050c0a11556225c0018121014a343c063869f015d02967f980368143000c05089850162000c04480431c3e068c0118936814308c4050817f1cb6187c30c86490c720294887911900860aa415589db22fa43a2052ce5b0c421af40f680af01122e0402140a1814a396c31086bd014207b458e80ae8143029472d86190c7208c4887911900860aa415580a11799029606e889b01ea2ac40c1891901d608ac02184e104ae02941c089db0556376207ac89b01d6022402140eb855e3c9c03440dd844a2db4058c0af03da1af431f86bb0c9230bc22b82bd09c6010a057c02d0016275a050c54113b5027e05a8688812702fc061888080e738fc68f8688809f020c545402d805a09840058003129a08bc43685270d0100b60148239005208942708179108a14248914029800600a43598d7680533f2c130800b1326229c30c8dc71db200bc2aa401b8006264a00bc527202202c40164015871212b2006c01502820aec251800c802b14842a582230b460694251849b02fe3ed2006c63b0c4e41b2004c0a108b5001e00480070ab610da004c00d02ae0022006c0150a06140400b84bb000e145c0068b1b1606073c58f84a50076008c0f9400d8052002422580070d56141c00b800900363d44006401b83ca00a200bc5030036005c8518d712305005e00d8017071a00240ab845d0125003628c85170019006e00b81b31dd200240a580070ab613c426c8389071a0e0421582190a2e146400d84550d0e35ec1ba8d148037146428b8d5a802b0c9400b40098036005c28b851b064a002400a8f63173900560a38af48013001c19583250a2e146c5ce83bd1ec603840a98009028e2baa004c01506f6002458c8d291bee07a2004c37b013a084c0044015813a013c5908b1b03d2084c7258073002a046a014c0170a2e146c5ce401b802e145c28d8b9d0036005c1928f628037051c5674017a3e2001e28c85170a36147400b8af7000e036c0758ada800f005c06e81c7159e005c06e80f515ee07040dd80070ac2158c28b851b0a3a2b9457380f907e602bc844813f003600a404f838d15e500a6014851703e609842d4851115d102be00385170a360fcc28e8fc50ac2156c057812306d22b541c38aef09260d2c578837d071a11b207cc5610ac62b6c09e80f9029a2b7a07acaf70a2e01a4011845c81bb2bb400bc0f5000e158428085070ab614140a4814b028e05140fc8283162a103c00b815b01b903d60dd851703e61404283814702920a2206ec5190a2e0062049c5190a2e0034587401994de018434940178ac214642b1855b0a2e146c28e80db0415001e1e68006801b20b40308b38800f006400b81c3038e2bec0068b1706520cc458880071625006600b85010a0e145c00c803b00d2024c0bf81cd08ba037407a828902922bda06ec0170a2e006401d8069012605fc0e6845d01ba140428380f50512052457340dd802e145c00c803b00d2024c0bf81cd08ba03d428b80190076128c00b8069012605fc0e6845d0a02141c14480dd02ae3d8a06ec0170a0e140428b8019007601a4049817f039a117414480dd02922be206ec0170a0e140428b8019007601a4049817f039a11741448d210ac2146428284eb02ae052414f8f4d0642089c2498aee812708ac280850701ba024c22e81c101ea0a240a48ae48127158428c85630ab6146c28e81cd15a2003430484a51d262c4491182028033005c049851b01ee145c11585610a32140c2b1855b0a3a037401181f3039a00643048e930406057c7548bbf1e5e060411440dd95fe070458b4093802e05fc0e6845d00462c14130822b077a024c2758b29043e3d2c2ff8655064a0c5c591409382c22b4c28d80f70a3230f459384d9013e306c2d285af0c9618340d48e0f012636041c2834303a1005e0dd81bd0ac214642b1855b0a2e146c28e8ad1039606d400b801b01ba080c0af81df15c203e407b82b904a62c3a0efc5610ac616b20e5c1bb01ea141c721814915d906061e98b0e804b0674012401f8862007a0bbc43107263af2069c1ed0d6235ec35986190046396c7988fbd008a034c0c08176836f0e4c2188cc481d30b6c0744131a086048207bc24d09c246ac07b41298846362207bc0f70262072c09485350a8226dc269808913cd04a629a81b70a1228f42698a81025212620dbc53503be06dc6f2806883bf14fc29a8a470112476a098c1b70a6a14f401d85410a7e147c2849035047204c453589d1045e077c771847101122a720efca4705b60b7424b8a9c826308e429a853f206a150409889c513c6276c4db81df075619946db81e11add077e16d82dd1c76279a098c2390a6a04c435a851f0a6a14f401d81b70a7e40d40ef813108e208bc21686a503c30cd474841318a6a14240f08a81026212620f0c569018e077c0db8535085a36bc03441df836e08e429a853f206a14f401d851f006e29540ef847101122af20efc22f1dc60b6c16e8e3b1579072e284850b1e6a15dc6af41b78a6a000c0db8089132106de00185351d1a42d20d3c22302fe01e2031c063024102e649d898112ee36a405c413b83360bc2041c0832386405c15c4083834e020c0e08b1c8123024400640838106021c2c5813b0a1207bc24c41a78b16) (ReplayFast.packedGroup 6 0x35d40d8828519f60714263817c8003000c17a83eb02da0fbc01a803b000200c41f0826102ba00f40158a6f0a82013a01ec3e101661142015c00300560ca40df8caf197e129463e402b85ea32a421283e107520d0c5aa802b007a044c0208c4f1b2e02dc6578c1f058a385432186030b8e19042d78f1503560c4465d833906b232d201ecca900560d0c1b58bc1002233740288cae806b001c001800104ce08f41f083ef04c2127c23e85451a0a06cc7e1893307d611445378047008205745aa8c7d18ea2f0404b81748003003400183e1084a0bd41f7806907d60eec0ae838f00020c9405b8d0506ca1144537833518022c1c031400187de00c401a842505ea0eec287800307c20fac0ae800d00d23fc40008b4f17f60e5c031803d02aa08fa01ac42505ea0eec2898331038a06fc03286a9069a38b2000c3ef0076109417a83bb0a160e3c00183e107d600c40ae800d00d20ea40008063007a02c43a2400180d20d0c5fc8035058a0d0c59a802b1c2a190c30186410b5e337402f81ab0002023c314833906b22ff201ac00d00d20984070827504ee05340aa803518022fbc5fb83f914de2ff42c18297098e2fca01ac2c500aa018c01a8e150c86190401e842d0a5e0c448298ca318fa0ce4053821d024a129c0b386a4807b25ec05f889480630034001842505ea0fbc03483a9068600c41f583bb02ba142c1408c8f17ea0a140d98063006a019405b8cfd1922055470a8c970c8610bc21685fb1a5100c6003800d07de000c1f0842505ea08f403483a9068602f41f583b502ba323c018806f00820f5c06b8081014602b405b8c91007a015c198836502020cd42e985e50c3219e408e904b049102de17a842507c20c94769403d969200ac60a82611c2a190c2e386c1192e11440ab8541050500c617a8c8f07520d0c3548bbb06620c940188b49192200f470a40b1866a3a82057c9711f92222a050c41b001901ce00384c2809f13847ad401d809e00743e48fcb0fb5007607b801d0d7a18fc03980771dd62702039c0f7003a02d4359404f81ee27a440f8d17150500766f3877a801b00341f4801c80870e440e48f1e803b00341f88003003a1f5c063801d0086013c2198a1a809f00745074043803a283c00e800d1436252402183ef00ed010e6f58f1e803b0074021800d0006020c4c0401d800e003400e804f0b16362c02180b6809f010c26a80031171010e03984d5014202bc22980c7001a010c11782b1018a3b141f1804e8087010c07140af8162037400683ed015e0032058c0dd0086003407a8083016203ac53840f58086031c06289d481d7003405080c301ba0f9c764804e81c702c400640dd89aa01ce03983e9001901ce0218072814b08bc158911880e7007406e80f501c6109c05282a500e6031c07c89c915163fbc05e80ea81f303d423d80c681eb0374063800d008627541f780c481d7134c520807f0285038e06380a1018a26f46f089c8814b037406380a1122602944838de111f60fbc00640a5818e00341f190170149037600680dd01c60f9c48340e3818e037402188cb056208bc00680a11b860fb431288f111f50376003800d0b1a04a400e40a1801a0414071879d0142135c3f340a181c61e7400680dd0f0202840c1876f04460e2c36140a18142003206ec0dd008620343e2847720a20312071c01d001a038c2138c8881c7003400e90d7018e031402187c481bb001c006801d09aa134c3ce81f50fcd031606282b1001a0af431b8d7b1f7e13641768dd8818b0ac401b880b0c364272057c083154d029646588fb01761e72039c0830019010e80b800d818e010c057800d03ba01cc0628a1d1f96275a006c0dd018a038c0068e810149038e0628e811439037606280731229003615780430a42007400690cd1f7a167406dc17f0979003605780c5001a3a044eb400d815e036c06e8043055e08c400640dd818a245c7408aae81b708c489881d3026a438a062c007015e010c12c8483003a018426183b0815f010c01180af018a387c46e40c5808607b4057807309aa30bc50e40af9d02031400180ae818b007402181ed0d66186473280bd0ed6010c34f80e3143902be02180231c3e2522052c0031301024e0f391ba8087010c52782351d02010c595407388ee04ea021c04317362ac2021c043143e0abc00e84d5123212d400189848087010c00e8ee500862464044913c803b0074049806900e60286041880c80e713540498073205e1e7200ec0a1001607b435e807301261f5c5c1857f003902860398133101a024e03983eb0126029403980a1012601cc00181331301024e04980a5018e1a7c0054093814a000c039894910d2024c0578a1d03da1acc07883eb00ed02c604189d6814b02941f88072814b031c001889b143e261405f8bd6814304cc8148a70812704cc039c003014202c403981212386010c052893722e60fa44b940738142405c05091c3016202840218073112e215c3c2822f05623fbc762809307c62232039c04301b6028406e89d50f8a01cc4e483e3137a03c431c80c480e702fc03940dd808602c40508003209a3fbc903909707c6102206dc0b10142020c44c880d209a275a062c043221e02c63eb80b1014a268405088690006252407d83e3141d02c605289a10142470c02188690006252403b80c502ba036c15c82b517ed)))) (q (q (q (ReplayFast.packedGroup 6 0x26001800900560004048402b8012002c03384d503da1acc07b802b0c32019441d914b11810196004800b00ce13540f6802b0d7a18fc032910f11610196004800b03da1acc26a80f1185e20aa004c0650012206404b80ad03d9019605980968013028c26a8097001202cc47340098906025c05384d5014602c405980b70012003419e91b51256000c2388523041a13540f686b11182456c1c7806504de0b52004c70703da1af431f86bb0c92008c78682c108ae0ab4004842f022d02de285854707ba24442e1800c816302cc09c40a3814e135404b81ed0d7a18fc05186790cce0e2400080b111be011473884d9201502c60f686bb0c92008c058800d1c2e06dc03b40b1977e369c07e808105b6167c03b40ad890630bc0e840a7812e029c220823900c5029e05186790cce029c000815b185210ac221800d015a3d7c0748d1c815b120c80e8b3d06dd029e211838d012e07b40ad8f4d08561ac46bd91ab09b23cdc1ed409780c23a0c12c81d709aa2cc404b86bd0c7e0f12051c6b303da018474181d7012f07b4554406780ce000c153804f00060246005822502fe07b435986191cb6136a033c00b0122000c033409189aa237c00581ed0d7a18fc185842500060a9c88780351245022e0c68b1c80cf13540f686b30cce18642a58121007215bc419405180020802019c5c1001900ae03b80f7116a034c4824025945a024401580511596093c0128a9d223614ac0534025805601440068acb004a38244524025805601440198abd0462093c0068acb015a00944928fad00761df436486190c5a396c0f390e2806700ac028800d00d20f7c2ea8a80805700ac2a080690006264401988a5017e28b40338abd1cca18642c3878a80cf000c4c88033011500ae0348003006600ac0f980030066025c154844507c2019a04bc003132200cc452806913ce3b6430c8639057a28b2019c003132208c4019800d00d23b3c54080970002193a04bc069000626441188033001a3b3c83e8a8080a3093c01988a501223c9c40e403380660e7c001899100a2193c5c580a31c7a093c0604051806628b415280510b0e2b2c0398024806700cc565858700a20a9404b4033953a14ac51682af0066029e35085728067000c4c88231145a0abc20e811107ea10ac05886190c5a091c12290e30536029c01981630206041c20885dd0be606140ee833d0c9d022e40e88a501161164006408b88a6207445280bf0116399430c80b18c72443c5164025816229641f08a81015a2af488786390c7a19e43248025001a30ec1c983fb068e364a012c3e10a8e0e7c40e8a81157a115c05a842b1322432411b802500bd02c61f08abd103a443c05b86390c6e00343168d7b016102b64f38003055e2af40888991015a10c48a08f2b21321b24367817f03d618b44928137200502b64c882af001a481c20e839f0856103c08180c5015a391c0d3864e818b2644060c103145a02b425a8e4703d6249205bca81035e007c45240b1873e38f46af810308563082056c1191a5d028e565809792ce193a048c0031321023e26989768103023c040858b0122284c26a91eb11b5020604080918106023e50b80710fa901ae72d8e6502fe01aa040c0cd142501c604780710102284a038c08f05b201c2047c08f0006251c0f686b30c32457c03b408f81a2284c001808f128d02062a58080811f417c58e817f1a1e40c403b408189aa236c50b807120ea0332038c867010203dc50c8de70d66186403b80c10cce0eb427e824700e102064338001044a02040058d0f142502060bf81ed0d661864001867b128d001e00381288097001c025406f800e3622032c00702dd018e00383c880bf001c72c4057800e064202ac007179501460038f20809f001c37c4047800e362a020c007225100c600385668033001c28a400187de0002009c53304d50006226800300020fac009806100320f84020802d20e624ea009c00300d200041f083eb00322dc40068ea1066a004c2c390a108c1004e018874500250106030802d208a355c49d401987d60c0c00c403d94462a4c64a89de803308e400c4035800e3cea00cc00107c22dc422880188063278c54b8e571589006600c82b903e60f4c69f402b9322279c54e80fb1149004e4bd8459112900461cc80110026303a000c38907d6001c00183e1084a0bd401a8f3306ca00c4354833b00563eb4687800103da1acc30c86b1007a04842cc824902d207fc6f780bd02fe456c1dd8bd108de11c428581b1123a288c0c4878f098e481409c403d80020bd41f0842506ca00c419d86a900563eb418f8da7001a0cd401181ad0092148c00181ed00460cd40d68d0f0d7619242eb86b30c321ac422b8e79085600f405e83bb17a20e3c285850f03620104059897c8083396c8ad817f091605f454f84c7056e160a01ec00304aa040402b8332806b00c417a84250d520d947d68da7001a0cd4037800103da1acc30c85e50046000c1f083eb006a061c5e880bd049206b40248523023a355c421403585ea10941f0836506761aa47d6831f20a900c61f082f5084a0d9419d8fad063e3ffa015c51307ae01047b2400187d6000c1f082f5000205b41f7838901da0ebc12f8c691f5a00ec18f80b306661144537802b0a1e17d40658f64805700ac7b280cb04ca06c467d84c702fa0714048402b8a16) (ReplayFast.packedGroup 6 0x191431986cd184102be2158431086600345c4807c8113134c0334057a3860224746805712ce022a02bce8d09c208e41728056810f021c36540ad80ce063c03140ab89a600a2054c4d300dd029e085800c81470214014806f00ca019c03580750866426407780db021901a67938068804b08c47678068800b00140124069800a01a204ec00505dd0266002812e812f001412e4091800a033a01dc0050075022e002864e810f001409b4085800a20b203fc00521f901f6002897a80f3001451e4075800a26da038c00511e901be002896080d700145234067800a27f2032c00514a9018e002887a80bb001441c405b800a254202cc005127d0146002896e809b00144e24045800a240a01ec005124100d600288e480670014496402d800a28d2014c00514c1009e00289ee80470014544401d800a266200dc00511a5005e00288ac802b00144874011800a22fa005c0051099002644480058016004400280010449001600b80050022002c004801d005a014400e80050022000c2fe801d00460014008800b004e006c00a88ed02ba12ac19784c8804f00740058e0b000200560f6800500c6005200ece3b05f6002a002c005205e08ac005801b002208940ca83e1005a00240118845167200d2002d02f0022057400d8225032a08ac01681dd1932322c0dc81c518fe2d5c1088fd1013a001200dc0010015005600481d1185e2dd2008c015205e002c00a83e1084e152c037801b002207cc0138587001600547c3800907c241142a882b9167200d4618802f01ca01c46178a9e8023002c00a82a5084e01341f08187057e00747d6801104760bac1dc806b004100760058015000202a406f401b801600541f08f87003602cc0f686bb0c921ac46bd80090d26115c5118f31157d006e0058015005e00040ec800d07c200247c38003009a0774213854b03e641142a886b30d621aec30c86230cde192401e80b91cb639940bf80bd0c3a2d8424f8e6b1cf2016200ac00b0002005435c80090036331c5ba401b801600040e8401787d6002a00ac2d900170054740800a802b002400b87db01ee207c15780150039005e00d801701ee002402e401b802e40a403240158046381a005c00b03da1acc30c801502fe396c00b4015963a0052005c00b002b006c0048a0701ee2a0c01489c1002a23fa014c1ed0036002450380f7185e2a0a00dc01b0052007600b8009003900a60f68017018600a46179082805303dc004881e80373ec400bc0f70006002400b801b0a4200cc424843f005222f404d8f071cda31ac0068de709ae1acc4ae86671dce46a402d83ac805300240198003129a0774001800900661c5400b801b0a4203dc014893b004607b435d86bd0c9218fc8178121026204ac21a82c102e63c32019ce81002e2e6c112818b003614846f386b11af600ca00dc0f70012006c23b800312e2125c16d859f12fa28ac004801b08ee2c747c28b9b0319005e03384230b1e01bc07b800900ce04cc00d8003117a25340228017127501162c7813300060024022838b07b1019e00180f70012019c00d8e811182135c5cd896280cf000c0908009198e25346b58e810ce6251c43c800a808344140204065998e01da030c07f01aa011a02cc6b10c461acc3168009145e31444f4403580121a644f44033a216021c15481db01ce15c2015cb890019002e23b80890dc2022a004c4d300b200ac01a80330012002c15283e100ca27fc4f986cb03aa27da005c00b006600d40048059005607b435d8649044a05fc1f0802313fe27cc866894305421b2c71f89f680b300ac01a80330012000c4a1907d00e900ae0338065006600d400483e100b208c403a8061149201cc0558a5702e2297c35886bb08e22dac324802b02fe0034115917d00f101d6019800b044a397c0f64061801241f401a405980ce01640018035006600244b1857f20fa002a02cc067006601840f686bb0d7a192431f800312c60164090406b8216434a033ce1f00cb00d401183eb00c100d60048085000607b4359803502fe186401984d300ca396c4a14065806600d40bf81ed0d66134c07b86190d3e396c4b14035801200cc07b902f006a01dc269869f147d00d601980f7000607b435d86490d6618642698067001a019401a8e5a80cf00cc112854b0fa501964b18e79024100d63598667215d00ce0048033006a09640f686b3007318b430c806a8067000403280f7006a090412c854b00ce1f8c1af8039055e00ca01ccf890071019e01a85e104b101968178008808b07b435e863f1ce240e4022403584b200240c380350b660e941ee403584b2000c01a80b300460194033814d02a2043c7ca8f9d028a0ca426480d880cf002412c8003006a02cc03280ff20de013c09083e1030e019c0e9807502ca00cc26c82a90be2151c01083d7032603cc5cb828280eb07b4359800d0cce18b404c90af015d019e2598259000600d4004822b00ca0f8407f8209009e081403e812102fe36b41eb8099032603cc0198b97222901960018035001a0964004822b03da1acc33c80650b1e0484033816509b23ea2033c84f1cea25f2032d1eb001100d600482a5085209640c3800303da1af431f86b3006a41d4032820d001a01d403b910f12e101961158dd31f46011c1748dac806707b43588d7b004617b47008f9909b200ca015c5250619)) (q (ReplayFast.packedGroup 6 0x274c536822f018608b484a404f803e00c40278ecb138d013e7a7803c809b008c001802d003e01240188a8713da208c6f28996807b0134040802b805600f2026c04d00ae1f82026c04d00ae26aa026c02300ae000c5198953145e11c4021804b803e01da022c22f05624264795819702d501064ab8963126201f44a1403f93be3b2454940018342000201ecded000100ee644800080732dcc000403599aa0002019d153000100c62ac8000805b0fa4000402b8a72000200dc00109aa134c2c5801b11d200ac47c401b805a28dc4398051003500b602380a1003621fa00bc001002e162c04189c109aa134c46380471359005e00b88548053005c3c14027855e4312012c58b0001008e796800080430fb4000401f87de000200bc017002a007400f803700ee45cc71f86871af6344426c800101062dcc726401f80ae00544e380170ffa03ec0a7401d87e2000200bc001003a005c00290171381007600b800100ee007400f904d0106004200fc00101061fda00ec001010610fa00dc0ff006100661478000802f000400b83f1006d005e00b8003002a01dc02b8971138e0d7c23540178002405c00b801909aa23e200cc48300ee135447f88c70172481a00bc001002e006480b89ba8033006c2698018803715a403b80b91bb6000480b8d908033000480b89ac802f00046428076802b405c000400f8a5214ac024400b80f60482004c0011ae2454c04681b5040e3da4912400783ee0002002c0830003000468780068003002400c80170002001400383e109a6022c035800f0b72021c00a4009802e00640008005000e0f84269808b00d6002403980148013001426980010116001c1f0806b002e0064004800a802f000402b8016801f00640008057055e00a2005c00b00ae000400280ab00320004002800f015d0066002808900030004003401781560012004c009002b11ec032400f855e01a2006c3910a56166a004c58f00820c62003c003000e003426b800900ae022c005803308ee066c24c80352262461c0bf817b007500360048007011611dc02b802900e2000c005849900ce05fc05f4007800e002402b800d002a2c740074015801a001c0048057032a003e00284d300f200a404e82af022202b2006c0090019001e0048007001b003c0334007800e002402b8015163a0014269802900c60abc0398065001a1d4c03540158032002402b817f0036018c00b84d3002a0014005847704f6372401f803a8037001c004805700e6006c00e802900ca11ec035401b8036007626980b6803705fc02b802900ea0abc00d800b0462446200dc547003e08dc0ce805f0192029c701401980060062006c01f00b20144006401984c2002402b80071d020014269802900c6014403980a3003e481c215800d80b60032003c00900ae001c014800f89a63a040024007800e002403c807f09a60054002800b026609ec58e8037007605fc886877c800f002400780030016001c2698005026602a2003c06700ca0abc2c780070832018a007c0250016005403382af001d00562698005033e2c72007c4311bb6019a004c05700122e6c00284d5001e0054019852b0032006c02e8033013216e4030886e80373a0c01d847109aa011400a8391241601b40054019801e2e6c00284d50066002401e801508f600d2007d02f07e6002600c8b9b000a015c1e6803b08e2003c00d8009005a008c0138003001610e400e830f002d00265cd8005003603fc027801900ae02141e6803b001e11c41c480030456002c279823109b23ab436486a7003a0e4c01b804d16ca00e4004401d80b200aa00dc05700322e6c00283cd0076003c23884d5008a00cc048801b046600d41f2803d02ee3d9c01540198a8e2e6c002829109aa015c1c483cd007611c40108045006a026401985290032002c118801d08520ebc1eb83e5007a05dc00f806100de029c02f401d80ae025a00ccb9b0712151c148823700aa007c059801900960be424085f5003a083a02ac0571736001426a8033079a00ec02a920b007a10c42db40559736001426a805700660f94060402181fe0e24148822b20de47ac0c383d70aba00842798055098a43941078364812f090401a809717ae00ca060c045007a090c02e40bf9b92078c3b740b9885610c401540b7832a0012059c0a100c20d92058c22f0a5a168a057c4d300c502a626984d7000a3a0401e409d8006002a03ec43305620662006c40f001901be209800c80c30cf4006405b8212003202cc44b0019014620e800c8083105c006401f873e003200ec2a31c81004607b8a828017015c00e805b0016004426a84d7000a01bc0998121015e115c324863d221d002e02d8057003a007c03784d3000a04cc23b827b0242056401d8529001611dc04e91f708f6068c26c807d0082016200fc057003a002c00f81fd0139007e02d800b0242015c00e809d08f60bcc03e400b80b6002c02b801d0152001426a84d3002201bc03980610242003400f805107c211ec03e40a988ee2e6c03784d71f0a004204ec00d013a016c0548b830cfd02a6088805b055e16e403e84f50152074c898803b0a5202c426c90ba8163133c19a85b1197201441ef812081530abc14e86330d9e02cc058857308620484099804f01520012058c4f90ad602c2059c2af1efa3ab427c803b1dde1002058c3fd0cfe) (ReplayFast.packedGroup 5 0xda010c019045e14a401386250d9209a4016808100420efc2b940218032006c01386c90a5208bc312802d010211c480f8617048a125472e8dc31dc601dc01087d8804f0064018801b09b200bc2d086cf004e01dc1f080210102397401c88de804f08bc2948471004e1a9a017c01b003214a411784710d4e00bc01dc02700ed00be1f080811b8600ba013c3910065006600d8471045e14a41588f1d2226481c15e86390d4e0efc01680188027009c009403781020e440254013803600c4238822f0a521364025802d01020e443538625002600e43ca403189aa006e002803109b2006c01a89f8806700b40404031856218ac00d80930149006e26c801b000a00e4470401b89b200c4016801a806308bc26c8005056200e43d0802b9e3a370a00dc0050072242a00cc0810a520ac426a8471045e136400d82bb0c7218643538247071e006401280bd01024134061803911f220bc2138fe309dd006e04085290562135401380531e3a444c903822f057a18e430c824708e21a9c09384d9003241346ec801a804f0ac40584019800a00942b48081000600e404d88030f36060c278822306c50026004801909aa009c015801d119900ae004801909aa009c46180250056136427784f10702088c6ec856d1ead00ae00484d50032009c46180011b9e2342013c00904560064241802700660ffa013c4d3055e0024000803909b200640138dcf1369009e00480070702009400c8003062a011c6ec812110b23c9c3e3401b86fe0efc00d8393003a008e00f8036803710ac30780c3003e006a004c015000a002200bc0252421003e028803a801300ac00e801f0062008c001803d002e00240408077192604845128a2308e2010a004c0170006007400f80310012048401b800b045e41346f2803f2046223c26984d505b6290c8158908801300c400b82b10006008c007801f00fa426c21584310012299c4b2904d00350026001807d017625dc26a88b7000e08ac1988009039d005e00f8031003a000c00b89c113be27346f0893a802f00c400e8003002e048449a80270ea5005e018801f003a005c01b8ecb1395005e012801709aa134c46491eb135d005e6f08016807b007400f80230062003c00180d9007a1f0c3e487cb0f8211c41c8806c807b000c06c800f045e00f402287dd00ab11c401280810fb201dc1c886a720190116012800301b2011426984d5009a10cc3cf91eb0fd10136012879b23d61f9201ec00301b2200c3ed881308660112018c03d000600b4018804d01b2013e4be8f4f1281013600f8031005a013402787fd103e1f3c404839108e214c4036404f807a007c018802d009e))) (q (q (ReplayFast.packedGroup 4 0x84014800d00ee1ff400d80130cb600ac0c18395001e1e62006c01f005200b42388531045e015c01787e100aa0034817861720121e52017c029072211c4298802b072208bc02b8025065a3b8c3d282dd23d61fc2015c0130cfa42f2014c02d00ae202404080130cb6060c269804c804300b40138057002a001c01080c31bca08b40168fab0101008600f802d000e009c1178057002a01dc0108a6d0056007c02b8d908023007c0138057000a0054003802d005200bc6f28010805f2a7c01080808053207c3ed9015002642da008c07700420042013c01f00ae0054002802713d2001c4e087c9002602d43648b391d59009e02b8025002a009c8f584d500122352013c01500ae134c00489b88043004c85c4007800a008400a80d900ae00b400e804f0042048400a8027025a25dc15884d5116e3a5c003402780420364090801500fa24ec35784d509b200e44574021804222c400284d51299008681781210042015c01c895309b2025401940218702001a00dc01f0051006604f84568027004c26c8009002a00e401a80050401004e00180190026136401a8005129a134c4a140198026000c130856909b2026c0168005006a46ac090807d011e0102009c019002612a400d8471045e14a4010856d04c6009c3538671078e00ca013c03b07c2) (ReplayFast.packedGroup 2 0x15c0078013003600b40248391075a19b43108dc7002a27b2009c01700ae40b40099058802f001402b8ac88013002411782b10a5a1354269804d0866005c08a848d2131007e7f78008801b000c006400b803e002a00dc01f03f5004e01280468023007c3fc400f803e2a1a006c01f002211c40138057000e)) (q (ReplayFast.packedGroup 1 0x4c0018005144a2aec003800b003d004e21980030032001a008c04b08f6008a004c005001a003c01688150fba206c0088009023d003e0068003000e) (ReplayFast.packedGroup 0 0x400e800d001e002401680490022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26702 : (runProg 6 (evenMask 217) (s26702,get4 s26702 0) p26702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h46 h54 h64 h76 h79 h84 h93 h96 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4869 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5608 u96 96),Z1114,Z1114⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7079 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5013,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1389,Z5777,Z1389,Z1389⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7424 u16 16) u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3752⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z5272,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1755,(R Z6410 u28 28),Z1755,Z1755⟩,⟨(R u121 Z2949 121),Z7635,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4195⟩,⟨⟨Z873,Z5391,Z873,Z873⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,(R Z3261 u125 125),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4896 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),(R Z5631 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2388 126),(R (R Z7200 u16 16) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3570⟩,⟨⟨(R u7 Z344 7),Z5040,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1544 126),Z5809,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2619,(R Z7456 u16 16),Z2619,Z2619⟩,Z3825⟩,⟨⟨Z680,Z5296,Z680,Z680⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6602,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u57 Z3019 57),Z7679,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4319 u96 96)⟩,⟨⟨Z910,(R Z5435 u96 96),Z910,Z910⟩,⟨(R u121 Z2123 121),Z6905,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4942,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,Z5717,Z1288,Z1288⟩,⟨Z2430,Z7278,Z2430,Z2430⟩,Z3620⟩,⟨⟨Z453,Z5207,Z453,Z453⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5845,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z7491 u28 28),Z2668,Z2668⟩,Z3868⟩,⟨⟨Z703,Z5326,Z703,Z703⟩,⟨(R (R Z1919 u69 69) u103 103),Z6768,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3057 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4515⟩,⟨⟨(R u84 Z1007 84),Z5467,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2207,(R Z6943 u16 16),Z2207,Z2207⟩,Z3386,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4965,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1341,Z5752,Z1341,Z1341⟩,⟨(R u108 Z2493 108),Z7348,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3691⟩,⟨⟨Z493,(R Z5241 u96 96),Z493,Z493⟩,⟨(R Z1734 u36 36),(R Z6194 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7572,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5371,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z6800,Z1963,Z1963⟩,⟨(R u126 Z3205 126),Z7784,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4623⟩,⟨⟨Z1079,Z5489,Z1079,Z1079⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7007 u116 116),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3447,(R (R Z4837 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4875 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1126 u118 118),(R Z5612 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2332,(R Z7128 u28 28),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R Z298 u69 69),Z5019,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1393,Z5788,Z1393,Z1393⟩,⟨(R u54 Z2566 54),(R Z7439 u16 16),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3759⟩,⟨⟨(R u79 Z629 79),Z5278,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1763,Z6466,Z1763,Z1763⟩,⟨(R u121 Z2955 121),(R Z7646 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4255⟩,⟨⟨(R u84 Z892 84),Z5397,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6889,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u126 Z3293 126),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4922,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5637 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2394 126),Z7232,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3579⟩,⟨⟨(R u1 Z396 1),Z5049,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,⟨Z2632,(R Z7465 u16 16),Z2632,Z2632⟩,Z3837⟩,⟨⟨Z687,Z5305,Z687,Z687⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6710 u116 116),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u57 Z3029 57),Z7699,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4351⟩,⟨⟨(R Z938 u20 20),(R Z5441 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2136,Z6916,Z2136,Z2136⟩,Z3353,(R (R Z4786 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4946,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5724,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2439,(R (R Z7297 u16 16) u28 28),Z2439,Z2439⟩,Z3641⟩,⟨⟨Z472,Z5213,Z472,Z472⟩,⟨(R u1 Z1672 1),Z5856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2764 117),Z7506,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3882⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5344 u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1928,(R (R Z6783 u16 16) u28 28),Z1928,Z1928⟩,⟨Z3069,(R Z7751 u28 28),Z3069,Z3069⟩,Z4549⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5473,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z2217 108),Z6973,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3424,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4983 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),Z5756,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2499 108),Z7383,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3710⟩,⟨⟨(R Z514 u15 15),Z5258,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u100 Z1739 100),(R Z6302 u16 16),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u120 Z2913 120),(R Z7590 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4063⟩,⟨⟨Z833,Z5375,Z833,Z833⟩,⟨(R Z1974 u118 118),(R Z6819 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3211,Z7831,Z3211,Z3211⟩,Z4647⟩,⟨⟨Z1088,Z5498,Z1088,Z1088⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7024,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3456,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4882 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5618 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2345 u125 125),Z7182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R u7 Z309 7),Z5023,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1435 84),Z5795,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u54 Z2573 54),(R (R Z7446 u16 16) u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3764⟩,⟨⟨Z652,Z5284,Z652,Z652⟩,⟨Z1782,(R Z6542 u28 28),Z1782,Z1782⟩,⟨(R u121 Z2962 121),Z7655,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4279⟩,⟨⟨(R u84 Z901 84),Z5406,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4929,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5645 u96 96),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2404,(R Z7248 u28 28),Z2404,Z2404⟩,Z3595⟩,⟨⟨(R u65 Z421 65),(R Z5195 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,Z5826,Z1560,Z1560⟩,⟨Z2656,(R Z7473 u16 16),Z2656,Z2656⟩,Z3858⟩,⟨⟨Z692,Z5316,Z692,Z692⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6721 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u57 Z3033 57),Z7707,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4431 u96 96)⟩,⟨⟨(R u84 Z945 84),Z5457,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6923,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3372,(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4953 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1326,Z5731,Z1326,Z1326⟩,⟨(R Z2448 u103 103),Z7314,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3647⟩,⟨⟨Z484,Z5217,Z484,Z484⟩,⟨(R u65 Z1700 65),(R Z5990 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7532,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5350 u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1937,(R Z6787 u16 16),Z1937,Z1937⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7766 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4567⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5479,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u108 Z2222 108),Z6983,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3430,(R (R Z4827 u76 76) u96 96)⟩⟩,⟨⟨⟨Z267,(R Z4990 u96 96),Z267,Z267⟩,⟨Z1370,Z5762,Z1370,Z1370⟩,⟨(R u57 Z2509 57),(R Z7402 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩,⟨⟨(R u79 Z532 79),Z5262,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1744,(R Z6326 u16 16),Z1744,Z1744⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z7595 u28 28) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4087⟩,⟨⟨(R u65 Z847 65),Z5381,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z6827 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3233 u61 61) u64 64),Z4687⟩,⟨⟨(R Z1097 u30 30),(R Z5598 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7062,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3489,(R Z4858 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4888 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z5624 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2380 126),(R Z7195 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨(R u7 Z337 7),Z5030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5801,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z7451 u16 16) u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3794⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5290,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1793 100),Z6570,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7673,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4295⟩,⟨⟨(R u84 Z905 84),Z5417,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1270 121),Z5710,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2413,Z7260,Z2413,Z2413⟩,Z3615⟩,⟨⟨(R u65 Z430 65),Z5200,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),Z5837,(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R Z2662 u116 116),(R Z7478 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩,⟨⟨Z699,Z5320,Z699,Z699⟩,⟨(R Z1894 u53 53),Z6752,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3047 121),(R Z7734 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4447 u96 96)⟩,⟨⟨(R u84 Z998 84),Z5463,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z2177 108),Z6931,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3380,(R Z4797 u76 76)⟩⟩,⟨⟨⟨Z152,Z4959,Z152,Z152⟩,⟨Z1337,Z5741,Z1337,Z1337⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7337,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R Z488 u76 76),(R Z5237 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨Z2825,Z7540,Z2825,Z2825⟩,(R Z4011 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5365,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1954,Z6794,Z1954,Z1954⟩,⟨(R Z3119 u116 116),(R Z7774 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4595⟩,⟨⟨(R u117 Z1056 117),Z5483,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2230,(R Z6995 u28 28),Z2230,Z2230⟩,Z3441,(R (R Z4831 u76 76) u96 96)⟩⟩,⟨⟨⟨Z290,Z5007,Z290,Z290⟩,⟨Z1377,Z5768,Z1377,Z1377⟩,⟨(R u121 Z2541 121),(R Z7414 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨Z548,Z5268,Z548,Z548⟩,⟨(R u100 Z1751 100),(R Z6346 u16 16),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2940 57),Z7599,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4103⟩,⟨⟨(R u65 Z854 65),Z5385,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z6842 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3257,Z4707⟩,⟨⟨Z1107,(R Z5602 u96 96),Z1107,Z1107⟩,⟨Z2310,(R Z7074 u16 16),Z2310,Z2310⟩,Z3501,(R Z4863 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4870 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,(R Z5609 u96 96),Z1116,Z1116⟩,⟨(R Z2321 u61 61),(R (R Z7080 u16 16) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5014,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1390,Z5778,Z1390,Z1390⟩,⟨Z2560,(R Z7428 u16 16),Z2560,Z2560⟩,Z3756⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨Z1756,Z6414,Z1756,Z1756⟩,⟨(R u121 Z2951 121),Z7637,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4235⟩,⟨⟨Z882,Z5392,Z882,Z882⟩,⟨(R Z2052 u36 36),(R Z6886 u16 16),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z3263 u125 125),(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4897 u76 76),Z35,Z35⟩,⟨Z1182,(R Z5632 u96 96),Z1182,Z1182⟩,⟨(R u126 Z2390 126),Z7208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨Z387,Z5041,Z387,Z387⟩,⟨(R u126 Z1545 126),Z5810,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2620,(R Z7458 u16 16),Z2620,Z2620⟩,Z3830⟩,⟨⟨Z683,Z5297,Z683,Z683⟩,⟨(R u100 Z1848 100),(R Z6646 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z3020 57),(R Z7690 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4327⟩,⟨⟨Z915,(R Z5436 u96 96),Z915,Z915⟩,⟨(R u121 Z2125 121),Z6908,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4943,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,Z5718,Z1296,Z1296⟩,⟨(R u79 Z2431 79),Z7280,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3632⟩,⟨⟨Z456,(R Z5209 u96 96),Z456,Z456⟩,⟨Z1659,Z5846,Z1659,Z1659⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7492,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3875⟩,⟨⟨Z704,(R Z5341 u96 96),Z704,Z704⟩,⟨Z1924,Z6773,Z1924,Z1924⟩,⟨(R u121 Z3058 121),(R Z7742 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4523⟩,⟨⟨(R u84 Z1008 84),Z5468,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2212 u44 44),(R Z6961 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3388,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4980 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1358,Z5753,Z1358,Z1358⟩,⟨Z2495,(R Z7356 u28 28),Z2495,Z2495⟩,Z3696⟩,⟨⟨Z496,(R Z5242 u96 96),Z496,Z496⟩,⟨(R Z1735 u36 36),Z6270,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 Z2856 120),(R Z7578 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4055⟩,⟨⟨(R u1 Z817 1),Z5372,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,Z6801,Z1965,Z1965⟩,⟨(R u126 Z3206 126),(R Z7785 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4627⟩,⟨⟨(R u54 Z1080 54),Z5492,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z2271 108),Z7016,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3451,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4876 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1127 u118 118),(R Z5615 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2336,(R Z7131 u28 28),Z2336,Z2336⟩,Z3525⟩,⟨⟨(R u7 Z302 7),Z5020,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1422 84),Z5790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u54 Z2567 54),(R (R Z7442 u16 16) u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3760⟩,⟨⟨Z632,Z5279,Z632,Z632⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R Z7647 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4263 u96 96)⟩,⟨⟨(R u84 Z894 84),Z5398,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 Z2070 120),Z6890,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4924 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5638 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2401,Z7233,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u1 Z398 1),Z5050,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1554 29),Z5821,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2635,(R Z7468 u16 16),Z2635,Z2635⟩,Z3840⟩,⟨⟨Z689,Z5306,Z689,Z689⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6713,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u57 Z3030 57),Z7700,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4365⟩,⟨⟨(R Z940 u20 20),(R Z5442 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6919,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3355,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5725,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2440 79),(R Z7298 u16 16),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3642⟩,⟨⟨Z473,Z5214,Z473,Z473⟩,⟨(R u65 Z1692 65),Z5862,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7513,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5345 u96 96),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1931,(R Z6784 u16 16),Z1931,Z1931⟩,⟨Z3071,(R (R Z7752 u28 28) u116 116),Z3071,Z3071⟩,Z4551⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5474,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z2219 108),Z6975,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3425,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4984 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),Z5759,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2500,Z7385,Z2500,Z2500⟩,Z3713⟩,⟨⟨(R Z515 u15 15),Z5259,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u100 Z1740 100),(R Z6306 u16 16),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 Z2914 120),(R Z7591 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4071 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u118 118),Z6821,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3228,(R Z7852 u116 116),Z3228,Z3228⟩,Z4655⟩,⟨⟨(R u54 Z1089 54),Z5501,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7035,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3458,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4883 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z5619 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2346 u125 125),Z7183,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R u7 Z316 7),Z5024,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5796,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2576,(R (R Z7447 u16 16) u28 28),Z2576,Z2576⟩,Z3787⟩,⟨⟨Z657,Z5285,Z657,Z657⟩,⟨(R Z1787 u36 36),(R Z6550 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2963 121),(R Z7658 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4283⟩,⟨⟨(R u84 Z902 84),Z5407,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2089 57),Z6894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4930,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5646 u96 96),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2407,(R Z7251 u28 28),Z2407,Z2407⟩,Z3596⟩,⟨⟨(R u65 Z422 65),Z5197,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1564 29),Z5827,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2658,(R Z7474 u16 16),Z2658,Z2658⟩,Z3859⟩,⟨⟨Z693,Z5317,Z693,Z693⟩,⟨(R (R u100 Z1867 100) u116 116),Z6725,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z3034 57),Z7718,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4435 u96 96)⟩,⟨⟨(R u84 Z952 84),Z5458,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2163 108),Z6926,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3373,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1328,Z5733,Z1328,Z1328⟩,⟨Z2454,(R Z7322 u28 28),Z2454,Z2454⟩,Z3649⟩,⟨⟨Z485,Z5220,Z485,Z485⟩,⟨(R u65 Z1701 65),(R Z6022 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7533,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5351 u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u54 Z1940 54),(R Z6788 u16 16),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4571⟩,⟨⟨Z1023,Z5480,Z1023,Z1023⟩,⟨(R u108 Z2223 108),Z6987,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3433,(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨Z268,Z5002,Z268,Z268⟩,⟨Z1372,Z5763,Z1372,Z1372⟩,⟨(R u57 Z2516 57),(R Z7405 u16 16),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3719⟩,⟨⟨Z535,Z5263,Z535,Z535⟩,⟨Z1746,(R Z6330 u16 16),Z1746,Z1746⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7596 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4091⟩,⟨⟨(R u65 Z849 65),Z5382,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z6830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3234 u61 61) u64 64),Z4689⟩,⟨⟨Z1103,(R Z5599 u96 96),Z1103,Z1103⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7070 u16 16),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3491,(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4889 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5625 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2382 126),(R Z7196 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R u7 Z338 7),Z5034,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5802,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2611 u118 118),(R Z7453 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3795⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5291,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1794 100),Z6574,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7675,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4307⟩,⟨⟨(R u84 Z906 84),(R Z5432 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2117 121),(R Z6899 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3327,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4936,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1271 121),Z5711,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2415,Z7272,Z2415,Z2415⟩,Z3616⟩,⟨⟨Z436,Z5201,Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5838,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7480 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3863⟩,⟨⟨Z700,Z5321,Z700,Z700⟩,⟨(R u117 Z1903 117),Z6753,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3048 121),(R Z7735 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4451 u96 96)⟩,⟨⟨(R u84 Z1001 84),Z5464,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2187,(R (R Z6936 u16 16) u28 28),Z2187,Z2187⟩,Z3382,(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4960,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1338,Z5742,Z1338,Z1338⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7341 u116 116),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R Z489 u76 76),(R Z5238 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1712,(R Z6110 u16 16),Z1712,Z1712⟩,⟨(R (R Z2848 u53 53) u56 56),Z7541,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u79 Z788 79),Z5366,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1955,Z6795,Z1955,Z1955⟩,⟨(R u126 Z3200 126),Z7776,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4599⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5486,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2235,Z7002,Z2235,Z2235⟩,Z3443,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨Z291,Z5010,Z291,Z291⟩,⟨Z1378,Z5769,Z1378,Z1378⟩,⟨(R u121 Z2542 121),(R Z7417 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5269,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1752 100),(R Z6362 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2941 57),Z7615,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4115⟩,⟨⟨(R u65 Z856 65),Z5388,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3258 u125 125),(R Z4734 u76 76)⟩,⟨⟨Z1108,(R Z5603 u96 96),Z1108,Z1108⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7075 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503,(R Z4866 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4871 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u118 118),(R Z5610 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2323,(R Z7097 u28 28),Z2323,Z2323⟩,Z3521⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5015,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1391,Z5781,Z1391,Z1391⟩,⟨Z2563,(R Z7435 u16 16),Z2563,Z2563⟩,Z3757⟩,⟨⟨(R u29 Z609 29),Z5276,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1757,(R Z6442 u116 116),Z1757,Z1757⟩,⟨(R u121 Z2952 121),Z7638,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4247⟩,⟨⟨(R Z887 u20 20),Z5395,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6887,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u126 Z3291 126),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4903 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R Z5633 u96 96),Z1184,Z1184⟩,⟨(R u126 Z2391 126),(R Z7217 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3574⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),Z5816,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,(R (R Z7459 u16 16) u116 116),Z2623,Z2623⟩,Z3833⟩,⟨⟨Z685,Z5301,Z685,Z685⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6654,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u57 Z3021 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4339⟩,⟨⟨Z917,(R Z5437 u96 96),Z917,Z917⟩,⟨(R u121 Z2126 121),Z6910,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4944,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5720,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2433,Z7286,Z2433,Z2433⟩,Z3633⟩,⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u1 Z1663 1),Z5852,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2757 117),Z7501,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3880⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5342 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1925,Z6774,Z1925,Z1925⟩,⟨(R u121 Z3059 121),(R Z7743 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4535⟩,⟨⟨(R u84 Z1010 84),Z5471,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2213 u44 44),Z6968,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3413,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4981 u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1360,Z5754,Z1360,Z1360⟩,⟨(R u108 Z2497 108),Z7364,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3707⟩,⟨⟨Z503,(R Z5245 u96 96),Z503,Z503⟩,⟨(R Z1736 u36 36),(R Z6294 u16 16),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u117 Z2862 117),(R Z7588 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4057⟩,⟨⟨(R u1 Z823 1),Z5373,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1971 u118 118),Z6803,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7789 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4631⟩,⟨⟨Z1082,Z5493,Z1082,Z1082⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7019,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3452,(R Z4850 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4877 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1128 u118 118),(R Z5616 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2342 u125 125),(R (R Z7135 u28 28) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3531⟩,⟨⟨(R u7 Z305 7),Z5021,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1424,Z5791,Z1424,Z1424⟩,⟨Z2570,(R (R Z7444 u16 16) u28 28),Z2570,Z2570⟩,Z3762⟩,⟨⟨(R u79 Z638 79),Z5280,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1776,Z6506,Z1776,Z1776⟩,⟨(R u121 Z2957 121),Z7652,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4271⟩,⟨⟨Z897,Z5401,Z897,Z897⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6891 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u126 Z3302 126),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R Z5641 u96 96),Z1235,Z1235⟩,⟨Z2402,Z7241,Z2402,Z2402⟩,Z3591⟩,⟨⟨(R u65 Z415 65),Z5056,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1555 29),Z5822,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2639,(R Z7469 u16 16),Z2639,Z2639⟩,Z3841⟩,⟨⟨Z690,Z5312,Z690,Z690⟩,⟨(R u100 Z1857 100),Z6717,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z3031 57),(R Z7703 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4367⟩,⟨⟨(R Z941 u20 20),Z5454,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6920,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3357,(R Z4789 u76 76)⟩⟩,⟨⟨⟨Z87,Z4950,Z87,Z87⟩,⟨Z1320,Z5726,Z1320,Z1320⟩,⟨(R u79 Z2443 79),(R Z7301 u16 16),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3644⟩,⟨⟨Z476,Z5215,Z476,Z476⟩,⟨(R u65 Z1695 65),Z5868,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7517,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3885⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5346 u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u54 Z1934 54),(R Z6785 u16 16),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7753 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4555⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5475,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z2220 108),Z6976,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3427,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,Z5760,Z1368,Z1368⟩,⟨Z2504,(R Z7386 u116 116),Z2504,Z2504⟩,Z3715⟩,⟨⟨(R Z519 u15 15),Z5260,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u100 Z1741 100),(R (R Z6310 u16 16) u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u120 Z2924 120),(R Z7592 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4079⟩,⟨⟨(R u65 Z843 65),Z5377,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1976 u118 118),Z6823,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3231,Z4671⟩,⟨⟨(R u54 Z1092 54),Z5502,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u108 Z2280 108),Z7047,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3486,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4884 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z5620 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2347 u125 125),(R (R Z7192 u16 16) u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5027,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u29 Z1459 29),Z5797,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u54 Z2579 54),(R (R Z7448 u16 16) u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3789⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5286,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1788 u36 36),(R Z6558 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7661,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4289⟩,⟨⟨(R u84 Z903 84),Z5410,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5652 u96 96),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2409,(R (R Z7255 u28 28) u116 116),Z2409,Z2409⟩,Z3613⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1566 29),Z5830,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2660 u116 116),(R Z7476 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩,⟨⟨Z695,Z5318,Z695,Z695⟩,⟨Z1871,(R Z6733 u16 16),Z1871,Z1871⟩,⟨(R u121 Z3045 121),Z7724,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4439 u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5459,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z2166 108),Z6929,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3375,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1331,Z5736,Z1331,Z1331⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7326,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨Z486,Z5221,Z486,Z486⟩,⟨(R u65 Z1703 65),(R Z6042 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7534,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5363,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1951,(R Z6790 u16 16),Z1951,Z1951⟩,⟨(R u108 Z3103 108),Z7769,(R u108 Z3103 108),(R u108 Z3103 108)⟩,Z4587⟩,⟨⟨(R u29 Z1028 29),Z5481,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u108 Z2224 108),(R Z6993 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3434,(R (R Z4829 u76 76) u96 96)⟩⟩,⟨⟨⟨Z269,Z5005,Z269,Z269⟩,⟨Z1373,Z5766,Z1373,Z1373⟩,⟨(R u121 Z2535 121),(R Z7408 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩,⟨⟨(R u79 Z538 79),Z5266,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u100 Z1749 100),(R Z6338 u16 16),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7597,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4095⟩,⟨⟨(R u65 Z851 65),Z5383,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z6839 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3235 u61 61) u64 64),Z4691⟩,⟨⟨Z1104,(R Z5600 u96 96),Z1104,Z1104⟩,⟨Z2295,(R (R Z7072 u16 16) u28 28),Z2295,Z2295⟩,Z3498,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4892 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5626 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2384 126),(R Z7197 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3568⟩,⟨⟨(R u7 Z340 7),Z5035,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5805,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7454 u16 16),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3823⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5292,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1799 100),Z6578,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7676 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4309⟩,⟨⟨Z907,(R Z5433 u96 96),Z907,Z907⟩,⟨(R u121 Z2119 121),Z6900,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4937,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),Z5715,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2423 u15 15),Z7275,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3618⟩,⟨⟨Z440,Z5202,Z440,Z440⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5841,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7482 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3864⟩,⟨⟨Z701,Z5322,Z701,Z701⟩,⟨(R u117 Z1905 117),Z6758,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3055 121),(R Z7736 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4463 u96 96)⟩,⟨⟨(R u84 Z1002 84),Z5465,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2189,(R Z6937 u16 16),Z2189,Z2189⟩,Z3384,(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4961,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1339,Z5745,Z1339,Z1339⟩,⟨(R u108 Z2487 108),Z7342,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3689⟩,⟨⟨(R Z490 u76 76),(R Z5239 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1729,(R Z6130 u28 28),Z1729,Z1729⟩,⟨(R Z2850 u56 56),Z7558,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5367,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1957,(R Z6796 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3202 126),(R Z7780 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4603⟩,⟨⟨Z1076,Z5487,Z1076,Z1076⟩,⟨Z2241,Z7003,Z2241,Z2241⟩,Z3445,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨Z292,Z5011,Z292,Z292⟩,⟨Z1385,Z5772,Z1385,Z1385⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7420 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3739⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5270,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u100 Z1753 100),Z6374,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2947 57),(R Z7630 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4119⟩,⟨⟨Z859,Z5389,Z859,Z859⟩,⟨(R u7 Z1996 7),Z6850,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3259 u125 125),(R Z4735 u76 76)⟩,⟨⟨Z1110,(R Z5606 u96 96),Z1110,Z1110⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7076 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505,(R Z4867 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4874 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1125 u118 118),(R Z5611 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2330,Z7112,Z2330,Z2330⟩,Z3522⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5016,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1392,Z5782,Z1392,Z1392⟩,⟨Z2564,(R Z7438 u16 16),Z2564,Z2564⟩,Z3758⟩,⟨⟨(R Z621 u15 15),Z5277,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1758,(R Z6454 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2953 121),(R Z7645 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4249⟩,⟨⟨(R u84 Z891 84),Z5396,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z2067 100),Z6888,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4921,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,(R Z5636 u96 96),Z1196,Z1196⟩,⟨(R u126 Z2393 126),Z7231,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩,⟨⟨(R u1 Z392 1),Z5046,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5817,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2629,(R Z7462 u16 16),Z2629,Z2629⟩,Z3835⟩,⟨⟨Z686,Z5302,Z686,Z686⟩,⟨(R u100 Z1851 100),(R Z6682 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z3022 57),Z7697,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4347⟩,⟨⟨Z932,(R Z5438 u96 96),Z932,Z932⟩,⟨(R u121 Z2128 121),Z6911,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4945,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5723,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u79 Z2437 79),(R Z7295 u16 16),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3635⟩,⟨⟨Z462,Z5212,Z462,Z462⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2761 117),Z7503,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3881⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5343 u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u54 Z1927 54),(R Z6782 u16 16),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3060 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4547⟩,⟨⟨(R u84 Z1013 84),Z5472,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2215,Z6971,Z2215,Z2215⟩,Z3422,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4982 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),Z5755,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2498 108),Z7377,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3708⟩,⟨⟨Z509,(R Z5246 u96 96),Z509,Z509⟩,⟨(R Z1738 u36 36),(R Z6298 u16 16),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u120 Z2912 120),(R Z7589 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4059⟩,⟨⟨(R u1 Z825 1),Z5374,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1973 u118 118),(R Z6808 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7830 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,Z4645⟩,⟨⟨(R u54 Z1083 54),Z5497,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 Z2274 108),Z7021,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3454,(R Z4851 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4881 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R Z5617 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2344 u125 125),Z7139,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨(R u7 Z306 7),Z5022,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1429 84),Z5794,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 Z2572 54),(R (R Z7445 u16 16) u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3763⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5283,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1779,(R Z6534 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2961 121),Z7654,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4275⟩,⟨⟨Z899,Z5402,Z899,Z899⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,(R u126 (R u120 Z3304 120) 126),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4928,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),(R Z5642 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2403,Z7243,Z2403,Z2403⟩,Z3593⟩,⟨⟨(R u65 Z418 65),Z5193,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1557 29),Z5823,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2651,(R Z7471 u16 16),Z2651,Z2651⟩,Z3854⟩,⟨⟨Z691,(R Z5314 u96 96),Z691,Z691⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6720,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u57 Z3032 57),Z7706,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4427 u96 96)⟩,⟨⟨(R Z942 u20 20),Z5455,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6922 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3359,(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨(R u79 Z2446 79),(R Z7304 u16 16),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3645⟩,⟨⟨Z483,Z5216,Z483,Z483⟩,⟨(R u65 Z1698 65),(R Z5970 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7524 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5347 u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u54 Z1936 54),(R Z6786 u16 16),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7754 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4559⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5476,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z2221 108),Z6979,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3428,(R Z4812 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4989 u96 96),Z247,Z247⟩,⟨Z1369,Z5761,Z1369,Z1369⟩,⟨Z2507,Z7387,Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u79 Z531 79),Z5261,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1743,(R Z6318 u16 16),Z1743,Z1743⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7594 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4083⟩,⟨⟨(R u65 Z845 65),Z5380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64),Z4675⟩,⟨⟨(R u54 Z1095 54),Z5508,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7053 u16 16),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3488,(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4887 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R Z5623 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2377 126),(R Z7193 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨(R u7 Z335 7),Z5029,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1461 29),Z5800,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7450 u16 16) u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3793⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5287,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1790 u36 36),(R (R Z6562 u28 28) u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7667,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4291⟩,⟨⟨(R u84 Z904 84),Z5411,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 Z2112 121),Z6896,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3323,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4932,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1265 121),Z5708,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2412,Z7259,Z2412,Z2412⟩,Z3614⟩,⟨⟨(R u65 Z428 65),Z5199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u79 Z1598 79),Z5831,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2661 u116 116),(R (R Z7477 u16 16) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨Z696,Z5319,Z696,Z696⟩,⟨Z1893,Z6750,Z1893,Z1893⟩,⟨(R u121 Z3046 121),(R Z7733 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4443 u96 96)⟩,⟨⟨(R u84 Z997 84),Z5462,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2175 108),(R Z6930 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3378,(R Z4794 u76 76)⟩⟩,⟨⟨⟨Z141,Z4958,Z141,Z141⟩,⟨Z1336,Z5737,Z1336,Z1336⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z7336,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R Z487 u76 76),(R Z5236 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u65 Z1704 65),Z6074,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7537 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5364,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1952,(R (R Z6791 u16 16) u116 116),Z1952,Z1952⟩,⟨(R u108 Z3107 108),Z7770,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4591⟩,⟨⟨(R Z1046 u53 53),Z5482,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z2225 108),(R Z6994 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3437,(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨Z270,Z5006,Z270,Z270⟩,⟨Z1375,Z5767,Z1375,Z1375⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7413 u16 16) u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3733⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5267,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u100 Z1750 100),(R (R Z6342 u16 16) u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7598,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4099⟩,⟨⟨(R u65 Z853 65),Z5384,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3254,Z4703⟩,⟨⟨Z1105,(R Z5601 u96 96),Z1105,Z1105⟩,⟨Z2308,(R Z7073 u16 16),Z2308,Z2308⟩,Z3500,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4893 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5630 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2386 126),(R Z7199 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3569⟩,⟨⟨(R u7 Z341 7),Z5036,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5806,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2613,(R Z7455 u16 16),Z2613,Z2613⟩,Z3824⟩,⟨⟨Z679,Z5293,Z679,Z679⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6594 u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z3018,Z7677,Z3018,Z3018⟩,Z4311⟩,⟨⟨Z908,(R Z5434 u96 96),Z908,Z908⟩,⟨(R u121 Z2121 121),Z6903,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3337,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4939 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),Z5716,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2428,Z7277,Z2428,Z2428⟩,Z3619⟩,⟨⟨Z452,Z5206,Z452,Z452⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5842,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2665,(R (R Z7486 u16 16) u116 116),Z2665,Z2665⟩,Z3866⟩,⟨⟨Z702,Z5325,Z702,Z702⟩,⟨(R u117 Z1914 117),Z6759,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3056 121),(R Z7738 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4467 u96 96)⟩,⟨⟨(R u84 Z1004 84),Z5466,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2202,(R Z6940 u16 16),Z2202,Z2202⟩,Z3385,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4964,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1340,Z5746,Z1340,Z1340⟩,⟨(R u108 Z2491 108),Z7347,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3690⟩,⟨⟨(R Z492 u76 76),(R Z5240 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1730,(R Z6174 u16 16),Z1730,Z1730⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7568 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R Z4027 u76 76)⟩,⟨⟨Z811,Z5368,Z811,Z811⟩,⟨Z1959,Z6798,Z1959,Z1959⟩,⟨(R u126 Z3203 126),Z7782,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4619⟩,⟨⟨Z1077,Z5488,Z1077,Z1077⟩,⟨(R u108 Z2269 108),Z7006,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3446,(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨Z293,Z5012,Z293,Z293⟩,⟨Z1388,Z5773,Z1388,Z1388⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7421 u16 16) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3741⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z5271,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u100 Z1754 100),(R Z6394 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7631,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4191⟩,⟨⟨Z864,Z5390,Z864,Z864⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3260 u125 125),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z1113,(R Z5607 u96 96),Z1113,Z1113⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7077 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3506,(R Z4868 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26702 ok26702)
