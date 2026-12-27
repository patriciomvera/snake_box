import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026906483659014172) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 1026930672914825288) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7674638249566820237332) (lf 16577781943) (lf 16577781943))) (node (node (lf 139271) (lf 981879283881033772) (lf 139271) (lf 139271)) (node (lf 9002857885867424759956) (lf 981902373625217110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1103500667102363686) (lf 5973385289) (lf 5973385289)) (node (lf 3326231) (lf 936849888569327652) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 9150666023434607001652) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421873) (lf 16107044970) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1103496271069052996) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 8781650087062056714310) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 13422362682) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1130525561656688652) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 7969849198544423469064) (lf 1941677) (lf 1941677)) (lf 100061195714571))) (node (node (node (lf 1597573) (lf 8855446047466539712540) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 8486529204579442917448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1130507970812559392) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 8781587009179482718228) (lf 2105589) (lf 2105589))) (node (node (lf 5436219409) (lf 9150666019036560490540) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 136353804124246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1130517867088445482) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 7969849217236121141290) (lf 3227943) (lf 3227943))) (node (node (lf 1946329101) (lf 900819986669961270) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 1103475376321282056) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1130525565817438282) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 12148056197) (lf 15033172026) (lf 12148056197) (lf 12148056197)) (node (lf 5436416009) (lf 1103486372243030036) (lf 5436416009) (lf 5436416009)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849)) (lf 1117018059967332363))) (node (node (node (lf 10000343173) (lf 7896017206044386557996) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795126800) (lf 1026938369496236116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1130496975964553252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 936849887629803542) (lf 3219847) (lf 3219847))) (node (node (lf 5704687637) (lf 8043681235024925491252) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184565) (lf 136354072559706) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 936856486981271620) (lf 3309873) (lf 3309873))) (node (node (lf 1564833) (lf 117659958689846) (lf 1564833) (lf 1564833)) (node (lf 55531042054213) (lf 1103500665089097736) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 7305577260705321746440) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 127005875298467) (lf 109964048269376) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211803272) (lf 1130493676490096662) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987)) (lf 98966515908636))) (node (node (node (lf 9740205138888510980100) (lf 9150449846254446313516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 15033172052) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 1103512761596231716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 855785095008075808) (lf 3326217) (lf 3326217))) (node (node (lf 117659959222418) (lf 9150566944242804670516) (lf 117659959222418) (lf 117659959222418)) (node (lf 864795044384964764) (lf 8855473108646722584676) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332689952801) (lf 134704671424600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 7969876249829001691198) (lf 3522875) (lf 3522875))) (node (node (lf 12953329821) (lf 126456051843126) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 1103475376589717516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584129097) (lf 7305631303900850290696) (lf 7584129097) (lf 7584129097)) (lf 3416479)) (node (node (lf 101166882275464) (lf 8486529200181396406336) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027366541) (lf 1130517865746268182) (lf 14027366541) (lf 14027366541)) (node (lf 1728691) (lf 7969687075554907602964) (lf 1728691) (lf 1728691)) (lf 85769020981276)))) (node (node (node (node (lf 548869) (lf 1116978477548601372) (lf 548869) (lf 548869)) (node (lf 1351106279510458380) (lf 1117002666804412488) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716473473078771728) (lf 1130534358689366042) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647175) (lf 9150593961442522431532) (lf 647175) (lf 647175)) (node (lf 1499191) (lf 9150593984532266614870) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 882806693175001126) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426366930954) (lf 900819985864540214) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 106115691323553) (lf 1130480481410842632) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 55528894275589) (lf 131948912214074) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416071) (lf 1130485979774369812) (lf 5436416071) (lf 5436416071)) (node (lf 62129856929839) (lf 7969876220142187741192) (lf 62129856929839) (lf 62129856929839)) (lf 125351036928011))) (node (node (node (lf 106663500726404) (lf 1026906484061798428) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (node (lf 5704933445) (lf 1130512368859136032) (lf 5704933445) (lf 5704933445)) (node (lf 2007229) (lf 7010483406417541988374) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 8855256909476329340980) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1130534359763107882) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 1071957878195994672) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186381) (lf 8855337975369133785142) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644392003) (lf 134702523547656) (lf 6644392003) (lf 6644392003)) (node (lf 9003074083391570215076) (lf 1130525566220091472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 125905692565637) (lf 15301640250) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1103490770289606676) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507191877809) (lf 7010429357724455305228) (lf 132507191877809) (lf 132507191877809)) (lf 7379472334386467536924))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 14362001492) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 138001058660388) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 7231979443291280621590) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576050203) (lf 9150612004428334268512) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513886294) (lf 1130525564072607792) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3424565) (lf 936857586492899398) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 8855419040162426601526) (lf 1826971) (lf 1826971)) (node (lf 11953940565910847266820) (lf 1103512759717183496) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1108016365720846502) (lf 828744803935240200) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 11208532105) (lf 1116998268757901376) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 1130496975025029142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 7969759128750899150860) (lf 2007267) (lf 2007267)) (lf 8043600157037493141532))) (node (node (node (lf 221195) (lf 8855337969871575646252) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 1117018059967332436) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 999900283084193824) (lf 3260685) (lf 3260685))) (node (node (lf 2214780937) (lf 8855446060660679245876) (lf 2214780937) (lf 2214780937)) (node (lf 11732417495893935570990) (lf 1117018059967381604) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123710025179345) (lf 138004682702958) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 8781560010671462629438) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531868) (lf 136351656640566) (lf 123158188531868) (lf 123158188531868)) (node (lf 98531217821735768159698950) (lf 134702523580428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843396968520) (lf 7010528434717234380808) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 85767544340491)) (node (node (lf 58827831894059) (lf 1035933474525855808) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756332376204) (lf 1130525562327777302) (lf 129756332376204) (lf 129756332376204)) (node (lf 2007221) (lf 7674566191972782178324) (lf 2007221) (lf 2007221)) (lf 8265006121918684200988)))) (node (node (node (node (lf 286731) (lf 8265123215508996046876) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 117661166649416) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 1130494776672829472) (lf 16175079633) (lf 16175079633)) (node (lf 1153058410315284664) (lf 7674701299961603538964) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 9150611998930776129622) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043081) (lf 138001058709546) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178785) (lf 972878685722574886) (lf 3178785) (lf 3178785))) (node (node (lf 14698111123) (lf 100062672142390) (lf 14698111123) (lf 14698111123)) (node (lf 106115288670369) (lf 1130485978969063432) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1103500669249847366) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 11611185315) (lf 14362001466) (lf 11611185315) (lf 11611185315)) (node (lf 4899528713) (lf 1103472078591655956) (lf 4899528713) (lf 4899528713)) (node (lf 16108085478) (lf 7674755336560062316552) (lf 16108085478) (lf 16108085478)) (lf 105560230330375))) (node (node (node (lf 2483101701) (lf 1035913683316555804) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 126457259802696) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1103500666699710496) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 6272631657866327261206) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 1035926877187293236) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 1130507971886301232) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375405) (lf 882809992917844030) (lf 3375405) (lf 3375405))) (node (node (lf 103914386137229) (lf 1035927976699134006) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 1103489669972656136) (lf 15235326147) (lf 15235326147)) (node (lf 7449927719) (lf 1130525566756962392) (lf 7449927719) (lf 7449927719)) (lf 3228009)) (node (node (lf 10846928735012479320070) (lf 131948912394298) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311039013061) (lf 1103500665894404116) (lf 119311039013061) (lf 119311039013061)) (node (lf 1153054011731837104) (lf 7674512144379207122956) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7379508363183486566428))) (node (node (node (lf 13221798021) (lf 864785690750566444) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1080983764853276756) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130511269615927332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 8781650060673777647638) (lf 3449251) (lf 3449251))) (node (node (lf 98966516703364) (lf 1080962874132299828) (lf 98966516703364) (lf 98966516703364)) (node (lf 1414164371814563866) (lf 9150621011627589025888) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 138001461477438) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 1071967774337515594) (lf 3359031) (lf 3359031))) (node (node (lf 999903581619568790) (lf 8486511180285328752694) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15369576645) (lf 1103464381473275916) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 7969669054559328321544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 12416589989) (lf 8265123235300205346880) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 138001058545686) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 972878683977744396) (lf 2023651) (lf 2023651)) (lf 8855256896282189807644))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140995116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 1117019159478976596) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 1130507971215212582) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 7969885240535582031904) (lf 3211535) (lf 3211535))) (node (node (lf 5972959253) (lf 8855464075059188760628) (lf 5972959253) (lf 5972959253)) (node (lf 12953575607) (lf 136354743648356) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 1103496270666399806) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522881) (lf 7674737355146901635140) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 1116998268757737530) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1103489670241091596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 909828288926007304) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94561892663307)) (node (node (lf 90068884532267569981440010) (lf 1080969471202246720) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447)) (lf 7896107269240841109532)))) (node (node (node (node (lf 548899) (lf 119857237147676) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 8486511190180933402696) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1130500274231050272) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 7674737328758622568468) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 126458199326806) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007638) (lf 1103490771766001706) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195173) (lf 7969786166841337839658) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 864791191127326774) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 1103472077786349576) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 1103496271471706186) (lf 6778806309) (lf 6778806309)) (lf 3490133)) (node (node (lf 125906229436579) (lf 14630469690) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 1103478675661520916) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958118) (lf 5534689831825006821388) (lf 1958118) (lf 1958118)) (lf 117653516222475))) (node (node (node (lf 2483200005) (lf 9150666010240467468316) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 9150666034429723279432) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1130534359092019232) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 7010528442413815775254) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 8486367063997741006900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1080983764853407834) (lf 12953526455) (lf 12953526455)) (node (lf 745501) (lf 1130512369932877872) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 999903583229689918) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 12214501430) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 1103492968507588616) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 5534689829625983565832) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)) (node (node (lf 88859811120685952352403462) (lf 16643981370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 1130488178931875862) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1153054011597390000) (lf 6051207673089068548108) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 8412526031313100505116))) (node (node (node (lf 581639) (lf 1116987273641410604) (lf 581639) (lf 581639)) (node (lf 3959840803) (lf 1035951066443415636) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571270) (lf 1130514568150859812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 972878684917268506) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 8855401024664405458996) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 9150666047623862812768) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 134703731900490) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1071975470918910040) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 8855464076158700388406) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 1103472078054785036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098343) (lf 6493974564656153624584) (lf 8121098343) (lf 8121098343)) (lf 3506553)) (node (node (lf 828759099600830600) (lf 8486511185782886891584) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027415693) (lf 1103490770423824406) (lf 14027415693) (lf 14027415693)) (node (lf 2056403) (lf 7674521155976508391444) (lf 2056403) (lf 2056403)) (lf 85767544586268))) (node (node (node (lf 11610988677) (lf 8043744281021662281772) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447573) (lf 868436) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 1130512369261789222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7969759141945038684196) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275651919880) (lf 9150620987438333214772) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047604256) (lf 9150666050922397696102) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564909264) (lf 1130534361105285182) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342661) (lf 7969930297422576746566) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 1035937872303685690) (lf 12013838499) (lf 12013838499)) (node (lf 126458200129735) (lf 1103492968776024076) (lf 126458200129735) (lf 126458200129735)) (node (lf 1974509) (lf 1071957875511640072) (lf 1974509) (lf 1974509)) (lf 98961684070411)) (node (node (lf 11544125602) (lf 131954281152576) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 138001058578458) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 828755799856988180) (lf 16712130791) (lf 16712130791)) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 90117) (lf 1035913683047972892) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1035937872303784008) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130517866014703642) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 855785094202769428) (lf 16577650871) (lf 16577650871))) (node (node (lf 385041) (lf 9150566939844758159404) (lf 385041) (lf 385041)) (node (lf 9002839869819446395028) (lf 119861129461846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901717) (lf 1103503965637296166) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 828755801064947750) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 16643981418) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1103500669115629636) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8781623070961850581072) (lf 3293511) (lf 3293511))) (node (node (lf 8338730055520019054755) (lf 119852807913530) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1103512759985618956) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999)) (lf 1116992771199516683))) (node (node (node (lf 1335443) (lf 9150593952646429409308) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1026930673317609544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1103489671583268896) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 8191327227616722354196) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8412724223781565628506) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087627) (lf 1103500667370799146) (lf 6376087627) (lf 6376087627)) (node (lf 3260711) (lf 855785096081817648) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 8043681236124437119030) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1130496974085505032) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 1130534361910591562) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342687)) (node (node (lf 15369412773) (lf 1035953265466703930) (lf 15369412773) (lf 15369412773)) (node (lf 5973286921) (lf 1130507970007253012) (lf 5973286921) (lf 5973286921)) (node (lf 7583965233) (lf 6272559594774731063308) (lf 7583965233) (lf 7583965233)) (lf 136347495776267))) (node (node (node (lf 11074084997) (lf 8486313016404165951532) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491191824) (lf 1035945568885194836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 1103478676735262756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 972878684648833046) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 8265042163909842763828) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 1103500667773452336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326257) (lf 972885284000301124) (lf 3326257) (lf 3326257))) (node (node (lf 1826977) (lf 8412697182392592056374) (lf 1826977) (lf 1826977)) (node (lf 11953868501719538221060) (lf 1130522262853320712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 7674512142180183867400) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)) (node (node (lf 126456052375714) (lf 1008911876090396736) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 1103473178237517846) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 828753600296828940) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819740897981153308))) (node (node (node (lf 13490004101) (lf 105564659515436) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 1035953265466703956) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1130534359360454692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 891813892027105312) (lf 3178765) (lf 3178765))) (node (node (lf 2214780949) (lf 119858847760436) (lf 2214780949) (lf 2214780949)) (node (lf 1564735) (lf 9150621013826612281444) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 134705074077790) (lf 6510288977) (lf 6510288977)) (node (lf 3211583) (lf 7674737351848366751806) (lf 3211583) (lf 3211583))) (node (node (lf 15100813469) (lf 12214681654) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 1130496974353940492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 7674566185375712411656) (lf 8121000009) (lf 8121000009)) (lf 3383707)) (node (node (lf 101166882259080) (lf 1026926275271098432) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906513037) (lf 1103500666028621846) (lf 15906513037) (lf 15906513037)) (node (lf 9224480056518695862450) (lf 6493974571253223391252) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10469457948)))) (node (node (node (node (lf 286727) (lf 10469670940) (lf 286727) (lf 286727)) (node (lf 1351104630041640972) (lf 13422461000) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298454544) (lf 1103472079396962336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905775325369) (lf 972878684514615316) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 1103478677137915946) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 10404369013426299748362) (lf 981884780365168694) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 141300197744817) (lf 1103463281693196296) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 1130514570432561222) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 10773132750418740527108) (lf 136347495596090) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1130488178797658132) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 8191237149027105013768) (lf 61030076833871) (lf 61030076833871)) (lf 136347495383051))) (node (node (node (lf 1089541) (lf 8855464061865049227292) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 1035937872572366920) (lf 4228259887) (lf 4228259887)) (node (lf 5704933397) (lf 1130514567882424352) (lf 5704933397) (lf 5704933397)) (node (lf 1941693) (lf 7231844335302459260950) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 123159932829786) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 134702523875376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7969930285327948841008) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 109963377180726) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 138001058430984) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 1103512764549021776) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301)) (node (node (lf 125906229436549) (lf 126450951569466) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013063) (lf 1130512368053829652) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507057660081) (lf 7231790286609372577804) (lf 132507057660081) (lf 132507057660081)) (lf 8043555121041219354652))) (node (node (node (lf 13221601413) (lf 7379517379178834346028) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 1008926169741606996) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 1103486373316771876) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 7305766419586253045782) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 963869282075836468) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312652513886286) (lf 1103512762401538096) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3473717) (lf 972886383511928902) (lf 3473717) (lf 3473717))) (node (node (lf 1564823) (lf 9150566945342316298294) (lf 1564823) (lf 1564823)) (node (lf 13490495683) (lf 1130534357481406472) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 7010438362724686807048) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 12416589991) (lf 12885590080) (lf 12416589991) (lf 12416589991)) (node (lf 12175328513094792527882) (lf 1103478675795738646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 828759097855049740) (lf 2007251) (lf 2007251)) (lf 8264961085922410414108))) (node (node (node (lf 352267) (lf 109962706092076) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 15301640276) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 1071957877122252832) (lf 3293453) (lf 3293453))) (node (node (lf 5972959255) (lf 9150593965840568942644) (lf 5972959255) (lf 5972959255)) (node (lf 1432179870104240174) (lf 15301689444) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 141302345490649) (lf 1130511271360757822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 7969930293024530235454) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 900825483422728250) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 138001058463756) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621361844068073544) (lf 855785093397463048) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 1116978477548142603)) (node (node (lf 90067113590792198824411146) (lf 8855473088855513284672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129755929673868) (lf 1103512760656707606) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543)) (lf 8486367050803601473564)))) (node (node (node (node (lf 548875) (lf 8412697168098940895260) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 981894677043822664) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 1103475377931894816) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445854497302812229816) (lf 7969849205141493235732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 125358687682646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 1130507971483648042) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 999900283486847014) (lf 3277089) (lf 3277089))) (node (node (lf 119857237680274) (lf 1080963973643714614) (lf 119857237680274) (lf 119857237680274)) (node (lf 7121298999747529801888) (lf 1130488177992351752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1130525565549002822) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 12148056227) (lf 1008926169741606970) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 1130493676355878932) (lf 5436416069) (lf 5436416069)) (node (lf 16108085478) (lf 7969930263337716285448) (lf 16108085478) (lf 16108085478)) (lf 1080969471201902599))) (node (node (node (lf 4630585349) (lf 8855473069064303984668) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1080973869248757832) (lf 7449468971) (lf 7449468971)) (node (lf 5704818709) (lf 1130522264463933472) (lf 5704818709) (lf 5704818709)) (node (lf 17249018049) (lf 6493992586751244533782) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 1080962874132086836) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719541) (lf 8855473103149164445786) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126020317460381850) (lf 1103489672657010736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440941) (lf 891817192172601406) (lf 3440941) (lf 3440941))) (node (node (lf 720662262378037388) (lf 100062672355382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 1130511267736879112) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 1103512765085892696) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 868410) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 1130525562193559572) (lf 114912455598217) (lf 114912455598217)) (node (lf 1085498367919390896) (lf 7969660049559096819724) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 810733700471226396))) (node (node (node (lf 73735) (lf 900814488306401324) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 1117012562409111636) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1103490771363348516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1116991671688134708) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 126458870415456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321431) (lf 134703329247300) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 972891881070067792) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 8855446061760190873654) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 1130485979237498892) (lf 13490495621) (lf 13490495621)) (node (lf 7584145509) (lf 828747002958528520) (lf 7584145509) (lf 7584145509)) (lf 3408249)) (node (node (lf 11879620745) (lf 981890278997311552) (lf 11879620745) (lf 11879620745)) (node (lf 14631395522) (lf 1130507970141470742) (lf 14631395522) (lf 14631395522)) (node (lf 2023635) (lf 6493929535256949604372) (lf 2023635) (lf 2023635)) (lf 9150404801462079504412))) (node (node (node (lf 9887580933094851559428) (lf 1080958476085788716) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915996995749) (lf 15435874388) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 1103489671985922086) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 7969930276531855818784) (lf 3244303) (lf 3244303))) (node (node (lf 5972860937) (lf 9150611980239078457396) (lf 5972860937) (lf 5972860937)) (node (lf 12886466742) (lf 1080990361923174502) (lf 12886466742) (lf 12886466742)) (node (lf 123709622460577) (lf 1130517868430622782) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567))) (node (node (lf 87650737709102135901454371) (lf 12885426234) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 117661167575234) (lf 1130511268005314572) (lf 117661167575234) (lf 117661167575234)) (node (lf 1630363545429098538) (lf 936849886690279432) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94563637493771)) (node (node (lf 11544125602) (lf 1116998268758081600) (lf 11544125602) (lf 11544125602)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679)) (lf 8265042150715703230492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724189696705167388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 8855446071655795523656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698602707) (lf 134702523744288) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 7674755343157132083220) (lf 2105595) (lf 2105595))) (node (node (lf 5435957257) (lf 1080958476085968940) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 14362165334) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006221000) (lf 1130512369530224682) (lf 136354006221000) (lf 136354006221000)) (node (lf 3227941) (lf 855785095679164458) (lf 3227941) (lf 3227941))) (node (node (lf 2214830107) (lf 8855301946572114755638) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933327044768) (lf 1130493675550572552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778560549) (lf 1130517869235929162) (lf 6778560549) (lf 6778560549)) (lf 3359063)) (node (node (lf 12148121765) (lf 1026943867054456890) (lf 12148121765) (lf 12148121765)) (node (lf 4899512329) (lf 1130500273425743892) (lf 4899512329) (lf 4899512329)) (node (lf 1974385) (lf 5682263784414951669772) (lf 1974385) (lf 1974385)) (lf 125351037141003))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1103473179177041956) (lf 52232775720983) (lf 52232775720983)) (node (lf 1157561459784024256) (lf 855785094336987158) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1220629) (lf 8855301945472603127860) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 14630600794) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 1103492971191943216) (lf 794709) (lf 794709)) (node (lf 3211569) (lf 1071961177267748926) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413179532) (lf 8043744286519220420662) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235375299) (lf 1130514566271811592) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 6493920521460625080328) (lf 131407143526567) (lf 131407143526567)) (lf 3441003)) (node (node (lf 12282290339) (lf 900825484228100160) (lf 12282290339) (lf 12282290339)) (node (lf 936859236700815496) (lf 1103469879702585366) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 6272568601973985820684) (lf 974947) (lf 974947)) (lf 8486313007608072929308))) (node (node (node (lf 1122313) (lf 11543199788) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 123152416637012) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 1103496268921569316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 7674728324857902694426) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 117659824472116) (lf 14429642899) (lf 14429642899)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 138002266783818) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 1071978769453793374) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 9150611981338590085174) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 7584145481) (lf 828750301493461000) (lf 7584145481) (lf 7584145481)) (lf 3539321)) (node (node (lf 101166882275492) (lf 8855446067257749012544) (lf 101166882275492) (lf 101166882275492)) (node (lf 13624713357) (lf 1130512368188047382) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 7969669061156398088212) (lf 2056371) (lf 2056371)) (lf 981870486714007580))) (node (node (node (lf 11611119757) (lf 9150548925446248644652) (lf 11611119757) (lf 11611119757)) (node (lf 101716973625493) (lf 1117024657037197396) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 1130514568285077542) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 828759099465662500) (lf 3227927) (lf 3227927))) (node (node (lf 1261056276323024904) (lf 126455917625396) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 175926223028272) (lf 131956831289446) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909216) (lf 1103490773510832196) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162439) (lf 8191291226307494019142) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 109958276907066) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121538) (lf 1130514566540247052) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177901) (lf 7231979435594699227144) (lf 16175177901) (lf 16175177901)) (lf 1116991671687872523)) (node (node (lf 1400994) (lf 136352327729216) (lf 1400994) (lf 1400994)) (node (lf 7449731147) (lf 1130507970409906202) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 7010528441314304147476) (lf 16712130775) (lf 16712130775)) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 85769021194268) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 109958277005384) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1130522264061280282) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 119858310889516) (lf 647185) (lf 647185)) (node (lf 9002857884217955877012) (lf 8412724221582542372950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 1130525563401519142) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073))) (node (node (lf 10404224881745549475850) (lf 136351522422836) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115691389105) (lf 136355548954736) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1130525565414785092) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 8781650096957661364312) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 123151745450042) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 7453367386077380771848) (lf 62129856929895) (lf 62129856929895)) (lf 12214255627))) (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 8855464086054305038408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981902380672499858) (lf 1130511269347491872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 6493974572352735019030) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 7379517383576880857140) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087579) (lf 1130522265135022122) (lf 6376087579) (lf 6376087579)) (node (lf 3309863) (lf 936849889374634032) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 8265042165009354391606) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 1103500669920936016) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3514795)) (node (node (lf 15369281669) (lf 1080989262411497530) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 1103489670777962516) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303419363537) (lf 6493920523659648335884) (lf 141303419363537) (lf 141303419363537)) (lf 1117024657037197319))) (node (node (node (lf 13221568645) (lf 8855247897879028072492) (lf 13221568645) (lf 13221568645)) (node (lf 11216124835161333678096) (lf 1080981565829988436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 1130500274499485732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 999900282413105174) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626131) (lf 8486403092794760036404) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711688377) (lf 1026943867457142880) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 1130522265537675312) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375413) (lf 999906881764573252) (lf 3375413) (lf 3375413))) (node (node (lf 1269911) (lf 8486484158687564480566) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 1103503963624030216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 7969660047360073564168) (lf 135805189808295) (lf 135805189808295)) (lf 3342703)) (node (node (lf 11879637157) (lf 1035933474257272896) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 1130494776001740822) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 828755799320117260) (lf 2023669) (lf 2023669)) (lf 7379517370382741323804))) (node (node (node (lf 13422895236) (lf 900814489111822380) (lf 13422895236) (lf 13422895236)) (node (lf 819754100241744018) (lf 125351439925332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 936849888300892192) (lf 3195149) (lf 3195149))) (node (node (lf 1543675913) (lf 8412724202890844700724) (lf 1543675913) (lf 1543675913)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 138003608961118) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 7969885257028256448574) (lf 3244351) (lf 3244351))) (node (node (lf 15101075617) (lf 9150666024534118629430) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 1103478675124649996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098313) (lf 7969714090555602108424) (lf 8121098313) (lf 8121098313)) (lf 774704900767711243)) (node (node (lf 1400875) (lf 9150611986836148224064) (lf 1400875) (lf 1400875)) (node (lf 129756332376260) (lf 1130522263792844822) (lf 129756332376260) (lf 129756332376260)) (node (lf 2040053) (lf 828750302298767380) (lf 2040053) (lf 2040053)) (lf 864776895999770652)))) (node (node (node (node (lf 548871) (lf 9150548916650155622428) (lf 548871) (lf 548871)) (node (lf 1351106279510409228) (lf 8265105225299742343240) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206729) (lf 1130493677161185312) (lf 15101206729) (lf 15101206729)) (node (lf 141303956054201) (lf 7231979442191768993812) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9961593105863934033926) (lf 8486529189186280128556) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638307581975) (lf 8486529212276024311894) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 1130500274902138922) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467))) (node (node (lf 14698127515) (lf 1008906378532044854) (lf 14698127515) (lf 14698127515)) (node (lf 141300197744801) (lf 1130484879457419272) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789635) (lf 1103496271203270726) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 10773348923200854310916) (lf 688186) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286983) (lf 1103469879568367636) (lf 5973286983) (lf 5973286983)) (node (lf 13503521126143398363182) (lf 7674737322161552801800) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 475147))) (node (node (node (lf 872488965) (lf 9150611967044938924060) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 8855473093253559795784) (lf 7449485359) (lf 7449485359)) (node (lf 5973385285) (lf 1103496268653133856) (lf 5973385285) (lf 5973385285)) (node (lf 1153058959936815292) (lf 7674566193072293806102) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10403094675) (lf 900818886352912436) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 8855464095949909688410) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868874) (lf 138001058758704) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638229) (lf 1008906378532257846) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1103486371437723656) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 1080990361923141690) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 1103496267847827476) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 7305577262904345001996) (lf 141303419117745) (lf 141303419117745)) (lf 8486276978811053899804))) (node (node (node (lf 11074183301) (lf 8043600165833586163756) (lf 11074183301) (lf 11074183301)) (node (lf 16174817457) (lf 1026940568519524436) (lf 16174817457) (lf 16174817457)) (node (lf 135804653084887) (lf 1130507971080994852) (lf 135804653084887) (lf 135804653084887)) (node (lf 3350935) (lf 7674701301061115166742) (lf 3350935) (lf 3350935))) (node (node (lf 98966516703378) (lf 1026919677798547508) (lf 98966516703378) (lf 98966516703378)) (node (lf 1414164371814629418) (lf 1035951066711900256) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422495310) (lf 1130534360165761072) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3506485) (lf 1071965575314260038) (lf 3506485) (lf 3506485))) (node (node (lf 1826967) (lf 119858981978166) (lf 1826967) (lf 1826967)) (node (lf 125907571876035) (lf 1103463281961631756) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 7305586267904576503816) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315)) (node (node (lf 11879637129) (lf 8855401031261475225664) (lf 11879637129) (lf 11879637129)) (node (lf 12175328519692063694858) (lf 1130500273559961622) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219)) (lf 8412535038512355262492))) (node (node (node (lf 614411) (lf 963864884029325356) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 126450951569492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401685) (lf 138001058676774) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 7231979448788838760480) (lf 3326221) (lf 3326221))) (node (node (lf 5972877321) (lf 123157382692916) (lf 5972877321) (lf 5972877321)) (node (lf 1432179870104207406) (lf 9150666049822886068324) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 123710025179297) (lf 1130512370872401982) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 8191327250706466537534) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 981890277923356730) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1103486371706159116) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361844068057160) (lf 882806691161735176) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 810742494416699403)) (node (node (lf 90068884478223274941366282) (lf 9150620994035402981440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332327052) (lf 1130534358420930582) (lf 129756332327052) (lf 129756332327052)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495)) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 981870487788011548) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 119860189937736) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430984) (lf 1130496975696117792) (lf 131956429430984) (lf 131956429430984)) (node (lf 1121531563521802424) (lf 8781505944386189901844) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 8855473077860397006892) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 8855473100950141190230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454570696) (lf 1103489672254357546) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522851) (lf 1071957877524906022) (lf 3522851) (lf 3522851))) (node (node (lf 1286173) (lf 12214288438) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 1103469878763061256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 1103512763877933126) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342673)) (node (node (lf 15369281699) (lf 1026940568519524410) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 1103473178103300116) (lf 44535120437257) (lf 44535120437257)) (node (lf 1966319) (lf 8191291192222633558024) (lf 1966319) (lf 1966319)) (lf 12885426183))) (node (node (node (lf 2483134469) (lf 9150620974244193681436) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1117002666804592712) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 1130525562998865952) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248952545) (lf 828753600967917590) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013723795) (lf 12080070708) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 9150621008329054142554) (lf 12416639157) (lf 12416639157)) (node (lf 794715) (lf 1130511270421233712) (lf 794715) (lf 794715)) (node (lf 3457325) (lf 936853188446388286) (lf 3457325) (lf 3457325))) (node (node (lf 846764701413228692) (lf 1080963973643927606) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 1103490769484300296) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (lf 3342697)) (node (node (lf 10847144912192639614982) (lf 1117024657037197370) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 1103512760522489876) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445818464107209818288) (lf 8191020978444014092300) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 8043591149838238384156))) (node (node (node (lf 188423) (lf 981879282807029804) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 14630469716) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1130512369127571492) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 882806692369694746) (lf 3383707) (lf 3383707))) (node (node (lf 5838921751) (lf 12080283700) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 1080987063388291168) (lf 12953559221) (lf 12953559221)) (node (lf 14967070935) (lf 134703463465030) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 999913478834339920) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 123157516910646) (lf 4362346525) (lf 4362346525)) (node (lf 125907571875973) (lf 1130488178260787212) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 7231817306008113594376) (lf 8121016421) (lf 8121016421)) (lf 3424633)) (node (node (lf 12416491657) (lf 9150566950839874437184) (lf 12416491657) (lf 12416491657)) (node (lf 14027415749) (lf 1103489670912180246) (lf 14027415749) (lf 14027415749)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (lf 100066027552796))) (node (node (node (lf 9887652990688889487364) (lf 1116987273641623596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996995733) (lf 131948912394324) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973401673) (lf 1130511269750145062) (lf 5973401673) (lf 5973401673)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 125356405981236) (lf 5972959241) (lf 5972959241)) (node (lf 1581121) (lf 1117019159479009382) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 1130522266477199422) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 109956800512058) (lf 11208532131) (lf 11208532131)) (node (lf 126457260597442) (lf 1103490769752735756) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630361895557480490) (lf 972878683709308936) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981879282806915079)) (node (node (lf 11544125602) (lf 12885770304) (lf 11544125602) (lf 11544125602)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7674593213570546450452) (lf 7986798647) (lf 7986798647)) (lf 8486403079600620503068)))) (node (node (node (node (lf 1204357) (lf 8486511165991677591580) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 9150593976835685220424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 138001058627616) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 7969930269934786052116) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 1116987273641803820) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 9150666042126304673878) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570696) (lf 1130514568553513002) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3162407) (lf 972878685991010346) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 9150449851752004452406) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 1103473177297993736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 1103500669518282826) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408215)) (node (node (lf 11611185285) (lf 1035951066443415610) (lf 11611185285) (lf 11611185285)) (node (lf 5973352521) (lf 134702523645972) (lf 5973352521) (lf 5973352521)) (node (lf 7584211025) (lf 5903624713299868942348) (lf 7584211025) (lf 7584211025)) (lf 7114227723))) (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 136352864600136) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 882806692101259286) (lf 3187075) (lf 3187075))) (node (node (lf 3557007381) (lf 105565196386356) (lf 3557007381) (lf 3557007381)) (node (lf 16711622839) (lf 9150666044325327929434) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 1130514568956166192) (lf 794653) (lf 794653)) (node (lf 3244337) (lf 891820490707484740) (lf 3244337) (lf 3244337))) (node (node (lf 1319067) (lf 8486466144289054965814) (lf 1319067) (lf 1319067)) (node (lf 8338874188302428700867) (lf 1103496267042521096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)) (node (node (lf 15503515811) (lf 8412616123096857378880) (lf 15503515811) (lf 15503515811)) (node (lf 972888033719779464) (lf 1130491477466808342) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974899) (lf 6493929530858903093260) (lf 974899) (lf 974899)) (lf 8855247889082935050268))) (node (node (node (lf 1140924421) (lf 8043645201829859950636) (lf 1140924421) (lf 1140924421)) (node (lf 12148170915) (lf 1080987063388209236) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1103500666968145956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 981883681927544884) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 136354475212896) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018385) (lf 134704134553680) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 7305793463174249873470) (lf 3440955) (lf 3440955))) (node (node (lf 6510092321) (lf 125356540198966) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 1103473177566429196) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 7010483398720960593928) (lf 8121016393) (lf 8121016393)) (lf 3187075)) (node (node (lf 96768164659336) (lf 9150593972437638709312) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906463885) (lf 1130514567211335702) (lf 15906463885) (lf 15906463885)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795)) (lf 1008892084880883740))) (node (node (node (lf 94568470126724) (lf 117659287601196) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915996881045) (lf 16107044948) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 1103496269055787046) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 1261056276323008520) (lf 1080962874132480052) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926223028256) (lf 136354877866086) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 1130512371275055172) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211591) (lf 8781587036667273412678) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 1080973869248479290) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1103496267310956556) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 7305766411889671651336) (lf 1941733) (lf 1941733)) (lf 12080021515)) (node (node (lf 1417261) (lf 963880277192114248) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130511268944838682) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7674611227969055965204) (lf 16712130743) (lf 16712130743)) (lf 981870486714220572))))) (node (node (node (node (node (lf 286725) (lf 1080949679992766492) (lf 286725) (lf 286725)) (node (lf 1351106279510458404) (lf 1080973869248577608) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 1130525562596212762) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147481) (lf 891813891221798932) (lf 8121147481) (lf 8121147481))) (node (node (lf 385035) (lf 8855446056262632734764) (lf 385035) (lf 385035)) (node (lf 9002857885867424645268) (lf 8855446079352376918102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1103512761730449446) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 855785095410728998) (lf 3162395) (lf 3162395))) (node (node (lf 10404368996933625331722) (lf 864791188308705334) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115691389089) (lf 1103458883646619656) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 1103512763743715396) (lf 6778806307) (lf 6778806307)) (lf 3162443)) (node (node (lf 55528894341157) (lf 126450682986554) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1103464382010146836) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856929871) (lf 7674728314962298044424) (lf 62129856929871) (lf 62129856929871)) (lf 5637619723))) (node (node (node (lf 1597603) (lf 8486529180390187106332) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 9150611991234194735176) (lf 3288719403) (lf 3288719403)) (node (lf 5973385299) (lf 1103490771094913056) (lf 5973385299) (lf 5973385299)) (node (lf 2007277) (lf 828750302432985110) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 8486322028001467220020) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8855446081551400173658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 1130525563669954602) (lf 6107521051) (lf 6107521051)) (node (lf 3326247) (lf 972878686393663536) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 8486403093894271664182) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 1130500272620437512) (lf 5570650179) (lf 5570650179)) (node (lf 1099004218327990436) (lf 1130522267685158992) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391845)) (node (node (lf 125906229502117) (lf 1117018059967332410) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 1130511268542185492) (lf 119310502125765) (lf 119310502125765)) (node (lf 141303419363505) (lf 828743704692031500) (lf 141303419363505) (lf 141303419363505)) (lf 16643981323))) (node (node (node (lf 10000375941) (lf 9150395803058917769260) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 1117010363385823316) (lf 12953460909) (lf 12953460909)) (node (lf 119311441748167) (lf 134702523777060) (lf 119311441748167) (lf 119311441748167)) (node (lf 3285391) (lf 1071957876451164182) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 8855337974269622157364) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 8855464099248444571744) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 52232909938767) (lf 1103503966308384816) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 1071964475802632260) (lf 3391797) (lf 3391797))) (node (node (lf 1564827) (lf 981884781439172662) (lf 1564827) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 1130525561388253192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 6493929528659879837704) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 12416508069) (lf 1080969471202066496) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1103475377260806166) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 7010528436916257636364) (lf 2056437) (lf 2056437)) (lf 819740899725983772))) (node (node (node (lf 106507) (lf 8486403088396713525292) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 1080989262411497556) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1103478676869480486) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 972878685319921696) (lf 3244301) (lf 3244301))) (node (node (lf 5972877333) (lf 8486511179185817124916) (lf 5972877333) (lf 5972877333)) (node (lf 35738356211759) (lf 1080989262411546724) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287299617) (lf 134706147819630) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 8781541996272953114686) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454621) (lf 131953610063926) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 1130500272888872972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621357445350457416) (lf 828753600028393480) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 85765799510027)) (node (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362766885004) (lf 1103503964563554326) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007269) (lf 7231844334202947633172) (lf 2007269) (lf 2007269)) (lf 8043645193033766928412)))) (node (node (node (node (lf 155659) (lf 117658213859356) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 9150548940839411433544) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 1103473178908606496) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315284696) (lf 7305766418486741418004) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1140957193) (lf 1026915280154820652) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161687) (lf 8855464093750886432854) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930391) (lf 134702523826218) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 1035927976698921014) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557105825) (lf 1103464381204840456) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1130517868967493702) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 10773348927598900822020) (lf 981902372551442490) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 1130491477332590612) (lf 48933166964745) (lf 48933166964745)) (node (lf 16108085478) (lf 7969885227341442498568) (lf 16108085478) (lf 16108085478)) (lf 105558753935371))) (node (node (node (lf 1409359877) (lf 125354795368476) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 9150620998433449492552) (lf 3154468903) (lf 3154468903)) (node (lf 5973385237) (lf 1130517866417356832) (lf 5973385237) (lf 5973385237)) (node (lf 17249018097) (lf 7969714098252183502870) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 1008905279020417076) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9150612001129799385178) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 1103486374122078256) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309867) (lf 8781623053369664536624) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 1026920777310175286) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 1130507969201946632) (lf 14161584323) (lf 14161584323)) (node (lf 7449927751) (lf 1103503968992739416) (lf 7449927751) (lf 7449927751)) (lf 3178857)) (node (node (lf 1368103) (lf 15435874362) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 1130517865612050452) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153054011731837136) (lf 7453151215494289850380) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 8855211860285916020764))) (node (node (node (lf 13221666949) (lf 100067101294636) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 1035947767908483156) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610110881943) (lf 1103489671851704356) (lf 122610110881943) (lf 122610110881943)) (node (lf 3416479) (lf 7969849206241004863510) (lf 3416479) (lf 3416479))) (node (node (lf 98966046916740) (lf 1035926877187506228) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414164371814629402) (lf 8855473106447699329120) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 134702926594110) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522869) (lf 936859785516154954) (lf 3522869) (lf 3522869))) (node (node (lf 1827007) (lf 8412724203990356328502) (lf 1827007) (lf 1827007)) (node (lf 15369543875) (lf 1130484879725854732) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 7674521149379438624776) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 12416508041) (lf 117660629778496) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 134702523662358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 936849886958714892) (lf 2056439) (lf 2056439)) (lf 8486322014807327686684))) (node (node (node (lf 1155085) (lf 1008900880974118956) (lf 1155085) (lf 1155085)) (node (lf 169328347742228) (lf 1080990361923141716) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769431) (lf 1103486373450989606) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 7674737335355692335136) (lf 3162383) (lf 3162383))) (node (node (lf 2214764553) (lf 8486529193584326639668) (lf 2214764553) (lf 2214764553)) (node (lf 1432179320012849198) (lf 131956697071716) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 8781650082664010203198) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 105560230330426) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1130507969470382092) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 891813890416492552) (lf 61030076604459) (lf 61030076604459)) (lf 94561892663303)) (node (node (lf 90068884532267570048622602) (lf 126456722931776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 6493992585651732906004) (lf 8121147479) (lf 8121147479)) (lf 900805693018800156)))) (node (node (node (node (lf 548883) (lf 9150566931048665137180) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 8412724213885960978504) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1103478676466827296) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 7674728321559367811092) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 9150620983040286703660) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 9150621006130030886998) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159866687688) (lf 1130511270018580522) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178789) (lf 828759099868315690) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 7379562420672666271798) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 1130491476527284232) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 125905692565667) (lf 119853881704506) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 1130496974890811412) (lf 5973286981) (lf 5973286981)) (node (lf 16108085478) (lf 8191327221019652587528) (lf 16108085478) (lf 16108085478)) (lf 12885426187))) (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 13422641224) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1103512761327796256) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 6494019608349008805910) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161207443) (lf 7379562419573154644020) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 126458467762266) (lf 136901614297269) (lf 136901614297269)) (node (lf 745557) (lf 1103490772168654896) (lf 745557) (lf 745557)) (node (lf 3522861) (lf 972881985465417790) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413228684) (lf 1116992771199762486) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 1130512367248523272) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563297027211302) (lf 5460866824533992112136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083)) (node (node (lf 10847144912193109417990) (lf 16107044922) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013001) (lf 1130534358286712852) (lf 119311039013001) (lf 119311039013001)) (node (lf 1153054011731607728) (lf 8781316788803793485836) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8264952078723155656732))) (node (node (node (lf 319495) (lf 94565114003500) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1026943867054456916) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1103492970386636836) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 936849887898239002) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 8412679166894570913844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 15033253984) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373654) (lf 138001998348358) (lf 123160269373654) (lf 123160269373654)) (node (lf 3473719) (lf 1071971072872398928) (lf 3473719) (lf 3473719))) (node (node (lf 6509830173) (lf 8486529194683838267446) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 1130491476795719692) (lf 15369543813) (lf 15369543813)) (node (lf 6913040457) (lf 7674539163777948139528) (lf 6913040457) (lf 6913040457)) (lf 3449251)) (node (node (lf 12416589961) (lf 119859653066816) (lf 12416589961) (lf 12416589961)) (node (lf 15906513099) (lf 1130511268676403222) (lf 15906513099) (lf 15906513099)) (node (lf 2056419) (lf 7305586274501646270484) (lf 2056419) (lf 2056419)) (lf 900805692213379100))) (node (node (node (lf 10537246853) (lf 11543412780) (lf 10537246853) (lf 10537246853)) (node (lf 99517816152213) (lf 136347495776340) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 1103490771497566246) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323024916) (lf 8855473082258443518004) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356162593) (lf 15435907174) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 1130525565012131902) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 8191291225207982391364) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 963880277192015930) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575462789314) (lf 1130512367516958732) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175177957) (lf 999900281473581064) (lf 16175177957) (lf 16175177957)) (lf 1116987273641295883)) (node (node (lf 1409195) (lf 9150666030031676768320) (lf 1409195) (lf 1409195)) (node (lf 5302214727) (lf 1130500273828397082) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 6494019607249497178132) (lf 7986667575) (lf 7986667575)) (lf 8855337961075482624028)))) (node (node (node (node (lf 1335429) (lf 1008892085552283676) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 1103486373048336416) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 8191291198819703324692) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 11543593004) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 1103496269324222506) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211559) (lf 7231979454286396899370) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1130522267282505802) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 15369347237) (lf 1080987063388209210) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 138001058529300) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210993) (lf 6051198665889813790732) (lf 7584210993) (lf 7584210993)) (lf 136347495596043))) (node (node (node (lf 9463472261) (lf 7379508371979579588652) (lf 9463472261) (lf 9463472261)) (node (lf 11215908654132681342992) (lf 1008923970718318676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1103475378200330276) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 891813891356016662) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 900818887158333492) (lf 5704491029) (lf 5704491029)) (node (lf 12953526453) (lf 131956025983066) (lf 12953526453) (lf 12953526453)) (node (lf 696349) (lf 1103496269726875696) (lf 696349) (lf 696349)) (node (lf 3260721) (lf 909834889216999492) (lf 3260721) (lf 3260721))) (node (node (lf 1319063) (lf 8855401025763917086774) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 1130517864806744072) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 15503646887) (lf 8486403099391829803072) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211819656) (lf 1103472078725873686) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091)) (lf 9150395794262824747036))) (node (node (node (lf 4899086345) (lf 864785693569187884) (lf 4899086345) (lf 4899086345)) (node (lf 12148170899) (lf 1117015860944044116) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1130525563267301412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 7010528447911373914144) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 8855419039062914973748) (lf 14429905047) (lf 14429905047)) (node (lf 12684992669) (lf 1035953265735155812) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 138002669437008) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 7674728344649111994430) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516209168) (lf 8855473083357955145782) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687948871) (lf 1130494775330652172) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098341) (lf 7231844327605877866504) (lf 8121098341) (lf 8121098341)) (lf 3219847)) (node (node (lf 101166211170440) (lf 123158187999296) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906513093) (lf 1103496267982045206) (lf 15906513093) (lf 15906513093)) (node (lf 1859763) (lf 7674539170375017906196) (lf 1859763) (lf 1859763)) (lf 1035913683047759900))) (node (node (node (lf 139275) (lf 8412697176895033917484) (lf 139275) (lf 139275)) (node (lf 9002857885867424759972) (lf 16643981396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 1130517866820010022) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 12080463924) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 1117024657037197418) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214162190496) (lf 1130514570298343492) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227975) (lf 8191327255104513048646) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 1117002666804314170) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1130517865075179532) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 7674701293364533772296) (lf 15906676909) (lf 15906676909)) (lf 864791188308672523)) (node (node (lf 26941055131685) (lf 1008916274136907848) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130512368456482842) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 7010555462912068419604) (lf 16577781975) (lf 16577781975)) (lf 1008892084881096732))))))
set_option maxRecDepth 524288 in
private def p34494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f262008143194d3f1e5ff8f5118013eee7dd808c9f8b01c411f8fc38cca3ef63af86ba801b00340e3800d029605040e48fbd17a13f0633d8fbf8e9e19ca7decb2b01d230727ddc67704861b0632586c08d5300241b1400b845a186411f8f850d72002c02a80590c7a2f245ed86a91ea207b47dcc56f17b93ede034806b17e922064408c489f6b04ac7bf488183fe3242006c14b028200345e08c0d01d231240e78b1a8103045408b807d008e2e4a006c1410296003460c8bcd01d22c9c0e78cac801b07a47d8800d1f5e05bc119806b0282051c0a5814f0c3e187410e86190bae173c0ff808111020a6c17981c305ea08fc2a386b91ea218f435481ed0ade2f7402a8f7691033ed4040c081013a02844408c2f07b230aa7dac23300d63ed435c863d0cde2f446728055080202327dac233048216845e88cdf00aa22041ec8cda9f5f05040a3814b029e32345fa8bc9194e3054116806900aa100404e808d0cde18f435c8c91045a0a6c17982f51f2b167c122468b8e821a2a440c23300d618641fd856f110207b435586410ce2023404e8bef095630d2006c147004e007c30f861d1f6208740f4861b0c3206ec17982f500fa053c0a58141022a0f4c18e81cf0b6200347ca8bcd17822ee45ee8be903fe15bc25588809f2b01547bb856f113e15bc30c8f9503fe2fc462f84ab0b3e2ae27cacc1901d22c9a006c00d179131466288b1b070a31527bbc23300d632f462c8c2b1a4207fc04e84011f09003660a8c8d17ea329c64e809d045a01a40548401095600320f4c61f0c3a07a47bb8f951f5e3ece10e8fb182fa07ea7d7cf951f5633a27d6c52d06d13eae1828fa385360bca7cacc891f5633347d681e91f460844654822f00d6015c0a78d351efa023433986450d423e1c1448f949f5b3eac66681411872025c5a5814b1f5a3e567ca82f29f5b176c2e781d705593eae7bb8c63191205b40f481fd028e30240348fab1f5202740a08c389f573df40a78d349f5308a402b808d1f0a19cc17a864505e61a8414481b09eef3e8c0f481fd042608546548ccd00d6089c0a7814b028234d45f68c391efa015404e808d0ce619143508f7719123e147c382f505120bca7bbcfa303d2084c654806b042a3334113814f1a6a3df40a58bed00aa050461c809d011a19bc31e86b903fa08fc17a8f7705e51dd63ba869c9f173e147be8f8a9f4f1d7434e4fa383d23e840a08c390c3e18747d1822302962fb407481d316953e963af86889f472e140f48fa1028230e4048806703fa186410781fb18c6009c01a81471812046403886630c7a1a1c0a7814b07a634d45f68d23015212ac0834fa18c3e18747cfc2211f3b08947cdc17703f51bee3ae86fa9f330fc402c808d0cde19cc31e86450e1a1bfc20284c306c11c2e04686478d121d7c338400d820e1a2434586410c8e19c4385808d001a0f220f4cce9028230e40f48ccd060a0bcc14e8bed03ae03a45a541e983ee32a40f481ff18c630e40ea8b4b02963e5e0748bec9f2719f443cc7410d451dd63ae865683d33e4c30c877503ee32a42ec85cf029e052c0a381411a6a2fb460480a903d2348c7a88d1708c610fc43c4f938c3217642e7814f0296051c69a8bed181212ac6918f511f26345a7cac30519d13e4e231843f10f93e4632586a49f1f059c27e47398ec21ce27c6c6a5011a192c33b4f8b828634d27c4c29d060e0bca7c3c17103613e1611f8f83811a3e0635c875d0cdd1eae30c80a1047e1ae431e866f011a0fbc1f88f7a83d3302461c8bb71efa01a430f86190956220442a81e90f56041c09b86890d16190432386710e160f240468323013e34241f08d2c976f045408b8119176e2e147bfc04700f93df630c83fd07f23dee68b8f511a45220e43a84b711053de60d18f4e9eef0a6c6744f75881a16ba7b9c5990b613d7e7af86d89eb73d6c36c4f7184aa3dbe304826b1edb1d4c7b5c7610d8d3d9e2f48f669ed30b743164f6784b60a027b2c5e50c5e1842375c5e50c5e183a0bcc1790051195632a86ea9ec7057417e4f618caa1bac17e46d18dd61b263b186d08ca31b2417e86510ddd3d7e3b186c49ebb094c135468581aa0a52329c6530d093d6e3b187509eb31794307471b8ec61c6a7abc7570d913d5601180250a293d4e2eb85c91e313cfe1f885a31e7d3d4619983d29e9f17a415f82d504fd39ce7a78e71071239ca7a7c39d071a39ba6c7cf4f1b260e246c746178c62185a7a7c39d071a3632000c007000208a40d98f4d84823d2e34e875d0d713d2616b862c9e8f0dd42ff837282f71d0433e417982f205ec2f1445b8bfe0dd422d4f458bf6135a7a1c3b700c9109605884249e8317442ee845c9e7f0024000838906c23cbe79784069e7b18cc30b4f3b8bf21852204c3ef08113ce61da80649e6f050c7954f358156032a799c4930c2d3cc62f286169e5f1bec796c75d0e19118623085d308b513de27b862c9e572cec2558b469e5317a40d1852a9e4f0e94792c32b06e93c8e1d683749e430ecc0324f1f875a0dca78ec41d083e17842e5827f033306ac0cc80289e370b7c3164f1985b218b278bc17d03e51c9e3b087269e2b150c7844f138bde11dc3044f119e2229742358a869e2311bc23d8a449e1f17c43044f0d8c1216f413445898b0e16240464f0b84ae0b941664f0982fa070a783c23d040d) (ReplayFast.packedGroup 6 0x7dc5fa4b8ba08e2e2c17185c70bae18744b1904520aa2fc482b82b520a1415e30f85c70bb6175c30e827f20a141565fc81d105722fdc4fa82f720a704fc5f74b8ba08e0b8c0fe861f0c360b944fa905317f2074415f8bf7063223fc1008b551f6a2e2c0608a78a0a7171c2ed85d70c3a2fc47a7905191fe412e0c3852515d5411e171861f0b8e175c30d861d20960b944fa904d208e0b14581813d063209345808525209f157c57550478c3e186c823504d8c3e186c823861f0c360744824504b828a0b8c8225049827a0c62823c13d062d41162e385db0bae173c30e896305560ac415e81c7037e2c0c2928af70aaa2baa821cfb5063941060eb81d517ee07fc5f8503f813e023281ec0e917a540ee30c80ad024e044a81ccbf50ade3002795cf2b162540de2dc85949fff3ffc11d861f0c3640dc81682f2a06f3ffc81585db0b9e40d60a582aca067175c2e790318a9a1662815c23b00fe187c30d902b205b050418e502b85e606fc2cc4fff83ee08ec7ff807f0282052c0a3814f0b3216547db859b2056073c2a1864f20622f245888bbd17d2089c029902d1f0540c632780552062305461a8c29044e0ff47c1503180aa40bc1138f83205a03a45a3502f81d22c8a816c3fd07f22cdc8128d0aa05718642eb85cf178a31946088c850a9a0154113809d1ea23e0c1fc8c7a8c8b0ff41fc8644a05340a48158b4f022e2d52815c11f02322e2a814cb8f17de04745ab5027813a2d5a7ffd029203605040d781f70bae173c8138093014202742cc8b57185e3ffc2a64b939726038c5e05029a03605040fb864f204f08a40d780570bae173c0a785990b2a166c0a3854d1f6e0d6c8138f8320420fe465350278452015c2cc85950a5a166c7a68faea03708ec03f49b1a03626c45b150258c323d44811c0e917b5408630c8c9d1ea2326a80fcfa9005a01ca80ec74f0d41406e1028201188140263a7865a9f83186459d8f51166d191663d8f5118f1190602a808d1f82035a03fc00d03d218642eb85cf00fe052c322901b18f62f148048f510aa231e48088c6500d60ffc02a822d0c3a186c2d8859f0a5e19047c1501b83d201fc00690198c3a186c2eb85cf202f16c42a485310b3e2bea80ac7630db1404e3208898a02318640fd802707a5401e0fb8c9c9fdb0cb41f64fd980ce081403a4fa98c323d44803464f813a026458b464583d219142b7864f00fe00348084645a0263f64327805703d20fec036807f045a3ea40fb8fed0282305404686730c8a1a840748b2303aa3104298816d03653fb60fb809d028230527d4cfd90c9e015c0f483fb00da01fc116861f0c3a07f47d4821d03aa2c8c2cf80991f053ea67d081fd0c9e07a41fd806d00fe003430e861b0bae173c0fd814102d6051c7d4809d17de16c42a4859f0a623fb2809c64f03d20fec036814b00fe00348098bc903ee07ec0a081fd02d62ef404e8fa8a02715bc8084fbd8d563ef412050118c3a186c2eb85cf0b6215242cf853115e53f66006814b02823f62807c43b150126c60ff8b5a91fb0104032464f801a31b40f4800d00fe052c8078c650ade0b8c8088c11060e0bcc15e82b50c3a186c2eb85cf0b8e16c42a4859f15e626c457f88fd13f2155412a82fd15ce1bb4292864f030a1b1c134501183d2003403f814b201e31945e2805507f601b4116809d0b3e3e0c0ff8c3d03aa03a458f500f978a01541fd806d045a07dc0fe814118223f3e04e8fcea01b31ec29a8d0a8ccb1d7c3324f839f060902805c52f18f14026050809318fe0f645af50079a1e0f645bb50058c322fcc60085351ea22ffa801c04900f94006035805702e23ebc0f6869f0ebe1aaa7ffc03f1ffb0eb40324fbf9f7e1a827fdc16706393fe602b8fae8c8319045794fed80f63fb27fbc119011a01cc7fac66f0eba198a7f9c093040a09027f8c03f00f93fbe3d687bb030e209a7f6c619156626b408188329fd701947f4c61f007e010409c464d87f60ffc685464b8e0a023432686788c7b1a74352863d0c96195c38186a89fcf19cc0464fe5811a19bc339863d0c8a195c37f86a98d5201827f1c08d06c619cc7f0c74f0dfd3f7e35287210e053f7602b805918f13f6e0d98fd582d607ea7d7c171036501fe0a5807e998315bc25583cc8c83079c4d6407f979a3f5403f8faf03d22dac0068c69046e175c2e7814f028e05046648bf7183202a404f809719822c9c7ec81d50a9214c43204fd98c3e186c2ed85cf055a0c74179464180ae31140b681b30d3e1a94320864b0c7e1c0c7ec831f003600f41f08cb49fb318641e98f23197a32e47ebc325087e0da27eac1e916d60034634823700ae051c5fb8069011a19cc32286a10a6206cc0b5817103f632327e9c53506c53ebe0f48b6b001a31a411b80571f422d9c0fb8c8d1f5e05c411b80570ce619143508fd18a6206ca7d7c067028202340488c1896d718641fd83ff197a3d4465c43cb8ade0c9425583ce811315bc19283ca801b07a47d7800d0282187c30d8089063a0bcc152814f195a08cc0358b6b0402024c6728bd1080201547e7c08d0cde18f435c859f048102267d081f7038e0a6c0e782f305ea053c0a580891f9e3ddc5ab8b5301d22c227e7cc19164e3f360748bcc9eef01ac10080930015022630c808907f610041ff8f771f973d446894faf801a3e840fb8faf03d1)) (q (ReplayFast.packedGroup 6 0x10fc4c84fd79f62419407f885f027a3f5c2b790ad81d2305284fcc63038e33a27ebd065027a427c2cc80530a5a3f5c855c54301d230a284fc0e9187141963bf80ff10be04f40a48147028a014c5e28bbd17a62fa47d8809721122f240358231011a19bc339875d0e9e195c37f9065051242345ee856f0d522fb2846c0530c323d441e98bdb004e0c7c19681c317ae14b4843c38506c541960a2814917d242240a38bd30efe2f147d88bc9046204f45de809700a601ac04686750e821b9c17682f717a2072c5e646a980a616642a1852d17b60e443544c3389c2102a3bfc13d0292051c0a28053210e30cc5de8bd317d2025c11a90890efe423404686730e9e1a8482bcf8703623f545e4477f828a051c6198bd3046a04f45de8097210e176c2e781af056203fc42f80530c3e186c18c8bcd05ee1dfc8494c33827a016c84f8c33012e193c60c4c33a10e04f40a4814500a6186482b8235186603a45c78c35207602b45ab811300ce045485486a50e424192854cf870362428e7ea8c14a13f428c84f50a781d230d2852cfd5194d428e09e8097011e2d5c81d80e5171d42862008f7ca13f415c11a9087028a051c2ed85cf035e0ac407f885f027a014c0748785213e09242ca8967187216142c48fbf9f7e06da84fc91503ee213c0f38c14a13b18644a6509b98563d446145099811a0bb484bc675212b1d04373508f982a418c6065087a10e03fc42f813d028e0514029861f0c362ef45e98097046a423c18c908505ee1e5c849c145027a2ef40a38bd305ee05245f490891f0a07f40fb8bc903ce25ca847c14502922fa4844814717a608d409e8bbd012e014c30c908d011a19bc3ae8663211e2d4c0168c33171202b4089811500e542465f08f6117d9423e0a2813d177a40ec0778b88a11b01ac0338bc9211741d45a950898c320fe41fe8bdd1ea22f6a843c13d028e0a3482a5057828e415a842ccb1051a2f32841c88f12dd1abe33b81eb0e421aba840c14b055141fe6228f9b191941f614e8b8aa0f741ec604506382ee418a83dc2c9195141e61e98cbc8def1d3c37b50778cf20d9c382c6e90e0941d610881f69feb3fd404646478592023432381049e5b02342058f2d0cdd41ce64682c9196141c682782fea0c7083c0fc4c3381ca418a5f2cc3317c9416e2eb85cf20b541be1648104a0db025c0478c19181a414c5ab506ba012199a834c2c903d5419e09e813aa0cb19dc335808d07e60fe41fe901f18551b6e3b086daa0c703bc5de50618e2a1ba4336505f8d5e4176390866aa0a70854801504f8eaa1bba824c38517f94116357801b20571c843245001803a00fc09d81129f9f1d0433a4c3398662ef407a8b10986703b40758b1697cb2f9461980e916853d862d4859497170c1417946d99ec21b623aac7570ea927c633b808c92672fec0a28bd28e2f1d8438b489d81c609aa44dc25504d5217e30c8b8b10be22744998145113632c45e98055027a308404e814919ee27c464981fb1f62009c63883d3045233bc03683f91f06166c2ca8f4d8b3e33e24f8c09d00d6089c4f88cf90b2a16642cd852d1f0640041fe8c710a8633b24f8c40113e12c061e98cee93e3089c0358fce92c7071c668489f83f6324a44dc1450c3e186c44d889f209227a244fc61f0bb6173c30e82b105563ec40e3821d113d226e30f85db0b9e187444f888f05620aac7d8889a911f0bd444789b2926722745fd885f1716187c30d89f117e624cc18a83190572258a4f8cfb10c3e187444f821d038e2fe24f4c88f12dd258e09f8bb9051a258a4f1c0571f0e06c47ea8bf4926722744f1893320a5278e5f98bfb0bb6173c5dc82b1051a223c488493390be2fdc44e8bfb05ee27d244ec85f171601fc0a38bf7113a2fcc02b822912660bcc2cc8289028214b42ca8bef036e166c04e8f4c9267217c5c5814717ee227403f82f51265251e35081b092672fcc11480570c3205040a78bef2066301c04e8f51180201b41fc8f84913b3ffc30f861d1f6240ac44dc1c70439217e5c5885f028e2e2c42f889b05e60c145fc489b9716217c0a08bef0bb6173c0a58bb911360ab40eb90449137052c5dc814117de0734822485f9366171c2ed85d70b9e187442f8bfb113e0924123888f1602226c15481c5037e149457b855315d5226e2e385d70c3a074415e8525209e2c0a42fc9b30bb6173c0a2905d03960ac442f905f111f258c17289f490bf41740a285db0b9e072c158861910be223c4a384b71265223e4d9823b04ae1954167485f8bae171c0e8861d0a4a223c0e585cf10be278c12489f10aa6416c4f4465585f6195436c488f848e0b14126889b111e157c44e505d828a417482fc247113d41764fa85db0b9e0aac4d98cd105ca258a82dc5950a91411e0e282a897172e2c4d94f6d9eda09a2820c25504d12e2e5c590472081416666881c7039631340ff8cb0a08f051c0fe81f7192605145e98cd1208e07fc65881d7165e415e09e905581d23082828cfa919dd413667783fb19f1411e66881fd189a07540e88b2f1962411c5b782011926412e0bb81f8a08f05145e9903b01ca2e8a820cb8b03fa2fec0fb8bf5029605045dc8bef17f24104822c0e916252e2e0fe8b8b208a0b944fa904705c607f42ed904d1e9e23fc0fb85c70bae18748258c40a08b2e2c1719051028a4112828c1fd208f) (ReplayFast.packedGroup 6 0x1a9435087210e9e197c33f86e501ae0ba421b82c909ae423c2748031185e0e8403048798c320fec1ff909a80bb03a4865828b00fe0a3406985db0b9e0b8c158867d046a014c11d809906d2017448c88791a692466146867d05c6187c30d81430632433c4a3891890f301a411a8879194e3d2e164891490f318640fd81f7004e07f41e98f8507f6348202ec053046a0a3404c83690cfa01a43bf805d122a21e4200909893c7425c04648799f1641ec0fe81f686d316642ca852d0b360da40db467d846a1dfc4f182ed8d421d3c37282ec86532454164907f06520c4448f43299922418c624407f8efe01fc5fd80e91842432c44f80d30bb6173c15882f920ba0a2c029887919a219f41948cf91e96421404c84c49e9716542cc86190bae173c2a68f5119de12ac4b689d3049207dc42e81e719250ca63bf8bfb00d2227c06980530c3208dc200868d210a14c40d986a50e4219dc381808d0652023c6778b6f095641d44e9856f19251a3611b80530132023433786730eba1d3c35c86a1048a06cc2c289f48cfb1dfc5fd8069113e014c0b08311210a026411484c519f210047c281fd03ee324c7bb81ff16de400c62644c5845216642ca852d0b3606cc1b4cf4b048901fe07482f920ba0a2c865877f02822fbc346807f045208bc11b8c19182a30e40fb824b0b2901fe0298c1d060a306404c807f187216642ca852d0b36091435e874f0d4206cc7d790a2864f07ec60a407f8b0601fa145c0e90efe131417c828b17f605045f742f98286053c610428b81a603a4262905d05ea432c2ed85cf0d1a0ac443c828b045208bc11b867d21090a2e44f806900a618641458cf301360fcc046866f0ce219cc3ae875f0e9e195c38486a1036614b42cc8cf90a6a33b47a88cef09560f2418f800905230dd41be8060851721e4148828b113e02a4029832703661a943908703065233bc1fc82f8865318647a883d319da0c7c21f83fd06d10c9e29685990a6233e217cc06900a619dc324808d013242fc17c801b0dda0c9c194874b8ec21d2c2e14879913e02a4029861910f206c435287210cfe035c21f8ced1ea233bc255894c90f308a41178237196219f6649867d19f11a3686580e902820bcc144805d045208bc11b8c19182a30e433ec1f70492165202ec053015219f461584ab07f201a4069805b21521a9439086770c9219fc346808d01ae041c327809b00ba2f9421b843f022a30bc614906d075605b41b9831f003519f630c8f5107a630a4013843f03f6035c60a867d045e21e47c3505d99ee050461a44c5a19603a4069877f0c3e176c2e7861d05c60a34158909d111e13143c2894702a241740728bb3122a0b240818ca70faa07ec0fb812b02ee089282ec28d122a01a411a80530592040c65381fb03ee41d40b581fd170206c4047802d00e241743524947851a08d4069805b0286251c5f250d183fa07aa4a3c143015201a4029861921a230a44a38c2f09d2135c21b80d70cfa1d0435190a8928f050c029809b07e2251a868c14300d2014c30c8f51089630ac26b83c509d230bc04d8947811a19cc3a786a121511e16603814317dd1316447828d213a08d417180d30efe13040a884c50efe014c3c28947087610fc2638c0517fe434404686730e9e1a844f149478f0a1304069877f00a618642e785d9128211742318f5118020fe4868808d0c8219cc00a874f128d434630c8f510efe0264047809b17ee2d54601907509e60eac81c84150b523022262c2e301a61dfc2608151213a18642e785d900d202a4255891502061f540b18955098613144a0864108ba118c04d805f1ea224ac1d58d1aa19703a4069877f0c32176c2e785d917e630440a08143056231c464290cb219a12ac63d8f5107a631e42318027087e07ec63282c91321433630c909d05ca2662865c0e91822050c6428645028231c43bf8bf300d2014c30c90cb191216542cd90cd18ca07ec0fb802703fa0f4c63d84ab219e092c634809904563eea867c61913ad43360748c11028231c43bf8bf3059225cc0748c11028231c411890cb191216542cd8143190a19140b090cd18d20c4463650cd8efe2fcc034805301323eec0fe820103fe2d7c8018c3ca19703a46088143190a034c0a08c710bb6173c158877f17e618642ec90cb18ca0b2448a8999095631ec06a8f5108c62642865c0e91822050c642814118e208e4322877f17e601a4029861903f607dc01381fd07a631ec25589d718da0c4463480991f09432611890c785920ba2862d0090d79430e1d38372a17f00b401990bf16dd227e0b58171113d43061958372a17f0f8467550bd886e136426b50b9805a42e285dc52d0b3142e608c8070a16f166466650b58462089c658506596ae40ec5c7477fa0ca04f40a4877f214d42b61fb83fb1a2634d4855c5430b313f5e2b78d208eff41943bf813d1fae03a460846458c3219127ebd065027a3f5c20083fd1efa42ac2cc4fd7a0ca04f40a390551f62419409e8fd7215942ce11c8ca89faf3f5c37f874f0ce604f4029805b00d608c4859808d012e193c0e58c18a167014c1188c1d012e0232858c2f704893146029805b0c3231647a883d318aa0c7c196843f18a20d827d6c61919de3d441e98ced004e0c7c21f8fad03853f5e7eb9065027a014c30c80e918563d441e98c29063e10fc1c88360a15f))) (q (q (ReplayFast.packedGroup 6 0x632346c24d06310a463bf8c0900d2014c7be808d0ce21d7c35586890c320b240b881eb03fa2edc0828109002e00142558d231ea20f4c68b832d1fee34245c2838507b23e6469641598cd60a2c0a5807f0efe18640ac8c8519ee301c1488ca705921a341fd83ff0f2f3f2c690468d8522329c0b8877f180e01a40298619011a19c4339875f0e9e1aac37f81f10ade34847a883d31a260c7c19685350653421c68242918efe301c03480530c3207ec013816b02ee0f4c62f8d2100620fec2c5808d0a5a14d43378d130eba0a420acc66b051604fc0a580530c3e186430d8401128e0c640ac879700d20234339874f0dfe0ca43468c1118e231ec5f28c688d1b1a3430d861f029604fc18c861902d605b444f81fb20fe305464e8be585ee12ac4eb468d8802014c034808d0cea1d0438f86730e9e1a8430d861f029604fc18c858b036214d41448c4117ca1a3461584ab21993106296840119de33b464984ab03f6009c1bd843709992f9634682f713d24332346c069080218644eb868d13d312ac65e47978c36187c145814b027e0c64200877f17e62fec5f78bf717ea0bdc0fd879702d61a320acc61b0c3e0a2c0a5813f128e0c64200877f00d605645f98bfb17de2fdc0b882f70d19251e200866b0efe014c30c894710be2fcc4f48fb717ea40e4046856f1ea20f4c339900517fe0c7c196874f17fa1bfc84349e98efe014c0fd9075004e05ac5aa8067005a02342c5866f0a5a14d43ae8bff0523195c1484947880219ac145813f00a601a404686730cea1d3c3a086ff0d421c7c0ac8329128e30446158c15095607ec2668023215210dc14480e0928f1004335805300d20234339874f0dfe056419486750e821c7c337875d0cc6251c4f484ab193a07dc83a81fd21722dea4f4c28b027e175c2e784cd099610dc26f84e113d2326c6528ca1075615241bc49e98efe187c30c9075026e055c40c4947880219ac0298069011a19cc3a786ff02b20ca433a87410e3e175c2e7835b0aa2251c63d84db8956136c26549478802014c034808d0ce61d3c35085351fb6246630c8c9d09562ada194c0530c320f0c1e98027063e0cb40fd8c9718ca24648104159880219ac0298069011a19cc3a786a10dfe19c43af87090d1219bc3ae8663051604fc0a586190bae173c1948f5107a6154418f8159065a100c1ec894717ca27a45bb8119203d2f960348c7516be00cc08c807293d3014c29a8fae928f014c6088c29184a246629a908682b31864145814b027e10040298069011a19c43af86890e120ca41e9831f1ea219cc3a786ff02b230446178c2907163f4a0acc07f051604fc30d84fd0c32052c200805300d20234338875f0d121c2433a87410dce0ca47a8866f0eba1c34331891905920bac4d789a102b2138480f853518fd24666798ced09c212961c58404865301a420082e9094a33bc255856f0651129630c82c9094a2662174c61905d2308233ec56f132d19ae145813f029601fc3bf8619012e0264047809b17de308461a8c3918322d5c617907507b23054174cc2b059215bc2558996851701fc02e877f00a62ee45e28be900d20ba4844828b179219ac5f682370a62162c04c808f21162f32335c05d0efe2ee403f8be905162f245e281f721120ba403480530b32165429685890b1608a41248bcc8b173e340d9428b80ba01fc5f49089178a0ba43bf8bb900d2014c117828b17da16642ca852d03661a943908677011a162604c809b179a16a45f0428b80ba2f14117807f17d242243bf8bb90c320a2c5ee84ab0ade2aea194c3cf002e046c083428b85d21dfc5dc806900a618647a883d317b60094010831f065a14d45eb8033070a0d8c37e86ff0ebe1d3c31f8673003602340538097011e2e245de8b530256032a03fc05d029a2f14174877f177201a40a78bd3046a050c5de80970bb6173c15880530c32175c03f82f7111e43345e6828b17da16642ca852d0b5206cc2a68be10d4a3d443908bdd0cee0fbc046428b85d21dfc5dc8069046a025c029828b0d4a1c8433b808d078a0ffc8128bdc851708d47e8407f80ba05345e282e90efe2ee4034814f17a608d40a18bbd012e176c2e782b100a6186403f81b30a5a0ca42cc8bcd17da14d45ed8f5117ba0fec046866f0ce21d743af86630d560a2c5e482c90ade07c2194c2e90efe2ee40348bbd012e2f4c029861f0c3608ec18c89e9098a2fb42c5868c85d305ac0b881fb179101fe029805d029a053c5e9877f17722f140a18bbd012e01fc03482350bb6173c158861f0c361a9434e87210eba19dc35c82e9210a0c6412289e90b3616242ca8bec85d3053402e877f17722f140a78bd3046a1a9439086a10e9e1b94335828b17920b24175428b8efe05345dc806902862ef404b81f720ea07f485c8b5280ff01a411a861920ae1a9434e86a10e421d743a786770d721b9404682e905922f240fd81f7004e07f41e9823f17ba2f341fd83ef2121017602985db0b9e034c07490cb051601fc1718235051a0ac433e805d0652023c4a38143123242a45ab86a120ea1d3c60a86e5218d251e17180d30efe0544146823500a6245416482ed036205ac0b681fb20fe31045b1905302c2247a194c28d0cfa08d417180d30efe014c4a38151065205b417681b0928f0a3411a867d0152034c029805b0c32050c48c90a917ca) (ReplayFast.packedGroup 6 0xb245dc400b8efe01747d88fb7001a1914029808d0cea1d04373867b05d619bc3ae86b9027e01fc428861f0c3a002c64881c7043a08fc4d880e51f6a2e5a005c77f00ba3ec47db82c910be079c00548518efe01747d88fb700a630e465481431a6a3df4046866f0eba1ae484f81ff047d19ee02e8fb1001a191403f877f1f6e014c30c88510cf6302461c907b027e050c5f68d3501523df404686710ce61d7c3a786890dfe042c2558d231ea20f4c68b831f065a10fc1b083851a1119ee029877f00ba01fc0068fb10c8a21447db86191f1a19ec2b78879011a19cc3a786ff1f5a2fbc3c28c01027e3d441e98bb917fe0c7c196843f20920d82194c0530c3234847a883d31a260c7c196832890f3186443c84011e993eb61648619133201fc3bf805d1f623edc029808d0ce219cc33a875f0e9e1d0434486ff0dce0bbc1448fbb027e3eb47e3c0a9097204127ddcfb10c3e187460e81c7181a08740ff885a9f5b01748468bdc8cf73edc30c85cf0bb230545fa8fc9027e050c0468bc9194e19c4339867501521d7c3a787410d1219ec38f8fa3193a40847a8843f08c6035c17289909f4702a42558107097a132a7c6cfb70c32217c44782891f1a30547e4813f02862f2465380a90c8210fc55d84ab20413e3616489b29e9b0ffc0a187969a5b3d446904cc1894e265a428cfb11f6e1ebe17c8c2117f633e46498cf7027e251c5e9808d015219c43af870919821eae4a3808d0ce61d3c37f861919de3eb47a8828919da10fc320458780ba3ec4649877f1f6e014c30c803102de006c0f6831f0ade2c0203fc05d00fe165400687af0b0e0bdc7a6458780fe01742ca800d0c36187c0a983190f5e21447d886450efe3edc02986190c3a3e342c38c09195241ec354896d12de08847c287ab078a34b41ec8d228b0f1dfc02e8fb11f6e014c2c34f8d8efe01747d88fb700a633e42c3cf850b0e27d2428c5951e9a08f44b985950efe01747d8859f20f51ebe30d861f02a6017403f8595001a0c643d7885113f1227e0a6815890a33ec417b905919251ebe02e8fb100fe165400686450c36187c0a983190efe18744fc82f710a22fec0378119026e08843d7485185ee33e442883f507f60ffc82848518efe01747d88fb700a63e0a03fc61b0c3a01fc2d8464d8c9a345c1fb8d22848733dc0a68bd280ff01fc121885103fe227a7c5c66f0119227e02e889f029a317c0e38ce492c70f64677489f81d22f040e38bd090a3017403f8fb10cb7016c653814d205e2f22121c61b0c3a01742dc85990a8601fc2cd877f1f623edc029861f10a208841ec8243194e326c64e814f07ee19147c142438c36187402e85b90c3e3ec4428822107b216642a1807f0b361dfc7db8053044e196c0a787a904860bdc5ff8c0107ee3eea32dc05d0b32150c3bf8fb11f6e014c6898d2107ee3e0a121c2270c36187402e85b90c3e3ec4428822107b216642a1807f0b36054c3bf8fb700a6186418c87a905ee0b247dd824312da25bc35e86bb078a1d3c3af8d0b0cb61aac1c881eb000e0182428c07f02a6187c30d8fff06321ea417b88628f5333dc0a6903c8d530bdc34bc2c910a101fe0a9805d1f621dfc30f861b0c3a01fc1f9840107f20ff47bb8f7d204216642a185b91a160f641ea8fa9081e04dc1108cfd023208041cd87a880ff166c30d861d0b621dfc02e8fb11f6e014c03f8645011a0a2c337875d0d7242c44b14645a16a08ac649428b811a3e0c337875d0d7242c464981ff189901fe02e877f1f623edc029807f1f460bd41458227113e0232145c05d02963ec40acc0e9179101fe02e814b1f6201fc1138c9080ff1dfc02e8fb11f6e014c046866f0ce61d743a786570dfe03a4354405d8efe014c03f828b029604fc0ac85950b361a5c02e8bf3182231c4642864500d2025c046866f0eba1ae47c590b118d13e2e145813f00ba304404b877f17e601a434b805300fe3214322808d0cde1d7438681590b2a166c2d48c7f17cb13841d0840a80bb1a5c0ac85990a5a0a2c09f807f0efe014c02e8be5180e30d403480971f1a3e6466482f7098a05ac0b88f8a9f3316542cc86190bae173c2d4854d1a523d441f78d209f1b0234339874f0d42162c7d790a49f1707ec6534be58d2e05642cc852d051604fc3bf80530c322f945f780971eee3e040fd802702d60f4c2c5806d18013e067db8bf502e2162a7bbc61907f20ff47e34be58d2e05642cc852d0b2a0a2c09f80530c3201a45f2832718ea162c1fc83fd213531d604c809b183216a4617432782d605c41934be580d2017434b81590b3214b42ca80530c32175c2e780970a9a0d6c7a88be502d600540b881fb20420fe4255808d0ce219d43af87410d121c7c0838c4182ae132a5f2c59b0b1606cc1f983f90d3a346c3ae85a90d7242c465e4933811a0bdc44fcf810489017634b81590b3214b4145813f029601fc02e80531266308444f8cf700d2025c2c589478c320fe41fe8cef1ea233b234bc1590b2a0a2c0a58697046a08a41178c930cd632c234bc1590b2a0a2c0a58c71046208ac6328c690cd709240fb41598516052c0ac8291852208dc11c8c708523322411a8cf882b319ac145813f029601fc3bf805302b232246048c3919f234d47be8069011a19bc3ae86570d2e0a4465481fb03ee05ac0bb81fd18c600c42c580610aae)) (q (ReplayFast.packedGroup 6 0xca47be808d0ce21d7c35586890592041400a81eb03fa2d6a26dc0890efe01747d88fb70f5e014c1948f7d011a19bc3ae870d194230541c5889f194e138420240818efe01747d88fb70f5e014c1948f7d011a19c43af86ab0d12045425c80812052136c1648f4d0216005405381eb174e07f47e5c04b00f9136e60a8117172d020625c811501121dfc02e8fb11f6e1ebc02983291efa0234338875f0d561a240058fdb0592136c0858fcd002a3f2c0f581fd00fa02041c58b7e9fb702243bf805d1f623edc3d7805306523df4046866f0eba1c346508c150716055c2024fd397922d4c5e08f7f1fa305bc8684fcd82323054606816f040607aa7e5c05d1f620ca47be87af0efe3edc02780471e9a2dca67ec32d07a5136e0e2805c81131dfc02e8fb11f6e1ebc02983291efa023433a87410e3e33f47dd8089193a3e3426d8c1481130ca467e8fbb0efe01747d88fb70f5e014c7be808d0ce21d7c35582c91f9607ac0fe80889f970ca43bf805d1f623edc3d780531efa0234337875d0cae001c1c88060811302241948cfd1f760b245adc39101031dfc02e8fb11f6e1ebc02983291efa0234338875f0d1219bc3ae8657001607140308005005a00c40828c0d01022d6a7a6c0531e99196e5f48bb3170202a408e81048113050c09f832919fa3eec1648fc9065233f43bf805d1f623edc3d780531efa0234338875f0e12196c0448d209f93176426085cf06b6118c30c8999132212ac21f8bdc9f7701747d8877f1f5b217c81c8c08879f15bc1e744db913e136c653489f80ba3ec444f4f978c3212ac40c4f8d827e050c5e48ca7087e12ac2664f7d846242ca67ec7af06521dfc02e8fb11f6e014c30c83d307aa0f6467e8ca9192e08e47a6cf2f011933f601080250f5e1dfc02e8fb11f6e014c118808d19fa3cbc5fe8b73059200b47a68ff7027e30927a6c4c106b6173c2ec8463215e2f5a797c66f0eba195c0298f2e99fb1dfc02e8fb11f6e1ebc0298231011a19bc3ae865719fa050c6828f2f80660e140304cfd8efe01747d88fb70f5e014c118808d0cde1d74331861f026e33f46128b57006601cc065902899fb08c43d7877f00ba3ec47db80531e5e05346038d0519fa2e02797c2310f5e1dfc02e8fb11f6e014c0748bd716a62ee467ec0331fed1ebe19483ff07fa196e69a8143029a3e5c61c4329801616542d4832907fa0fc46948143029a30bc0748be086531ebc00585950b52166c2cc852d0efe01747d88fb700a618641c88cfd0cb60ca4797836706c610fc18f832507a62f7409f8c2a9e5f3edc37f874f0ce60234118840719410ca6029805d1f621dfc7db85990a5a1ebc1c88cfd001616542d4859b1e5e050c65383291a513cbe32d805300ba3ec43bf8fb70b3214b43d7839119fa002c2ca85a90b36305461783298462102c04684d90cf21c14194465b80a601747d8877f1f6e166429687af072233f42ca859b1e9a3cbc20584d906521bfc3a78673011a08c432d432980a618641b38363086e0c9426b83289e5f0e443d7800b0b2a16a42cc852d0efe01747d88fb71e5d3d36029805d1f621dfc7db85990a5a1ebc1c88cfd001616542d4859b18663cbe65082310cf533f630c87110e2a1d3c37486ff0cf20d8c046831f064a08c41e98c9c90a7138479647af801616542d4859b0b3214b402983910f5e21444298c2119e604fc5e9843f1e5e0d9a580c75d0e1a101a429c00b00ba3eac0a08c1c90a30be482e47af8f5e13040a787a88f5f002c02e87af19ee3eac67247af8722002c2ca85a90b361664296805310a2052c07487ae90a3186467984e108161c443a786ff06c60c7c1928b008f5f054c005805d0efe0544006cfab17a1002e005800d196205040a58fcd1831003602e8fb1001632343bf8bf70c3e186c30e82c9001a2dac6668595215616e465c839107fa0fdc6648cbd02860f6460c840f026e2d9c08c87d6801b01747d8800b191a1dfc5fb82c90c32003465c8f51197a42ac666856f198101fe11882c9002e006408583c703e100363bf805d1f623edc0058c8d0462014c04686730e9e1bfc30c8391001a0d8c18f832520f10036296852f216d002e3bf805d1f623edc30d861d00fe002c2cc85950a5a150c2cd85b9080600341158851027e050c3d78853072219ea429c77f00ba3ec47db822b00a60234338875f0d122ffc6898c9b17b60b24054810b1f0612ac1008fa91a151ebe30d861d0b72100c02e8fb10efe187c3d78bff1a26326c1fc82c91a163ea41ec83d5081e08041108cfd0736214a3d7c61b0c3a16e402e8fb10efe187c1fe83f70f0a329c69082c907220f642078b8104421eba428c00d0456186c00585950c3a01742dc85990a8614b403f877f1f623edc30f8bef182a30a416483910cf60fdc61583d9081e08845ab87af8402214a33dc0531fc90036005805d0b32150c296807f0efe3ec47db805305f2003460a8c21185230d4113814b07220ff45de808d087e41da006c07f05f2002c02e85990a8614b43bf8fb11f6e014c09f814117a619146768cf7072210fc1fe864b06cd002e03f877f00ba3ec47db8053001a19143d7867b00ba3ec4006864500fe1dfc30f861b10a221e40058bef182a0c64684c2c912e521e61fd887880171dfc02e8fb11f6e00343228053011a19d43a086e7027e19ec175800b1792) (q (ReplayFast.packedGroup 6 0xf3c7a884cd8f5241321e7cd17185219341fa81191f510ca611981ef00ba00340ac814f0dce0534002800b0efe3ec47db80530c320234338875f0d121aac384867906523d4403f80a902160b2482a407f97a62f7403f83ce865333b416483288467196c0ac41ef80ba056485582ea82b301747d881ef02b2003437381e90466002c7d58c9083df056402e800b001a0be4002877f1f623edc029808d03de3eac0a584cc83df19d43a0871f0ce21d7c38486ab0d123edc30c81ef0212041c00b87af059233b467c8f51079e33ba3d7c6710ebe1c241e4902083df18640f786790f5633b47a883cd99de15bc1e647ab8c321ea616489988cf330e467c8bb7059207f4085801503d507be60a8c41194d056602e800b001a0be43bf8fb11f6e014c0ac81ef0e2a052c37486e709b719e40464005801a002c3bf805d1f623edc0298619000a04fc0a0814302021b9c04482f905920234338875f0d12136c7a88fc70c872fa42558bdc848734d4255824289b7072c66b4005801a017430c8005029e0534373864305d63d4485587a901d2136a3d4cbed07f62f72175c14d05d51b9e3738231046633b48558cf88dcf3ec46498c9b21563df2321c4b9000a05340a7800d0efe01747d88fb700a6186404686710ebe1a2435586431ea242ac32d86e7020a005405481f11f722fb2373c0050cb6053c26082c90f52308232dc05d1f62227c60a464397b6326c67680a920dd136e43c8c3887971d3c3214329822a30a408b811917562ddc8298f7f1fa23152002c0050652429c5f44329800a186425582eb1ea230ac0748bdc85d700348118c2883df002c02e877f02a23eac00690ab19ad001602e800b001a0be47d880890efe3edc0298619029604041648231011a07bc33786710eba1d7c38686890d5605640828005002a07ac0f881fd05d6344c69a8f511fad0bae3bf805d1f623edc029808d0cee1c843a186750e821b9c337875d0cae003400585c70bae1874255824305d60bd412781c50b360184292858d0aae26a217cc61905f2428468990ad1a590be62ca90ab0b52344c1f98d0e83df045402e8fb1001a02240a5810104620b243bf8fb700a61864046866f0ce219d43ae875f0e821c3435586e702b20be46898d35186a3d4408b81191a422ecc5c0856f1efe07f40f742f9820208c416486190956090c175815518523d4417442438c323dea0acc00d001601742ca90ab0b3616a46898c2917ca343a080c61919da33dc7a884ab19dd022681084ab194d00363bf805d1f623edc02983290f5e00346048bf509b608cc04640818ade33ba006c619011200344cc8243010204040a7903d05f1040604482430f5e0ca43bf805d1f623edc029810102b20232080c3cb0113090c040832906b601747d886190b9e17640a98141028621446498cf902022f4c231843f19de15bc2558a80801b022412180810f5e0ca43bf805d1f623edc02987ab001a02345ad835b0c32173c2ec846302a2196c0f4400d84860204005877f00ba3ec47db86710ebe1a2408380a9001a2f4a3d5c24301021ebc194877f00ba3ec47db80530f5602340ac8b5b829e324c1198cf882b301747d8877f02a207a4119815918291eae04083cb0982053c3d482f88797090c005805d0efe05447d58c1d01d2090c30c8be909562f741e98f2f065a2f5a121c0810f5e0ca43bf805d1f623edc02980d30296090c6498cf904660234338875f0e1204041e58cee82031dfc02e8fb11f6e1ebc0298081065233e46498233011a18641e98f2f065a33aa044c08106520d6c3bf805d1f623edc02986190b9e176408181010112054c09f8141028621445e98463192633e421f8233150215bc3d5465b8466161e5e48ca7087e2a0a044c0890296002c02e8fab099b30740748bd08113045404087af0652002c3bf805d1f623edc0298c9319f230841198117023202345d18b6f0ce2414c7bf875f189a07f431f86ab0b0d02063d7832900161dfc02e8fb11f6e014c7be808d0ce219cc33a875f0e9e1d0434486ab0dfe1c7c04484db010204fc0a184cd0cb62dcc0828b5b002a029c05481eb171207f40e28fb51782080c5a94b73828604fc02e8fb100a618641648f8d19422f246538c9d071610fc1e9831f06c1133630c899905922f24653843f0999196e08a877f00ba3ec47db87af00a60ca47be808d09b602040a1813f011219cc3a786ff0ce21d7c35586890016040c5ad8b7318c6071432d8d2703fa07ac628816f1781349e30c861d00fa008402583d307c9196e2ec85cf06b6118c32d90af16a5318e2ec85cf06b6118c037811d0cb642bc5c44b7380ba1dfc7d88fb700161ebc1948f7d00a6023426d8081027e050c5ad8f4d011219cc3a786ff0ce21d7c35586190c3a07146938fd318a207f47bf8b7319fa0fa2628c77f00ba3ec47db81eb03de05bc6318c5f0ade3142693c05d00160ca43bf8fb11f6e1ebc0298f7d011a136c04081c50112187c30d861d00de088c69381650b5e093a693c05d06b60ca43bf8fb11f6e1ebc0298f7d011a136c040813f005a050c2ec85cf08c602247e6837d071e0e2c24b8d269f9b1dfc02e8fb11f6e1ebc02983291efa2e9e046866f0eba195c0304b5b8bb2173c1ad8463179242bc65344db86521dfc30c8fbb07a63cbc1968bfc8103136c040877f00ba3ec47db87af00a6) (ReplayFast.packedGroup 6 0x7be30c890f128a040c3e741018b9e175c2a88589020231e463282c90ade07ba321c5cf0bae154430f861919122fb468b828d0a66243c4a2907b020641d409b87ce85d7176c2e7893b056240cc5ff864305d607da49dc5cf2066187c2ed861b027e05344bd81d705520c5c5e98b6a92330ac45bf8bdc82030a3408082c9179116265d182c90b11196e0028b230592196a321c919194d0bae175864318e90bae2e785d70aa218641758c8918f23214255852f12890bae2ec85cf08c618642538945127614c41758d1692f7173c2eb8551000a186458f8b4b166e3cac4bd4c75848e2daa1e5c3cb0ccd318e30e83e898ab3fd403a4c5183ae2f42620c7ab0c8712ac321828d190930a66148b2e82030a345ed8bed1756040232dc005163e2c4432d8b4a985f1864044894c974718642eb85cf193615445d184a7128930a60eb8cd09357176c2e782b1000a186458f8b11165e3cac4d54bff859226cc69a8be989561eaa4d9c56f136519f6253867c97cb027c2c54be19a36027c6154bd7800a2c5c04f8b3e9233175c2e78c9b0aa22e8c48c4b7b96f608c41178c7096f72dec6494bd389563392085c1eb002a05c40858c7b095632125dbd05b0b212eae5d58bec976713b422f4645a16a19146464b898b9e175c1ad855117462e225d5c56f17912e8e654853518c92e266328bc916ff0a344b04b7b846a3192580c08d160219ba5bbc6fb0cad2dce17b896c96df080442a4b6ba19a433a5adc2f7219d2a065b58ccc942716c42cf8abe93d3152455b49ab85920a34485498f83ee324a4bdc535156d25de30d861d206d258e30c8abe913f16e42c84879811a1c24338467d8c32344c6538d351ea20b2433e8d2090a33efc04647af845e3e1a3d4c1191f2d1e5e37e87098ebe1c223bfc61907e60fbc3cb46e780a60234337875d0cae0184003858a8cf3319483a8b5e8ceb41d41f4465b851a16262b789108b0f0e5420244cd85ee25ba1e7c4110b7108ce0348232879b1684203432982d6162a17cc4370c810ba6115823518d108ce054828d0c8107be29789aa820314d44d5408183d233e203fcd230bae173c2a8900d135d017e029838b06c5017610086a8801b18641e9400b8bae173c7d89030800b1dfc0028099011e026c0058bf716aa300c1ec8f611f75002e002809b011e026402e8619001605040a1800d1f5201fc040805f020233dc6908d35059219f2080c07f0c32266402f805d000a026404d800d010201fc0478fa90016050c0a0813f0c32173c2ec82c917a633e4677856f020211748078cf48203002c0a0805d000a026404d800d0102017c1648cf9011e3ea4677856f16de33cc676807f0c320eac50983e1073633aa02fc05d000a026c006807f0016050c09f8fb10c32326c5e48ca71942017c541843b194a0eac50a837306560e6c64b405f80ba001404d800d1f62002c0a1813f1942326c03f86190b9e176422e83ab00be2852040c595215632e42d48d0e80ff0014047809b001a3ea40058143028204fc02e8fb10b9e1764080808904660b2403f8d210102117468f843b13210206006800b02860174002808f013605040808fa900fe2dec68d8d0b1f62022416483ab13020f841cd8cfe80ff0034005814300ba001404c808f013601fc1218fb10112050408082c9027e08cc255856f1a2602040768d308103001404d81431a52023c5c083ab12f60f841cd8d0480ff165485581ef1a1d00360058143028204fc002809b011e01747d8861900fe003417487a901010bae69a843f17d902062ec85cf06b6118c30c8cf717a633e46798b6f087e0f640408a8085d317642e7835b08c618642c3400d8bb2002c0a185cf027e0d6c2318141000a026c047809900ba3ec40ac823305d20b2417c82eb0956003466442f9a15e2e041ec8d2885d73f24690400d80ba3ec4002808f0136002c0a1815902820ba4164813f046602a403f80830efe3edc19284ab1a6a15bc00681c518bd0ba667b8cf316de12ac4b142338c862d4c1ec8be082b3329c5b18ca109560f6464e407f8bb2002c0a185cf027e0d6c2318141000a026c04c805d1f6218642ca858900fe056417485a920e608cc66442e98c3233cc69482c9046710fc4c7415980ba3ec400280990136165403f800b0286050404781ef19e60b240ac41ef8b522d9c66483d913d10566005813f000a16542c485d90286173c1ad84630136023c02d8d2916fe12ac21f83911a3625dc1ed83ba80ff32342d48ca08017001404c809700ba30640058fab1839002e0028097011e2d5c04d8c2f07b230ac005832307c23092005c005012e023c5ab809b185e0f64615805d1f6230540058c390ade026460c80830efe3edc61082e9059230d40a68bbd015200340e28c0c801b014c018816f208a07c2005c005012e31d42ca400580ba1dfc30c800d000a2ffc7a890ab1f750016006800b0efe01747d88fb700a600140ac813f0282050c37382f9011a19c433a875f0e821a2435587090e3e08cc855861904663d4417581ef00fe02a408582c9079907be5f681ef19f10bae8108bc91f46329a119cbdb193633b40f7c0a90592042a0acc005001a1dfc02e8fb11f6e014c30c8159029e053437381ef04660bac7a8865b06521a243af8671099a0232194c107021202a41648bd2846707bc0ac814f000a003430c82330652))))) (q (q (q (ReplayFast.packedGroup 6 0x173c30d861d00ba04fc0a182b1021605441b489aa82a3050c09f852d05d231946538bc900ae12ac14690cd05da06da085c07f0216090c32d8c628217187c30e82210bb6173c15880050c322c8c6468c65194e2f24255828d02a221340ea89b080bb16542cc807f0c3e176c2eb85cf0c36187418c810b029a0ac402e81eb059207c41b4c03f052316e47fe854c83e3001458f8b27162e2c4417b828d120d07ae0a6829080bb186c30f807f0632176c2e785990b2a042c0a682b116d614b417480690c3a088409b829105920da40f58c1100ba2d7a0f5c0571f5e05c402b86a50d421c843a786770d5a07c40f583c50402409c04643698bb6173c1588c691832421433e8b6685230ba46468c65182a2f2402b82f7013a0a341b441598c3e1874110800516460564593410b8c36187c03f83190c3a0a441e58675059216e40858643190a12ac2a846758c36187c03f831918ca042c044467181420fcc0464243859201fc17480690c3e186430e82210ce2090c100809310aa1dbc42b84ab078a321404681710d5d19c600286191e562dbc584465b859218640a180050c3e18745938cc9095605440ea821d188a21541018b67007e3ed47908f43173632d46628431130505660028b1700ba2c22085c0570c36187c03f831905d201a414883cb02b20b243218551095630d417b809d12de0f1404686710ebe1a24355810b03fe317c0ea8ce48aa300fc30d861f0632171c30c85d70c3a05444b682f71e4207542948c250aa23032321c03f0b8e18642eb861d199212ac0a88f2103aa32d42948c450aa3146c4ca415980de186c30f83190806323460a815916b50f2e30f861d044204dc1e582c90aa2190c2558c3500ba2e02321c61912da215417b820116ad154630c8c1916ce332408c84ab0fb50f2e30c8c8d16c63054653811905ee12ac3f34291800a18645918b27162e3cac1648b728487187c30e82210c322d9c5c084ab10aa26c40ea81518c3e176c2e7861b05520c545b54101891a0192044c61b09fa18646468c15194e328417b84ab09c2274203fc0050bb6173c2ec807f17f630045898bf300da015c11a80891f5a3024831907503ee07ec1fd8bf116aa07f400f803518aa02540488c030f0a2fbc260813f1e860ac45dc8c0508ba0a3421d894081132fcc11a8057180201b47b08599180614b41f7810120ea07ec5aa816b011104066008f6118060fbc2cc852d20662fcc0028b130bb6175c2ec8101012a027c5aa8bef007e054409f8242820308d402b8f8080ff01fc0804243825601940e980b906da060c01441518b2a3d843214089812a162a03fc07f000a2cec0eb8cda80ff0544148807f0bae173c12181430112418c83a81fb004e0f2c33a8069000a2c7c5a58b1716362c2402b83fb006a02447fb43cb811241d463140898486050c2ed85cf01120ac40a8829100fe196c1e583ad0aa21dfe01f80648cd715bc84145518bb6173c158865b0c3e186c09b866b05921dfc2b7888f0aa225ba3bfcc8918722e145f6828d0cfb04643e1466b8c3231945b18bc9182a0a3408c84a70f910f2e32d83cb059226cc2eb85cf0a92186c30e85af19122fb4146890f12260f942ad83a912110f2e6548c650a620f2a121c5db0b9e0224158815100fe0d6c2eb824320ea07ec0138c630cd619d62a48f228cd7001430c8b1f16223cac146894c8487090c1648c410ce9090e6328bc9051a30ba044c15100fe0d6c09f814d011219341d68feb00ca007c01f81fb0cd60b243d584ab048630d45c0856f02321f8233ac6191222242c2b782428cd72d8c60a87a9194d1936002861f1e562d1c58b87ab164641d409b87a9161102260a6813f02a201fc1ad861d0cea02245f4867c82a301fc03485db0b9e3d842ca859b02a231ec02b82350c9a0ac45ee86790cd6327233cc28d1e95193668d835b027e05346158be11a421dfc046866f0eba1c34619837d07260e7467f8d1f0b130cac0f7c45306e505462ca866b0bb6173c0f782b10b3214b42ca8f6100fe01a45bd81510286318c1e582c90b122f1463f8c1100aa02a41f7809f011a19c43af8689020a0454321c2491a4d16260a180050b120a346288b108b1305c402b85990a5a3d842e386190bae1874488890b03720f941e286a50656012c3908677011a2f5c1d481d30a4a0d621e5c14300d2328460a8c6517920fbc04f82eb80ae0a3442841518bb6173c0f782b11ec201fc002861d0bb2054463182eb16d63cac01f83e507520cac79c845d06e50bae2ca8f6102c2092c69341ef8b2a19ac0a68f61027e01fc1ad806916f607bc04482c905d6162464281710795162609f861f0c3612ac5b5855183ae0c5a1e5c057029a04fc2cc852d1ec23e6461a8be51a51022630d84fd0c32328460a8089194e138455542eb8c3613f400286191e562d1c59f8b1709c2264a0f7c14d0bb6173c15481d7000a3cac3d58b2280ff01fc080c005185101fe2e790330bae15442ed810118f6348c80689192066348c80685cf0bae154430f8619027e01fc55b82c90206327441b9075026d040681982910b9e175c2a8864d1fba01a430f85db12760ac417581430c8604040f2906320ea07dc0fd813703fa05ac0f7858918f22f146088679187a0c940548119006a024400d83cb00e116261468bdb177a2d4c29a80910b1507be0f7900b0a62) (ReplayFast.packedGroup 6 0x15c0028f61167e2f5c1f7808d0ce61d3c35090bb037205ac0b881fb1645002e002800b00ba2c4c0e78bf880bb002c002807f00ba002c7d8861f0c3a02240858151039e072410e8cdb02860b2430c8cad19ca12ac42a81ff1891054608582c9011201740058fb1000a05440ac81c7165505660028b270c3e186430e8b1b043a090a0a8c0051e6d042e0058fb1000a2c8c0e78c908113002c0e6800503962caa02ec05d0016001403fcb2f039e334202ec61b0c3e01fc18c800b1f62017465e8c2b193a0bdc684405d8c36187c03f831900163ec430e810b02a20224145805d075a072410e866b1f62187420483eb099a06fc793405d801601fc30d861f0632042c0a88089051605647d885c70c32176c2e7861d0bb219340e781c900ba09fc10e8ff1026a19bc1db840d0796033a337c61f001601fc7d8861b0632042c0a8828b0c9a18740e4821d0cd73fac7f8464d85923ec40e489b30813187c30e8221199a30e44d886a88517186c30f83191f6219147db861d191a32a460a83fb013a0bdc0e485b10b3e1e4c145408982a2002c03f861b0c3e0c640858fb10b8e175c30e808902b2073c0e48525081218741f283a90c870cac1ac44098bb6187c2e3827f0c3a08740ac8c630c3e18642e7861b0c3a17647f883e5026a01941da80cf09fe0f2e0558642811302245f482c9199230d417b83ca82a3002c03f861b0c3e0c6408581510b2a05642044591813a02445b34409881e01920acc61d007e01141f5415180fe25da085cfb1000a2c8c5938b1702b20b2408582f7215625dc2ca8b37081e0f844b58383166501fe00580050812002c002815100fe002c0e685908c87117c26b45919f62001430c8b4b164615bc1648cc080ff002c0028409001601fc2cc852d0b2a166c8558f611f623edc30c8591193a346c5f08d0b046201641f88389011a19bc339875d0e9e1c3437f840b217a0d9a2c8c00b0b3214b48558f611f623edc0e6800516462f5c59f8b3704620fbc02c832507123f8a03fc00b000a01fc204c1cd165d01fe005800500fe05460e68b3a80ff002c0e6864c80bb339425587ab1921002e02e814300162fcc02b8c0100da01fc5fd82e9180e05442048bf918122fdc0028b130b8e175c30d861d03aa196c5f885b10a4a2ff42cf851b15dd10266048c0100da2fdc0028b130c3a300c05086710b4219bc3ae83e907ca1c3401f8f3908121374602415197f616445fc8bf317ee301c7bb800516260ba40ea8bf102a2024c5aa803f00ca0eb4819415182da05422c8cc071eee2fec5f9805705d22fdc0028b130c36187460180a117f207545f885b902da162c194c52d0b2101760058bf300ae3004036807f17f60ba45fb885f0c3e186c18c8bef05ee027402e8fad18120fec046866f0eba1ae47c290b103fa161419481f880bb2fec5f9885f00ba15461e28b5a80bb01b402e81b38b36165202ec09d00ae24ca005c07f00ba33bc0d981430c86050c005415180ae0542005cc7100d233dc1fc84ab19a2001459785c70bae18740ea85510cb633ac294866b001607ec1d6801f00c919ae6268cb10c3e186430e8c93043a07fc28d887e8cb7011479045519962001459781d5189a05b411480570c36187467980a10b1614b444f44a78b463e0a0d9c05d00fe33bc0d984a70aa1190e67b84ab0aa30204658861b0c3a16c42cf8962836733446588c21013a31c41148057000a2cbc0ea8c4d02da16542cd85990a5a06cc34e875d0d7209040fe81ff131d054685d858a80bb05440a1805c899b0b24335436995de0a462aa8afa80bb017403f82911a4632f480c8c7a85230da40a8805d00fe154414884cd20323212266c5d70b9e186c30e84cc8aa3176c2e78d3509562dac09f82b086d3017403f85d70b9e186c30e836918f632f480b8d2286d3186c03f861f062a054402e85d70b9e18741b48551190a13362d88549099915461b490190521133630c84ab12c62aec262c585156d0da600285c70c32175c2e7861b0c3a2d2c6448d3503aa12ac15c85b10a9214941b4828d027e2fb21b4c9451292154c4a14291999212ac6668c690c32175c2e7853113d1090e0ff885482a3017403f82e90c3e176c2e7861b0632054463d8cbd1856015c17b809d06d234840a682b117ba0a3448f415180fe05440a685db0b9e0ac430d861f06320a420a8c61b0c3e01fc18c805d048631a460c8a811992015c0a843cb8c3225b44b784ab0ade34d21b4c005167630ac0348619214202344eb89730cde040c3ae87ed0d223fa40af84e109be346c7a18d1e85db146c5704291894e2daa121c07f00ba090c30d86190c3a30e461a84ab1425090e30d861f0632186417b84a713ad07c602b81b283d7187c30e8f9d03ed054617480690c3212ac4eb815d02b6132c0468fcf0e3d042e0028b4b16462c5c2b782c90999017630e807f00ba07ec085816b004e007c17485db0bae173c30d85d9027e050c2cc8595056214b40a885b90a9a3d0c22e8f1e82a3050c09f8005163e3cac5888057219a06cc14682ec8217186c03f861d00ba07ec0b5801f0bae173c2cc859502160a440028b1f162e193c02b82f70989042e00f80050bae173c30d861d05222c9a02ec07f0bb6173c02e8c7b193a042c09f82b10cf22f72085cc9d02e2015c65e8c2b05ee0274262405d8b2a166403f85db0bae)) (q (ReplayFast.packedGroup 6 0x6b2398c0c5032600a2396c32b06f5193e03087750c9d1ca680480608e4b17a42f282c6843f14cc190836283d710340f5421b843e18ac10d4723881e16e20f6c2271f7a07b210cc04904321c86097807c8e3f008c05a828103591c661a8857d1ea6148a38ac331065e178a383c6c90d891bfe3178f308de3024c01a82050de11be613d86f5809a033a157c6590cca01ca153c2a70baa0aba379c1b71fbe0d8a378c0671f89162e02b858a8dd7015c428463d80b218f222dc45b08b91ba603590688b0f026c2c346e587e630ca370c22b216108ce11a82328dab028479f405f87e2017a002c0051e551b3e2f28f3280c3014c030410580d204120d8c057036101d6033807483db01ac0f6410780d2041a1b2c05906c90d8e02c836280e3019c038436180b20d821b3c05906cd04260348108836b015c0da41b980ae06e20dbc057036d035e02a80d6879301b41e4407380ce01ca0b8c5e502e11b1e3ab86d48d6f1d3c398469b8e9e1a6a35ac75d1f151abe3ae870682e71bcc0b946ad8de61bc2355c6f30dc11aa637986ce8d4b1bcc35b46a18e4a1c6234ec7470e791a663a3872c8d2b1d1c394463f8ec618fa349c7630e6d1a2637487448d0f1ba439a467d8dd21c8a33cc6e90e2919de37486f88ceb1c843a146738e421cca338c7410d25006e3af801a8cdf1d7c37a466b8ebe1a622e1c74d0b8518fe3a485c282e71a540b9401b8c7e006a327c0570f5d185e2f286168c9b179479d46498bca3cf2292c5e70a490a0e2f48282850b17a414244af8c3212ba258c619096112ce30c84b2895b186425645238bce148a295c5e70a55149e2f385268a53179c29442818bd20a02143c5e9050d09fe2f4827e8c23179430846158bca1852309c5e50c2500e61e180388c8b00147e0460f8bf21baa2c8c33306e513360228f38898f00145a544c5800a2d0a204c005167d0f2e0028b3a878f001459b43c5800a2c9a193c00516450c6e0028b088627001459742e98afa18b2165c0ab019d090e365823f8e8e1ad20f5c6350b7107a616d8581043905c624885fb0c1d0546115809d05ee08fa085c58107c9023627981688113131c4f182ee81030eac20a407f846a015c8638f870d421d3c372405d8636189418940398016051c30c805d1576017442f800b007201fa02ec00b00722e2c5fc800b00720bcc30c85d70b9e0204126859500b90206005807f829e2e2c5e940398016176c2e78039206901762a481e9098a258a01cc00b028201b40a7803900fe075c144805d10be00e40058305029e050411d82e3000a186458b8f2b1646274c4cb82cb05f61bb43b086c7056a227446e405d8072002c0a7814100da017403fd06320ea07dc0fe81d7000a2c4c58b8f2b16362c2405480350232024403881070cc61d74343405d801605040eb8005163e2c8c117856f00ba2d2a01cc00b20fa00140eb8b10801701fc66d8039027a002a01cc07f19a2002c044807f02b201b407f85db0b9e0514155885f0c36187c18a8b6b078a00e47d881c90c8a02043228cad183a015404e82f711023e12040c06d028a2ef45e683cb05ee090a01cc00b01fe176c2e7814500fe0aac42f861b0112187c18a8b6b078a0564036810b02a20ba401c8081195a023460e8f9b013a0bdc7c2890703ce038c5cb408d8016187481d83e90cb60faa040c145177a2f3404e909280ff002c09e800b011201fc0028b3b039e31ec0ea8c5902da33bc174814517ba015414681b10d3a1d7435c85db0b9e0ac465e80ff10be187c30d83191856027417b8907047e079c0fe900680ff05c40e781d5027a0514085806d007231c46108cb1189a08a404e816d029233dc4a3858b0a5a14c42cc80808073186c30f8319028a042c2ed85cf056201b407f885f05d22dac1e283c7079601fc60c8c11181a0a3419390a90d4a1c8433b8649011a024c83280a5007101fe1748145021601fc81d8409013a0bdc7c281fd03ee133203fc59103d601fc17b89b11f0901fe5b38c45191a080c03f4551803640ac35244cd81c62e4c0ff8b968813038c5cd43cb828a2ef45e68bc1013a0bdc7c281fd03fe07dc5e4417180da03fc42f8145000a187c30d8b2f164e2c4409e822b00aa0c643278b1702e20bdc0fb81fd0aa23e12121cfb100b21e445ed90ab175505c60a28005164e2c4458b82f702e2038c5864171800a2c8c593861f0c32187481d8b090442080442e814909462d1a044c0050112072c0e68b2a807300e400d4089801604f4044416b804a00741d9835882a305445e84159800a2caa044c0051852002c2ed861f0b8e1864044824303ae074c13f815920ea07ec0118113019e04ea0acc00b028a176c2e782b10112075c0b581d302e20562145c0ad019d05c604481d7048603fc42f814500ca0eb466d81710ade33a2121c0410c3e186480041719712326a0b5c00b01123d840eb81d3176e09240fb81598c3e186c18b800b028a176c2e782b116f6336c2eb85db03062dac0a2810b01fe217c30e806d078a0f1c6488bd102a20fa41f2903b007e31b40b88f870d4a1c8433b864900ca0d2c01480a3003605645c780391819056681f8cde82a30a34636410b80aa015c5e2408981fe217c0a28005163e2cec58b8b1100ae08d4036828d00ba2d2c1fd856f164607dc831907503fa2c6c584809100ff00d462a405d80da) (ReplayFast.packedGroup 6 0x337e50982fe99b702845804cd7896e2a8a666c63509f933262e2862c93a317944e84cc58b0a29ca619cc331e1d33062078351077532f61ab83ec997315745614cb5833e14aa658c47908f6119c507472981361ca2398c1a10e611c7e055871e96a7015c5a94b3381362cca177c23105dd32762f78c9c995b00d47ec453587fe14d2516c5551459300604a80728e4715e439146e984621ba2372c09f0dc91b8604e86e087930fbc1e44993857e264a367c6310d9d2fd6034806d180201ac8088bf482271864089802507a632a60a3800a971f18c45c74049809206b244ec06900d62272653c44b10ad1a9644781870d4a1cfa652c01d004a0d62650c5df0a991f9e0ff81508c7b1f9c31e4c9d88d610642224c9b8be617bc57e4c2f8ac2156c2b28ae2945f28c42c28a36944f363c1c88c2e944b154c2b0855f145d28865138a251441325e0b682350361324e289802887930c8c1e44c91807a0e4c28d834498730b7c31a8c38991b096c0674c8982ea070a642c22b0142168c7964c7f88da11c423b8a5e98f700841b94c798b9617142314c75895e0f4a378c4f10c59062e102816d04521bc463a82f50cce1a6c80e818b0362099c14482c698eb08140384c5587363152638c1d10a4931a6097862c98cb0e6c67d4c638af2149262fc603056130ae6158d830726363262cc62307d930ae1c48c2a98ab0e847784c518aee2f22340c67d0d01313638b8434989305b40d84c4583ce3c2a620c5ef0c1130f62988be8845f08bc7fc4c398af618b261ac039079530ce3a98f6b1eb930be1d083a31df130ae1c18d869853142c2924c258bba174422f454f9ed609ba2a5c54f0ba2152a610c3851d8116ae2d581e0983b160403d83ec97e305b45f84c19864a0f2260acc0d1add1946328889a8fcf006400387e6982315dc2914c0d87160e5475e485190a201ca15dc5fd05762e4a39bc2530e6d30268628240980f35d40758d48980b038c6a44c03980603a40778dd4980737940728e2697ff06e47c980d697fb353c0718d428cd319a40834bfb81d239a24f4c2df13d12fe67b5826a97ef03a40778dd88a5314a413f4bf38a1615325f8c2290b1518f631e81f097df17742f0818297db0c841c0836097d305b411b81f08e531014394871097cb02a406b49f180aa27c25f0c41d17bb0cec2f145b784223c5a2d9c5b30c4616da5edc6930d892f5e5eb80bd018220025ebc7b9017e23325e9c635082213fa5e8c6030bc52f362fe82bd0c252f262858522978b0b7c2c0807b04410d561a6835500512f067638d79070a3b325decd671d120e14745472b8bf22e4a354c6a90e552ee60cd821a976f066c14347918f2201825d5c71b08852e8e16a827e973708146e24b978bf218425c9c6330c212e3e2478b5a971715dc3164b89849a16e25c2c1a30a492e0624180c11edd2dfe34a86ca96f7163433a89f08d0b17dc3424b738d3a1b7a5b7c02d109b0fdc4264b6b8db61b4a4b9c5e912e52d9e20d84b28e0f17c412b826b0e0e0a525b1c5e91ed12d7e20684fe96b717ec309418182fe06042f145358a6a0d9a5abc0d107a52d5603683f90d692d4e11a8fe6831705b40c54b4b8dda1bbc7b587551e192d1e0218064945b158c2af8a2c944b15642ae855514492cfe59f8a7e968712dc55e4b3f896e2b0259dc5050a39227e44f8f0e963717ec58d4b379b6603b46cc4b3387e20e2c3f0836683db15bc0f64b2f89560f22157c2af00c11a2e2a181c28cd31a2c3348072820b02a40824b1b891e2c6a586c03516192cae0168072964f41ac0384b238afa148a052c0a50152366a58fc05100512c6e3188f58962f1444589c6010bc52c461ff852f06c52c36102807516133f0c1204a8184b60b741404a139eae1bba4f4c07b0275278e162864893a7066c13f49d18c6618b2068c41b095d0336068801d01991d3e2f2862f0e9d26ce1998374936315dc2dc46a98d5209a2294c5df0a5126ae3018462932f180c15549958c6e09342d8499385aa068c143498f828613e24bdc6350c5925de31a841309fd25ce16a862c92df096c141496d85aa0a024b1c6dd1eae226a4a3c167062d24ee2878028926718ac31285ae923318dc126831c92270d441f6490f8ea61822485c5e705d1241e483826a9213143c2868028920f16f430448dd82c613f244fd04f05f91a96352820a913b0954169488f80da01ac43f4881848e0c5243fc5050ae9217e02b87031fc23e447f3801103e1217631583e490af0cac86142ef85920bba42acfed07a5214633286fc909b0c941c887e786c61f865bb80608f9300cc04c87c38736018210bc41b099e12b20f6c1ff02de07b210acfb50256011c10b82148f5f10ec06b42a188a60eac07082a106e51eae03d81368a7f00c40304539804a02bc058837b0a7214fc2f1430f861e0c447da812b008e085610a874c85430a6415087a9866e0cd42f1464780d608c4323479385ba09fa3c8c77503e11e161db84148edf425486447638ba218423a1c74303691d8612d827e8ebf0ebc03245a78af2169c31646d18da20bea2d6c2471fe116ae2d685ab0c591d76281851c8eaf0b24082474f8af218b23a6c0cb01a202bc13f474986420d823a3c71506b11d160f8801906c51d0e7ef83668e830954166473da0823d7c166473784d23dac37682fa8e6b10fc06b47338046))) (q (q (ReplayFast.packedGroup 6 0x2f6c2b9431b878a38bc18d4ce983fe0bea5cdc5ff19d1275674b8b9b1ced27264ea89c897a318645e84dc19b823a646e682031cf937066e081ff040a37226e0cdc1040239e25e8d09b17a124ce2bb852b12760f540878933026d421e17288aa9f9b174c7e64fff821e421a5e8c41b17a138be0fb8fff04020c9a600c037180137ae09b813b216e02b40a3804f0016354619680289a8b35446f58d4501d2376a6a8d0b91aa203bc71750b981c603946b250b7804e051c006c00d0015066616e819888b3174422c8c24a15742ac45150b593720b944b450b387a20f92858c10d095d06660cc90a1018a0a024eec9dd139142be25d8a1ea15b1a4c2b94fd3865642827d4c4891f513db67e98f6ca1572c0c0f389b8a153180c67450a78a4a177c13f50a58a4a177c286850f050a428e0628028a143097412f8028a137098484d509f88aa11242f146979cb23a9c74e86971d6d42762698ccca137098c01450998b3216ca84bc483091227fa273ceb509ce3982840d08105594256301841f04c6178a846c47914bf423452f4c5f829e135c0a68c5ea127263482088d4a12301ec1f4508f8bc20aa223cca3d14fe11e456e508d88fe11ec50f4ea79d6e3a9c17b8e6688e311f4238508b81be26aa057c0af0162178a844c1430269243612a82531219421e21184aea10b17b454c507b91a612ec4754a0fa0f612042368a0ea10729ec2368a9ca0ff21541f4486d890611dc436507d8bfe152283dca4708ea282243dc87508da21ea83cc45f08b3053422c5077870a03e283ac5ef153d41ce2f88966a0e315542af88f6a0df160c359506d86560dda834c5050ae141960f08b4703b52be62ab8af8a0bb0afc48c505b81aa390a82cc48d20512ae625b8ab8a0af18042a45055a05e09fa828c09700c12d7e2468b5ea09f0f8c27e504d9142061c480504985820c5a384c7090e1d41162fc903f8c62124c7ac503d8c62124c5af503b88de290281cc5ff0bc6324e2888c929f8f144c7e34433830e10ca81bc46b151540c67c58028949f12ec52747ff8af2103c3ff4f3b8c6e3cea354c6a9167540be0c981a1005140ae30081bf0a220db42a6502986de0ee2813c40f204b15e41f65023883a2c5a810cac9097629a2357d0610809198e3578662a03f049c1f34b7f83420a12487c5f1121d10ce219842d085e2dfa80cc1d505092a8e55184b714ad2b9e1358ae708852b368028acc954f2a9c25b8a5c9edb3db4530501780ee04ea7e7cfcf15b5403e12980c104d5403625d8a6aa01712ec53c500789762352399c04d0e654016162872aa003124430a46b38a0a15ca105c1870d66082a556caad096e299a7fbc4bb1fed11ce25d847294273d8c509826a9ffb093c0ee4ff9803e008c0674ff7896a29327fac92f01aa29027f6c5b903a60eea7f5c135026e3fa602380ce88e3121c23889fc941b12042368a0c9fcb02dc0704fe38346149a7efc41d0bc53f7606381ab05093f6e3088f310bf6125a7ecc3550a453f5e15e86149fa712d47e8c4bb14a93f3e2c28ad29f9b106c5e44fbb8bfe3eea7e4c36f077d3f1e0de854c9f8b142c2934fc386de34827e0c6011f753efe2bb8c289f7b15dc2954fbb86de1532589c5e70a162c4a7bec1a50a5532f62428a5895532aa47be4cb18afa01dc65e4a5f94c212145054a1d84a617c41494473896a2942234c4691962122463f8a4688d311cc50e846888e728fc52f847313fd2876235847f141911a650e846915113ee628485850ae53ede2ca85469f5f0c5c0e883189f5b050409a48c58aca23127d5c8c30aca23a27d4c477091628327d1c3d307d53e760d285269f37071c3084ceb8c0206fc285854897930dcc2a6481f8afa2f22359cceb0d652016402881e94b73fc41dd4805897612f4402481f94b612fc40f4ae79ed61c72511cae70abe15945114ae795ce158c5194f99847a3e5e0c387369f1b160c2d84f8b8c02144c2f14f87955e12d45644d4f84a63dba5c4c50f032a14925bfcb7f1675292e2bb8d4e8fff18dc5c447fd8ffa12d425c87fe8ffb292c25e87fc9f03152c0e683be9efb294c25a8a5e9ef7293425a8a5693ab12dc4ea4811897e12dc25d88109eef01441ac490f84a61d2c4874aa9897612dc5544f6d896e12ec5554f69909e035443e4f4d8b8a17242a34f4b8ce61c0a79fc1d10b711f2e25d87ca8c7f094c2fa863e9e7b12f452f493b8a5614941ab893a9e77093418a4b7f96fe09ba79cc4bd14c13cde25d882493bb12ec4ee48238976208a68bc1870fd3345c787472789761fa2219c6090ea61c9c7b58b3b086609ba3dbc4bb0f6d3cce3178ef89e5f104427e4f2d882213e2795c4110b5d3c862ff836f08b13c3620785ae9df317f415e86109cd3152c6e2c1cd0775363e0c38bdd84a609a219cc33917b9353e31785ae9a6b11ac23d8a849a63061c1374d2d837e153268dc2491a3534a619d85149a4f09242dc4d239592119c5484d218bfe151a68fc3b9008a0efa68dc19f0439345e1298f6c8a9f153c3044d138abe158451a4d0f85720a9a685c2d713a1227e172889e9a13009401080ce84db094c1364d058bca18c43164cff883a00a267cd0710c1133de124822497930d445e44cf3881a13f2107c1e1041e077a677c5f90a8d33ae7ab826e8a9f153c3a94425884a178a674c41f0bc5339620f80dd1355) (ReplayFast.packedGroup 6 0x1584504417d82fa448222bc5e70bca44a20bec465224e1a642e286290bca17a42e5817d131e23ac83c911f2256008c22b845d01be052c0a2868d1fd60b1c8718c1a88af119488f85c50b9a17942f48457029e0ac434682c701ce2f3a346c6290c421a32895c465223e17142e5907906d602ec2e686290c4217a489684570292053c05c8feb056244aa896c465223e17142e5907906d618a431085e908ba037c0a5814501b63fac895c029225a10c489183a50d1a44ca891c06306a60f0288fc5c50b96050c09f845c931f11944c7912302c61b5e31084d309f505f623291270d3244ac0be91308d33120c23285e7224a263c29b85550b5f122452b4537891229620bec17503760d6c0d784650bce18842f286270bd2447c4698a69126e29c412985030aa617d407380f3052e29ec36b898f0d3205f429b851b0b062c641d685aea23f11942f385e50bd210c488f817d131e03044798553120105f60ba817d0376188431388eb226a0e941d485b9039603cc59451358c5217943138c95189e44cc126821d196607fc44451338bca17a41638cd2a263119489380bb0b8a173431486210b96070c06f845d0292050c0a78135132e448c0e58722a25b17942f488d3017a2022475c5e70bca44a42f285e9018211f447551238bce17942f48bd7225a448c897c80901821efa896c483224944ae2e585c508ca41e2894ca6914f6154c53851278b8a172c1b79078a24b179c89285590abe298a892c5e714ce155453751238bca17a4891855314f6030c48051238bca17a453880c311f144862178a48931f1884209898f12ed447e2f285e9018223e288ec60105610b4e12a81e705a5446e15f8f3aa233112c2c85117815e00a288ac19f0afe1492854d0a90051444e2bb85aea2230b1c0ed510f8c5604da886c6190c59442e006832d00150f361fa83cca2131a7c3328caca20f15f42955105815a02c42575103856a1d82880c41107c943fe3148134a1fb3acc2998e86952f2a5c2368a70a1f708d40db50f987a20cf2847c5d3211d43de11485330b151bce29982350de543d604780608cab3c2c1728654a1a30ae486846bf82be19c435f4c07980e03d40748e42a1e702a408350f185b204da0c0c18103e518f6299863ca1df08d435a4dd3874a43026a3c32507ee0d8a167c257059d34ee6e98d471a7543b60718da68cef011432d8065076a13fa336c6770cd93f5e2fe8fd6a1d720740ae87eaa1d304fc09a50e78082033a872c0e1003a01925f4c33306f5217e2988be90d4e1a1c2b3458b90be0d8c00980190b15438e87189df02ae1fb2871c15d02aa20924cac5771329438605580e097f303045fc4c098132302403050df80a206b2800c5fb2001437616181a321ba09fc31586250ec6149286ec5d50bbe18443118524a1b7068c285827f0c56149286cc51106e2153286bc5e10baa1172444c87508fa222243dc489090621ba436c86d10f52c5e2f48b16a1ab0bc402e50c785aa431a869c2d50346431a868c1bf03b53dce12686371f7e3dca867c41f08bd43360df82a7027e0172816d02d0629432e2a183bca1930acc7b350c785661d827c2c0a107e63e121e6c0a107992e9e0298ba6a18b028412084070cf21b0a5f6c3fd17d90c361fb832506c10c0e18683030c59374e07780e91ba5427684e86eca1873a441468eb6a16b02640304e458bde3dc25fdce4517f635da84ec6db04aa0b3a220c41908810a4e12b82e5052541760c081fa8aa305b42a88c969fbb0b5482e4f8f85ba3f72408c6391f1d1ff640887fc9f3b18bc3914cad812632b20cbc57f032d062e047818a9ea7010c0bc4cdf99be226a4e9c2db13a53b2e2918b8906a93b0e16d862c970b02f47b749338b3216ba385c50b1709147e13182610a1640ac1aa8f9d213502ce7058d7501ca390a051c57701460b740d185250bbe3f7485240a38aee028c16f807b033e33da051c0a30822147c059849a8a3f18d40b184fe8167058c84e40a3893e3d4c85e85771712045428b851f18a214ac29185df0ba214340fc83751eda028c23480291ffe043c0a680b30d1f053c85f40b3858e0bcc7618e9d1d963adc1c18e5905922602051c49f184a00a405580dd0166028c16382f3211a3b0c74e8ecb1cb2382c75b832107061d5c01d83450cee1a3a28fd0bd0aee2e241a780290e161774285851f1eda3ffc08784b307b6050c2cc89329ba30374612470b8aee2e247b681f90aee2e2485e8f53069e00a4211810f09660f541ed8fff014604546e890b52176164438550b589aa3ffa6e8c5770a4a028c1ba870b029e03642cc90b50b651c2e24f82c705e642347698e591d3a37447658eb707e201a43ab8231012a01643854eff81ba0ab26cbceff0722365a85fc2ab038e0ac2854d09b215142d60e890b4a17b15dc1ab8f7c9ea715dc2f382d90c6e09347a9862d0b72148c1f083d51bd6050400550bb8c0206fc5e450b985b2059c48c50b783ce1d026a3c0ef01c6351a85ac2a7038a1494842c5df0ba20aaa7efc06503bd15062a085e29d330b640b3813a9cfb12b40a484b29cf318042a6450f941612dc50a41978a1e065c2924e77827604dc05686f49c5f013c0674dcda16a27ea6e4c41d0679326e3018fde8357326c84241998356066258bc25b162d081e0f38206980b133c0684c039806356c6028d3c97b7)) (q (ReplayFast.packedGroup 6 0x2d3c5a689b30b223d1c29683d51b5600cc1cd80610cae3e9c1178da31ea2106c82e408589be36d41fc8daf010a0e6c8b34085810a137c6da83fd1b5a06d432b83f91b5e018401991668b13022c08d8da10a660ff40db8db5029a053c6cc828d1b5106d67d3808b023636840da852d045e07c47ea8da2836b06d46da84df829a050c38141b589820fe46d789b306662fa41d58b37028a2d5a08dc1b51b3a06e409f813d0286050469b8b371b3636d46d4800300d236dc6d381cb038e36946cf8099045600c408d8db109be2e9c1fe83f91b5a36bc2a183ab1365137e1cd83911b5636b42a18f2682370e8408d41b5836a03a40018081012e36646db8da7029605140a681c7039636a46cd8db51b3e369411580690062137c2c48db10b1a36b41c883fd174d16362a183ab08a60de22c4c05307420fcc64244df81d236646d3829f038e367c0a28d9b00d2072c6d2814b1b5208ac0a68db5000636dc04b84d909c236c426f87e70dc2368c2cd8f091e2a10542968dad06fa0ff433d44df80a61af435c900916aa1f248c043fb9b3a06e469b42378742026c08dc3f3174d02966d980811a6e06e46ce80eb09be36646d38145039e075c6cd8da11b4a01a402b82f7013a45fc348811b02bd02066d98b3701ea04fc6ce4003800610041fd8db5029a2cda001c6751b4208dc29880031b322cdc0748d9d027a050c0a08d9b014a36d46d48069051a06dc37586a30d4e026c0bd86891b621cd42c684f31b5a166c0404003846e04fc6ce809701ea000c2c48db28ceb014c02d867518f61ebc6cc8da9028a04fc6cd8d9d00d2025c35a8da70d723e421fdc3ff08020fd41fd8dad1b6a36c46d783ab223116261be8391073636b42c48daa8ceb19d40a08d9d01d206d60da8d368ceb06d469b867500d2366c09e80e91b3919d669b8da9047203a46d38d9d0396071c0a18da51b3e36d404c859f006210044f88ba70cea0e441cd83a10b1a36b46d58db10a5a3c9a7c8c1cb1b4a0bdc7ca4c7b9a6e08e45ffcda90f5f05040a587039b3a0d8e0748d988373004c0dac1cf1b4d004e6d081b922fa368429980131b6613346d583830642050c6da83fd06c61c0c7c8870102f606d414681411b5106d60da80150e69004e6d080131b560e5c3d78dad064205046d48143027e36d46cc83fd051a1bca0dcc1b91b591ebe0dc8da0802713346d9804500ca196c1d48db1002636b23c8c605093d19fe1918c90837305046d4813f046a050c09e8d991b6a366c14680a5037219fc7c88c490f2106e65f287af086e36cc1d7801198f60192007c055051a003c7f38641203a00540dc400f801e00445ff4f93851a06e47c98be4a307168466d47758eea0182429c3f310a51e463c88d9ea303459c6d7517f84561ad28bdc06b04623f9a8bbc775036d3c7e1998f1e963f1c5458f4f4b8062137604d8060870f3d2c1b14013870e0fc402c91770026050c0a08db51b521374642917aa2ef0e1c1f8917706c210f48bec13f1b3145de1c383f11fc21c448bc8da522ee102a8bdcda522f3075c6d3440b8142168c205517789ba050c6da51758a6607c21c3c38b070e0dfc69b8db3099a36aa8b9c1ff04813d2e7a58566a2cf0f546d540038a62000c8b3479183aa369a001c00300221e4235fc15105ee1afa5d9cbb308c545c613f8f6722df0134065513993ae12e43f645af890616ba719c57b049244e2713c8631b7a15546e64dbd93de26bc172896090c725744f382e51351114622884470bc5216e431884f05ca216a644cc8903c5356e7338d5b01da389a6dcc9cb13be11ec4fd48899112080c0ff8dbc911336e41008e3290f721ec4444dc18c06117234bcdc10d2d45b61908b10a2d7114c8b4c0e5179d459e11b86e698ef31dc29885331a2931de643852f18ed41868308406931f012c4c7516587120e8459a5163900603043dd5161818202fc3e0515f89762b2a7cbc2e51f2d457649c898d05ca272a8adc99112820b944e742cb809e0b2a8acc24d03c5455e0df81e0a2ab08f432a51538afa1c2a7adcf0f1eb63c2a8a8c1a31f7d453e2bc8f0c9bdf080c1008dee9e37160478d4b77805a2ddc87a514d8baa177c2a350ad840e079c85686b0a297079c32a50b7a02a42da8a4ce6101d238ea8a3c0e51c054516312861098ab0e4462a4f738aee3dca8a1c5df0a4d45062be8c28a27f073c2a64ca18baa328289ec6870d4d26166cf851b1b5524ee31b897291030b5c44047dd8afa24ea132c027004a09923ecc9850fba12ec3ec4985897a12fc4c249c3884239f23f2c9c3097a1f92411c823101144ee25e84bb1001260e4c184b9096e1f624c1c7db097e260a89cc2db0336087289bc2111fe144d62f285e91202030453d4d2d8b9217141b78d2ca267188431385b891df41c4477855911e144c604d8099197d44b612487228daf447c36b512b82ce13ea84bc16d10a308a40f8463f995a2df2281c5030c7d1a3604a8851061907660e181d888f31354256417d82fa11e4245868d212d1fd625f87f48d1b119434691278c42448627c88eb828613fa346c17d08221a3223cc68d0bca23ac1c6839d07460e5c890841108f144862f38d01167a3434500c0450c85263e2f3864291d717942178a088d1b23ac21785e70bca1a32475c5e7085e23ac2b1856514cd23ae2f38a010abe281a346ca6914f6) (q (ReplayFast.packedGroup 6 0x11c450689ff08ea28fa617c04f06b1222661788891b751d8615a80cc89cf139c75b429781aa0a5a336ce5d1c6a03a46b342b7856e1d82309c27f0baa184a1a1c037068619b403943ff80b20ffa6cdc46f188136662b0855f1479356e4c684bb1341352653d84bb15b134de56d84bb14f933fe2ef826304c20d546084cf78c660b548244c9786a2441a63fc2dd1a0931ee0278d0906b130be03788891c62081471b4c0780de08044ea4bff8f520dca5f8c01f0046032a5c2c023004e1f741ac4b73818e03146494b55809e1d1a5a7d163017e02f44674b4d85ca270259bc3850fc12cbe1fc8b2e8fc31f841864b1783ce3ee257cc0b119fd15ce2b98b7305992b8612d8b1720612aee87181691ccd28e62f490a1001a178a119c233185e28e42b1855d15c128e66178a3915d92a2626890b09473145c6178af88c97009c0f943ffa2da0ffc3254669806e024408c8668945b24242934a258af225ea510c57b033a33da4f8cecb171224241aa8f7c930b0b6c8508284928f450c7bc482382aa02f466f47e786de06fc2a547758a220dc42a3475f8a4a18ac3b045bd8bde17b42f885bd0bd62aac541894d156e1d7c471877515761f9c7df8c51030a01440df83fb032a436444280292136037413490bf0d8a0b8c85b89988fcf2ac42f68ab70be225342f78a830bd606fc86c8563142a0dbc24684131f8e153468f8dd100511ebe124857b079d1dd655f85ed156e17c44a681bf0bda2adc2f78a830bd6157c2b28ab1142a0dbc5f9475f8bda2adc2f8894d0bd61d1615a825b0e8706fc840470d8b021622382c2db0336440a381c2d504b6431c159904706291bce012802101911bae37580bf01821ef2375c807017a2342373c0bf01821ed2353cc7f0d4e120c2448a3e8a6f120c29b46b98c4618ac18a46a798fe1a9c54446b5881a0fb2353cc7f08fa291a348ce411c1203946b9468989862a7a059c0b30d1237540798d488d1303b40738d3c8cf7174c2f082aa8ceb18e416c89468497092c18a458d980e356a2c5c2531709090e12182688b1317a4761454184a62fe43a98f128a77208c25f8f3c8a6b01f41f544df8b024242252c5850a1242b21fdc57f033e30a21b3c3f30d690d9616c831886c701043af42f98b52093a175c2d5219108ce5108a2d144a28e20dcc52d06cd06d6019839509b906c61139172823700c43ba40a584520fc41c4853308161c447f0901d0e89021e1c88b10810342d400381b0802b0a340d840138a7a15142f1400f8a761502001c0131a6e003c1be80031b62019402283931b55004e0078003074236c2007c0031b62003c1f98db50026137c69b4013800636c400783ef1b5e0fcc6da80151b5a004c6d983af2231004e0018db1001e0fcc6da814d1b32050c0758d9c801f02040098d9d036a34dc0438da90296366400780031b6206e400a8dad0236368407590ed1b660ebc5a381d71b3e2fc46d24087810206d469b80151b5a021c6cc80a5075e114c008422f80420192052c14d014a36d2043c11b1b42000c6d881b9001e08d4175400f800636c40dc80151b5a046c6d0806d00d2021c6d78d9b066605140a381491b3236a46da800f086e10ec1b983af1b6506d60098d9d036a01a46cd814506c506d60018db10372020408d8da1036a1b9a009c0031b6206e4040811b1b42004c09e81411a6e366c6d48069046a1b9a0dcc09b013e0fea040c52d0236368429885991b6d00560018db10102366409f8d9d013e0fc40a28d9b00d2046c6d08057029636a411a86b50e1a05346da84e1002a129469b40158236368402b80031b6202046cc813f1b3a027c1f881451b3601a40a58da9046a3f9c80e8fe1037200540328289008a43946d58437043f0dfc3a441b9800636c41f880811b3205146cd80690236368402b813f1b3a027c0a58da9046a3f9c7f0814d1b6a0df4429859b043e36cc21c83670a6a14b42cb8db68103000c6d883f10236368402b80811b6608bc6ce809f037210fc6da814f029236a46cd8235051a01a47f38fe1203a03a469b8015043f0df41da821f1b55005608d8da1168e00520dcc0031b6208bc6ce809f07e2046c6d08057046636a40a38d9b00d20be40dc8fe71fc20e241b341b9823636841148da5045e367407481b885f3046c2998da08467000c6d8822f1b3a0fc404f811b1b4208d4299800e845f000c6d883f102363684009813d0286050469b8d9b1b6a36a404d843f046502060018db107e2046c6d0843d01d63674009813d028234dc6cd8da9013608ca001c0811b4a000c0dcd1791a6d02060018d370372367408d8da104520274040837d076e0eb41d98db31b5a36ac29983210b1616241fe86a71b6a1c140a68365087a3662042c28d192d020608d8da10452000c69b865b00ca2d1c4c2801f004200ac6cf816d010207c434f866b031a07f40ff81f51b45020629685331e4636b200acc971b3d000e08d8da1010a005404b8d9d027e36640a18db5028236a41178dad0132369400180811b6e0eac27985a9082908be1468533072210fc37980190e850056042811b1b4200546d685330722162c0dac23517fd005608d8da1010a2d3c5a681b51b5e01b411780810f5e36a45a9901d002a36642298373004a0a846d34015846a0a3437581b10a5a005417c8378836b06d4117c3ab010106d6199811b1b42) (ReplayFast.packedGroup 6 0x3eb285fcbf1050923ae20888eb1cd542b62f48a249ebf3d7c6c749ffa15a27fa328c155017a19423f9c4bf09761fca3f8c4bf0fe142e60f38572a16f01ec4f4813d02712f1617d81e504762f12856c4bd0fdd1f5e25f87d6a15301f401083d2a14f12fc3fb4d0b8b02342a39bc2e50e6d1c860258720a147160403d8222a13b24ac68b886aa0bf17fc24e46e98afa0fb20b7c12b019901c601a820302de01c482f86e8a0af031c8514f758c6a3dd20e0c1c120ad416e2ea8610834f069c2bf90a6947f15f451f50478c6e26c27fdc63905b23fea7e5c0c11ee13ef62bc893a9f2b03a40718b0a95cf03541298ae69e7315f47944f37881a0eea674c2e519d23c2a788c2df00f616041124f03a186390a5d5c41901aa2eaa757c6350af61622755c3511645388e0c28c969c2709547b590410e9606142808c629bdf009438387312205378631386210b612b1656281e71335344e2ce85a31d5d25fe4da856112fd288e5118ae91a262bfa049c0931b9e02846e54093812602547524dbf83fe36fa552caa5096e29626edc60308be30942ec85e10dc536a62f78f94993715ec0f546e3993642a21a3c36d22990bbe37e866f068d042617782c90dc63e940844da1886200ec1a34423884610840144a9d8b021ad2233cf1115b22a742338a7a983312fc53d4be5a28e35aa5dbc0611e7a00bc0014a8185b62eda4d5cfcf15a9260e21180b88fc705b48ba42d785ae1f8a483c041222d034608884d501a1238620d845c912f0fd48c148259bde000a411cf030b3e3aaa40ccafd160a154c5784817912e22842a988908f7f03bc3cbc13f1cc90c3660c879706191ed620884c88e0f0ad454046e7857e42e22ddc5d50bbe1522264c3e91f960f92217c2df1079067607f819c859f0924312862b033e1c1c65a41a9904a11ec405419da13a0bf2081c10303520b7c3fe410385be0b6c081819d059e10bc40542cf817a09ae2dd87c0833b067441184c905ca095c58d81a905be0b6c37387bf04d61b1480a8da9059d1b9e0ce8823099206a408182df05b61b9c3da47fb833e09247de8707832e26c41f08da08dcf0b9412b870704d63dac37680eb05f9067637382df035206723d9ca0b097e1fea373c10303520b7c37387b31016120c41e47bf91c212e43df47ed896e205a3dac8190f811b9e312810308ca26aa340c375184913260d482df130506764a684b90fa906460c8819d00510b5e79c87ec82071ed437384d9035210dc16f82db05ae189448384d31e6e13ec09f8141017a033489c8de11c26376c711898305ca040c5f286810991294e1be8060920f1ed40d482db103312e447147b583520b7c3da88188fb71fec2b1882e8f6b12dc40546e783521b9c3d9c4bf097229523aac4b914a51bbe17e86ed0dde3dac3aa89068dcf06a416f82db0dce1ed425b87b28dcf0b6c24782df0352202c26c84b7102e1f6c2de86e71ee1208e0d482df05ae44e20d4c2df05ae06a441187ec9e6f189409e84fa904712fc4e541a985be0b6c0d485718ae202fc05e88d48ae31f04060880a83533cdc82d904708ca0b6c16f85710f820b6c16f905b208e119479b848d0ae2133c3f187fb1ee217c43ea8563035220ba2b8c5710b7712fc46a45718c4a18ac25f8217078626347b88823113616ec11d86cb14f21a742b885830b3e16c453e4f3785be3cdc7ec50a5a25e02fc05e88d2a123051409e8fd4a08f1894823905aa10f421c45a505b85be3702824c9890ab2261a7ecc83d097e29fa79cc2e50fa93cde16f8b1b1b811ede25f87b69b832d6c79b880a96b712fc79c47e591ce12f43dd47278fca12fc39342638bbe098c7ec4b1395b211f453d49ab857a2d6a0d4c41b095a03440a289ab0666187c3158dc1162630a40d4909a9b83106c25680d1028a26ac1998dc10c560dd41d38cb4a08f270c26784f9081a116a819c1cf056140c632d83e89fab380c73080e31c7508c611a82311d05116e20d80d1028a116a7e6cc05099e04f427e444f889e05140684fb994d612fc4174f9b8baa17347cd4fa18baa3e6e2ed85e120b93e562f88940928f068c4a34015846a00524e1c3d113853c362ee8f0c922715f44894c1987ee30627a5c3a11e953e4631c912a9b6f16046db421f87e2087a3bac5ff0ee93e2e2a1859286373e8418d4f7d8af2440222bd12508ad3cf601690f49e5f17fc86c4bed88722fb20d5c60503551c262bc87089e5b0edc47e4f278c3240cc7a8814f001533b667686191ea2002a791c2dd21492c360498b0c9e1b10847e64deb8c3e37aa507c09910991c7e00e871e941b28345074d1b8afe346a644c2611f151c263178f0c8b0f32240f04179809a05e21e4c22922e90c2e1fc84e107921c242c3430186020c2c3164b0981262c240384f15870645b260acc151d913b2e2be840d1d870d441f24e6b8c6a3cb271bc2e51ba12e2e2f38b8a9c6317e461481c717e537561e0872d077d374612b86849b77053c33a4db786a232d2687c1bf1a1d36d62fc850b18523e6c5e44db38bf23d626d8c47720b536be0b38dad8c6a3cba125c2d70c6e092a6d5c35900960fa26d4cac1020620f22c2cafd160a16145814da7a29235aa6d2ce6b1c8e03a46bc4da389aa42c26d0c1fb0435246616b8f3b028224626cfc351182136762418a48947f18e44b94a0d891611dc24189fc88e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c3718791132a05a485e80650b1926562cc89949aeb35d470580ef1ccd1a063c886e301f615dc5c490bd0d0203746edc02912120d3c6084681a17a15dc5c485e70d02376c7928c108fbb14ac1a787dc8d1f180c3474f13895e1ff26d5d1050ff923362618ad28d03143434046e38dc6317c07d46e38c0a03ec6288fbf00a20d3c84d849f211a2334028850b0bce06543714c5f98a2142c1a790ba919b2d1c26247b98f7223323d7c6350f5d290e23b848314810a462418477148503ee1488c5f01f636726d1c48d082d20de25f883693c3119420b49bd93c215744de4d9d8b32062265cc5631971293e25a8a4e9b373d5484a4c5f98be2b2c8068c5f8aaa03ec569855501f6317a64dcad318bf12ec5394803897a200a473c8e70976233a526c4bb1405200652684b91001313688d81411fb9310620d8da2958f058418b4a579c5e439c1e04a1f8af242a43da499ba076295a48cce4101d235ca3edc579082236ac7be44178c6a23aa0c4c6350af23caa07dc291082e03ec0c487da8fcf18d41e747db89a618d472284bf0fb6104446e44178312287c25d8e44831303ec0df836f1942105c0c447459336272a20bc4d309aa317a0c4cfc10bba0dbc84540fb831203ec3a28ab2831303ec3028a0d0311099e0a784fa831303ec7228267158e158c8ba8a1081f70a443f380fb0c6a1d144bb818911fe23d446d88491e261d4c45a873903ce41bc8a7418983120a443f389cb139e460c4f3418992320a443f380fb082e06242098635029e23724bbc2491935246614887e701f6104c232880f8c6a448220bc41708ee3672377c16312ed105e148841703130df42cd81890b7b292425f880e831331043ac86530bde3ee4626880b02aa02f467c86ef01fa06242a7441785221f9c07d84130c6a136446e84171526292462684b709a216f220bc2910fce03ec0df85ef18821d4438d8417082606fc0b189770c6a2374815800d0c02053454482b10af20f4c2e68ca112f6329c42e47e78572093448c90d122ae2d1c02182b9037e180481591491b3606b207dc0fb0fce1d1446a40fb81f61f9c4e54a1f9596158c50f40fb81f61f9c722ca0b0ac629aa07dc6050d4e03ec17187e714c22924620875b0d5a3d8a07dc7e71492298462080fb0ea606147b5904113191f9e0df860105221f9c15c824d123243448ab80431b361d140d64d9b84c2277e17882a88fcf277c3f382b515091f9e3f381bf0c02458c559c8c90ac623d24efcab322bd1f9e3f389df056a2a14559c4bb090645d454549df93361d144ef8a85897623b24efc6050932120c81581bf0c02277c1718a8500c6426c81a4a85837e455c0ef823b030a2d2a4efc1bf1d2240ac1be86010a5a0a2475b82a9054e43ec84d8fa70056018c09f86571aea4144733499b8976277a3f3c7450fce23966cd88e48fcf030469a84bb150a39144cd42918fce2acc2af82909567181455987e70ac645b28bfca5d097a201a5a6c4bf0f79208625d84bf10412ace3f385550abe2d34559901f906637be25f8a6e956718145a687e7230e41c415a825b0abe155454a8f130ea61c5c23b823322fe0b7438387931bde415405d80c714de064c25b8419156610d4211901ea30f1f9c2af8b4d0aaa2a5423b917514dd461625f8832a30711dc8ba41898312061c1158c08a303079c74e517d89062912626c0c10c12153c7b787530a361704626517598821d4c38b85ef083203048ba854e959f45f4567517f8fce15542af8b4d159e157c2aa917d897629ba8bcc4bf11a126964d288d0a2eb146c21a4b4d8fce157c3a29075120626dc7e58a7c934b12ec47447e795de45d43028565169a1f9c4d251738f520ef273cc5950a952ab641584bf14cd285e47a8a6b1f9626a220bc601082e17742f08e7905620d6c0698444902712fc25b8812934b26947dc47b9897e1ee24d2d1730c0a08cc0d59175151e285c55684771e261d4c38b89a511e2096c16e87071bde0ad482a80bb0842299c20c8435203f0cfc20683d1203e12ca8bac55915c926965338fcb134945ce5358745158f120c47a8a93018239144d44ac385e219d250bd00d158e15645618a170fce403452b900d158e1564561874511ca2a142f78fcb1335260e08789828e8b18043a2516d969a1f9e2ca87e69b3712ec46640fb9b361d6432985ef205606fc0ae8cf90476077402d806301f6426c069911c96972d2c17d5167837e18048b1c25b2101452612d82eb228602ac1564fc1837e3f0250bca170aca2b1a8a1d02f218d44ee8a18a62903744ec40d84bf14ad451e89d84bf1035450e25f88269437286c25d8a06883b107481c49ff815a032a3f9c7f313fd44e60cd8f10a25f42bc51e47f994121fe2895c24d079f15e41e7511b85aa446a470c4cf11c142be85787b2a22f1f1425f892092e715e44b94925924212ec49250af92562d344c08a0b222e42ba892c2df0f55445e88b88c90be23f2e2418fcaa22f18d425b8a150c3215e45b14f918c72059c1b24dbb897e1f126cccdbb1f212d365148d991475282625f8a0892d7445c48b9117169a25aa88bc98105ca24aa85cc2e5217144060f388fea1eb1b4471b50ed89560c32833d06702712b9e2fb8ae697df06f45f750a385be428a86cc1df219301140324bff828a43a2132c26517fd430e0a3814111ba0f8c8874fad828e) (ReplayFast.packedGroup 6 0x36449247eb8d2e1fca3efc0d9222d1a5e088855d0d2e04443ef87eb0aba15940888acf0c0a028a48bc931097625423f5c55d0ac6298c3f2c4bb19711f7e2ae81110fca04443e3855d0aca03644258acf11821fdc3d6c5f118661fa430480c30ea61d6c3d687df0fd61b6c3568ce88fef044453689c50fee29344c348c18fd206147b9484b926212fc3e747c78aba158c89d40fb9ee2182405d8753026a1b6c07d452198aa30aa219cab109862a4a1e7c6372255044621983fb02220f3c50541118866454c08883cf0aca234406c8935086645040c2848b0fd10f3e1e78433034624b21e7c4831182232421983cf11821f1c29080d91096245c11e857d185206144b58b4a88b7133c22d48c1918204442b28902918311fc2b287c782221f1c219488795aa276c4a98887149a267a3e3c7c70a4314843f447c781b2259a290c18522810f3e241892d022210cc28585e70f8e0f3c4918b230a4212dc46086190b8212ec7d54923830a179c06c87e91646148425b89230c32170449243cf81b206141e747c78222159406c892d030a10cc2f387c7129212dc46f86190976253c47449498bce1fa425b89490c3212ec4a9894f8afa17023e3c1110aca061406c87c7169924b68a084328f8f1fa425f87d0822310cc1fd811108ca105c52f411188663efc0d181108f8b24b425e87c6822310cc7df8111030a03643dbc8d50fd224e2088c43322a204421e7c4bf0f8a1fa43d841118866181405181110c6a0f3c23f87f2879f10cc08886350c0a028c7df818501b21f2c3f487b68223181421980a302220b8406c82f318a2442c5c541118c6e09341e7843318a218dc12689b107aa181405187fd1f7e31440288577171204446ed47cb897e1f2a4a1c7fd0223108c08884b2886703643028433225e158c2b28aee886710cc302894308ca105c23449438866253c4a18249146e44e47dc49838b0606224a7c9430866260c302849b1126036449784bb082e253a559c5db1449260e62689829127279c5758893135229360f38f5a946f03645498e45156615044ae4433930610cc081819b128628a42b28aef0af6092471982250efe286e7d881dc943342844d6c5950ee9260e7228ab3130603644be895c930703642b1892b12fb17c4303c253170110ce06c84331c8a120c4a18a290aca2bbc4498aeb12ba26a40f38c4d1eb6279a219c0d91c8a2acc21980c10c0e30cc4ae460792fa10ce303847f145228dc219886a92fb03642b1909c92df12fc3e6494381b218142b1912e91ef12dc4a148c799261522462c9ad0aba25f23eec50d0fb921a62ae855910d121c61678d1a8fef21942ae88708fbb0d3c591475f815e032a38bc50b17e60cac5e446778a6e1564244429b83c60a6c0ee42638afa1f720cac1950ab223120cac8c70aba23da07dc0ff05a5036606c80fb032a0ad412d81a321b6325c38b4195832a03642ac826311f5036606c80fb0fee0ad412d90d303461c144b787930bda1d7c31586250bba3ca402780cb015a02ac842824f029e05040f184af0cee1ff23fbc0d9120606563fb85650ab2065407d826314e60a440d580c11f96153c0c28c9712f12386241854e8fef1fdc06c8a7c8fef098c0ca80d920ea03ec060848315f61fdc711854e8fef157406c8a3a8b8318e478c426381b2339407d419581f60364672819504c6170438bc5650ab228c22f6c1a32205098e06c8a7d01f603640ca826319ca17b42ae84bf0b82231c3fb82b504b6068c3c945ed94de23dc15a825b03461e4c8c2426384c615942ac819501f603646728a310b8312342e04263832a03ec06c8ce515f6157413184650906281c2e0c6030afa1a3c4f880dd11c1098e06c80fb19ca2bec2f68263030a18242a7875301823dac820904884c703ec06c8ce515f615741318483192e281a131c5ed14fa18243a9871701823dbc2e08435067e441a0cac0fb01b2339450d81a3032a26942ac88e6832b03ec06c8ce5032a156464d419581b203ec2448a1b032a068c0c28a1919ca15f413189f101ba2b3c2f6854f017603043758a5d130611ca50dca19192e03ea244c4830912297250cc0d901f6339450d85590aca293450c4a1b959e157450d4ce58b2a33aa0d2c1a5032a00a2347c351081a3b2c7a883b884cf099c18b42a5816238ba06cc0fb0aee0a9434781eb19fe036420986350aee24ca06cc57713e218047df81bf03a203624bdc2dd12f533062468fc897a3134427e468f81f60a9431a87fb01f60a9430280a30d1e367206cc0d905591a3e3008c510a1606fc1a78bc91f7e15dc31a84110b72414c62880510a16179c5e888550f690a9615280fb0c0a1a3a41bc6e313b111be530846f14911a3e67f857706a2207c6cf8c97081e17444f883e50d1e0f041dc81d503923bfc5f4468f86a215dc2078c97217a32d465e807d07ca27c467f8499106e33043478ce499833d442258ffe997b15dc1f648378932367c28685d10bae17742f380dd08a63d4c660479187223592371c15521d51a5e23f8cbc8d0320dc53942a58dc6181407d80a30aee1e443408fa9171242f44ca81691bb60a943b0806501b23512152c6e30d0203ec2bb8b89217a376c30280a30f2226540b48fa91cce02ac1528b471ae90a9607d8577171242f46ed80ab028a14ac86c82a51f6235d43bf81cd04361a5a733c60501f6)) (q (ReplayFast.packedGroup 6 0x217a06dc0db022201ec16f84d086a712dc46a40db8222030c6db80c3022225dc302840f0a3211940d486a7205217fc1b7834b06a63f1c01480db219d146608880c3225a189428c8e33033610ac0fd45198222030c3ff912d0c4a033406c8605058e044412480c312ee05a42bd8537030a146229bcfb3222114663db90e322c23792271cfb303b91346124857b1f3d069e16d81a688df19cc2b3418991ee24ba0c1cd35133504460c485770222030c0c184130c6a24ca149c1a31e45060e0c481830222030c2bb840f06a23b0c14983b917d231047a842939b3e143420785771d86181424c8c4107a50626088846f0222030c26884e3052603640c4855511322bdc4f78a4d135d138e209824d2131134608880c30ffe03640c48555193511be237855508f7120c535446f890629ca0c1c1111b3a060a149c0d912ba15544b041af87da2fa452d41a98a6e15542d741838222030c0c186810aaa206a0c4c89312b9060e2078c9706a2400c65e41118186207c08880c30306119437781830222030c3028189081e06a20c4c0c303060364302840f0ffe0bcc0fb8db908f614640c4846f097640da0c4c4650bfe0dbc8148fc710f60b1c86f8eb51d3639fc2718ac5030e440445741838222030c06c81830312036406181110306104c3c88605058e18d420b8723091a08ec46e8da9029e05342688609142e1d6c35681af05f638ec48f80d5139d06be06c915d22b612dc8ba88e28307044406180d90c0a1f0417981af0bd20b747b68745081e18640fb8c41093216cc2d3855d028605247539089018a2dcc13d827105260efc1dc81cf0696060c82b45b39b5218243ad86ad0ea21c6c30284990b6608ec7c082fb19f20d6c8ae915b02ba327406a895485ff14940d0819305fd157620781f705ba17a430c8fff0b4e0a4c68f83b9069640bc0148bef21610a4e1b68543205e07742ae8063214106be30280d90f8204443e28da90c121d4c3a8875b1ed61b24356874b0e8a0bec2f7823b052606bc888818517ba2a14849474b9b5218243a98f6b10b6218c8ae915b0f8e12ec20c850511da24343a547c791fe061c3f4904112211f166208f6c8f831ffc06147ad829e118a0c4c4130dce18d42bc81890e462d8c17988dd22160034793836d1b891e462098811049a1ce60a78f908e4f0b7434b8285018e2be483c46978bc241e223dc95508f624e2149c293143a22d22f7c955097624e22aec2dd050a2dcc1b69057037a07dc0c1452585ba1e4c14380c721410bfe16e905721420a020d4c2dd08ca1a9c8148fc90bfe0dbc022834b1f8e428482b901905010446061881f0222030c06c8579081e06a40c487b5082e12340f58583078611946d4823b0c121d6c356852505fe054c66684d1143e2152292c6090ea61ce44f3906913e906a608880d90e4e1494871855d16b606a22aec89f0fb114963e587c48a330b948ae847b134112162008b7a82233134088442b84ba42fa088c0c3103e10ac46a842b1016036421584bd127204443f48465082e2982088c4bd090a11940888417030e21ba242ca6b1a2e21da215c4bf09061f0406c847f0fd2094c2f884bf1a9e182421587530e961464417447f897e1f520cac4650781044620b881a818704440ca80c30c0a08cc0d18485032a11fc08887ea88ff04440ca80c30c0a08cc0d1847f090b15f41abd10706ae3c8a23fc565032a157408888330aca15746f7419581b2065449281111b3a1fcc0cac0c3022211fc0ca855d0ac6036430280a312ae31343d68465090a105c65c45098282446a23fc0d905b615ec719819b04923c24112877f03b90b3e2f785f1127906562ae8563018604443028579032a1ff430c893b0e4e0b3c794834f06ea423424f81690dc639cc738865b0f210b3e8a38a62832b04446ce40c3832a030c167855914750b3e0888a308187065449680c30f5e1fcc0cac1110aca157457d80c30f5e030c0888195059e15742b18a630492067c78842cf8c0a028c08887e4832b030c2bd811101b218143e382cf049232d40cf8d1b044a3c241f081db208e0b1a07dc80314b1030e29280c301f604444f08483129103ee06180d90a4a044407d88ff032a20fc45288ad149a18d489588b681f7030c29281110d2e1fd44a481110fae17c43ef80fb08fe353c2158559121e142451940fb82221f5c2f8816705b21fdc2ac886901f628ca3fbca2b01f6219a3fac697018624b234bc0c302221a5c3f5c94902221fd42ac90a68fbf23142ac89788faf0364493855912511a5e06185250c6a1f7c34b886512ea2814526912b13751a5e06187df0be2036430290af0fae353c30487530856384a23fca2b10ce25e452689be8187149408885650aba030c232847f082e29ba061c0c30aba149408880d911fe065442188b1114e18d4526912b1171030e2ae85650a4a044406186970be21fac462889515e629344f5816705b203ea3f5c6970c0a0f3c05187ad8aba158c088888d15be268c52689bc8d2f15742b285630222036430289570146257a061c55d0aca044480f81110d2e15742b180c314c623043fb40c398661eb406188c1104d1a5e2ae80d910951496302908d0d2e149445f84bb1185149634b87eb1246036430290af022230cc3f48185125a15f42928501121e10ac4a4ca030ab2281a496c0d9124b181405190ae9247) (ReplayFast.packedGroup 6 0x35449b47d38fa6035440647d3897e1f4a061c58b09360afc53d8839017e382c5f880c3114226d40fc91808b174014409858b05820aec2f8858f145e391c40a8dbb01aa1fc240ac92101aa27f2409c58b05820aec2f882d5200a43745c985d504fe0a040d080cb004a30bc1bb8813103a20542b0855b1519205606a8814903b38f41c18e3e9027204c2b08ff4902b15844b748138b1e3314723458b8b1620ea404c2bf0a76125c32447ed83ce21d23aac755097e1fb23aac7551011203625f880c8d131a2455f480f981a0dfc6b6469784fe0a040268f34883f0dbc2ff869708be09fc140841f22dd202e536855314c91f062c287c0900f2b5425d8a74900728d457f82d51446156c3038af49003013c61787f7804a032a302c605050d1fd625f88290aa620c23f5c4bf096e20523f4c5f9058618423f2c413101d1f7e40988008fb34174851447f88fe24e23ebc33f15391f467bd8ff719ad1f3e30c8eae8f9b0f4425947cb893e41e23e3c0e118051f161158f848f83163c76c47bd8baa1a5c1b590a08f731ee422243578afe0d5a3d8c0bf01821ec23ddc5771e511ee683b84348f6f17a44bd4513829a04fc66641c18a2607023c8c41120491d6e30f803f0082419a2a8c0570aa1062e016818a8ea717a4570475184b645c23a5c22d112d11662ee84588c7b0e4431e474780662cda393c23b180d1bbe00f8b8488f3106c23c40818452020235fc09d0d7d1b5e24686d68dd30a4454b41998332149233bd0e117fd181e15f850b03463f8c4c98605809e1d322f8d0e101c2097c4b645b38b02066c16d8a8113a609742a7874d00f215760fd82228a9f07ec85145419f6213460e581e8899f050c73544b98bd22d545bf874681bb096c30082b5037e0ab42f480dd204640ba1dcd00b15ad0da68af8a6a859f0684027828685270dc434b419588ca13fc353410fa27e0eea06dcd131045030e2c085b28173030c05c85590526036c06c83b908f606541b48931114e030424184b7128a325c2be818513e2153c08782ce88f7030c3748292877302e42ac80db01b2245c1b4c55d0527036405c855f12ba036e06d82930172157c53580b90526157c4be88f481b7036c14980b90abe29ac2af915e869b14441b6834b084243e206dc0db052602e42af847a81b70d3405c829306d2157c53580c30abe036c1dc84b70be218243a886c90186279c55884b91526123426744b99c6e26a21dcc2bf05fe3fec206836d069616547344369852602e42af8fb8869b02e414985590abe2b92149c0c3103e1bbc06180db017215641498677192e06143f488e68527030c40f80c30dde06541a88ecb0afa2c8c4f8850d0526043c1e942938dde030c64b81850172156414887e911f504a62068dd4817312e406d80b9025212241a684d114ce2974239829311a230cc68b80bb10e60b7c85b4293988212243028f0f0ea21b2424c8a4506d20afc149436981b20bfc6d8802501c10d3609480db09762b6a094c0db025229f2149c9c71c6e2622094c0db01b2259c14980c301b612e4094848d017225f4303840d0bfe0dbc82c8d1f096e3f1c1a588df021e00a2149c0c3097204a424680b9081a0a4c2ff836f20b233047e3834b0e4e075417f429381b60da2098c2bf1b3104a609480db08ee02e4149834d02623c3c4be875111b21b2471b88b2869b030c06d84b9017204a4149840d08ee03648398811098225f430488d917561d42149c47701b222a44ac9175127d04c62a088ba8253036c06c896701b6030c25c8477081a04a454f80db1e1e1d4436489b71c6e27e2094c2bf0cea053c40840b98262036c05c8489097204a406d80d90976254c4be88e88263036c05c84890186036449a86ef11a2388c3f4412981b6030c06c834d06aa3e3c149857f0976221a05cc0c3103e12e406180b9091a04a431189f10d1e043e0878c048253030c25c80b90bce10341a88b230afa244c5af85d718d102e62f384b9018610341a88b231d9615f465889130bba175c2ef850d12122fa41dc80b909d63ffc1e940b98c5a31a4094813109fa053405c45418a8227321aac5df04ba097c1aa8fe2869b264c7bc8947018e0d32377c0c30dd3068c64b4681951e155454a45b3857e0b542f4819b048e274c7d0821c8973036c25c858b897e29f225cc0db10750d361a690a0832b06542c584b90ab21eec25f88ce8b17030c40f81950972157c3dc44b9832a036c8bc87bc832b1a0406180d90972162c2ac855f0b66298c4988351192e36dc37481851fe206543f445b3897e1f3c41385f1192e06145a788e08b171a0406d80c301b241cc2d9880714de155455683511b6e1ba42c58ff1032916ce06d80d920e6030c25f86ef192e061437588e0897312e42aec81f018512e606d80d90972157c5eb855d18661f3425f84d08abb12e42af855d0d02030c2328a43205233042ff836f069601147e38029083e134c79044b98aba036c06180d920e616cc25f84b90b1629442328477099f106c2678f208b1712fc2c5893488ef11dc8be46ef906615544154681818610342aec0db01861a0429b881f0ab91ab606c89590aaa257a340c5370ab203ee07d84bb097e20722d9c0d90b65181e83888f08b67201c30387d08abb157c40d4537904245fa235ca6708d62a3a28cce3b01da35aa268c0d9126a157c49741118a36))) (q (q (ReplayFast.packedGroup 6 0x66416a8463093218cc2518143073910ce26284d50aa610ca26acab709862a62262cad30aa62b2a25ac58b17f5118e231844d094706641a78dab205d118e0cc82bf03360b540d1834f205e1c7c058835508c511c65a18a7a873b053c7d7435589aa1ff21a7c19903421fda0cccc4d03310c6e56e8ac109862a820ccc2bf0332076c5d190c7063609740e182bf0bd20b541438ba30bb617542ef825d120e0b4401c419980720afc5d1831b0bd20b5414385db0baa177c12e8907069e2e4c0cc84990d4e02e43e041998072066415f8ba3063617a416a82870bb617542ef825d120e0d3c5c98355188202e46a48f870aa62b4425a8ab4869f0db4418431b857e456401c82bf1746431c0cc85250c920b461b68752859f17545c9849883330afc5d181318baa2e4c06ec0b90a75030e26990d680730afc01c8b4700720b544014039857e00e40988ac30262030c15d819881873ef409890d30262030c86380dd057608ca166c80d1d523b346bc8ec71da202643a3413180720afc06182d50262059c6cc8ffb059a176c13f84d3038a20442628c34859b00e409882bf0cea18e42f482b30b8104c606182bf02621fd40ccc49f08e104c601c82bf0262066416a81a30a5104c67de803905aa0afc0988281018e030c3fa849f225e1054156c39d065d04c62ea85e1057e030c16a87f5026109465f28e3a826344bc846849f0f96105416786e680730b5415f81310bb609fc0cd82d5057e04c42ed827f034600e20ecc13f176500e616a82bf069e18e409885db04fe0a04419803902620afc061834f171e0c6c30c8f510bae173c2ca8547046504c609890d30262030c30182bf04b6076415682d50bd206fc40441d985aa204a098c2d5069e42b4098819b069e18e415f82d503b2059418e41d983b2030c15f834f05aa0a04098825f205e2e3c0d181c51e5e08ca0ecc34f01860afc098883f0612013406580ad180a0b5413b869705c6068c0e2823b030a18e45c785e9225e1fc413384e90b2a0764228850101721fac421884b17f6081c0f386b1202a1a4c16682d10aea095c255894a83b3152c1194131869e0afc0618131048e0942098cba30baa178416a82870c720c740ec813f02622eca128c34f107e0c2451f834f01860afc0a38c0505c62e8c1288b8f225e02e4269814b0fd62fec421884b03ce0b3436f869d0fbe158443f84a31579212e44885611141210e4bf89a6907f0afc16a834f107718e40b28316869f0afc0ac834e9043187488583ec86370b542ed828104fe01340cd807d049a0c6c88d403980160f2c18d81c500710d3e15f80c3069e1fd62fd8b92869f1fd41a780c3057e0b542f485ed1013366c3a847f5869e431c06e80c2869f3ef4410834f057e15940c98808869f1fd415f80c305aa0dc41a782870502097c81741318bd2078c0268277032604c429e81e090431fd415f82d5082a2084143828120a6097c16783e7066640ba410c7f5069e26cc1238f7f1042068c0d08643082a0f9a1a7c415018617fc2f49153225e20ec5aa834e9077454c89787f5057e0b54167834e8feb31343fa883b1ef208ca41dc0c30baa17843e54821857e19223facc4d01860afc16a87f5032606844108753050120862ff8af90f951fd615f8ba30ea716548a6470380420dd2324cba30bb3077c12e81c28acb0afc0f142cf859e3f4a262c6191ea2173c2ec84e907b2118c0a28136878b3e441e28595203511c684684c4873b20841ac434f893e0cbe37383a3072e0e746c342c1858220ec1c283951dc50b0676f8d7b07163b72098cb9b083a00a2091cb471005030e09180c30262031c0324131857e048c16a8b47050d048e0618123026218cc16084970cea2e4c2e78c7f0567053c86141318936048e32480c302620afc091834f0331048e0618131057e366423484c5056601442388359004a0cbc09187530465048e15f85f101660acc09880c3057e366423485f100a20d64196832b065e11c42c68123096644bc26b8d970e0615942c542b381860b5415f8287018a098c16a8131057e0b3c06190c71b3211c41ac912f065610545134131928e030c0988a0d08e21fd4373912f04660acc40747f588e21052373c7f507260e6c6c9447188e2030c373849688e318dc15f80c31b3211c42628972907735f41bf8d7e900b20146b3480f837e203a41cc59107cd20ce829904290630734650482f86b20cb41f4482b8ba60cf2414ce9101da38d2413c1c303bd208e41185310a663b32411ce8b0a5e3a52405cda50a6219b2402ce8b07163a3a401c8fd050d1fd677a83a11b111426027875e81871fd428480c28feb3f7406141d9974609740ec40c38186200c40280c3057e0b5430b8b930e5643742e985d504fe0a040d080cb004a02b44058cf7029e31d425987f4901713b425787f48fd71fac53b4805818620123fac8230fea202a411cab914e9200e05c88028c930b0432448218656289a40ec0250042032a40ac74d050d14a62be834f0a51030e05c80c29027096c34b480f84b618044ef480d945e28ea404c1c303c11fc60a784fc8e072c142b08af08d1330544078c211ae5181e0b6910910a1162e3448ada818720240618465141a0b0430b40c38b161fe415f80c31012162c24d86390f820b5430387f10c020bc438147f18be2390c2b08a9101aa256a3e9c7d3148e) (ReplayFast.packedGroup 6 0x382143c0630346068406d82f3044600342468287083e389c05c833d8b1e0d3219cc5191d6d018e06d800d102a018c0cc43099eca173c3a742238612037400690010446036c0b482f306720a0412f80e1089a3f5219cc0db05e640040b490e106720cf46d381d31f390cf60b48dbd1f3a074c0e2859910150ce60d180fb903614dc2a980fa8613037400690010446036c0b4864d0fd20c24140825f01c2300c0e483af19410c260cd80db21c20bcc0b483dd089a369a181c6a71d6d0a1e34b871f0f7a0382111c00d050e09fc2158605102a176c0238063060628840ef81c304460c22181c0630bbe036c0b481e303be070c18190e10b1a018c0f180db0baa12647b2824e86070dbc69082f907750036091800c83b30e241c18ede8187203475d400d81b60bcc18181d9001a274c0cd8a8106720cf422c8eb70186283222cc0b91b990cf63a68047103a18140a290e1180a16047d1400d801a0a1c14081a12142176c0ec83030bd22894059825f01b6038412782930b0d00360ec83030c2e036c40e81d905e60cf409f8143001a116450680b91b9a3ada22cc5e921ae3d04230905517360dd21aacee1073636020ecc1d91502066c30289d30bb60c0c386874d008e188c27883ec83b3036c1aa81d9027e0bcc128844d85ae12fc8ae41d986aa076406d830309ea1fa427982f31f6a20842f48a250867093c2c341d986aa0c0c24d843303463c7413f874d0c0a17540108fc506ea0762219c30306aa04f424d8c051f6a13cc06d82f3225e02e46e6880107ce3d44160435586060cf4140825f06aa2e3c3e34355867a0a042ef85d50bb60c0c06d85e90936300c2298a25049e3edc2c3433d86060cf45c790e101b60bcc1aa896b1b4d0d56181833d0c621fa45c790e101b60bcc6d390dd01b60afa1a7cdcd069b161475d433d81b60bcc181833d017237346d3433d81b61a5c0a682771b5a066219cc6310c250c567758d8107163b92181c5b30605088e4e9825d03361fa40fd862304450a4e2ea82928613036c31d870c86070c2418182810baa036c30a83148607048c06d83030dfe0c568468aba8607036c0b483030b190c26168849f21ba1fcc40d85610a6d0c0e06d869704ee0662175c2bf12d50b562fc905e85a3125c24f85fb1ec90afe6de855710c5099e6c083851dc9066612781e2826310cc2c540db85aa0afc06d8287050206842ea90a11726270c05c8b3e81b7036c16a82bf0c7240b409880db03320c240a780db007218e4679419985aa18e40b28fae8263036c16a8039057e17a47a785db0baa177c098875f00c6159406d82bf05aa18e40cc883b0612099a0ccc2bf05aa036c01c85e91e9e177c2ea85db02621d7c031850903320c240a780db007218e479b82cf875613f20ccc2bf05aa20ec06d41318c7219d40b385c1028e053c827813681b700e43ff8039057e0b5418a82810baa2e4c0cc82eb034242842ef85db0bc2064c2f481310be20b3c16881c30b2e0d3424c86a70672078418183ad01b602e46a44303828e04d4833830306960cf21a6c2d5057e0c5414080390332068485082d10baa2e4c0d180b9096a3522167c2bf062a0bac09885f105aa0a042ea8b9303320b3c24c83390a490b3e15f831505d604c42f882d5050206642f082cf0672017409e81431e250ce60e980b2859f0afc18a813105aa0b3c140413185aa0afc18a828103320684850803906d604c42ea85e1063904c615f803905aa06640d083150502428409885df0a4a074c833836b069637241ec83ba863b052c3d6431580721ffc18e82bb062a126435380d9057e203c15d87c0862b0c74178831d0c060d3c062819904ee0b5415f82a9038a072418a861b069a0b5415f8199063a180c13b82a9038a0c5430d834f037e0aac0d181930bd2427c28a871506710d3e0cc831d05aa0afc13b86970ea202b4058835505e20aec3538499057e203c0cc82a7038a01740a18597095e036418d85851e090d360c980390bd2450c58f9172863b00e43ff81990326118c82b842106390ce618a834d0c360ce21a6c6b900ba04ac1f5431d857e0c742f88199069a068c2cb844d069e1f442a98a4e869f0d3c551444d89ae162c239895313562a1c06a8e50869f154c552431d88c615d40cc819320ae00e41b5834f063a11641b583d10a510c7630c81a103262be482b827705aa0afc2f483d116ce12b4093813d089a0c7438a862307d515d62ba89e301722aa22bac039017215d2324c4bb15a115d62488aa88a8b2abc25b8a688a530d2c6e4434d8332118c3988039069a118c15f872b03321cc44d686a709320d3c26b80b91a920c6c756859f0b2a3c12292c16100b913160f08545077912d625a8835097e29c225ac553159212f44164463869e0afc16a902d0c6603721eec6231fe23cb41da83ec869f06641a781d3057e118c2f883dd02c21632210c421094704343e643dd88c60d3c15f84991726174c1ee81612162053c67b43dd857e0d3c23185f1057e066424c8b931e8a068c39581d302c212d42198bfa867b0f7419e44638332068c1a781c50e6200e415f90011e5e0e7605c8818869f0d541ce834f057e118c395837a88c706641aa834f205e0afc0cd82d503461c7c0e984990ffa44140a1858c86ab0d54251439d83320d3c81781930342074c01c839d077a0efc1ea8942873b)) (q (ReplayFast.packedGroup 6 0x3a186c413204906660ef868b077503ee00686250fd2004c06d82f305b60b7431580b91b9a03ec0cc833121920c32198c1a303420d6419687b4861b1fa4614912f062a1ed20ccc0db001a0b7416d80130c4a1fa407d80b91b9a0bcc3dd912f03320c267f8879083331894208833910b9048e7bf879081f702e46e680c385e60b4403140b382460032009c0db001a189416e801301f602cc14082db033209f40614281876a196c89042738c4a3cc43f482dd04fa2fc4098c3b5104d03ee009800d05ba18943158f2902621b3c3f480fa826304c4009800d0c560b6c16e8273001a004c06d828102620b74061428181b6003416d80130c5604c416e827d033209ce7f886b48187113406182f304a1030e312814d027e33ca05bc0b9114602e458189b913f631144b440138026036c4b5827305e6030a009c2730166036c00682db05ba18ac009827d0346068411980b706b200941968b8f089a0bcc07082511fe240c205bc00d04e6004c0d182330c4a3cc41398013034602cc1198b8f06f22d1c06d800d04e6004c0d1823301660b7416d8b8f089a068417981d900fa13a4186862b028a038405b84af004a3e8a133c2810612099a009c00d0c4a004c19e905b05050bae6a883e885033b746bd838f1dc1004e00982738166003431582eb04e61c2c8974273817202cc175800d05ba0cc40d181a104e60d3c1ac4273801a0b7416d8331034218ac29a8331168e003406d82f301660bac05c8dcd066209cc0d0827d0c3e17a41a5834d0b220a021a6cc05028a09421a5cf5107a6009420e82808663036c05982eb001a02e46e682f305ba18943158c2906620d2c1a682dd185e0d3e4e1875486970cb41ac8045062b0f541a585910936283418a434b87aa3f3467e4331801a02cc17580b905ba0cc41a5834d8506178473e875486970cc4006862b01660bac06d80b91b9a0b6c17982dd06963fc41f5434b8c560b7442e834b008e0faa1a5c0cb01560c32198c33101b602cc175833d050617542ef806500420f4c1a585911f6d0d2e05c8dcd05e64244602433d91fa0cc219cc2c11ea23f342c84331801a036c16d8198861b0ce42798da686130e641c08d7c8503126c506825f168e099a13fc3831dc9097e24d8a0d1dc1030e2c780c28263003405c82dd0a7502ce006812301b60b74059412381720b7431287e90a7502ce22682f30b1e1352031d08d1d6d003606d80630bd2003405c863505e602cc0918a250b9e3d946e684170626126c0e987228247018c0068da301b6018c2f4800d01722e3c6e682f30c6a15e45128411221a002c189877f10a902ce03185e9001a2acc13f400d81b602e403180b30d9e3734179800d067902ce06d800d024602cc4e984328167018c059863120b502ce00680138b1e036c05c82f3069d003600682ff001a02cc09889d30f26436c1a680db05e6018c17585e90172373412f835b066a0db46768a0d0936004c78182d484bf036c03182eb001a02e46e680b30f26274c09890db069a0bcc12f85950a96072419c425f81b602cc4e9800d0f26093c098806305d60a0486d834d0172373417984d904be072479683dc84bf058c6d342238b2a16ea059c00d05fe097c09880e100c60bac111875306da126c09180b28447008412f813101c209742ef806305d6003406d82770ea60cac1b68fe3141a126c7ef868b02c60c24111858c86130bcc75382f31d6e3734431915b0abe36c448d42eb8c621fa216ac0b912d104c600689ad05fd018e00682ff02620b54031870905aa0d2c09882d5017215e4207830885ab04c416a89d31f3638ca16ac0db001a04c418680a3225e018c05c8dcd05e60bac195833105aa0dac81042d5804a1dd42a5914d0a8e1e4c16a81c901c20ce2175c02703f2036c05c82f30f760c348978dcd20420bac3ba836b94fe155c32442eb88d2125477082eb1d410c3616886fe861342cc55442eb868212d2098c06301b60c243ee813106960bac284413180c6003418480db0a4a118c1e887dd05e60c34210813109ae3bba186c37d01720bcc1b590010619118e3ee8369004e0cec32580db05e614a4406846306823a7c2ab8561202514a606d82f31d75149618483d101b600340318309017237343ee82bf12d6400421085198262135c76d450985e6135675d83d188c612ec7e783b8861b1614773843707a23ba418684a1155112d653b87ed13150cee0cd854e8613018c0068511096a0d2c1b6833b19de0c2225ac06322a6003405c84b5225e13166a48561204112d62888cef0fd212d41958623082a0f921a3ce111a7e0e54706433b8a2220ac2a34309865a0cec2a583471a42151c3c984990392071426241d983b23b741c98ee280c7036c179800d061212d400582ff0656018c2bc8b630b4a0f92031c0db01720cd419582f30b1e0db41b8841507ca188c3f48dcd1cfa018a25ac33305fd0c2606d82f3001a0c2400585950af21d3c5b185a507d20f9417f834b0fba44bc3bf849f144d0c262ca8309001a0bfc05c83d187a22aa2231ca7d198a29e220fc4d515a5088e0e685ba80c7125423484d706363bb2006c00d04461b3c031819b1502181440a804715390a1e27a858880c7088c03180db05e617a405c8dcd19a22892031c0630346036c179828708b20d3405c87d31c750f767518e871d6a0294759434d8e3e) (q (ReplayFast.packedGroup 6 0xb0c05c8dcd0026031456e807d03ca38cc85540c581b6003416180b913b901f64dc896902ba1b64785401381b600341618013034603141ab80d0802700341618013073901e64f6855313c9004e00980fb00f201f419d840d09be007c01181bd0b2a152c4638f510ba62a2203ec00d0586036c03c80fb0172373417981310bd218ec24c86a719ea3c6a03cc0fb0336003403e8f9b00f2134465040798216036c00682c300fa177c2ea85e1002603ec06e82f306da0e9c54e80791471042e03e85df0baa3edc00682c300fa09c400980fb01ba0db40cd840d2246261203ec00d01f6066c16d828501b60b0c009842b03f605ac085800d033601f40f4410b85b60a1406e80b91b9a0bcc1ad8ced07560e9c386810b153a13ac7a88047220a032a0b5c00d058602e400980fb03360b6c21581fb01ba10342c081e9224615740eb80cb13fe0f0405883db09661d52098c01301f6066c1b7800d0a8239e207dc0db001a0b0c068c0b9114626e458289fb12d242ac8aa40c5801a0b0c061c0b91fb102ce05c8af080c711dc8414013801a0b0c119800d00c607540eb877f0166004c16d80d11771004e006806303aa073c05980fb00c64324006806303aa02cc06d82c30026075c0e780b91b9a0bcc51e877f0bd2030c31580b90efe0fac1f68f1f0262126c13f825e818702e46e682f3147a3cbc2ff861f0c560fb47d18c051e1a116c0a2818109e6288c421884b03ce22246fd80e31cbd02ce47e806280fb072c73c406382d6030c05982dd0026003416180db0bd202e46e682f3225e0c4c0628063050a066425c40638bd2004c05982dd018605ac06d800d058602e46e682f3062603148978063093601f450c406383b2283403141d985ba0a4c03e8358833317fc0d0849b055905ae06180b3001a0b0c06d80c7185e190c4d6849b141a02e4179912f1b9a36041c88ee4818b0f841ef84f70275030e05982dd0bd2030c0cd80c5050a17842ed85d50fb1048e2ca907c818702cc16e8013001a0b0c06d85e90172031406182f3225e3734189813102460d52061c0c501b602e400682c30bd20bcc8978dcd03b20cbc12e834708a617fc2238a230186210a091c4f30de20f8c09d40c58166036c05c800d058617a413880c7018a0bcc8978dcd0626048c098825d06aa111c81c40d19f360a12059c0b90026003416180db016603443fc819907aa1134179822302d6126a111cd8107221d5477289c308b6374a068c0b301a20034111819b05b61604377828509c615740e5804b1fa63282111c0d101b60bcc00682c301721fe422683130bd2088c24d85ff1446210c42581e70eaa106c22780c3030237ea111c0db001a0b0c3fc844d05e6066403140b381a2036c179800d058602e43fc844d0626004c2f4812304ba0dc47a3819906aa111c22980b309e213cc111839b1446210c38680c31a7d02ce09182c304ba0d5422984470bd20d1c51188430186160405940c38626060442581e7018504c62408a690ac229ea059c313024609741978453050e088c059839b07262ff2068c0db05e6003416180b90ff2113418980130bd209e4400813101a206641aa85810de106662408a7e81a304c406d800d058602e43fc82f3089a200412e8bf1103a2bc412880d1033109462b08470826317a406d800d0586004c05c82790ff20bcc226880104ba2074189825104ce04c437842678ff20bcc226825d08b61d52128c00d058602e406d85e904f609c43fc82f3089a2004091831304a214f47fe425d893628341aa4251865e1484228849a844738346bd80ef1cd906662c083ed00f200a20b5c2170ea904c605c83d708f21d5207dc2230509030e71c80e51ad101f6025906680c73bac1d08d8080270034161912f01721312007c5911ef90036009800d0c4a18ac0078063081e24ca031c06301f6003c009800d05b60b74312862b01863f6c864833100f9030e00980fb0262018c00682db05ba18ac061841102d63fc4022882e82d7004c07d81310186104406d800d05b6003c89782bf00c60bcc312862b02d61c8418a83e882d72f4c6d684d30935030e06d800f002603ec098912f057e030a098c1a318c6177c141407d8bb20a0a031c00f0026003416d82dd0c4a018c2078723204a3fc4829807d003e209a031c0131e7203ec00682dd0c4a18ac0318f650baa0a0c7ed841107da414c3f34123824635ec1c88edc82470e6c1c18d7c80c7036c00682db001e0b740098063061244bc15f82f308223df44d982c080c70bcc168844d00c503ee007801301b6003417982dd0c4a18ac13e80fb009e0664139812318c62e2406580b90262209c0558dcd07520a0461283028247003416e80fb009e1894009827d0332003c06d82f317e2032c098882702d61c8c1d48281039a11340b484e721fa20dc73040fb801a004c16d82dd024603ea0ccc00d05ba2fc413e800f11fa209a07dc00d05ba2fc413e8013220e003c06d82db01f6209c7f8902681f7207417982d10dfe1134897837511fa099a059ce6d07363572007c01301b6003417986250fd203ec059841301723734289800f03320a041284199801e004c07d80b30826003416e862b03d61f947ba819920a6409a0ccc28304ba06641d78830801f004c07d80b3001a0b743158f7505b6189430f85e904ea09f47bf830d0502013c0ef80cb0162) (ReplayFast.packedGroup 6 0x2dc0868c450dba3d5c6c7836883d3064c69b807d0e8a01f46e0810d03fa02dc14482f30afa356c5c481f907720b942be8c4503ce1b7432a8f57047641040c28205192e441c6e380a307c218bc2dc41939ab6043405b80c5047a19540f383b8818b01f43a240b78bde031469b810d00fa1d1411e810d03fa356c1dc81e700fa02dc15e81f7049e3a5a062cf33016f0364143407d8172003413980b7050e370403e86190bce0b6431982e8816f0da405b8dc105b201f430c89d1050d02de143810d030e15e40628255016e079c0c982e30e79064e6e081e9047605840c940b7900e154c05b40c5818a154c8028987097626720f4c255021a061c1218206816f02dc25d8acc816f4014536407d83d215e42be807d0fa202e455490050aa602da0f4cdc105b202e45548633058a07a45c94191801a41ea09cc81f0145043613a8f6d1b8201ec00682df021a1eac09c81431a123ffc0c880cf2146007c0fd42638fba0694131419f8bf217fc24d4103865e065c2bf85e7001a0fec3fd819f1b6e445488385d11e920cc4081906d019a0ce43088ef90b1e0bcc19d8a3b0dd611347078391071234fc32d8e1086770bcc00680cd06760cf46de855b12d50cf670a8e0f0b3e20341c88dff03ae34fa19dcb4f0ab61ec44dd88bf12ea25ac32887ee867302e457e842f0672156c60c4339941210ba198c5e70afe18b4197c5d72229065e03d82df0afe067c0cb855c833b067405d889b0d8a3dac80a86ed178a1d020cec07b05be27a409c815303390c5605c90a485270c8c597866300e504a62498b1b02510a0614088f282bb0a4c0ae430d8b3a101a184c0b912c900161ec80048607079c5ed889a85ff08a462442f1827604dc05690e6832718cc1b24157a1d6064c0ab89d885bb114c07042c19ae235dc2558d5285770dec1dd417782ee00340d642b586a2028a159c1870eb90ab616c82858c72242a132c26506e5099e0c382550d51002e179800b07860c4c0688644835f37a46b180e51c5903ee09f81410cf501fe03f81af1b6e036415c82b301f506be06c82b900fe0aec0d7849b141a366406690a51c1506be15d849d08d20ab415d82b919ca1f0207dc0fb0c721c640d740fb85760ae43538499055a1f0203fc2b901f618e414282f105720ad407d863905760bd433a888104ce093416082a7028a423c5ce807f03e632241ce407f851237cc7018ddd00fe37e215ac2b501f50a1614280cc856b06fc15d8267049a0e72133c2b904cd03ee15a82bb0d4e126417880fa856b0ad43ff82bb01b20ae435384990f810a0e2e9828285871e4411942b585e20b0c31c82bb05720ad416e805d049a13ec0a68d0f04650b760b282c285b7008c00e81ac859b3a2c1fe8e9285870aec24e846905860b6417882b901f63cec11942c385760ae424e8469019a382c160c0d9214903ee15c81bf1d22180407d852d05ea0a2475b8d0f219a43ec0a2824703e61a8c72c876f1d390afe1118c1c856f18c477c41af903e06ba15ac2bb093506be2068ecb0afa0d440d742ad8ffe0ab2159c6010a3e1d0a156cc5f13290aae30090808527000c41282051bed0a1e56e84bb14fd0a1616c82f1158d0a0e2f09080850324042a988f884ff1c74260844084fb1a8421a42798b2243041f5404d809a06b213ac88b097621da139d00711d9099e0b290d481f7098407d425f86b230bc80b425d82c6088e03d82df13d2088c09b4239a0d63cf2111c0ad1c5d07a62e78cc883cb02ac7f540dd81b203720ddc2390909068e1c183fe8343027c429419385ea1b8a098c6230565036e16c910c81a3456c4b5835d1b79031e6918a6880f308f40b540138b3e081a006c0d1001a459c009400d80f2004c7eb8079058600342fd8f65018e2e3c009870501b6437416e82b70e0e0bfc12d8021086e17a4248806502623be40d1861b038a2f843d4858f059a163c1e88bc082632d5430d8610818f031c00981e500f2003486e85e90342032c77c861b1b35031e03c801304b600341618b8f220606ec3fe400d80f20b0c86e800d05ba004c7998707056e031c0c9810b05fe163c11183d10a31003600981e500f217f412d82c321ba17a40068ef90c3604c20f2c079002617f416191451ecd01e60f282dd08f6036c0098705056a1c1c2f69103018e06140c9807903d20bfc55482238846128a0f4c57905ba440c12d82b50f6e07a42e7908080f32c1403c822304a3154c57e4223934e2b8c4488ae9047a12920f4c1c50fcd079623d8fd8826320745f8813083b31c74222410b8bfa18c4308400d801a096c2fe8ef90c4a1a5c3a88f67055602c408541bb883618945e6810b089e265a0d1c24f03c1066e5fb8bfc833329a423e8ac8830300a457c80ab08b905ae69d8de31ab20394712415d904a37b2098c5150849042e0a3814f095d03ee0dd908081bb25642ac895681a30ad400940c5933e12ec4c440b7949e2a9203ec473154d004e00980b722a2367403e40b781b602dc00682c308b102de03e80db05e6004c00682c3017202dc2bd87cf01a21d5205bc0b9018a004c03e80db05e6003406e800d0586036c41e81550db202da06ec57901a318d43db83130822075c2dc40c580fa004c00682c301b602e406287cf1391031606d800d058602e44f28861123a25c412b807d002627cc28281e7130615ca03ec0db001a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c0b483f100b200642018d67100a026c0728df31f6a0c3c1258e850e9608ac74a8fe70b2e3f840dc401b8032005c72e812b1be6013c0208e8b00b2006400b8e5d025637cc0398e3501ce3a440448e890642049472980690efe0df4053803b025e045484481411d263a1c21f821f0dfa1c047d2866f003605ec08281070eae32441a2850704b21cd42548173051e170a020c019002e3974020877f075e0034748816f012b37cc03fc0e700fd010600c80171cba02546f98fb503fa359c0208e890066026c02981431d260fcc09e81411ca63a1c03480af1d0a08ac25340af842208c411b4095802e3974027c04f1acd010600c80171cba0104048cdf3009f039403f4041865604ac7da813f10520e9c61781a70199006600b8e5d18d631b400c8e8900e638d40a080c51ace20a40728df3009e010419583a710ae30bc7a38375088e142c51c80af1c5d01066e180171cba04f472981431d263a2c0628403100a01cc71a843f21da3a3400c8e891ace03946f9804f0152050474380410122015404a806718d631b405b80b1022a04b40b086470b4e093c1078e828163032c40e80b118e9031600b8e5d02863a4c0398e35008200647448dc3099a01140e980651d22003473a837d0752039c21d8e8b1be60a940668035022a42c43468cfd1d1902de74a88230b3a06ea020ce8500323a24006804103c21334748906500e638d40738df3019a006474484cd1d220ea4745843d07e2168c6e181150daa010a04fc489162501ce00b813f1cb9010e04a906100e501061be906480330e4c6e180191ace00dc00b8e5d012206d439486590cca12f460040199b86006402180411cea37cc28d8037013e1a6c37b8c91016e0d2204fc0171cba199c600811d013d01fe09f8e34803301946e18037012a01fc0e98e750a36006474a859d03221c447f086f70d6e3c541a4856d1d16120c1d78e908033005c72e806500fe02446e181d31cea031428d800d006e100c6358c6d028603fc34d86f7192219fc1a4831f00320c84746818f1d1603041d78b571be614e452b40ff812a199c38881931801031600b813d1cb902de00c80c1031d01fe0068dc3002e3974742807f013f04f4729407f8b46025400b8e5d00fe101c048c3f302863a4a03fc70f0cca300408a811d00e303346f94017802e359c0388e3501d6038c7488df306c602240208f2d1d163a24747832106fe003404f828b1ca602a403f8dc302320d0c25b866880ff01c471a80e31be6005c6b3804101d63a440448e891e5a3a3c1b18e8b06fe00341458e5307e2015403f80711c6a038c6f980171ace03ac74880891d123cb474783631d160c841bf809f07e2074c73a8c910dee1c44272840480ff01a474281db0b46336c113810d1d0501c60a280171ace01c46f980f11d22053403f801d00ca0ebc7458059076e3a3c1f8809f06fa008c0448e891ca637cc05381171d2613840f48dc30122052c743409180d232143238e8504263a0a03fc0891d12394c6f980a7022e01a40a98c6d029a3a4c048837d076e0ebc7478e8b059a027c270805903d2370c01f800d016e038403f814b05063a1c64286471d0a3a0c0e98211226e39d4516824f2162146c66687d0816f040403e4091829a3a4c6f980891d1200ec729811702a62d1c3bf8065001a370c099802101220a4c7468e75029a3a2428d80b701c20a0c63a40b7807610dc2298e8b059a0c841c187490f620bba044c3b5008a3f7c0e9906480e3005c6b3802981560034873401782a6016c07780f50cda37cc74880ab016e3a4c014801708a60b740a282ab1ca61cb45f483791d123a341d584ab06163a3a00bc02900b6054c07a8e91016e03bc6f9866d00e2005c00680cc802f00340a581150156025c0a98e2f002e038415485fd1fd2126424d910f0d69005e02d8bbd1d123a1c72982cd1d16014c6358c6d086e112422a81091b86417400b407180b6054c0a2866c8053016c0a980f51d2202dc74980ef1be619b405580970bc217540148dc3005a031414482a304c2096c7438e2f1d12081c0388e8b059a02240a28e528113025c08c80ff1d0e3a4c029817f03f63a0c118808880e302ac6358c6d028a394c08c82931d1a0ccc0bc8e7503f601c47414207815638bc744802d00b60df45de84530b220dcc0a28e8d0de6394c08a8292818b00a46e1805b02a603d474880b701de37cc33680ab012e052c0a290e105ba394c21b8e8b059a0464062817f9ca63a1c0848e89009e033c13b8e7500e23e6c741410986422ddc1b040298bbe175402d815301ea3a4405b80ef1be619b4055809700a631ac636804702960514729810921c20b743af82cd1d1610dc0348e87008e045400b817f00520c7c10383611fc23f9c1158e85042708440fa40179d163a0c323917b002e3f841b08207900a0f845de4109808e02ac6464089859201a4044810883d31abc6004193897a10120c8c3f506190436109904a818b2ef40068e2e816f0534336407d832601f410380b71ab60314172810d0772311436d86ed05fa054c03e81e70caa06440f4857d0476095c6e0862f0b6216e42c190b90a02148c1f08deb16c609ca0f4c07d032606440f48207801a26920c8c0b9032107a6006862f0af2356c05b810d0772079c32a823b188a1b7c34e807d11ca3e34359407d80fa1d141dc81e91ab6) (ReplayFast.packedGroup 6 0x682147c0390e950a2e01c8550850f00e45d3428380722d4a140c039160109ee01c84da84ef00e4320427580723e0a125c24b19c109ce247807c8487090c783426181722b0413a89e313ae09cc50a826115621a3c03e427581722b04139810d142909ce1398277150600344718a550182106413a807d056e253412985f701aa403c5fc86cd0d061c7435087b884ef2c6c7e88aaa84eb122c243847515822aac58d8a8284c30984139c0b915810986130807d0fce08ec0068f330f5e2664471894d1f2e2212130c2611582157c55f4261957e098403e90450aa62ada130cabf0ac2285212dc25b08020fcc77e425b9df60fd4780425988923f92128c251040608146454251987e0804621424f93aa1c9c1018e7a849705f45ce42378c4218a418c872484633fac06641ef8756114c0f78025054208be2f2849a84171be413d8732841300cc3e141ef875607ba0d4c0950c1604ca04ac7250129027e04f81a904a205fa089c1131d52168c76b41138b3a167c75240bd94862a42036c22f06e9004e009830280d7033403d8e7680cf173c2eb8595017215242c284c6807302e43d3807d00720034033406989261f92033c77d00d22c6c318806680d31df406082310f19019e3c787990f0e227436e86c71c6e3be43c0403980fa18e403489e3092600e403380bd05b2059c057806b0ee61db406082310ee101ae036806b02260c9c80883ca8227179478d40bd80fa01a405e811300ce342c25f87648227044c5fa40bd80fa01a44f18493007202f43bc406793c6124c01c80670ef2082405ec769017a08c43c3420993c6124c01c80670ef207f431c82d902ce02bc104890b0f3a08dc3cd406793c6124c01c877d097e07f4033806b0182082c06082310ece278c249803905b2059c0578209055a1e22104c06b03ee0c9a034c0690ed612fc3cf40698f4600343bd80690f42223c39f86ab113a1e2a034c1970eee1e8c03e806700d600343bd80690d621b14104823b1ff60ae43c1900f0f3d01a6034901505a61e2a11bc06700d61a92118c9631139089e5d68b990b422ed210fc0cd04370c54108405d849a01f4208863702ca1fc402e4219893e423467041af833606ba10ac48d00f908465ce8b9f0c59083e03d80cc840f04fc0a684fa812b3f9404a85e283d3015c87741db8aa6155c51d41bb9436086a06ec0dd0abe06ec35640dd83b6037406a8a8c83b715542ac80dd0377035434041b9801a022406080b92251069e2af8afc834b38ac6af80e51bcd0666317857b1a4d064e4bb807c832307ac20986cf208a124c0eb8dd48267003416341298a1604ca05ad0450251025605a8094831f02e4480417f8b5e06620bcc13901b228f20b9cdd1142104e615b807c826717e438b8526825f13cc20a41198112030408c412d811e2c9c5db411d908e030443a411981b244a208bc0b915f90436249807c82132c6c03e41078926278a082c01b00f9028e29585230a1a069204ac29901c102466b080e31a99006e0838bd3082215dc0488b1b1496006c04a8598812310440838635020a028c15a813916be024464b4105820a041c20885770c6a04245e8907e821310442bb863520a616e2083c6350aee133c27985b9020a418c083800d03a2093443881d302b22e2c10c82e1056a1e42083c4110aee041c31a85b9149631c45cb8598820f04142bb86350ba23d6430884f31e7d0416208863522263efc2cc40ff828604f463a40cb8af21322064c41100f9031631a807c816f003445440b187c604da057c77f05e1029e02380ad024e032204ac50b0a46215c71840919362074c2bb8c111fda0cdc15d4027804e00840d6408991de0a0203fce3716d6311203bc44b092901ce25083d280e30814116859f1611013e3178b96808302e42b6403b881a01f200dc5770c5e2e5c499401981720c6a00bc0171cba00ec6b38019027e20a200cc01b1b8600ec6b380191d1e005c72e8143027e3a4c71a804106fa0eac1d88e8b059a3a2421f81088083005c72e80191d1e13cc02081690076359c09f8e3501ca37cc01c80cc8083045400b8e5d00323a3c279801b1b8600ec6b3802d011e31ac6368041025a16ac027805986fa0aba027c019082a3a3a020c0171cba00ec0488d668077006474780171cba00ec1db84f305a2105201dc04100323a3c00b8e5d007613bc7498e910cb63a24027837d075a104c3678e8b06422fb437e866f001a03346f986eb1b42157c852404f9d22005c72e88fd0129010600b8e5d02c600ee00c8e8f002e397401d8df311fa0eb400680cd21ce02ac02081431ffd010600b8e5d02863a4474984610d4e3cc4317864d083e165c411403b802e397403f8e908037006474780171cba006c0958125025e37cc03b803b1ace3d0c74880e721d238d200dc01b1ace00ee02980191d1e0f8474480171cba04f40a18141027e394c7498e871c6a01a40728df3042a3a141ec809904563a3419183f910f22cba00dc0191d1e005c72e877f076e003474880cd0129006601d801b003201043bf86cf001a0c540384041802e397409f8e35003600646368d671052039427a8df31f6a1c34066403b8036010474580590032005c72e8169027a050c0a082f51ca63a4c743806900763fc42d681fd0f8a3a1201dc0411d16005c72e801b027e38d40a18e93087e04f472980690282)) (q (ReplayFast.packedGroup 6 0x2cf40c4c3911a19060e0808123003201740b0916502e7006406f862702e5058600c80df0c4e05840b9c591131e0f920b0c1d719aa00640afc38900b9048e00c805d01be179c3138b7d02462dc413c83e916ea0cb41c58359008a2c1a091c019023f0e4c02e4101820201bc0fe811f024504ee1cd813787262cf2093c05d0bce189c6868393074233ec0938b348247006402e80df0bce17242e285e5026e048c67d839b072e2cd468881cd092a153416141378032037c3138278823f006402e839100de006402e85e70c4e0e0c1c4811f1a022cf4093cca50dde0114175411f803201741c6838306b601bc06f85e70b92171431485e50bd2048c5988c4f1a06073424a88fd09e615346398ba50276308c299811f1fdd048e00c86ef03e50406037801900ba037c2f385c90b8a17943138101194a09e409183910dde049c0e680450a9a354411980b907d22bf42d48c76824f2c841018b18820301bc00c805d01be189c08082790706048e62982031931040662782031929031e0c180c680330df406f86210bca17a400c8101039607440eb8123019a0c545c88b95171a2c2c018809701d203d4030821b1762195c0a584991f4e2e8411a87e3029a0b3c5d44123803204040eb80df0bca189c2f48137162a048c0a28b0f01d63e545a080ad024e058424c41238202075c0e58137163a006458a81d11632037c2f385c90b8a173431085e50bd2172c87f8d0902462c3c0758b410932057c27e81730a9a0e9c0a78b3105622cb428d8a89051a06220b9c5e506f62cd4299811682bf2c742f385c90b8a17941d5841303ca2cd209bc019020207440e5837d01be179c2e485c50c5217942f4815f1816303c0d28123177603b4618849902e63fac09b802303b6026c61683ab0826309c0f2c54d0a66037457e41db806205b42f2853f0cae3e9c00a8c1f060a04cc144864f0426304a0b9c0df0bca12642f4862702e506963148b8d026a03940a28bba82bf006431480e901de057c09a8145170d057e00c810101ea03a404b81d103960df406f85e50c4e17a40918be3177e1264018853f09b21974338815f02e702b409381619c5e1ad20afcbc3012e045431485e50bd23fac09b802302be0bd409982890c9e084c5e341238c5217a40a281e4820300640918b29183618a431086270bd204040778145042202ac118412381be17242e281cd03a6005c623812319aa14cc2a685e70c52179457e8a9905220364670821f0cee0ed45e78cd301aa146c4ab41238c4217941d683af032a338200cc12301be172c0a1813d19c612bc10f81630031048e0e585e5062204cc2e285cd027e050415840198bca0062080c1db179d037e06f81010bce18a40b98219024607140e58c47165200c40d2816106e20dbc20a805d02ca0e6c10f825f19a5058609180df0396171431486210b96087c0b0831d062d0696594852d086e0aac66e805d16660dbc66a4123820205cc2e4812282f306941cd8178834b069459880ef1749086606f81010b9217940e681d71f7623f410f82190efe3a62157c39319a5087e31486210bca189c2f4821e82e7093406fc0df0e4a02e42f385e515e20abc15b817305690ade2f28a7e856b01742f386290c42189c2f480c10682084463d8cd2855f17942f48904855733741d08b2881bf037c08085c90b8a173431085e50b9606fc696911d0282053c83e845d093e3d8427e421b8bca17a418a8b8683bf163c2c28ce683b72ca40748c1a820304042f385e5046605ce36b807c820305cc31486210bca189c2f481d7020200a4155821a820301f42e285cb09a631e422e8101075e1c0a0b9c24d03b617940b98afd055e06140ef8725056a2c742e285cd01be0ac45e1814101d2303a15ac24d03b617940b98afd055e06140ef872501be17940b98afd0a62093412486210c4e0adc15a8b48856f076c2e685c5049a17940b98afd055e06140ef8725056209242cd82b717d60be40a78bdf17ce05041d08f4b1776198433c86e4856f076c2e685c5049a17940b98afd055e06140ef8725056203a415b8141186d0ade12682490c42189c15ac2f912650abe12485c50b9a0abc39281d11632037c5df82b101d2050460542af886e179c31486210c4e17a40ef8b29002e0b6c29986f519aa092c8b5821082e7076c12685e50492179c31486210c4e17a406c813303be0b6c37a8211062a3eb40b942ad8aae01720edc1cb039a18a431085e50c4e17a459481db0386007c01180cf04220c548b482ab8c522ffa0edc1cb039a2ca406f85cd132e2f3c0748141183505e65878f95162905ce22c8cce80bb05cc155863300ba17940ed826101b61eca0b9c17302f2143a0edc4b7141505e602e82ab0c3201f468282df0f6505ce0bc892b10d601f400688c913820aac0b98a29020a28ec58d823d142225ac87a898082e70aac6c786c50d922c6c4b581731301017600688c9055a1604435805d1382076c49582af147625ac7cc42af8c5618743a782aa83b7188c77c82aa80bb01740ed82ad8afa28a20edc59b055a076c51842ada00a0aaa02eca3b00ba0aae05c8a3c85531dfc47e813a84ef10fc13b424f93aa093c6df8dca809301240268002854b051c87842a39c5e1f1a02ec2c500b90a862e88eaa83d3073c0944039807207a214cc03919b5068e01c81a2852700e41b341a18072) (q (ReplayFast.packedGroup 6 0x34ac2a1803b1a1a0e4402e83bb003244c409080310a7e213432c8d190cca0f6c31f400980d614b401d808706fa012411680c7038e069c00c91310a5a1cbc34386fb0cc2018429f80090242318402f854318a5031e024822d0a5a01ac01d808706fa33740d88ce70e5e1a1c2a186fb0cc2335426e800900bd0126296806b0076021c1be85e5037a06fc2f4818f003244c42f380c7024204b40f181b10d6e1a1c35e86610482137479e81fd005e0122096c37d003244c42f281a70d6e1af412282f50265048662d81c719b9031e01890b51812197c0c3846e810f179c02e813b07220e846868d010c86150c4c780511a562df40438c5a80d700ec2f38b3d0b4601ac02e813b07122cc459a898f0c86150c583805116922c64043c22d161901ae01d8b3d0b4614b403580b916820df401d8b3d0b4600642f386290bca189c2f4856b15da1cbc37d8b29038e2c640d6904d074e089459a83db1a8e2ce2035c03b0c4217942328fc92242119a01dc0190bce179401d817302f2021c1de806b164a2d040d681dd018e432c1b78b490b3e11ac57640c780760064043806b164a06b42f385e501722bb42cf8597169101ae0b98179010e00ec00c806b1986310c659851b018e17942f3839c818f0ef42f385e506de031a035c03b00320774090817906fa00ec043806b0132018432f867302e60ef42f385e5025a432c1b781b10b3e3184683851b018f103406341b18a5a0df40d3c0b90ad504b6090817906fa00ec043806b0bce17942f4808908ae02e4096859f045a2bb46048187085a313a0bac553034d04b622b812102e605e404383bd085a3e2c683412182f20df401d808700d60264030865f0ce61b040b983bd18ba340c28d8175024204b42cf8f8b1a6504b62f385e515da06c406c8f09194504861be852d2196159c2cf8d32810f05cc09083d51a3a05e41be817302422d0400c8cc30076317401890b50cae1bec1d28d11064a283c043852d0b2e34ca090c12d03b600ec0bc83a506fa00642f385e5081a0f8409081e5196e310c01887e1109a10dc2338553018d079609081e518a62d641fb802d050e283c116852d0b2e31820f2c031216a19643328cad16ea283c296852f0b262e0a096c1db02f20df401d801907aa0f8462b8cbb025a2de20edc1db07aa2ce20edc179074a2cd4192803b16320064592837d07c22c1c65686671fc22c446a3818386522d220bcc1730076006402e81dd03b6060c1f0817883b70e5c1cd8b4083072cc41d18d0282f3189c00c8629044a179c2f280b91e2e07920b9c03b0032179c2f285e90b96060c02e8233025e078c0ee81bf03b605cc24f8179019a2a2405c85450ac22c120f2c1a5109505ce01d80190bca179c0c181dd046606fc0f1812f046e060c01d8627003218a42f383e1044a0f542f285e9093e126c63d82171f5a0c540fb80b902ba05ca0edc019029608da0e2c51b181506b658c851b1661060e2ca8182834b00641288b6516b207fc5b041838756179c2e485c50bca151c1ce41758076037a0b9c5e5110505862f2849f093613a463c412d847232b2090c0190132023c5b240df80320772035c1f3166200f458c403b8076014409080df038e17942e285c90a9a02e457e858f18ed00ee01d806a824f14cc57e4123975214cc5ca406b80ba079409180df00ba171c1cd8397168207bc02e80df0bce18a42f285e9093e13cc0bc806b0415048e06f8b3100ba171c1d18d0303de2f5409780e91845037e06f8b2919a601440908cd5024614b4297859319cd048e66980510242335400c8cab0132334c1ea81db16de3362090c5e7074a190a080c22922ee42d206fc0df0032179c31486210bca189c2f48cab1652339c116803303c205d42cf87c90736302432b805d03fa1bec0268f15042233541d58ce1086202e453d40df8032078406f812107b204042c9412182ea037c19f80190bce18a431086270bd2049c0d6904b009a00ac6558b2916d2323c1088123040204840964127803218a431381fb04410406296801919562ca466a8cd90066283a06fc0191f16078200cc0190bca037c0d2812700ba040486082131661049e080818303ae337400c80df0202075c86082af00b904060e28101034a00642f385c90b8a17942a682330b5205cc59a8d0d03a605840934173820200642f385e5046616a40d2805d071205cc59e41c5834a0712080c1a5020207160e681cb165104060e2801901be0de40e28101003201742f385e5046631dc1248afd0ac622320e2c5c90b8a15247a6862701be00640d281cd038a2d2458c82790172069406f80190b222ce42f385e5131e16dc5988b210a3615bc57441a5834a006406f862704f2263c2c883e500de080a0edccd307c22da20d2c01900ba037c2f283a30722126c688412380b60792080c01900ba037c2f385c90b8a17a40fe8101004e074c7bb81c517920ddc0f2410181be040409181a503b6374c1018b310032017406f85e504270e5c24d8b408407037c0ed8dd30032017406f85e5141a126c1cd8d0283e700cc0188c4e83b7069400c805d03b60f840f2c1e518ca2cd20f2c38307222cc20edcb7507222c1a0d2c1cd030617142e4854d0032179c2f282330b5231dc08b4183839a006406f85c90b8a0de47b085488247060c091817383ae3372091c1830202048c00c805d02e6) (ReplayFast.packedGroup 6 0x17242e286210bca189c1db83af0b72043c0dc80fc8087002400080190b8a17340a79033046d0026004807c807700042f38a00801300042f3803b19ba002402e83930712334c5008cd480130064655803b19ba002426c80010bce17942d18043075e0ed466a8cd3014a005c0e48c470a3602e45764043a24e00ee20680010076196c669403b8bca00242f3823300ba00641c18cd50a864192004c4110011009e2f28076800300040648026805f179435384131419009e0008009803244ca000c027007600040248009005e168c0778c2c805f00240218027007601242f385e900a6168c5d680cd057e082a004c0430002017c0248009007617942f4806118fa00bc5d680cd00ae04540958c5b03162df2017c02f0bce17940dc402f807600240308c7d0086000402f805d009217242f2852d1f76011c02b8bad005e12643538d2480af006489885e70bd203341058115025607f402b8b7c80c3009c2d18048805f17942f4802f02020a2409981670629009e00c800903c2009c2f285e9031e006401d80012262017c02480090bce18a4310806b045201d417a82b90632091418482e30d7a094c804901d0a7e0184003802f0066214413685f50d8a1b2414a80e918162e3461180cd0446082a03ac72501b21794582406b803244c463e8c0f00ea01ac030865f0d821b846378725053a03a45e14075981e00643148621063201ac03086610cf21b940a78c8280d7179c2f4802f005a00c45ca8b5d1876033405391250415009e00c803b000244c402f804900121794021802705ea0ae4183830900ea31bc11582450d7a402479e8061005e01aa03ac229048a1af4804901d1e7a0184003802f00ea2e84146813f170d01d62f480cd027e04ac5a8801516d901ae2f48b5d02de2e52013c0190012077402180090bce009c03581fd0e4a082c06c9135172901ae0218009004e00ec00c80012262017c2f4872501b244d45ca80cd022a04ac5ae8057805a2c9c79e40278086006401d80012262017c0248229004e090435e9009203a02240404027809208a402181850bca17a40c7805f0076179c0fe802705b602e453d8aed00ae1be489a826f175a1b2c25d8695014a2b645d4806b0ad644f40db406b80be017401d852d05660cfc1bd848d0781015e2f28043051204ca021c01900120782000c03b167a00045a483f50115000602f803b0002017402b80430781015e02f803b00022ca402e85c90b8a043c2cb404380be00ec59e8009163a015c024822900022cc403a806b161617a40668043168a045459480190bce179422581dd0932082c26c84ed03fa2c5435f814f1659022e594806b161601d40248009163a08a401d8b3d0142017c2f390c5080e07f43888713041640743608b19048a0bfc17a808985121c92021c11507e6068458a812b160e00dc02140878a9206e2035c06b00eb012401d85a31679000601d8b3d0092168c043805f00762cf402480a100a62c1c028808900122c7411482410d761994361867900ea0f340c180008113179c0fe820102ee2c82043c08700762cf41ed8b3907de01240048b1d0452017c2d190c4810f014c2f385e903fa0b6c01d8b3d009217a437a8b0b0b4601ae05c913480bf002400c81dd06fa179c02f806b166200ec59e8f7706560e2459a406b807604dc02fc03b0742017c09d8d0080bf00ec1d0837d0312179c01d800918fa0124195898f1eee0dd45be8c5b0a5a181a029c00901bd012601d8019197e2c94898800918ce012432c86650cae014c00c8cab00be2e6407780e5182e2f2c7c48caf046a0a4c0a68cc680bf00642f480cd022a017c5958b6480bf17a406680191fd204ac0558c1701d22f2a024c0190bce17a4024853f1e7a01846218b65005e2e64655820f0415012600c81b51966179c313837d073e0e2c6618cb70656263c61782791732114c0728bca808f002401d8019167a31f465f8c5b2262046c84b4009801200ec00c85e70bca17a40238cbf011202e403581210092061c0ff8aed193e08f478482b913c9012600c803b009244c400485e70bca011c119837d00d6048429f865f0d82071c65f86290c4e17a40438225043a3c2414d811919e22eb40a880cd025630b2023c0490012017c04581fd1e2e07f40d2809b0bce17942f481b917223ed402380cf181602ac0748bbe813702e42f485e70bca022400c818715da168c2ce85971995022e035805f00320024314862701160ae4784809a811701ac02f8019009200242f386290bca189c2f480c71e120a6c14f84570172021c08c8225025a168c04589f71722312c17b87610256302a096c01917322f2c3b0812b01d2305a045cf4b0cc219e401883a10b46302404584bb0815031e02f8019001218a4313809b843a021e2f385e50172205a035c05f0032078a02fc009038e02e42f281de809301240e38b288093002405c85e50bce0064592803b167a168c57687a50bd2022405086290c4e2c640d6904d030e089410e83db1e122ce414d83ef165a08ac13a40098092006400481c719550126024801900122c9401d8cbf074214b46218f4b0cbe19cc0d3404980320024592803b197e0e8402e809b0a5a18a4313859d1996150c65b83bb0092071c6218f4b00621964426866519760f6c5b282251e2e069403a4049803232ac004c52d007601ac004859f0b46)))) (q (q (ReplayFast.packedGroup 6 0x2e446940a78172228a052c0b913f5028605c8b04813f02e44dc409d817229fa04dc0b910b1022e05c8b02811302e44824087895e0982040cfff04c101de33a814f081a204203ac04700f901b6256826080d704c433a40058cea053c0a3800501622042031c6d10d09018613e86cc80bf3b1475f84ab1ca9015e6aa84ab1b0901460288ca50b020baa02ac2610c3200fa029d045153100060008264809300042e04047800230e2022c0010601010e0008b54807f000478d403b8bee0a5a009cb051372241457888a31606141444d86cb047e061c0094005800218e42e082d90cea059c06d82a5029e051c1308fad09fa23f4002402f8d120172014c55b00b9009e2b0805c80330d0402e4011801a23d2004c3a920d900062e585e50b8a0004004801108ca009c01783ad1e9a00a40138001005e00241d68f4d0032189c31085b10022179403186e918ee073c673859f195500be01380110012172431085e50bd200bc066803b1f86015c0ca403b8012006431086270b6a00442f385e5013e00442329126805f17943108011005e10dc23291210d4d00be0008027005e0df40088465001200640be824b176a2e9411381d5039e2e440888b94805f0004013800907523d3400884650b8a17942e5802f005310dc22f817d00522ed45d48699009100be000802700120ea47a680190c4e18842d883b30022179403186e918ee073c0894027805e009c00480010bce17242e285e50466073c2a4402780ba0044013838d19a9009e02e801100760e5c66940118012006431086270b62004400480010bce17242e285e5004e00fc0148ce11762073c043403f8002010c0ea803e8087002400083af1e9a179c31486210bca189c0dc8029042100fe0048001075e3d341da83b70032179c2f281b9039e00a463b822717220bb45d24027802200242f385e5004e126c2298f4d0465009e00480010bce17242e285e5007d004600480010bce17242e285e50022009c017803f846615240e78ce0805f002400c8de0804f00240088d330032330c1be8be300aa000401383ad051e3492013c0091a6617946888f4d0a5e045a008c0110012000400c86210c4e009c2d88f4d005e00fc1be83b500fa136424684ed008e014c2cf8043008a308a029c0190bce17945e58cb701ba01262978afc8087011c0008043179e2f645ef81cf014a2f0a021c5e50bce03740218afd0a5e33ea023c009000200646658d2b19ce345405083f1039e43dc6434045800230b46138c1b07e20c8429781d5038a0e1a021c0550b3e08b404e81a31a1a0fd414c403f80123d3400c86270c4216c42f385e5046500be2748784804f00440008627075e009c653911909d20f92008c009000217242f2802f008600441db81610936073c83e806c8023000401785c50b962f8c22e8d2f007e0eb4008403f801234cc6888f4d007d010e00480190c4e18842d8802f000218a46708bcf076e3cb4097821101c6306a017c02f0086002400085c90b8a18842f28045045e31e40238549093e13f40e78163043d011e01d862713660f92022c009003200041be83af196e34545ec8d0d04b6167c11680550531010e01780090032188431385b50b8a172c6998cc317c6117427c8d2f1a4a3444116840100aa1684050858b095a16441be8280805f00241ad8c791e9a00bc6998be31a5e00fe21f852f153100be1ad8c790bca1264000835b18f208bc1da862109fa00bc1ad80091e9a31e400085e5039e31dc57e81ab0c121d643298046805f002400c8ce719ba334c655822d0142068a004c001001207540228001005e00643108627076e16e41da83af001200fc2f385c90b8a179408781b8805f02e40048001008600bc0e78048805f010c00480010b92171489f8053007e05f421b85e70bca00bc0dc4053807e010c00480190bce17242e286210bca189c2dc80530a9a06e2029c1cf0001010e01f8045017200041d683a90086017c00c86210c4e16e42f2843100a629ec62185a318b5017e00c86210c4e16e405c8cb31a02168c89a40538bce1794218851b14d1010e00c86210c4e16e42f385e51986014c62e403f808a02e400480010032179c31085e50c4e00fc0e780431986317402483ad075216e4029cd251a06168c28d8aec809332042e485c50bca34442a68126808701f401f8001008a0edc1da8627009217a401480cd008604ac1f640438c42010c27e4049800200240e78045017217242e285e517620edc1d783b5021e048c57e403f800218a42f285e9007e012406682f100a6015e0b186a680a7000431485e9019a0bc4232911e8093189c00c8629007e089402280b9001200042f385c90bca012443d886d039e07ac7dd8816807f179405c80450012000400c85e70b92189c0e7805300ae00fc5c8851b14d205fc23681eb017a3eec2c7403f800200fc23285c50c4217942f48d0902de439c01480230086060427d86a680af00042f48ba502de00a461180eb17a9014e0008009039e119402280b90032179c2e485c50c42179431385e90cb60ea42dc854d013e2bf427f816f0245012600c8b911732081400140458172002400080190c52179431385e903aa23f4032877f003e01141128049023a07d40d240498c4e006431482250bce17945c88b99174a000c28d82051121011e00084cd0002054c02d80190bce) (ReplayFast.packedGroup 6 0x37c46fe859f03d90106082806f1c02145c6a183a71c2e1f2432f8673017a0104296859f00e5020e086801a80ef387409f804880e3006c0578491077d01be00b806f0a1615f4638406f8a2e005c03780711a86072c0e88df51be200c40b685931c4214c404180bc80e7164c710407183ae005a037c01703ae006c6a180af01fa385c084906c80b7006c0ea81e880b3006c0e581d10251012607a80f31bd1011600d8631029a04fc27e40379636006a009c01b057a05140a68012805b0014179402b8036028c29386230ec5005e00b8d73005600b401b859100dd00de01b8e650056012400b869100ee0164276813d008a036202cc02d0056012400b8691092e01da016c01b002e0124348800d006e39945c7802d0256342409e802b00ee35cc0378fdb0896111c311808700e60fa2024c797006f00ac00680171ae603d407789191da63824165802f08a634241b9402b800a006c00680171ae64004367802b006e05a409f8e410d2203b40958ed3074e34241bd85f918b2184201bc01b001a005c6b98e6501de24640248e09028a3be405580cd0c4a3faa015c01b0d9e00ac016c005001a005c6b98169019a39940778e088057005c1dd800d1ae600ac72082cb0f7e3822015c115002e35cc06980e90d2239940958dcf011e00b402c40178036016c00b802b01c623f4704402b803600ac139801b006e016e367807c806f006c015849702164392015c00d002e399476980eb01e2390470480ab21cd005e00d80171e6604fc09e8143028203ec15381bf039a165c0898a7d096e021a00bc01b002e18c45c786cf027e23f403290c91c8238240108ec101ce3b4c0808ec902460dda00bc01b000a05a409f81430282390476a8eb5002e04ac3bf8e092002039c76983af1d9210fc8ad40178036050c76a813f1c82373c02d802b006e00d40328ec11d0240041da83a903923b4c3268ec9002e10ec2998a9880b700146e781411d6a05a408a805b002e07240e68e811d4a04c4038822b161206cc76b405b8036050475a81431daa04fc720828d00b63b4c073843b1c1201dc800894080b704fc72081411d6a0a3411a813d1cae02a40a18ed5099a3b0402d8e8103a62d1c04983af01623b2202dc28d0516021418f83210d463b240bd83af06e610dc06b40498036016c00680f501de24647698e09059602ac87082dd09220122034c069003501b6860859106e6008419a8065011601b2052c1390035028615e801a813f0954129891481071cbc3438fa70cc207c40418a52813b046c836807a8137008c16d88268117164409e8056811303f40808d8c80cf044408f815f1b05015e0448057011603f40338d5681173bcc2558e5a80af044408f805681130224088811f1b1502266ca80fd1ded01ee6b7806f823601ba03ad15d05ae216c05f815c80df04447644047821e04ea002c00500f9006e03e80050186003404f801b00de011c045808900ea0b7c2c0819700f60954059807d0b2a026c0c280cf0ab9026e35487d7004d0226045800d013e01bc05381e70112095404d80a5020e090a04dc08b022e2c5c2a9873b01663d5c8208185192e00a2037c01b0141011e00d80a1013e011c16a80a5014e031c8aa4047814a116404f819d026d006e03e809d001a022400d80b300de051c3658695008e030c08c809b030e2cec0454047818612dc0648047003602cc05382670115051e0a380c11135051e06181190136006c05980c11a6101be04e806f026f0034044406f818601bc03e8119808e12dc064406f8232029c08280b300fa006419f8413018234c4365823f026e08ec106806f204904de31a872282330cfc0c291070166061c053405f80be0464160412f919a2a6208dc10f02be35ca083c185030e450405940df9a86037c70e40af9a86043c70c40779c823b4c07688fd1ae5019e6c884ab1b2901267608d73023a3b22022c12f1d9d004e12c8086800b02bc002801310220b640b380450c720124050840d05520f144858027016501266d78013800a1ce40574005808a030c123824d001a011402482d9000a072c0eb8067050a004a002c2d902ca01dc00240af808a030a035cdd71a72046c6ec4045820e0b14006813702ce0b640578ffb0cea056403580448277398c0748e3e826f278c2478107200a0b140068049019a04d609a8e0520da381c08790c91a7904d608083791c0d01261e78049001a0c548028b4f026a00a43754135801a01240838314809302ec74c863902ce04dc27e82d9026a01241ec8ca8809302ec74c863902ce04dc27e83e3009104de05d816705b2052409a4133826639bc0878d628267057c0888d60812304440af80908263373c75282051d01038e72080e31cc904be76a84ab1cad04b61e3815f0811049e24d86310247126c0cf861082430df41a240bd86fa02f2020c37d008101761bf805c823b0e1402e411b8716017208cc39500b904461d0805c821f0e4402e41018706017207ec39b00b90396240805c81bf0e8c02e40dd88ea017206dc35d00b9036625882608193186413040b187fa09da038c03500e101d6064818f00ea1864058407580ea030a064c0c900f9033e0e081748193030c064805d00f6097454e40c98192158405940b181620982064c197018502e67af8c44816312dc05840138172004a063c0b9215502f605c85688163)) (q (ReplayFast.packedGroup 6 0x19f425b84bb0995001e7ae86c50086011c23680e500fa109c01b80ab000e140c2e88eab1525010e02180479eba1b14364807d006e2924022ce371319010e7ae8f6b0dda1b343508289096e032403e8087006e010c21a84190b7a2a7c01f887d047a031c17d404380fa3d7419f8429008a024c00c804700fa00dc0438a9f1526010c883823d1322061439b40478d9a194c362871b01aa17dc222811d01f1011603e80871eba1b3432986c50e361b24129808b00e617442f5804501aa2b9c342803b088a03dc07c82e707fa056c31e404580fa00dc54c8b230a062a4a021ca93020621f201cc00d0001002601c8009035d00e60998091033500be01b807c8017010c005402b80b6002a012c0590015004e009800a8047038c0054021810a002a00fc1d70015005e1dd80168007000c004c15f02223502002c0e90042014c0468073015600240028ca5099a023c276806d017a011401187e71f6e007c0258c92803f003400f805121bd008e005807301d2008402980090156023404784ed00da072c2a5854d0b2a177428880ff0fb5007e00580a1001a06ec06681f50ae205747b4806a800b002c03980e90042014c055808d011e13b403680bd001a0334050801f002e073c0eb81d50282152c2ca81fb01be0014011811f02023b8a011cedf02be3b72010c16300f9007e09e877f0042005a004c50b1d56002c074800900fa023c00ec57d00371f7400d401780ce0222005c00b019e01f2005c095003a002c10a80e1027e43840a68093002e013c006801f004604bc0408b4f01a63792011c01f0016052c0a68017009e02d475c401f802e025400e800b042a03840128023009e070c1bd85991045007600b804f020a002c00680c300ee4394070809b0492161a00bc00b012a007c2298215011e007420a80168043164442b805701b1007e073800b01c20094011813f0296438400e803900e6070c2cb837b104602d46b58e0301de398200ec0ed012a002c04190e4802f046c03d400b80fa007c00680950016033405180930ae204d2005c095003a002c04e84f309d2024c051801f20da003460182a307aa02b404080470581002e00f80a3012a024c00e800b010e003400b80390ba200845918c031ff201344134021810e00fa00bc09509e6005c276801d0146024c0108125005e164402f80d880430254279801d0146024c41c802e803b025404990c90039007e04a80a30126049a00ec0950126028c043802d003e074c0328123003a00841bb802b0162005c02e80d100ea3af2058c0950126019401080a3010e048c1bb875b11fa073401684f3007e02c441180b51fa9007e016809501261dfc00680f309e63cb41788065168e0b7c00f8fd5016607e412740f3802e00b404a80930efe028c60e83e700ca2d1c2c8801f03f2093c059805d9d620174759409d812a028c049808702460272078ca7d0aa629aa076c0a300f9025604a807c81d7421c01e40e980e6022c073c08700f902f60398fc6811302246c3810f1de1010e63d8271008501d6057801901790016002807481a30014068408d800a0232071c0050351006e6da801a81bf066400d404f809e006a06bc1910035034e00281568017001400540cf8216006a063c00522b5030e7b2801a817f05c400d40bd800a218a05ac0051b7902ce002885a8163001417c40af800a4572055d03f003502a681e801a814f411400d40a3971e006a04cc60f0035025630b801a8127124c00d408f891e006a045cf590035021e318801a810b182c00d40778bf6006a039c5f9003501c600289ce80df00144e54053800a05a2024c0051171010600288ba807b001445e40398c22006a01ac005123d005600287948013183400d400780362c6c02940038036042403e801b002e00540e78df50006124c8228e1d000e38642998a99087a10e46ec814d1c3d001e00d80150006411400b81d51be22fa40048e1b1c2e146c191803d000e1a7c3378120800f006c00a8003208a005c0e78df503aa37c40038c3d1c4242642cb4003802e073c6fa81d51be205b40038e0104521dfc0018035212e0f2429683791c3100d601a82050d3e407433586bd031a009c7f940158036350c00a801b016a037a003c01b002e075c0038631163600e406f8db31ba900e600d8017000e2c6c0eb8d43002b124c05780fd2182385a003c017039637d40e88df102da075c02086571f4e001c01c8dd9002a38440a081ae807301c46a1813f08a6012470e40078036001400b81cb1bea07446f880410cae3e9c037816d03ae350c15e8baf00e603840a6814b0046387c7088039046a01dc1fc81f10c16001c04a8e1b0a5a34a2039cdd90036001400b81cb1bea07446f8816d0082195c7d380151c220af41794041808201be002801b002e072c6fa81d11be2075c6a182bd012e37a409f8169028204f46ec8143022a38446ef8e1f051a0214054869f0d463e940bd90f301ae130c4aa4041802e072c6fa81d11be205b40eb8d430062294c10480df015e125c70b8453086e0cac6ec81af028204f41ba8e111bbe14b411a8f92800f04140378e010a2e350c0208e19015e001c05e852d0a5e01ca003c099002e1cbc3438fa70cc2294c0038031079237c40e38df48083006c6a18105002e01bc70080990c16010407e85911c2e386c836871707f6150c0e38f171c42) (q (ReplayFast.packedGroup 5 0xdc3f38379003e2d3c06680028013001404c807d082200dc3f38dad003e0334004800f994e003a009c01b055a001c00b8007018a02fc00d80130bea0294000801d0182008480786c50d92031c06280bf00e2094c052829514262a2c4bb8f69132202e454d401d800e031405f801b0002004c12980a5149202bc34286d31ed6363c0c988768037004c00380c50022000400d80bf003a2a4c5358021818217d4129841901aa2fe434186d30e3a03e407b86850076111404b835f05064024529803100660184136401d94d611b4549401b8022006c072807d01ba00dc520401b802229ac00080130022006c0178a92803717d4129841901aa036c5fc81d880270294008801312b9005e23280c511d601f2009c007018a0ab405f857901ae01f2000c07d000203340098037000e005420887e70196007c2c885710005000601b80a5000e04140628015082223ac3f38021003e03ac01683130002058c005401580fa01a4003400b802e04b427e800b0013053400440138f5e001a008c105000f00340528011000e030405d8a7d005e004c03e8087002a029c00d802714d5006e039808b000a01bc1fd801b0a1600ac01288770c3a008c03c4015800e030449c82530da63dac134818514fa29cc0148c9701e1004e0038011018224e40178a49008a01ba008c011014a03aa008c02f0022235423688da80230044144802d002601f40498015002200bc09f8e4f01aa236a00ac07d0152004e481803500fa00dc00a8011000e0d4c009803d01aa007414480c9116a00b412b8e4f00c600842d18e4d005a00e47148e4b01de04046a5865b1c9100d603e8037002a001c05d88d9119600a401a84b7002500d654c8071004e235c01583fb004a05ac11e8840803b039406e88ca802b0014481802911f5004605288aa800f01f400680070022021c46a84b700aa09aa008c011000e003445980070022003442280a5016e005401788d8802b010403f88fe802300340088015000e23d42a9807d014e23ea008c015000e009c0084015801a005403e82a1015500560528007002a007442488ab11fe08f48a588b4803b01f40038015010e00dc014801d00910056003800d1205004e0438013040d001e0178007002a029449c4015800e00d400a800700fa021c052804308fe12dc064803f109e08f466f89148087001c00a807d008611b405281550faa054c04380a9004e25742be82630036027c25b896117f202042f980db04fd010e00380a5128100d60528966802b001c0528034800f094c003806f002a00bc03880d50bee10642368bf90d061b4c38e80f701f21a1401d8443088a025c11a83fd04f6) (ReplayFast.packedGroup 2 0xa800d002201f4000800701320014039803708221f9c6d6801f001e002a000c001002629ca000c0a5000600040098ae512c2006480780e501821b2c36684b70d2a1a8406484350b7e002428e81871131002e073800a8013039c01f4003800e01f400484110026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34494 : (runProg 6 (evenMask 217) (s34494,get4 s34494 0) p34494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5015 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1079,(R Z5666 u106 106),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z7123,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5288 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1337,(R Z5792 u117 117),Z1337,Z1337⟩,⟨(R u12 Z2257 12),Z6434,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3430,(R Z7526 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z605,Z5415,Z605,Z605⟩,⟨Z1634,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1634,Z1634⟩,⟨Z2507,Z6610,Z2507,Z2507⟩,⟨Z3647,Z7831,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6852,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z5039,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,Z5693,Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z6316,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z7166,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z344 7),Z5310,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R (R Z5816 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2295,Z6476,Z2295,Z2295⟩,⟨Z3501,Z7656,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z670 46),(R Z5444 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),Z5982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6664,Z2605,Z2605⟩,Z3756⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1837 52),Z6134,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2888,Z6888,Z2888,Z2888⟩,Z4687⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5199,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u20 20),(R Z5755 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,Z6356,Z2210,Z2210⟩,⟨Z3320,(R Z7252 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z456 12),Z5355,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1433,(R (R Z5837 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,⟨Z3550,(R Z7743 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5480 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1726,Z6014,Z1726,Z1726⟩,⟨Z2657,Z6741,Z2657,Z2657⟩,Z3823⟩,⟨⟨Z958,(R (R Z5597 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1870 u116 116),Z6180,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5245,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z6398,Z2240,Z2240⟩,⟨Z3359,(R Z7444 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5395,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1547 u93 93),Z5854,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2463,(R Z6554 u28 28),Z2463,Z2463⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5502 u63 63) u127 127),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,Z6054,Z1787,Z1787⟩,⟨(R u52 Z2678 52),Z6786,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3875⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5638,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1963 102),Z6216,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2963 121),Z7064,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5019 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5670 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2054 u38 38),Z6292,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),Z5296,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1341,Z5800,Z1341,Z1341⟩,⟨(R u12 Z2261 12),Z6448,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,(R Z7589 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z623 u15 15),(R Z5419 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1640,Z5956,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z884,(R (R Z5548 u93 93) u106 106),Z884,Z884⟩,⟨(R u52 Z1824 52),Z6104,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2829,Z6859,Z2829,Z2829⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5043 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2141 46),Z6324,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3206 126),Z7193,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5324,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2308,Z6492,Z2308,Z2308⟩,⟨Z3517,(R Z7696 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z686,Z5451,Z686,Z686⟩,⟨(R u1 Z1678 1),(R Z5990 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2611,Z6680,Z2611,Z2611⟩,Z3780⟩,⟨⟨Z909,(R (R (R Z5576 u63 63) u93 93) u127 127),Z909,Z909⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨Z2914,Z6892,Z2914,Z2914⟩,Z4925⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5207 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1221 84),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2219,(R Z6364 u28 28),Z2219,Z2219⟩,⟨Z3325,Z7257,Z3325,Z3325⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5362 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1461,Z5841,Z1461,Z1461⟩,⟨(R (R Z2424 u15 15) u63 63),Z6524,(R (R Z2424 u15 15) u63 63),(R (R Z2424 u15 15) u63 63)⟩,⟨Z3566,(R Z7749 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5485,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1738 u38 38),Z6026,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2661 u116 116),(R Z6754 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩,⟨⟨(R u84 Z999 84),(R Z5615 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1893 u38 38),Z6188,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2951 121),Z6978,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4958⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5255,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5777 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,⟨Z3376,(R Z7450 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z551 12),Z5400,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1574 u15 15),(R Z5858 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2485,(R Z6568 u28 28),Z2485,Z2485⟩,⟨Z3613,Z7786,Z3613,Z3613⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5508 u63 63) u127 127),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1791,(R Z6062 u28 28),Z1791,Z1791⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6820,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,(R Z4083 u106 106)⟩,⟨⟨Z1038,(R Z5643 u117 117),Z1038,Z1038⟩,⟨(R (R u102 Z1974 102) u110 110),Z6224,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7077,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5029,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R (R Z5679 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u102 Z2070 102),Z6300,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z3119 u116 116),Z7140,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1361,Z5805,Z1361,Z1361⟩,⟨Z2276,(R Z6456 u28 28),Z2276,Z2276⟩,⟨Z3469,(R Z7593 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5427 u93 93) u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1649,Z5964,Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6638,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1828 52),Z6114,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6869,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5047 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R u126 Z3302 126),Z7203,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5335 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5827 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z6500,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3527,(R Z7733 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z695,(R Z5468 u106 106),Z695,Z695⟩,⟨(R u65 Z1695 65),Z5998,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2620 52),Z6692,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3795⟩,⟨⟨(R Z938 u20 20),(R (R Z5581 u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1855,Z6154,Z1855,Z1855⟩,⟨(R Z2926 u116 116),Z6896,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4940⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5222 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z5765 u106 106),Z1235,Z1235⟩,⟨Z2223,Z6372,Z2223,Z2223⟩,⟨Z3333,Z7291,Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5379 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5845,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u79 Z2431 79),(R Z6536 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3572,(R Z7758 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),Z5489,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1750 102),Z6034,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,Z6760,Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u84 Z1007 84),Z5625,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1902 102),(R Z6196 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2955 121),(R Z6997 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4963⟩⟩,⟨⟨⟨Z268,(R Z5272 u106 106),Z268,Z268⟩,⟨Z1317,(R Z5781 u106 106),Z1317,Z1317⟩,⟨(R u12 Z2249 12),Z6416,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3384,Z7470,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z559 12),Z5405,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u79 Z1585 79),(R (R Z5862 u63 63) u127 127),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2497,Z6582,Z2497,Z2497⟩,⟨Z3619,Z7798,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R Z5519 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6070,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6842 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4199 u93 93)⟩,⟨⟨Z1049,(R Z5647 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7090,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5035 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z5688,Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6308,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7153,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5306 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,(R (R Z5810 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u106 106),Z6466,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z5439 u117 117),Z654,Z654⟩,⟨Z1656,Z5974,Z1656,Z1656⟩,⟨(R u52 Z2564 52),Z6654,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3713⟩,⟨⟨Z899,(R (R (R Z5565 u63 63) u93 93) u127 127),Z899,Z899⟩,⟨Z1833,Z6126,Z1833,Z1833⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6884,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4555 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),Z5705,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6348,Z2194,Z2194⟩,⟨(R u126 Z3306 126),Z7229,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,Z5347,Z436,Z436⟩,⟨(R u84 Z1425 84),(R Z5832 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6508,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,(R Z7738 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5472 u63 63) u106 106) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6731,Z2651,Z2651⟩,Z3803⟩,⟨⟨Z943,(R (R (R Z5586 u63 63) u93 93) u127 127),Z943,Z943⟩,⟨(R Z1865 u116 116),Z6172,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2930 u116 116),Z6903,(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5769 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2236,Z6380,Z2236,Z2236⟩,⟨Z3352,(R Z7358 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z531 79),Z5387,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u126 Z1542 126),Z5850,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R Z6546 u28 28),Z2454,Z2454⟩,⟨Z3589,(R Z7765 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z774,Z5496,Z774,Z774⟩,⟨(R Z1762 u106 106),Z6046,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2671 52),Z6782,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3863⟩,⟨⟨(R u84 Z1017 84),Z5633,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1954 102),Z6206,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2959 121),Z7048,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5277,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1326,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1326,Z1326⟩,⟨Z2253,Z6424,Z2253,Z2253⟩,⟨Z3390,Z7508,Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5410,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5866,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2501 u110 110),Z6600,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3641,Z7823,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),(R Z5527 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6078,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6847 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4275 u106 106)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5651 u63 63) u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z6256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7108 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5016 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z5667 u106 106),Z1082,Z1082⟩,⟨Z2030,Z6276,Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R Z7128 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z305 7),Z5290,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1338,(R (R Z5795 u63 63) u127 127),Z1338,Z1338⟩,⟨(R u12 Z2258 12),Z6438,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3433,(R Z7568 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z609,(R (R Z5416 u63 63) u127 127),Z609,Z609⟩,⟨Z1635,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z6614,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7845,Z3649,Z3649⟩⟩,⟨⟨Z859,(R (R Z5543 u93 93) u106 106),Z859,Z859⟩,⟨(R u52 Z1821 52),Z6098,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2825,Z6856,Z2825,Z2825⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5040,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z5694 u117 117),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6318,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z7167,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R (R Z5312 u63 63) u127 127),Z387,Z387⟩,⟨Z1379,Z5817,Z1379,Z1379⟩,⟨(R u46 Z2297 46),Z6478,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3503,(R Z7688 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z679,Z5446,Z679,Z679⟩,⟨(R u1 Z1666 1),Z5984,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z6672,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3757⟩,⟨⟨(R u84 Z905 84),(R Z5572 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1838 52),Z6136,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2897 52),Z6889,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1206,(R Z5756 u106 106),Z1206,Z1206⟩,⟨Z2212,Z6358,Z2212,Z2212⟩,⟨Z3321,(R Z7253 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z459,Z5356,Z459,Z459⟩,⟨(R u84 Z1435 84),Z5838,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,⟨Z3551,(R Z7744 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5482,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1734 u38 38),Z6016,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z6743,Z2658,Z2658⟩,Z3824⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5610 u106 106),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6961 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5246 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1277 121),(R Z5774 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z6400,Z2241,Z2241⟩,⟨Z3372,(R Z7446 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5396 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨(R u46 Z2465 46),(R Z6558 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3608,Z7777,Z3608,Z3608⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨(R u52 Z2680 52),Z6788,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3881⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5639 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1966 102),Z6218,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2964 121),Z7071,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5671 u63 63) u106 106) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2055,Z6294,Z2055,Z2055⟩,⟨Z3107,(R Z7133 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5297 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,(R (R Z5801 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u12 Z2262 12),Z6450,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z625 u15 15),(R Z5423 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z6632,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R Z885 u20 20),(R (R Z5549 u93 93) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,Z6108,Z1825,Z1825⟩,⟨Z2837,Z6860,Z2837,Z2837⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z35,Z5044,Z35,Z35⟩,⟨(R u7 Z1137 7),(R Z5698 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2143 46),Z6328,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3208 126),Z7194,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5326 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5822 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2310,(R Z6494 u28 28),Z2310,Z2310⟩,⟨Z3519,Z7723,Z3519,Z3519⟩⟩,⟨⟨Z689,(R (R Z5453 u63 63) u127 127),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5992 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z6686,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩,⟨⟨Z910,(R (R Z5577 u93 93) u117 117),Z910,Z910⟩,⟨Z1849,Z6144,Z1849,Z1849⟩,⟨Z2920,Z6893,Z2920,Z2920⟩,Z4929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,(R Z5761 u106 106),Z1223,Z1223⟩,⟨Z2220,Z6366,Z2220,Z2220⟩,⟨Z3326,Z7258,Z3326,Z3326⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5373 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1464,(R (R Z5842 u63 63) u127 127),Z1464,Z1464⟩,⟨(R (R Z2425 u15 15) u63 63),Z6530,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3568,(R Z7750 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5486,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u102 Z1739 102),Z6028,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2662 u116 116),Z6755,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1894 u38 38),Z6190,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2952 121),(R Z6982 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5257 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3378,(R Z7452 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z553 12),Z5401,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1577 u15 15) u63 63),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2486,Z6572,Z2486,Z2486⟩,⟨Z3614,Z7787,Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z5509 u93 93),Z811,Z811⟩,⟨Z1793,(R Z6064 u28 28),Z1793,Z1793⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6839 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z4115⟩,⟨⟨Z1044,Z5644,Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u110 110),Z6230,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,Z7078,Z3018,Z3018⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5030,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z5683 u117 117),Z1108,Z1108⟩,⟨Z2073,Z6302,Z2073,Z2073⟩,⟨Z3120,Z7141,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5302 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R (R Z5806 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,Z6460,Z2285,Z2285⟩,⟨Z3472,(R Z7594 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5428 u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1653,Z5968,Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z6644,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R u84 Z892 84),(R Z5559 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1830 52),Z6116,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6874,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4457⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5048,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R Z5702 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2154 46),Z6336,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3303 126),Z7204,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5337 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1421,Z5829,Z1421,Z1421⟩,⟨(R Z2346 u110 110),Z6502,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3530,(R Z7734 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5469 u106 106) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),Z6000,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2623 52),Z6698,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3799⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,Z6160,Z1857,Z1857⟩,⟨(R Z2927 u116 116),Z6897,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5223 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5766 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z5380 u106 106),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5846 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u79 Z2434 79),(R Z6538 u28 28),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3574,(R Z7759 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z758,Z5491,Z758,Z758⟩,⟨(R u102 Z1751 102),Z6036,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2667 52),(R Z6769 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3859⟩,⟨⟨(R u84 Z1008 84),(R Z5628 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6200,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z7042,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4964⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5274 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1319,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1319,Z1319⟩,⟨Z2250,Z6418,Z2250,Z2250⟩,⟨Z3385,Z7479,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z561 12),Z5406,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5863 u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2498,Z6584,Z2498,Z2498⟩,⟨Z3620,Z7803,Z3620,Z3620⟩⟩,⟨⟨Z833,(R (R (R Z5520 u63 63) u93 93) u127 127),Z833,Z833⟩,⟨(R (R Z1813 u67 67) u103 103),Z6072,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4215 u106 106)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5648 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,Z5690,Z1123,Z1123⟩,⟨(R u121 Z2121 121),(R Z6310 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),Z7158,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5307 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1372,Z1372⟩,⟨(R (R Z2292 u76 76) u106 106),Z6468,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3491,(R Z7643 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z656 46),Z5440,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1657,Z5976,Z1657,Z1657⟩,⟨(R u52 Z2576 52),Z6656,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3716⟩,⟨⟨(R u84 Z901 84),(R Z5566 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1834 52),Z6128,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2878,Z6885,Z2878,Z2878⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5055 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R Z5706 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2196,Z6350,Z2196,Z2196⟩,⟨(R Z3315 u127 127),(R Z7248 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z440,Z5349,Z440,Z440⟩,⟨Z1427,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6510,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3546,(R Z7740 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z704 u110 110),Z5473,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1704 65),Z6008,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6737,Z2652,Z2652⟩,Z3805⟩,⟨⟨(R u84 Z945 84),(R Z5588 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u116 116),Z6174,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2939 57),Z6905,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4947⟩⟩,⟨⟨⟨Z141,(R (R (R Z5234 u63 63) u93 93) u127 127),Z141,Z141⟩,⟨(R u121 Z1265 121),(R (R Z5770 u106 106) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z5389 u63 63) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u126 Z1544 126),(R (R Z5851 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2458 46),(R Z6548 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3591,(R Z7767 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z775 12),Z5497,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u52 Z2672 52),(R Z6783 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3864⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5635,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1957 102),Z6208,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),Z7049,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5283,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1328,(R Z5786 u106 106),Z1328,Z1328⟩,⟨Z2254,Z6428,Z2254,Z2254⟩,⟨Z3425,(R Z7512 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5411 u63 63) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5867 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),Z6602,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3642,Z7824,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5528 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6080,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2813 126),Z6848,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4307⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5652 u63 63) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6260,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),Z7109,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z5001 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5017 u106 106) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5668 u106 106) u117 117),Z1088,Z1088⟩,⟨(R Z2052 u38 38),Z6280,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5291 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1339,Z5796,Z1339,Z1339⟩,⟨Z2259,Z6440,Z2259,Z2259⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5417 u63 63) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1637,(R (R Z5872 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6620,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7850,Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R Z5544 u93 93) u106 106),Z864,Z864⟩,⟨Z1822,Z6100,Z1822,Z1822⟩,⟨Z2826,Z6857,Z2826,Z2826⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5041 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5695,Z1128,Z1128⟩,⟨(R Z2131 u106 106),Z6320,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),Z7191,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5315,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R u46 Z2299 46),Z6480,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3505,(R Z7692 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z680,Z5447,Z680,Z680⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z6674,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3763⟩,⟨⟨(R u84 Z906 84),(R Z5574 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨Z2912,Z6890,Z2912,Z2912⟩,Z4721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5205,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1207 u20 20),(R Z5758 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,Z6360,Z2213,Z2213⟩,⟨Z3322,(R Z7254 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z472,Z5358,Z472,Z472⟩,⟨(R u84 Z1438 84),(R Z5839 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2403,Z6520,Z2403,Z2403⟩,⟨Z3563,(R Z7745 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5483,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1735 u38 38),Z6018,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2659,Z6744,Z2659,Z2659⟩,Z3825⟩,⟨⟨(R u84 Z997 84),(R Z5612 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,⟨(R u121 Z2949 121),(R Z6972 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4954⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5248 u106 106),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1282 u93 93),(R (R Z5775 u106 106) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3373,(R Z7448 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z548 12),Z5397,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1554,(R (R Z5856 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u46 Z2469 46),(R Z6560 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,Z7778,Z3609,Z3609⟩⟩,⟨⟨(R u79 Z794 79),Z5506,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u52 Z2683 52),Z6789,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4055⟩,⟨⟨Z1023,Z5641,Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u110 110),Z6220,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4981 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5027,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5673,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),Z6296,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3116,Z7137,Z3116,Z3116⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5298,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1358,Z5802,Z1358,Z1358⟩,⟨Z2273,Z6452,Z2273,Z2273⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u79 Z629 79),(R Z5424 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1642,Z5960,Z1642,Z1642⟩,⟨(R u121 Z2541 121),Z6634,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1826 52),Z6110,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2850 u63 63),Z6864,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5045,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5699,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2147 46),Z6330,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7197,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5328 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5825,Z1391,Z1391⟩,⟨(R Z2342 u110 110),(R Z6496 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨Z690,(R Z5466 u106 106),Z690,Z690⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6688,Z2613,Z2613⟩,Z3789⟩,⟨⟨Z915,(R Z5578 u93 93),Z915,Z915⟩,⟨Z1851,Z6150,Z1851,Z1851⟩,⟨Z2924,Z6894,Z2924,Z2924⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1226 84),(R Z5762 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2221,Z6368,Z2221,Z2221⟩,⟨Z3328,Z7260,Z3328,Z3328⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5376 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5843 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6532,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3569,(R Z7753 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5487 u63 63) u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1741,Z6030,Z1741,Z1741⟩,⟨(R Z2663 u116 116),Z6757,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3841⟩,⟨⟨(R u84 Z1002 84),Z5622,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1895 u38 38),Z6192,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2953 121),Z6988,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5268 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5779 u106 106) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2246 12),(R Z6412 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3380,Z7453,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5402 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5860,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2487,Z6576,Z2487,Z2487⟩,⟨Z3615,Z7791,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z5513 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6066,Z1794,Z1794⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z6840 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z4191⟩,⟨⟨Z1046,Z5645,Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u110 110),Z6232,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3020 57),Z7083,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5032 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z5686 u63 63) u127 127),Z1114,Z1114⟩,⟨(R (R Z2081 u72 72) u103 103),Z6304,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z3121 u116 116),Z7144,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z5304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z5808,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u106 106),Z6462,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3486,(R Z7596 u28 28),Z3486,Z3486⟩⟩,⟨⟨Z652,(R (R (R Z5430 u63 63) u93 93) u127 127),Z652,Z652⟩,⟨Z1654,Z5970,Z1654,Z1654⟩,⟨(R Z2556 u117 117),Z6650,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3696⟩,⟨⟨(R u84 Z894 84),(R Z5560 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,Z6118,Z1831,Z1831⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6875,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5049,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5703 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),Z6340,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3304 126),(R Z7217 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1422 84),Z5830,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6504,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3531,(R Z7736 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z701 u110 110),(R Z5470 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,Z3800⟩,⟨⟨(R Z941 u20 20),(R Z5584 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,Z6166,Z1859,Z1859⟩,⟨Z2928,Z6898,Z2928,Z2928⟩,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5227 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6376,Z2225,Z2225⟩,⟨Z3341,(R Z7354 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5381 u63 63) u106 106) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1539 126),(R Z5847 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u79 Z2440 79),(R Z6542 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3575,(R Z7760 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5493 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1754,Z6040,Z1754,Z1754⟩,⟨(R u52 Z2668 52),Z6771,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3860⟩,⟨⟨(R u84 Z1010 84),Z5630,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1951 102),Z6202,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5275 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1320,(R (R Z5783 u106 106) u117 117),Z1320,Z1320⟩,⟨(R u12 Z2251 12),Z6420,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5407 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1606,(R Z5864 u117 117),Z1606,Z1606⟩,⟨Z2499,Z6588,Z2499,Z2499⟩,⟨Z3633,Z7808,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5522 u93 93) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6074,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6844 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4221⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7102,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5037,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z5691,Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R Z6312 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),Z7163,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5308 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,Z5814,Z1373,Z1373⟩,⟨(R Z2293 u76 76),Z6472,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3498,(R Z7648 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z657,Z5441,Z657,Z657⟩,⟨Z1658,Z5978,Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),Z6658,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R u84 Z902 84),(R Z5567 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1835 52),(R Z6130 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2884 52),Z6886,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5056 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,(R (R Z5707 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨Z3318,(R Z7249 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5351 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1429 84),Z5835,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6512,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3547,(R Z7741 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5476,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1706,Z6010,Z1706,Z1706⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩,Z3806⟩,⟨⟨(R u84 Z947 84),Z5592,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1868 u116 116),Z6176,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2941 57),Z6906,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4949⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5239,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u121 Z1270 121),(R Z5771 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6386,Z2238,Z2238⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z535,(R Z5393 u117 117),Z535,Z535⟩,⟨(R u126 Z1545 126),(R (R Z5852 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2459,(R Z6550 u28 28),Z2459,Z2459⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5498 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1773,Z6050,Z1773,Z1773⟩,⟨(R u52 Z2674 52),Z6784,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3866⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5636,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1960 102),Z6212,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5284 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1331,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1331,Z1331⟩,⟨(R u12 Z2255 12),Z6430,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5412 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5868 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6604,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3644,Z7826,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R Z5529 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6849,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z1076,(R Z5663 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7113,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z5013 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5018 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5669 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),Z6284,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u52 Z3079 52),(R Z7130 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z309 7),Z5295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1340,Z5799,Z1340,Z1340⟩,⟨(R u12 Z2260 12),Z6446,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3441,(R Z7588 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u15 15),(R Z5418 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1638,Z5954,Z1638,Z1638⟩,⟨(R u57 Z2516 57),Z6626,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩,⟨⟨Z882,(R (R Z5546 u93 93) u106 106),Z882,Z882⟩,⟨Z1823,Z6102,Z1823,Z1823⟩,⟨Z2828,Z6858,Z2828,Z2828⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z5696,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2137 46),Z6322,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 Z3204 126),(R Z7192 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5820,Z1388,Z1388⟩,⟨(R u46 Z2304 46),Z6484,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3506,(R Z7693 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z683,Z5449,Z683,Z683⟩,⟨(R u1 Z1677 1),Z5988,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2610 u116 116),Z6676,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3776⟩,⟨⟨Z908,(R Z5575 u93 93),Z908,Z908⟩,⟨Z1846,Z6140,Z1846,Z1846⟩,⟨Z2913,(R Z6891 u28 28),Z2913,Z2913⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1219 84),(R Z5759 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2217,(R Z6362 u28 28),Z2217,Z2217⟩,⟨Z3324,(R Z7256 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z483,Z5360,Z483,Z483⟩,⟨(R Z1443 u76 76),Z5840,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2412,Z6522,Z2412,Z2412⟩,⟨Z3564,(R Z7747 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5484 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1736,Z6020,Z1736,Z1736⟩,⟨(R Z2660 u116 116),Z6753,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨(R u84 Z998 84),(R Z5614 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z6186,Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6973,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5253,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,(R Z5776 u106 106),Z1288,Z1288⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨Z3375,(R Z7449 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z550 12),Z5398,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1558,(R Z5857 u117 117),Z1558,Z1558⟩,⟨Z2472,(R Z6566 u28 28),Z2472,Z2472⟩,⟨Z3610,Z7781,Z3610,Z3610⟩⟩,⟨⟨Z800,(R (R Z5507 u63 63) u127 127),Z800,Z800⟩,⟨Z1790,Z6060,Z1790,Z1790⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6808 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,(R Z4067 u93 93)⟩,⟨⟨Z1032,(R (R Z5642 u63 63) u127 127),Z1032,Z1032⟩,⟨(R (R u102 Z1972 102) u110 110),Z6222,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7074,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5028 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,Z5678,Z1103,Z1103⟩,⟨(R u102 Z2068 102),Z6298,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z3118 u116 116),Z7138,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5299 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1360,Z5804,Z1360,Z1360⟩,⟨Z2274,(R Z6454 u28 28),Z2274,Z2274⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z632,(R Z5426 u93 93),Z632,Z632⟩,⟨Z1646,Z5962,Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z6636,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R Z888 u20 20),(R Z5551 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6865,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5046 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z5700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2149 46),Z6332,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3301 126),Z7198,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5333 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5826,Z1392,Z1392⟩,⟨(R Z2344 u110 110),Z6498,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩,⟨⟨Z692,(R Z5467 u106 106),Z692,Z692⟩,⟨(R u65 Z1694 65),Z5996,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2619 52),Z6690,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3793⟩,⟨⟨Z917,(R (R (R Z5580 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨Z1853,Z6152,Z1853,Z1853⟩,⟨(R Z2925 u116 116),Z6895,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5221 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5763 u106 106),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2222,Z6370,Z2222,Z2222⟩,⟨Z3331,Z7261,Z3331,Z3331⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5377 u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5844,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z6534 u28 28),Z2428,Z2428⟩,⟨Z3570,(R Z7754 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5488,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u102 Z1744 102),Z6032,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2664 u116 116),Z6759,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩,⟨⟨(R u84 Z1004 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z6194 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z6996 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4961⟩⟩,⟨⟨⟨Z247,(R Z5270 u106 106),Z247,Z247⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5780 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6414,Z2248,Z2248⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z557 12),Z5403,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R Z5861 u63 63) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2489,Z6580,Z2489,Z2489⟩,⟨Z3616,Z7795,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5517 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨Z2735,(R Z6841 u28 28),Z2735,Z2735⟩,(R Z4197 u93 93)⟩,⟨⟨Z1047,(R (R Z5646 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7084,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4992 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5034,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,Z5687,Z1116,Z1116⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R Z3123 u116 116),Z7147,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z5305,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),Z5809,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6464,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3488,(R Z7633 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z653,Z5431,Z653,Z653⟩,⟨Z1655,Z5972,Z1655,Z1655⟩,⟨Z2560,Z6652,Z2560,Z2560⟩,Z3708⟩,⟨⟨Z897,(R (R Z5562 u93 93) u117 117),Z897,Z897⟩,⟨(R u52 Z1832 52),Z6124,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6878,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5050 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6346,Z2189,Z2189⟩,⟨(R u126 Z3305 126),Z7227,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5340,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1424,(R (R Z5831 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6506,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3534,(R Z7737 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z702 u110 110),(R Z5471 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),Z6004,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2639,Z6713,Z2639,Z2639⟩,Z3801⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1862,Z6168,Z1862,Z1862⟩,⟨(R Z2929 u116 116),Z6900,(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5768 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨Z3351,(R Z7357 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u15 15),Z5384,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1541 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6544 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3577,(R Z7762 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u12 Z771 12),Z5494,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u102 Z1757 102),Z6044,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2669 52),Z6774,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3861⟩,⟨⟨(R u84 Z1013 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1953 102),Z6204,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2958 121),Z7046,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1322,(R (R Z5784 u106 106) u117 117),Z1322,Z1322⟩,⟨(R u12 Z2252 12),Z6422,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5409,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1614,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2500,Z6592,Z2500,Z2500⟩,⟨Z3635,Z7809,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R Z5523 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u67 67),Z6076,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u126 Z2809 126),(R Z6845 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4247⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5650,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6252,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7107,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5038 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z5692 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),Z7164,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R (R Z5815 u63 63) u127 127),Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u106 106),Z6474,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3500,Z7652,Z3500,Z3500⟩⟩,⟨⟨Z663,(R (R Z5442 u63 63) u127 127),Z663,Z663⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨Z2596,Z6660,Z2596,Z2596⟩,Z3754⟩,⟨⟨(R u84 Z903 84),(R Z5569 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R Z6132 u28 28),Z1836,Z1836⟩,⟨(R u52 Z2885 52),Z6887,(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5196,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1203 u20 20),(R Z5754 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨Z3319,(R Z7250 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z453 12),(R Z5353 u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1431 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6514,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3548,(R Z7742 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5478,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨Z2656,Z6739,Z2656,Z2656⟩,Z3809⟩,⟨⟨(R u84 Z952 84),Z5593,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1869 u116 116),Z6178,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4950⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5243 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u121 Z1271 121),(R Z5772 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨Z3357,Z7425,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z538 79),Z5394,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 Z1546 126),(R Z5853 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,(R Z6552 u28 28),Z2461,Z2461⟩,⟨Z3594,Z7771,Z3594,Z3594⟩⟩,⟨⟨(R Z782 u15 15),Z5500,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1782,Z6052,Z1782,Z1782⟩,⟨(R u52 Z2677 52),Z6785,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3868⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5637 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1962 102),Z6214,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2962 121),Z7063,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5286,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1336,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1336,Z1336⟩,⟨Z2256,Z6432,Z2256,Z2256⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R (R Z5414 u63 63) u117 117) u127 127),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5869 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),Z6608,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3645,Z7827,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R Z5530 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6084,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6851,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4319⟩,⟨⟨Z1077,(R Z5665 u106 106),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6268,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z7119,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z5014 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34494 ok34494)
