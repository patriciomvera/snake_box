import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s40890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 93465468076074) (lf 57349)) (node (lf 1319057) (lf 8855392002071987912728) (lf 1319057) (lf 1319057)) (node (lf 15503843527) (lf 8855392030659290234956) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 137999715532836) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1253513) (lf 837753102634795032) (lf 1253513) (lf 1253513)) (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 119855224012890) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 134704133701680) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 112157300195380) (lf 12550824083) (lf 12550824083)) (node (lf 1777875) (lf 1103496267042521096) (lf 1777875) (lf 1777875)) (node (lf 3187075) (lf 134704133898320) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349897) (lf 1080990361923141643) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325111) (lf 8855446061760190873654) (lf 12819325111) (lf 12819325111)) (node (lf 193520556769312) (lf 1103469879702585366) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195179) (lf 882806691967041556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335429) (lf 3457383) (lf 111057654333488) (lf 1335429)) (node (lf 12013887651) (lf 1035911484293300248) (lf 12013887651) (lf 12013887651)) (node (lf 118760544960648) (lf 8855473095452583051340) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 1130534359360454692) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 981879282806915079) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251149) (lf 981879285223211052) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502292496) (lf 1117015861346893920) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 134704671424600) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 1116994971229945914) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091763) (lf 1080983764853276724) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346960920) (lf 1130494775330652172) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227913) (lf 7969714090555602108424) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 7527046284777389129752) (lf 14698373275) (lf 14698373275)) (node (lf 17181376672) (lf 1080963974583681078) (lf 17181376672) (lf 17181376672)) (node (lf 6778806307) (lf 1130517865746268182) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 111063023288394) (lf 4630618117)) (node (lf 15369281669) (lf 1035922479140732972) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300482) (lf 9150593983432754987092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192058031) (lf 134701315325990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695889) (lf 94566456066055) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1080958476085968940) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 1117019159881777254) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1693419988264484952) (lf 1103512763341062206) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10268893331) (lf 1080980466318344203) (lf 10268893331) (lf 10268893331)) (node (lf 1515703) (lf 1117019159478976564) (lf 1515703) (lf 1515703)) (node (lf 15101272217) (lf 1130517865075179532) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773))) (node (node (lf 120957017686156) (lf 1035911484024455192) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042021443) (lf 8855392020763685584954) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 1130507970409906202) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 747685506053357600) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 7822257251347178405932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1117009264277127252) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107217) (lf 1103500667370799146) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288604689) (lf 126452897726516) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 100064014286900) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 1130517868967493702) (lf 2105565) (lf 2105565))) (node (node (lf 10330573015638421454856) (lf 1035951066443415563) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015911211163) (lf 8855355989767643299894) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 134702523645972) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 972878683977744396) (lf 3244315) (lf 3244315))) (node (node (lf 1302679) (lf 837753100688637976) (lf 1302679) (lf 1302679)) (node (lf 15369674949) (lf 8855464078357723643962) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526599) (lf 1103489671583268896) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244369) (lf 828755801064947750) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548869) (lf 3440993) (lf 1071957877793341482) (lf 548869)) (node (lf 15100813457) (lf 8855419023669752184856) (lf 15100813457) (lf 15100813457)) (node (lf 14564253893) (lf 981896876067078220) (lf 14564253893) (lf 14564253893)) (node (lf 61030076801099) (lf 1130507971080994852) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 614411) (lf 1035911484024225803) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 8412670155297269645356) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 8486529217773582450784) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 16442523696) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 981901273039798324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 137997836943368) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 134704670769240) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576584) (lf 126452293746699) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 1026920777712959542) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 1103473178237517846) (lf 15101272273) (lf 15101272273)) (node (lf 3375405) (lf 101165002719252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3309929) (lf 130849266532400) (lf 1597575)) (node (lf 55528357404707) (lf 1080947480969691160) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829040083011) (lf 112158642618444) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 134702523793446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 1008900883591462956) (lf 253969) (lf 253969)) (node (lf 3020201997) (lf 8855446056262632734764) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078755344) (lf 1035953267077333092) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147495) (lf 138004682702958) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295441557) (lf 1035940071326973963) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091735) (lf 1035951066443415604) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777877) (lf 137998104920076) (lf 1777877) (lf 1777877)) (node (lf 3178765) (lf 1071957875511640072) (lf 3178765) (lf 3178765))) (node (node (lf 10805797013) (lf 8412490000317058220056) (lf 10805797013) (lf 10805797013)) (node (lf 5033746499) (lf 8265060181606887161914) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 137998776467478) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 8781587010278994346006) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 118759604682840) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 94566456131628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860593516738) (lf 8855464092651374805076) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436039342) (lf 134701583302698) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433759) (lf 102263641554996) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1080958477025542188) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 1117024657439916144) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315284696) (lf 1130514570298343492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6715326495144419672198) (lf 116556688949259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 8456585268) (lf 16711622839) (lf 16711622839)) (node (lf 190221619183642) (lf 1103512759985618956) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162391) (lf 8781316788803793485836) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 83571339853848) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 981886980462428218) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099004218327990436) (lf 1130514567479771162) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 101165808025632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 8486340038001930223660) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323533) (lf 1008926171754922074) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124990160) (lf 1103512761998884906) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10805715085) (lf 7113965579) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497424) (lf 1008908577555300404) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 1130496974085505032) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153058959936815324) (lf 1103512763877933126) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 101715094462613) (lf 123154363039840) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998013082) (lf 8412670160794827784246) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810645) (lf 1103489670777962516) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 7969669061156398088212) (lf 3211553) (lf 3211553))) (node (node (lf 53328528744465) (lf 7822338305145354944536) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747289221) (lf 8855473085556978401338) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1103496268653133856) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 891813892429758502) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 108863999754288) (lf 286731)) (node (lf 2886000675) (lf 8855446045267516456984) (lf 2886000675) (lf 2886000675)) (node (lf 14564253833) (lf 1008918473831350348) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545428901930) (lf 1103492970386636836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017446539126980612) (lf 1116976278524854283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266125508770) (lf 9150539918246993887276) (lf 102266125508770) (lf 102266125508770)) (node (lf 1695943) (lf 1035951066711900256) (lf 1695943) (lf 1695943)) (node (lf 2056419) (lf 138001461477438) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 116555346772020) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 1130484879725854732) (lf 1630359) (lf 1630359)) (node (lf 3326211) (lf 134706147213416) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845061103626) (lf 9060728938) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819308705) (lf 1035927976967716918) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 137998776008726) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178801) (lf 891794097059708948) (lf 3178801) (lf 3178801)))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 909834889216999492) (lf 873787397950718084)) (node (lf 55528894275589) (lf 1116976278928293912) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 981901274113589332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 1103489671985922086) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647179) (lf 94565113888775) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 1026915280154820652) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 9150666049822886068324) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 1130512370872401982) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 112158642372615) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 123153758814260) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 1130507969470382092) (lf 15101272217) (lf 15101272217)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 14832328845) (lf 9150359763266782461976) (lf 14832328845) (lf 14832328845)) (node (lf 15235326147) (lf 8855355991966666555450) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130493676758532122) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 909835983359918150) (lf 10000375941)) (node (lf 11745419427) (lf 8043600165833586163756) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 8855473099850629562452) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 1103486373719425066) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 116557292929076) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 954863182198259764) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1130484879457419272) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410180837560) (lf 1130522266879852612) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48929945346069) (lf 119853881704459) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 7527109351664846848054) (lf 1531963) (lf 1531963)) (node (lf 14832853195) (lf 1103469879568367636) (lf 14832853195) (lf 14832853195)) (node (lf 3293463) (lf 7969732107153134878732) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 8855256894083166552088) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 8412724206189379584058) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 1130534358689366042) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7969759141945038684196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12349390984) (lf 837764097147093036) (lf 12349390984) (lf 12349390984)) (node (lf 8707854107422429315212) (lf 9150612001129799385178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 134702925594672) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 136348502523956) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1080966172666970164) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 138001058430984) (lf 119311307530437) (lf 119311307530437)) (node (lf 210015244632126) (lf 1103500669518282826) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 101715094462601) (lf 125351439925259) (lf 101715094462601) (lf 101715094462601)) (node (lf 434221) (lf 954863185017077814) (lf 434221) (lf 434221)) (node (lf 1843407) (lf 1103496267847827476) (lf 1843407) (lf 1843407)) (node (lf 3227941) (lf 738671705970737172) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164884619280) (lf 918817893981454360) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 1116994970223198266) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 137999447556128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178841) (lf 101166210678822) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 130854232637488) (lf 548899)) (node (lf 15235063971) (lf 1026904285038542872) (lf 15235063971) (lf 15235063971)) (node (lf 14564335753) (lf 8486529206778466173004) (lf 14564335753) (lf 14564335753)) (node (lf 16175177933) (lf 1130522264732368932) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 918828891043889196) (lf 13758505101) (lf 13758505101)) (node (lf 3288703019) (lf 8486484153190006341676) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412365) (lf 1080987063388291168) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 134703731900490) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1035930175722176523) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 1008926169741606964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 1130491476795719692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7969660047360073564168) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 136347898544139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12752191648) (lf 1080963973644107830) (lf 12752191648) (lf 12752191648)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 6125039690877872898070) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 936857586492899398) (lf 2483101701)) (node (lf 15369281699) (lf 954857684640104492) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 8412724220483030745172) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 1103496269055787046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 1080958477629521964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983254668) (lf 1035922479409578028) (lf 129753983254668) (lf 129753983254668)) (node (lf 16175079633) (lf 1117019159479009382) (lf 16175079633) (lf 16175079633)) (node (lf 2023655) (lf 1103500668712976446) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 1026937269984591883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 1117018059967332404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130512367516958732) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 828743704692031500) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 954846689523826712) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 8265096210403906191418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 134700509560858) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195205) (lf 882806692369694746) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 1071967769371410506) (lf 13221666949)) (node (lf 15503581351) (lf 8855256905078282829868) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 1117009263874359380) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792662138960) (lf 1130512369530224682) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5435957261) (lf 123154362794036) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1035927976698888244) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 1130534361507938372) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 119855223881739) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 8412553067204515938358) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1130494775867523092) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 765688909446594572) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 8043618169236979400728) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9150593969139103825978) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391780391) (lf 134700912214048) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 90166933192740) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188963496839159814) (lf 126452897726475) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831894059) (lf 8412634126500250615852) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 134703462531120) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 8456142859) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 981896874993221684) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406036) (lf 1103490769484300296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952545) (lf 1103512764146368586) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715631349909) (lf 125353386295396) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705567) (lf 981884782781349942) (lf 69823216705567) (lf 69823216705567)) (node (lf 123159933730974) (lf 137998642249748) (lf 123159933730974) (lf 123159933730974)) (node (lf 3260711) (lf 747678908983590932) (lf 3260711) (lf 3260711))) (node (node (lf 15100813471) (lf 8043735262827291246616) (lf 15100813471) (lf 15100813471)) (node (lf 1468229558850871302) (lf 1116994970625966138) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9076870067985174806694) (lf 1130494776941264932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 8781559997477323096102) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 936849888971980842) (lf 90117)) (node (lf 15100813457) (lf 9150539907251877609496) (lf 15100813457) (lf 15100813457)) (node (lf 1892551) (lf 9150539935839179931724) (lf 1892551) (lf 1892551)) (node (lf 1621357445551800420) (lf 134702523777060) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 106507) (lf 954846692946640920) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 918828890439909420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 9150666044325327929434) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 138002668585008) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 100062672109579) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 1080976068271767604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777863) (lf 1130517864806744072) (lf 1777863) (lf 1777863)) (node (lf 3195139) (lf 138002668781648) (lf 3195139) (lf 3195139))) (node (node (lf 119309428072601) (lf 1117019160485757030) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819325103) (lf 9150593966940080570422) (lf 12819325103) (lf 12819325103)) (node (lf 193520556703776) (lf 1130491477466808342) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3178857) (lf 972891874627551280) (lf 1597573)) (node (lf 15235113123) (lf 8855473066865280729112) (lf 15235113123) (lf 15235113123)) (node (lf 118761216065672) (lf 9150621000632472748108) (lf 118761216065672) (lf 118761216065672)) (node (lf 1080994217999302828) (lf 1130496976098770982) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758734477) (lf 981879285827190828) (lf 13758734477) (lf 13758734477)) (node (lf 3288703013) (lf 8412724198492798189612) (lf 3288703013) (lf 3288703013)) (node (lf 12396716465226540220432) (lf 1035953265735155812) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 138003206307928) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235091) (lf 1116994970222805003) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 1117012562409111604) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486494232) (lf 1103475376589717516) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3260681) (lf 828753600028393480) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 7822194189957278826520) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 1116992771602710582) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 972891881070067792) (lf 2483200005)) (node (lf 125905692565637) (lf 94565113954348) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532354) (lf 1008922873220038740) (lf 113263389532354) (lf 113263389532354)) (node (lf 131957436235982) (lf 137999850209318) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302663) (lf 94567060717612) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1117024657037197418) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1130534361105285182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10671562903) (lf 1117009264881107028) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 126452293746740) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 1103500665357533196) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7674512144379207122956) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 83569997676568) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9150539925943575281722) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1130511268944838682) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 882806692772347936) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 8043618180232095678508) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 8412724223781565628506) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303419363537) (lf 1130522265135022122) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436088337) (lf 126450682724363) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497452) (lf 918836583665713204) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972369429) (lf 1103473177297993736) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 1103500669249847366) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421438472) (lf 123152416636939) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 102816351084699) (lf 9150503894947532996662) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 138001058529300) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 101164465848332) (lf 3277083) (lf 3277083))) (node (node (lf 1564831) (lf 8855274908481676066840) (lf 1564831) (lf 1564831)) (node (lf 14295801989) (lf 9150611983537613340730) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 1103490771094913056) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293521) (lf 101166210220070) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 8781505956480817807402) (lf 155655)) (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 8855419052257054507084) (lf 13356277897) (lf 13356277897)) (node (lf 61030076604459) (lf 1103489671851704356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 83571944275992) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 8486457131592242069548) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 8855464099248444571744) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 16845176880) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 100064014286859) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 1008922871206674484) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 1103512759717183496) (lf 1728663) (lf 1728663)) (node (lf 3260675) (lf 138003205652568) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161560200) (lf 131948912394251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911309487) (lf 8855464076158700388406) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101272225) (lf 1130494776001740822) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 1071957876316946452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3342697) (lf 936853188446388286) (lf 1335443)) (node (lf 55528894275619) (lf 1116976278525526040) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 138001058676774) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385041) (lf 1008900880973791243) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 9150593961442522431532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 1080989262411546724) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 1103489673596534846) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 112157300195339) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 123152416636980) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 134702523580428) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 10805797005) (lf 8486276976612030644248) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 8412634134196832010298) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1103512760656707606) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 1071939182069088278) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1071975470918910040) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 6863008545114027376684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 138000118186026) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 102258474123275) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 1103458883646619656) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 1103496271069052996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 1008926169741606923) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 1117024657037197364) (lf 1515673) (lf 1515673)) (node (lf 190221619118106) (lf 1130534357749841932) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211543) (lf 8781343810401557757964) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 7822239225953552613400) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 8855419042361449857082) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074083391570215076) (lf 1130517866014703642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 891800694129475616) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 837764095804915756) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854109071898132676) (lf 8486529214475047567450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153054011731837136) (lf 1130534359763107882) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940557) (lf 131948911951879) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660481040) (lf 1026922976333217844) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1531272257522515988) (lf 134699301601288) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 210015244697710) (lf 1130534361642156102) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 119307280507029) (lf 123153758814219) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126002723126591642) (lf 8486457137089800208438) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810637) (lf 1103490770289606676) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 1297054836638023696) (lf 8265060162915189489688) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 125907840311429) (lf 9150620990736868098106) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1130517866417356832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 909828290939273254) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 114361557975088) (lf 548875)) (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 14564335813) (lf 8855446073854818779212) (lf 14564335813) (lf 14564335813)) (node (lf 1630361895557480490) (lf 1130514568150859812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887797121270329483274) (lf 83571944439832) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102266259726498) (lf 954857687458938924) (lf 102266259726498) (lf 102266259726498)) (node (lf 16040714439) (lf 8855473106447699329120) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 134703329247300) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 1026922978682372154) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638307680279) (lf 1080980466318344244) (lf 34638307680279) (lf 34638307680279)) (node (lf 2023575) (lf 1103464381473275916) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 1117024657037197319) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17248542905) (lf 8855473083357955145782) (lf 17248542905) (lf 17248542905)) (node (lf 123709622460577) (lf 138001058545686) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211569) (lf 7674755343157132083220) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3457387) (lf 972885284000301124) (lf 1089541)) (node (lf 10773132750418740527108) (lf 819749693805723692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 8855419056655101018196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 1103490771497566246) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 94567060553772) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 8855464070661142249516) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948557) (lf 1080989263351119972) (lf 16174948557) (lf 16174948557)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 112158642372619) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 1103489670241091596) (lf 2040025) (lf 2040025)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 774702707247513624) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 9150503897146556252218) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264549) (lf 1130494776270176282) (lf 57731139264549) (lf 57731139264549)) (node (lf 3350935) (lf 7674611231267590848538) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 8781560015069509140550) (lf 11074117765)) (node (lf 12282290339) (lf 8264961094718503436332) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 1130507971483648042) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 116553870114827) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 981884780365135924) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1103464381204840456) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 134703328591940) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768329) (lf 1080983764853276683) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341803) (lf 7822257256844736544822) (lf 4228341803) (lf 4228341803)) (node (lf 14698569931) (lf 1130491477332590612) (lf 14698569931) (lf 14698569931)) (node (lf 3326231) (lf 738667311682322444) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 9150404799263056248856) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 8486511182484352008250) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 1103472079396962336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375437) (lf 765702103586127908) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12349374600) (lf 7822338316140471222316) (lf 12349374600) (lf 12349374600)) (node (lf 8707854109071898083468) (lf 1026940570264436826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 138001460478000) (lf 974931) (lf 974931))) (node (node (lf 936836693155217544) (lf 136347495333899) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959873587) (lf 1116994970222805044) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1103486371437723656) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018097) (lf 1130522267282505802) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307280507017) (lf 1080989263955099748) (lf 119307280507017) (lf 119307280507017)) (node (lf 173726729928748) (lf 8412697182392592056374) (lf 173726729928748) (lf 173726729928748)) (node (lf 1843359) (lf 1130517865612050452) (lf 1843359) (lf 1843359)) (node (lf 3162407) (lf 828752501322055700) (lf 3162407) (lf 3162407))) (node (node (lf 1297089471455625232) (lf 8855355973274968883224) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1468216364241534982) (lf 102263037968442) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1071983720075411622) (lf 1103512761327796256) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277145) (lf 1071957877524906022) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 108858631045168) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8855464059666025971736) (lf 11476983971) (lf 11476983971)) (node (lf 118761216065732) (lf 8855464088253328293964) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175177901) (lf 134701181108260) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 981879283881033772) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1117015860944126048) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 138002266783818) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 102263641948218) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 1026940568519524404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 1103472078054785036) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 5903633718300100444168) (lf 3383707) (lf 3383707))) (node (node (lf 12550660251) (lf 774702702281457688) (lf 12550660251) (lf 12550660251)) (node (lf 17181425848) (lf 1116992771199942710) (lf 17181425848) (lf 17181425848)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 7969714098252183502870) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 108864000032838) (lf 4630585349)) (node (lf 125905692565667) (lf 981879282806980652) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 1130517866820010022) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 1080958476085461003) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 126452293779558) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 1130522266477199422) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 1035944471588290644) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 125352782102580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1103492968776024076) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 120957017735316) (lf 981868287690702872) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 8412670162993851039802) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 137999044444186) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227973) (lf 891813891624452122) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 972891875701358672) (lf 13221798021)) (node (lf 15503646887) (lf 9150404810258172526636) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920055308) (lf 116556689129556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138928) (lf 1130514568553513002) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731785) (lf 123151745187851) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 100062672109620) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1103469878763061256) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 1103492972668338246) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233365) (lf 1026943869403299936) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 837769593363054646) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 1130496974890811412) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 855760899175481356) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 8264979098121896673304) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 1008908579568877626) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 137999447097376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 972878685588357156) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122437) (lf 774702707851493400) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 8486421102795223040044) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 138001997414448) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 1130512367248523272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105585) (lf 1130534361910591562) (lf 2105585) (lf 2105585))) (node (node (lf 119307817394325) (lf 125352782102539) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216672815) (lf 8412724203990356328502) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1103512760522489876) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 765693303735009300) (lf 3309863) (lf 3309863))) (node (node (lf 10805780625) (lf 8412670144302153367576) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 1103475378200330276) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391835) (lf 8781587019075087368230) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 972878685991010346) (lf 155653)) (node (lf 1843361) (lf 954846692342661144) (lf 1843361) (lf 1843361)) (node (lf 15503777987) (lf 954875279644983372) (lf 15503777987) (lf 15503777987)) (node (lf 1621361843598311524) (lf 138001058660388) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 8043735273822407524396) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1080983765792981082) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 134704670638128) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1080963975187660854) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 1117004865827602484) (lf 3557187621) (lf 3557187621)) (node (lf 2023641) (lf 1103500665089097736) (lf 2023641) (lf 2023641)) (node (lf 3219847) (lf 1103512764549021776) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 1117019159478976523) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 1008906380545622070) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401054597152) (lf 1103472078725873686) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 936849887495585812) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3211625) (lf 118754235842608) (lf 1204359)) (node (lf 8338730055520019054755) (lf 9150620972045170425880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118761216049288) (lf 1035940072937799756) (lf 118761216049288) (lf 118761216049288)) (node (lf 1957999) (lf 134701314867238) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 981879282806915083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 8486511174787770613804) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 8855473108646722584676) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 16443179112) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 102263037575179) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 119855223881780) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297240) (lf 1130496974353940492) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3293449) (lf 972878683709308936) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 8043555118842196099096) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 7822338323837052616762) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130522263792844822) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 972878684648833046) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 114361558171728) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1080958476085526572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593524939) (lf 8486529211176512684116) (lf 119860593524939) (lf 119860593524939)) (node (lf 131957436235950) (lf 1103512761730449446) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433735) (lf 94566456066059) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 94566456573996) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 131949851967594) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 1103490773510832196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282175639) (lf 1117009263874179083) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 131948912394292) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 134699570495500) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 7969660049559096819724) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 1080947480969248792) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 954865384040333370) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820260036) (lf 1130512368456482842) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 891813892027105312) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 8264979109117012951084) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 8486511200076538052698) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011731837136) (lf 134701583761450) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5436219409) (lf 7113965575) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 954865381221548084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 134703462809670) (lf 2007261) (lf 2007261))) (node (node (lf 88520954929301) (lf 1117015861950873696) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078634) (lf 918834387998048310) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843421) (lf 1103486372243030036) (lf 1843421) (lf 1843421)) (node (lf 3293467) (lf 1071957875780075532) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 9150422813661565763608) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1026922978078392378) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 1103492970118201376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 855785095410728998) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3490145) (lf 104465953177648) (lf 286727)) (node (lf 2617548835) (lf 8412724187497681911832) (lf 2617548835) (lf 2617548835)) (node (lf 14564335815) (lf 9150566957436944203852) (lf 14564335815) (lf 14564335815)) (node (lf 1630363545429098570) (lf 1103490771363348516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887652990688889487364) (lf 1080947482513244184) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95669055742114) (lf 954857686116761644) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695947) (lf 9150612004428334268512) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 134706147213360) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 954865384644313146) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1026937269984591924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14161600663) (lf 1130534357481406472) (lf 14161600663) (lf 14161600663)) (node (lf 3285391) (lf 1103512765085892696) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 136348502524010) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 9150611981338590085174) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101206689) (lf 1130496975025029142) (lf 15101206689) (lf 15101206689)) (node (lf 3506477) (lf 882786897804951572) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1071961177267748926) (lf 1597587)) (node (lf 55528894341157) (lf 9150666008041444212760) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1117004866230616140) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 1103486373450989606) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1008900882987483180) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 1117018059967381604) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 1130511271360757822) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 1080976068271767563) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1080987063388209204) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 138001058463756) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 5682263784414951669772) (lf 3244301) (lf 3244301))) (node (node (lf 14832378011) (lf 774702705905336344) (lf 14832378011) (lf 14832378011)) (node (lf 13624713411) (lf 8486421110491804434490) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (node (lf 3309885) (lf 6125039693076896153626) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 130854232637544) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 7527091331768779194412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1026937271729553492) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 134702523826218) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 112159246352436) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 837769590141796404) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 1130480481410842632) (lf 6107586579) (lf 6107586579)) (node (lf 9445854497302812229816) (lf 1130517868833275972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143619768341) (lf 1026940568519524363) (lf 18143619768341) (lf 18143619768341)) (node (lf 2039993) (lf 131949851967540) (lf 2039993) (lf 2039993)) (node (lf 1558295504352788506) (lf 1103464382010146836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 7231844329804901122060) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 8264961083723387158552) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565910645915652) (lf 9150566947541339553850) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820014244) (lf 1130522264061280282) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 1071944679627227168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 12349391012) (lf 8855274919476792344620) (lf 12349391012) (lf 12349391012)) (node (lf 8117504253868195217548) (lf 1026940568922259546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140753663541456) (lf 16443179056) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10805715081) (lf 131950455947316) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1035930175722176564) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 137997836484616) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 1103496271471706186) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954929289) (lf 1035953267681312868) (lf 88520954929289) (lf 88520954929289)) (node (lf 483381) (lf 8855392018564662329398) (lf 483381) (lf 483381)) (node (lf 1843419) (lf 1130512368053829652) (lf 1843419) (lf 1843419)) (node (lf 3277089) (lf 7969714097152671875092) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884619280) (lf 8412634115505134338072) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182341) (lf 1035930177333149754) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 1103500666699710496) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 936849888703545382) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 118759604551728) (lf 286739)) (node (lf 11476967587) (lf 1008889887871205400) (lf 11476967587) (lf 11476967587)) (node (lf 14027366537) (lf 9150593979034708475980) (lf 14027366537) (lf 14027366537)) (node (lf 13355938164155175485482) (lf 1103496268921569316) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9887797121270128132100) (lf 94561490010123) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9150621011627589025888) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 134703463465030) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 1026922976333217803) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 1117009263874179124) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004269683425430) (lf 1130485979237498892) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3482023) (lf 7231754255613330292744) (lf 3482023) (lf 3482023))) (node (node (lf 10404369013426501148682) (lf 1117024658043895920) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17248542881) (lf 9150620988537844842550) (lf 17248542881) (lf 17248542881)) (node (lf 141302345375905) (lf 1130507970141470742) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 1071938082557460500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3506539) (lf 1071964475802632260) (lf 872488965)) (node (lf 10773348923200854310916) (lf 837764092583641132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 9150566961834990714964) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 1130512369261789222) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 94565113888779) (lf 647199) (lf 647199)) (node (lf 129753983303844) (lf 9150611975841031946284) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027432081) (lf 1117018060370149476) (lf 14027432081) (lf 14027432081)) (node (lf 2040055) (lf 1103496270666399806) (lf 2040055) (lf 2040055))) (node (node (lf 30238650343447) (lf 1008922873824018516) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 125351439925300) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777817) (lf 1130511268005314572) (lf 1777817) (lf 1777817)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 837753097467363352) (lf 14832378005) (lf 14832378005)) (node (lf 14161633475) (lf 918836587021303866) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103475377529241626) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 891797393312710682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 7969930299621600002122) (lf 13221601413)) (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104516) (lf 1035944470984310868) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 1130511270018580522) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 119855827861556) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1008906378532012084) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1130485978969063432) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 138001863475268) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233367) (lf 1117012562409111559) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228341787) (lf 8043618185729653817398) (lf 4228341787) (lf 4228341787)) (node (lf 14698504347) (lf 1103472078591655956) (lf 14698504347) (lf 14698504347)) (node (lf 3375385) (lf 828753600296828940) (lf 3375385) (lf 3375385))) (node (node (lf 12819112095) (lf 7527109335172172431384) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1008908578226700346) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 855774093315014692) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 8043699245025388494892) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1035947768177016922) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 134703328297008) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 8456142855) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 102263037575220) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 1130507969201946632) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018081) (lf 134703731245130) (lf 17249018081) (lf 17249018081))) (node (node (lf 119309428007063) (lf 1080989262411497483) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 8855419040162426601526) (lf 1564735) (lf 1564735)) (node (lf 1794255) (lf 1103500665894404116) (lf 1794255) (lf 1794255)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559))) (node (node (lf 10805829785) (lf 9150503878454858579992) (lf 10805829785) (lf 10805829785)) (node (lf 12027736546106338197510) (lf 9150666026733141884986) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108012517094375590) (lf 1130534359092019232) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293529) (lf 7453376409769309945894) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1071965570347876400) (lf 1106053)) (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 972891882010476680) (lf 9150611993433217990732) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906676941) (lf 137999715991588) (lf 15906676941) (lf 15906676941))) (node (node (lf 11610988677) (lf 954857688062918700) (lf 11610988677) (lf 11610988677)) (node (lf 3020251173) (lf 8855419034664868462636) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 123153758896224) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 134704134553680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 102261695397899) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 1035947767908483124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 1130493675819008012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 675614714117668872) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 6715389545532692463640) (lf 12550627475) (lf 12550627475)) (node (lf 140750240546976) (lf 100064014712886) (lf 140750240546976) (lf 140750240546976)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1071965575314260038) (lf 1409392645)) (node (lf 11611185285) (lf 1008900880973856812) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 1008922871877861460) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 1103500667102363686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 1116987274648551468) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 16174948497) (lf 9150666050922397696102) (lf 16174948497) (lf 16174948497)) (node (lf 2023607) (lf 134702925938750) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856673923078) (lf 1035944469373550603) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 126450951569460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 1130514566540247052) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735308) (lf 1008889885857579032) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734412128323) (lf 8486457139288823463994) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603336999258325028) (lf 138001058578458) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260741) (lf 936849887898239002) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8781623070961850581072) (lf 1105927)) (node (lf 127005875298467) (lf 819749698637578284) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 9150666041026793046100) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792661942320) (lf 1103496269324222506) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 125353386082356) (lf 3288473609) (lf 3288473609)) (node (lf 1071961176664260774) (lf 1080963973643681844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569923) (lf 1130491476527284232) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1130514570432561222) (lf 2105589) (lf 2105589))) (node (node (lf 48929945329673) (lf 1026943867054456843) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276715) (lf 8855274924974350483510) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 134700106907668) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 972854491231944716) (lf 3162395) (lf 3162395))) (node (node (lf 1302683) (lf 8412553050711841521688) (lf 1302683) (lf 1302683)) (node (lf 15369609413) (lf 8486529196882861523002) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 134702523744288) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 101166076461092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10268844169) (lf 83571943833624) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 918828889097732140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1080983764853407834) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 134703730999344) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1026932871938015284) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1103492968507588616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 1103500669920936016) (lf 2105569) (lf 2105569))) (node (node (lf 101715094446217) (lf 126450951569419) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672799) (lf 8486511180285328752694) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 1130534358286712852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 828755799856988180) (lf 3326247) (lf 3326247))) (node (node (lf 1319065) (lf 8486457120597125791768) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 8412670172889455689804) (lf 1630403) (lf 1630403)) (node (lf 66527500755045) (lf 1130496975964553252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 936842186350526506) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 101166479114282) (lf 286725)) (node (lf 15100813465) (lf 8412697165899917639704) (lf 15100813465) (lf 15100813465)) (node (lf 14027382981) (lf 8412697194487219961932) (lf 14027382981) (lf 14027382981)) (node (lf 1621361844068098150) (lf 1103486373316771876) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 352267) (lf 1008889885857349643) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8265096202707324796972) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712335) (lf 1117012562812010586) (lf 1712335) (lf 1712335)) (node (lf 2007219) (lf 138003205521456) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 112158642372660) (lf 3557187605) (lf 3557187605)) (node (lf 1777815) (lf 134699302060040) (lf 1777815) (lf 1777815)) (node (lf 3227907) (lf 1130534362313244752) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 126452897923174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292335) (lf 8486529194683838267446) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 1130493676490096662) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 972878684514615316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3228009) (lf 1071975465952673840) (lf 1335431)) (node (lf 1351717) (lf 1035911485635477528) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1117004865827848268) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 137999849750566) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139271) (lf 1008900880973791239) (lf 139271) (lf 139271)) (node (lf 3288702989) (lf 1008900881645305900) (lf 3288702989) (lf 3288702989)) (node (lf 12396716473473078771728) (lf 9150621013826612281444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 134706147819630) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 1026932871938015243) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 1026943867054456884) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 134699570036748) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 101164197412872) (lf 3326217) (lf 3326217))) (node (node (lf 981886983952621714) (lf 8264916047727113371672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 134700241584150) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 101165136936982) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 1071971072872398928) (lf 4630814725)) (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 1026937270387376212) (lf 119860459299010) (lf 119860459299010)) (node (lf 1080995317645164718) (lf 1130534359494672422) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 100064618266676) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 136347898544234) (lf 5704933443) (lf 5704933443)) (node (lf 206716307046488) (lf 1130512371275055172) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12282159251) (lf 116556688949255) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 136347495776308) (lf 12416639129) (lf 12416639129)) (node (lf 190221619183690) (lf 137998105378828) (lf 190221619183690) (lf 190221619183690)) (node (lf 3277077) (lf 666609717644263436) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 1116976278525083672) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 8412697184591615311930) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 1103492969715548186) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 936849888300892192) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 8412553061706957799468) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663541484) (lf 138000118644778) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940489) (lf 9060565044) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 981886979388424244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1103475376321282056) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 138001997692998) (lf 1941725) (lf 1941725))) (node (node (lf 84122774184073) (lf 1117015860944044043) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 8265096208204882935862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 675621311187435540) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 837753102030815256) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 1035930175990972474) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 1130514567882424352) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 882806693175001126) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 107764488110128) (lf 155659)) (node (lf 2885984291) (lf 8486511163792654336024) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 981896877409255500) (lf 14027382921) (lf 14027382921)) (node (lf 1630363545429098538) (lf 1130512369127571492) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887797105876965343236) (lf 1116976279532273688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102266259734699) (lf 8855392013067104190508) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714443) (lf 1026943868799320160) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 138004682096688) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1035944469373550644) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 1103463281961631756) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 1130534362850115672) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 136347495776267) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 1026920779055136822) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17248821409) (lf 134700241125398) (lf 17248821409) (lf 17248821409)) (node (lf 3522861) (lf 8781532965983954173972) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3391851) (lf 891820490707484740) (lf 1597603)) (node (lf 55528357404677) (lf 1080947481909264408) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979607107) (lf 8412697198885266473044) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 1130507971215212582) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 1035922479140667403) (lf 253963) (lf 253963)) (node (lf 130303739125901) (lf 8486529189186280128556) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948559) (lf 125352782151780) (lf 16174948559) (lf 16174948559)) (node (lf 8523800631) (lf 1103490773108179006) (lf 8523800631) (lf 8523800631))) (node (node (lf 954846693886673028) (lf 1117004865827602443) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1117015860944044084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 1103486371706159116) (lf 1843417) (lf 1843417)) (node (lf 3260685) (lf 5903624713299868942348) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 8855211858086892765208) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 918836585679126586) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1130491477735243802) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 8781587032269226901566) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7822239236948668891180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1035944469642133588) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 138001058709546) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318982) (lf 112155286732811) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 918834384642424884) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1103463281693196296) (lf 1745107) (lf 1745107)) (node (lf 1121531563521802424) (lf 1103500669115629636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 1035947767908483083) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 136347898544180) (lf 16711622809) (lf 16711622809)) (node (lf 1558295504352788506) (lf 1130485979774369812) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 7010501415318493364236) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 8412535036313332006936) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 981886981804605498) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 137999044902938) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 828753601907441700) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 11141415048) (lf 9150422824656682041388) (lf 11141415048) (lf 11141415048)) (node (lf 8707854109071898132620) (lf 8855464095949909688410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753663525072) (lf 16845832240) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 14026940553) (lf 131948911951883) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 102261695397940) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 134702523547656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 210015244697662) (lf 1130517869235929162) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 101715631349911) (lf 1035953265466703883) (lf 101715631349911) (lf 101715631349911)) (node (lf 483373) (lf 9150539923744552026166) (lf 483373) (lf 483373)) (node (lf 15101288655) (lf 1130514567077117972) (lf 15101288655) (lf 15101288655)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455674384) (lf 8486421091800106762264) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412670172895966150788) (lf 1080966172667363386) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 134700912672800) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 972878685722574886) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 12348882992) (lf 548883)) (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 1008918475173527628) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 1103500666968145956) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 819749699241558060) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1035951068054077536) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 138001998348358) (lf 1859795) (lf 1859795))) (node (node (lf 46730922074117) (lf 1035930177937129530) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437260579116744491030) (lf 116556688949300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 1103466580496564236) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 666607514862911496) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426299748362) (lf 1117024657037197323) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17248493729) (lf 1035927978309894198) (lf 17248493729) (lf 17248493729)) (node (lf 9445746396616225063072) (lf 1103489670912180246) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260721) (lf 6125012669280108625942) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 909835988728627270) (lf 1409359877)) (node (lf 11611185315) (lf 918828887084269612) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 981901275455766612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1130514568285077542) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 1080958476085460999) (lf 647215) (lf 647215)) (node (lf 129753983303820) (lf 1026915281496997932) (lf 129753983303820) (lf 129753983303820)) (node (lf 132505178579089) (lf 1080990361923174502) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130743) (lf 1130517868430622782) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 1008922871206674443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1080989262411497524) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711884953) (lf 1103490769752735756) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 666609713886167052) (lf 3211535) (lf 3211535))) (node (node (lf 14832377997) (lf 918817891967991832) (lf 14832377997) (lf 14832377997)) (node (lf 15235375299) (lf 8043735281518988918842) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 1130496975293464602) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178821) (lf 84669375053850) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 8781587038866296668234) (lf 11074183301)) (node (lf 12282355879) (lf 819749697295401004) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104460) (lf 1080980466318524500) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 1103490771766001706) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1026920777309929524) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 1103466580228128776) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 1103512763743715396) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 1117012562409111563) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959775259) (lf 8264979114614571089974) (lf 3959775259) (lf 3959775259)) (node (lf 9224362949183415074970) (lf 1103473178103300116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 7969759128750899150860) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 7822257240352062128152) (lf 1319071) (lf 1319071)) (node (lf 125907840311491) (lf 8855446063959214129210) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808365607) (lf 1130496975696117792) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 972867685371478052) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1188963496369373188) (lf 9060122635) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831877675) (lf 8265060173910305767468) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 8855473103149164445786) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 138001863180336) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 9060728884) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 954875276826345524) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406084) (lf 1103489669972656136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105593) (lf 138002266128458) (lf 2105593) (lf 2105593))) (node (node (lf 88520954912905) (lf 1117018060974129252) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 9150566945342316298294) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794207) (lf 134700107366420) (lf 1794207) (lf 1794207)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943))) (node (node (lf 1319071) (lf 918817895323631640) (lf 1319071) (lf 1319071)) (node (lf 1468229558381068294) (lf 1080966173606936634) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1108016365720617126) (lf 1103473179177041956) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342681) (lf 909818391173873702) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 972888576092618800) (lf 1204357)) (node (lf 15235080355) (lf 1026904286380720152) (lf 15235080355) (lf 15235080355)) (node (lf 114362498449544) (lf 1026932873683042380) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906676909) (lf 1103512761596231716) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758472325) (lf 954857684640038923) (lf 13758472325) (lf 13758472325)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 9150666047623862812768) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 138002669437008) (lf 2040053) (lf 2040053))) (node (node (lf 10182981044251920580612) (lf 1080966172666970123) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503480342) (lf 119853881704500) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769369) (lf 1103473177566429196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 7969669054559328321544) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 6862963498122637312024) (lf 14698111123) (lf 14698111123)) (node (lf 17181425824) (lf 9150666024534118629430) (lf 17181425824) (lf 17181425824)) (node (lf 6778806339) (lf 1103496267982045206) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 882806692101259286) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 936859785516154954) (lf 2483134469)) (node (lf 15369347237) (lf 1026915279751774252) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300482) (lf 8855446078252865290324) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192058063) (lf 1130522264866586662) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1035922480751755308) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 1080990362862747750) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 138001460822078) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 116555346771979) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1080990361923141684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1103496267310956556) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 7305577262904345001996) (lf 3326223) (lf 3326223))) (node (node (lf 120956615032972) (lf 1026904284635496472) (lf 120956615032972) (lf 120956615032972)) (node (lf 55530505150531) (lf 954865382698156090) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727093284) (lf 1103486372645683226) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342661) (lf 828753601639006240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 3473785) (lf 1071975465952804952) (lf 73735)) (node (lf 127005875364007) (lf 7527109346167288709164) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 1080980467258097748) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792259289136) (lf 1130517867088445482) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957257) (lf 125351036878859) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 1116992771199516724) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1103472077786349576) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1103496271203270726) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233353) (lf 1035951068658057312) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276699) (lf 918834386655871030) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 137998641790996) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 76972793659404) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 8486340027006813945880) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 1026922976736215098) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798886) (lf 1130507970812559392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 1071957877390688292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187977) (lf 819738704125280280) (lf 1187977) (lf 1187977)) (node (lf 90068884478223274941366282) (lf 8855355984270085161004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 138002265882672) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1035940071326974004) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 1130514566271811592) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 1130522267685158992) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007061) (lf 1080990363466727526) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732412989545260630046) (lf 1008906379203444790) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556769360) (lf 1130488178931875862) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162411) (lf 101165002260500) (lf 3162411) (lf 3162411))) (node (node (lf 15100813465) (lf 954846691000483864) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 954875278302806092) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 134701180649508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 972870983906361386) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p40890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc859827f0c1636728b3c085010e36da702c0e501ba340a1ebc21300a61b6434a86930d221a0405281b3021e091485283d70b89364e16b8ea900d61c3436c86d70daa1a5434982b522ce078c1c78327066645941d080cf035606cc0878e051c9e364c7378dbd0592072c8b951758c6a29028b9c08508ea1a4c3488061223a039406e8e9f19e201242418485014a429423383b8a2e336ec0e58d90a2df36dc0e58d8c9c0b39bc70282971c9d45b64328748a2d701c48b4c0b92233446438e4763907a1d8a8b3c2d70daa094c88151658dae03a41d04ea98daa4592386c6d90daa1c34754809b05ae0ad48b2c21b0525026e7548e211c8e0834031870d052a1b6436a809b015202cc0e18e8f056a0b4c1c7830f22c5449685782e081373a3c7548e470e1a0a5436c86d5056a0b4c149802b229e3744042809b22be0384892409b8daa0b4c1498027013611d40f180cea2bf0afc8abc06322393aa60f18ea8a29b0a54170513da27a1dca8a3c1cb026d442e3c882e09d5344948858ea91a19442e8af82d71c8e0314747914d22ae1c3474782ad1cd6084415e830f228e442a754c2691d51458e17090af049145864328772a2bf079436b915d8daa0e3c8adc34107414566433875ea2af1c34890c6d90daa0adc15c82d32221026e38686d90daa02fc04d82b70572444610a829281371c34747911101820a5436b86d3013603ac07480e7088a3c1c6fa83a11a1a3bec890832700be022472382bf222d455643287c0a2a7064c05c91518ebe452643387368e1b1c3475451438ece07b2386c70d00ce031468683911bea4524747470d87223a3c8958e6b0e1a0a5c71091431bea09a4686914983c61b541c78329064e36b472381532291453e0ed910ca2871c348958e6b01920b5c7238e8f052e38848a183911bea45341348d0ca29b45240a5815902a635f46d6914b81fa05228a4c0e12242018c0f5876b0e121c8403c5143a25639ac3868e8f052e388414d8d4b05ae391c10882bb061e0ca46d682691a1a451c6fa81ab0366450a8a3c06304921dcc380871d01ba44848a38153000a01c28a3c06302a604dc12491458e9e20f43bc51439ba203ec0e580631afa09a4686814f006e03748a0c13700e244fe3a4913d90ca1c7289dc8670e8544de436884c8e1b44ac3868e6aa24f038488e470da26e078c89386d3010e44ec06682bb05ae391c74780630e1944ee04391270daa0e3c18783331c8e018c10882c504921dcc38087911d1e0b8406880691d1e445c06b80dd1e0e352c6868049019e12ac052513988be111289bcdad00c2078c89386d3226e033415d82d31d1e39ac043870ca26f078c36a838f06823aa289ac75104220924899c70f0ef544c6437882f90d220ba897c77b01721c3c39e512d8daa1b4c88f512b8daa44a6169828ea24f4484892cdf507223aa2890c1c30daa1b4c0e281c72241448e1088248a217442c6d651219b5a374488fc105034d1c363868df5222e422c783511d85c202e488dc7912233219439a51178da6039417087910e021cd405c847708f2444a386c6d301c20b843cb870d0eda15e42bd81eea22b1b5488151139dd642cc77d51118daa212605e80bf071d1c5638a8848a21f1a9c3769069a0d21b02886c6d50da6069a836c6a720d9442e1948ea8a2131a9c883c5170d8944160668578a207078c1c747ab8d460f6c2b384f68e331c643d55101843a087c34e50cb8ad6432a87fc4eb0e2f1fbc362871710c143f6876871b8e3621aa87dc6a70ddd43e642c879f90d21e7a87bc4bd019d1c6e38d88570d891b3635b869f0dee0d1436650f58d3e1bcc36450f38d4e1b12878c219006143be3f584eaa1db1abc37747a790da1e9a875c57f21d31fa44348806a1cf04a40dd50e58d46133c2968569025213e2871c4050771438635a90df8a661bdc86b485190a219f23f5c85d0fd54376086810b0d391d6638b8758a1b71f9c3fcc86d0ff143663fc886d10ad435e34f86c8a1ab08142cb50d38cfa1ff442e8850a1a31b541b3836905fe0a32867c02b005a16ba04cc56b0132080c0de50cd84460b5414650cb840202640de50c98d221a0c84150c785a60a2a862c2d10519430e26284cd0792006c3db88650dfd4306375865910d621b442150bf8afe42f642d885d101142ee35085c50dce13da10bc217042a0daa85cc36706d6085485bc2d3051942d62888509021d427e23c8657213d423e1d9908ea167122c1d984489833306460dcc1b0bf618046114c1b985617f46104c19983a306c2ff8c188003001c00082bf049642c617290af8ee642b6432879086d71b541b550ab8f8e42a641e874ea14f075c2bc50a5818e00c210cc21704321a72851c48d0891428624a80cea13f002400083f32126128a368c6f70da1129623b84a4a13b150c845509b8ac611ca84cc53f0da1425e34f86d0a12b1b545f950938f82424643287dca11f122c220508d8dae1b6c2cb45918b2a16443745087875a421a845c1d70b1a42262438578a10f11742418440a10b1aac28f86c4a10715ac374508185aa0a3a83fc21b051541f62158610a0f71b0c2dc907990b2204e4348812a0ef158c374507588561532839c5eb20c141c6081810d037541be25684bb019d41b6361906b8dda41a642b906790da21aa832c6ab0d89418e26984d50061418610d82d104c1) (q (ReplayFast.packedGroup 6 0x44b441d870d014e45dc8b391c1239a38148dd51cd8e1e39de2418e768e1f0b0c36991cb0e1e038406e8cdd19fe42743058c74a39711fc2408edc8e1f46dc36a86d30e1e38d46e28edd233a182c3bb8be718ea4726384818f23851c3e8e4919d0ef638643878cff0f92463a8e4c6d50da636cc71b860b07522f9c63a83f5031e1c4e3e580b90e261cfa70cc7730ef61c04387871d0f9238628e0c3d722ee46dc34486910bf2077c896870d10760b0c7118e5919d2120406e91c101d647240668e771cb60ea41fa87c10f921c04387871d0ef601d4003824aa393077c03491c7890e033a8e2c70923871ce405c51c18db21b5c335908ca2ef077c36a82d3051e0e3c156832904d5423670282c30daa1b4c8b38db71cb2397c67484810caa31dc5f4818f1e1702e439a87390e021c2438e87c51c3345dc03a40a787ae46dc34486910bf2077c896870d10760b0c36c86d70daa1b4c0738081014e3b5470c866b1e16260465b8c7717d232fc31b908d082e46bc1698db71cb239540c783a501720fd439c91b990aa1f128dac2d31c9d46be0ef912d0daa0e3c18782e90f221c0439a8773017209348da508d8daa42341368e4f05a60ab4147508d83be1b54369832907220e3c84691049e1746dc16186551dc212048d74e198102077c41d83d70e1a1b6436b86d5082a10643338e190ca6399c169828f071e0ab4768c32904d9386634486d70d021b2436d869309ee1b6434885c50daa288c6528c51197a14747318f0b1da20b4c14785b5055a386276ad1b70d121a442fc82c30db61b6436b86930d0246ec20a84190cce13dc3648ed50ca6288c8dc8c51197a1e4428e87011c7e1dcc8ce4ed5a36e3b9c76a8e4309020e948dfd19d07ea46f63bd88030f9146ee8db86890d2217e436c86d70cd646ca8dcc6d5196e2fa413b82e4a36f018c0328e34a367021c16186d50da646cc23d8655196e31dc5f4827705ca1e4438087350ee602e48ce91b5831e36ca8d9ce3b1dc2467424091b6814f039c1eb86890d2217e4386883b0586029c05680e101ca46cc8da8e3b1dc246748dbc77b0e1e1f241fc51b58db21b5c36984872116199c73b8df11bce194c3058cb6a367077c03486d3235e121c84580cf05a6375a8d7c1df00d21b5472f8e3b1dc20b4c1c780cf061e12341268eef0ef60ea438787c907e946a612591a184160a4a8cec2110495463e1d483f49bb7376c8458e82a2e3112c0524e778da644e241dd171107633b406d919c90770f5c386918f03c646cc8b880d11cde01247138e4b0422468416680630db21b5c36a86910d121a0413486670be23a2c70085c7056a174c052824b0eee1c2441d8e771d06194455d863d234b09dc5f44e7788ce117c73b8e7f0b6a182c65151998dae0e828b8c70d23420f5c71382cd00c61b548b880c90386076c6dd808501721ce438487771d16174c125820b04220a4c7255171a31e0f5c713870d235e46cc725919922e246928ccc211059a018c8cc824b0bb6144473d5199a3420b3403186d30eee1dec384870f0e721f2405c91a91bb6422c8cc8e82a3671b54169828f055a0e3c8d8c34104d946be36a8085010e36ec725910d05a646b60158292a34b468416680630daa02e439c87090eee469c187838f05a6392c10891a4a34f018c36a82492246082c72591a385a60a4a8b8d1a922e2466e0d58ddaa31f1c348d083d71c4e0b3403186d50da64484694912b0106392c8c791a3234e466c05c838f019a46a46ed91ab840a15e28d4c1c5038e36ec8968d90a34f084416680630e721c243bb91a58496174c74551a39a5203548cecddb072239ba8c7c3d71c4e44848958e4b042234a438691a1059a018c18782490eee1c2439c918f2337020c0e181d5017203546ed518fa3363a0c71391212256392c10882cd00c60c3c12487770e121ce469480832342463c05c80d5233a376a8d0c6d308fe12048cfce7f216639ea8cec6d32115463e369918f225a36ec0e2908b1bb5466e71391212256392c10882cd00c60c3c124918f0ef61c3c3e4919988f6018c2888e7b0bb60fe28c7c6950d1246361a0833c87af1c3436a82d707ae44848c7918d03860e3c1a0825b1cde1b5c1d086d31a5a0a6c84586d90dae19ac8c991978caa194c78151939576464c56051958caa288c517863514514636386918f07ae448489582d700d61b548c681d507220e3c1998e6f1a5a1b4c8c88475019e08242bc51938c6a2b228c6c6d707420b5c36a918ca323021c14d80d70019463e1eb912122560b5c36a8e4f231b0c9c881518b80e2001409b518981ca11ec8bc42e785ce02e28c3c08d05c24616395918390ce1e4a6c9c483019d0f5e6c982630dae0f5c8c0c1d5074145968b280b8a2ff21543a6517d8e9a45ee42a8738a2cb1cec41cd0a9026d0f5e16b91651b263aa4035870d0dae1b541c780cf07420ccc0d583d7052a20e28bcc0b90caa0b9e39e82e722e71c3c3cc483988ea1b6436b86d50da645cc05480b322de45c417087910e0220e48458491091a19ac8bc81cb1b42367432a860b17de063c63e51799b9637246e286550c1618f42e88dcea2e745cc737517780120fd28b9d16708ea00348b9848504ca38128b9c0dd0db21b5c369826504b633ec70286671a12427432985d118ed003616186d305c244743c8800d00c201943808d8d1b36) (ReplayFast.packedGroup 6 0x71c00686671c8609dc32985d117d11c06053870d10760b0c1eb86d300c61c048cc8ed1019a0b4c6f890b3089200b41d1914f0e12366c6c684810bb646fa384d1670da642cc03182c31c9e3a5c6de82110902176c0e5824b23221ddc69687091cee1ce474f8e1d81ca02e26f8c70118423a6a380c2df1842029c386883b07ae1b6436b86910d120d2c38082690cce17c46f88d9d19fe3bdc32985d322be288a6f8c2690daa1b4c85991bb1be247348908e77232e2fa41b68b3e9be31b4c85991bb222a37c41618e1d0ca61c3c13b8e669c3b32fc4c091770c6e33a46c691eb22dd1c0616f8c21014e20ec1eb870d0db21b5c34886890cce17c43808e131c3a445432985d3056a37f48bb91cc8e031a4434086d90b8e09bc8da8701222a0ad472a86530c4e399c14b91cc9cab464c14b82a51cb2349473385db01ce012465280a50b6a118472a51158daa1b4c1698293005e4452773c341071d1c06106806305861b641ad8ef71dce092c8e686530ee60ad438082d30f223b4417280e11bcd46d636990b31dee194c2e98ca50b6a3b262058ec8a2bf054c1c88de69dcf0a5414b912b1cb537c606e80d71c0a39dc66642df9842029c1eb86d50da60b7c6f88d9d22be36326f8c2df1842029c41d83d70e1a1b543698df11dce388c8afc2d305263b440179199222b11241a0910381960e3a773c6950d123b9c19e91b522293b9e36990b300c20b0c1a08391222a033416984491cb2375c01683a30902176c07081c7229e0fec3e29167238937c636a8e5b05a63b448cc834122050b7e6108df11d360f5c0538df123323b44066870d10761b4c224802d229e38ac34486910da642cc2fc86d90dae0b7c845866a85bf0b0c7738d9b0bb632dc8b882df05363452773c27505863a5c6de84810bb6072c8c88cb722e20b7c6964df1810e3084053883b07ae1c3436c86d70da61a4434483910cce17c48ec91dd23b637c40e38ef701c2457c85984811dcd34e636990b3088a34e422f8ee0a3b31b4c71b8e432166194c71a85d1196d472607080dd19b9308641d83d70e1a47248ec8c210c16478c07091e8a3c71c34610860b23c647648e4847f011220ec1eb915f038e47a61c88df0a3cf09fc885c77f0e02442a6f8c6d90dae1a4434486670be2476c6f8515f8532457a610d1e323b24724031870d08fe022441d82c3184244ac8f391e91bae071c05c87390e121ddc8f58ce904d2399c6fe85d3041a092a8f5c063038e02e439c87090eee1cd4380871d02a601c40038e670ba6092a8f4c39123b1479e89580e122df0e446eb4c21a3c647648e480630e1a11fc04480a710760b0c36c82952242308415a82691cce33a432980dd05ce071c8b781ab1bad3086890829523c64724386847f0112029c41d83d70db21b5c36a86d30d221a2416982931da200ac8a791e522be038433385f11be2194c2e98c77196e10ac0518c20a3cb071c0e58daea3c74724386847f0112029c41d83d70daa478c6c682d3051e0a4c76882950056360c8a780e11afe07148af51e38c1647728f0c78123bf460c17251dd8db21b5c34886890cce17c46d491db8ca6174c65b51d987ae029c8e9d1991da203340ea91d2a3af0a5c68e4b91973a2e643178b90a3930f5c8e48e2aa3ab00dc03851d38da646aa8e4c3d723920e446ea51c98e1a0f5c41d80a71b16018423f8089058603840e380b90e6a1c043c88e43212b194c1744ed18daa1a5434481d507220cf41c740a787ae3b44053435b9c6e176c76e40a7814e0f5c1ad91c9212a38da8c2d18501214746433872aa12b0f5c38686d3216642528e7c0e501ae38ec73b8d20a393029c288870d2377176c2e98ee6a2f71b4c6d98dc90bb642cc6e2435b83be44b405383d70e1a0d6c6d985db0a2237121adc70d014e0f5c1ad917aa35f1b4c07080e51baa422c71d517b8a22425671a85d11c850d6e386917b03be44b48b380a710760a641ad45d9a0ce20422ebc5111dc115162888d3886b7174c2eb85d90422182c16186d90da609fc3bf87010f220b8c3178ac51902425415a823f0a8a0d6c1138caf234b16e489bc67d226e20428bdc0a70e1a0f5c71185db0a223962053c511014d3b460ef86d505a60a3c149838f046e3b428b8c08700c608448ce827f0eea219c3c04df9a2f61dda65dc20507411c16031919c85bf0a5c14a8087236e0b0c36986550ca61c3c16f8277197631d48d2863101d639dc38280b9031e373a382c087236e1cdc39c87050e121f3c3bb919d1c6a38dc6fc83a90866014c8b851a5810e46dc71d8ee11b96467424091c90eed45de36a91a5196d3b563148c7a9a3318a48c94be780aa0292387c6d517da18a45f340a787ae46dc34486910bf2077c896870d10760b0c36d86d90dae1b5436980a7224244ac8b3870f1a4a388c72c80d70902346467480811daa19ac72f865518ee2fa48d791b5072206f276ac6db0db21b5c34986890d02105420c86671cce1b2473184f70ca63144511851d1979346601a8e1900ea092c38e80190e021f041fa470f83be44b405391212256459c1eb86890d2217e4386883b05861b4c8bb8d191daa1c3c2418445096646ec14d91cd9572470655f8629157546ee8db8d211a7233348ce84811c313b560408ed49a331b4c07080d7211634628bbd1bb01ca035c6a040a787ae1a2434885f903be))) (q (ReplayFast.packedGroup 6 0x2e2940cdad08fe367293fce6708fe39aa93ed23324f9498602f9260a2271b4c889527d9ca60b24761527b8896111293cc14f00e549de0a78138a4eb017c0a98138a3b3240c8ec8dd0a4e7182c21b5233858e48ca938c60b050600540c8442f858e0d6400b8019033210bc1414f0b80be3c2a937c1e5073d482e0a9920aa397472c775847d1df549b614b8e52a4d71cd405c47218e422154934c79505d1499e91c82c11ca549963c882e91cfd446e88d82e8a4c7498c16682cf1c5d498e72382cb1d85498605c925d8e6a219438e8074a25f44bc125524da4ba493292fc03900e949761ba92558dae47fa926d24d24a9496e15f80cb0192193432485cf0c9e092c92cd0af05d1495e312800ca4ab075c0f18ddea4a7002403a484f90d2213c33e524d83c64932920c05f248149461ac837ea49f30843ca524d83ca462a925d16900f149260a9924781b6491602f8078a48712c42cb5241807201c291fc15301b60afc8a0523d8b9e193291dc05f22d548e616382bd1ce5446602f9118a46f17ac326523580be00ec0395233859e39aa918d20d0dae1b6432786670bd6396473d8eb1058e0374174518b8dae0e7a8a0c05f2316200c3bd8249002a001c8a0518b80be1c943a8918a9bf337e4126522f9ce60c546c8522da2fe1d828a4c01b01724524381522b90061e1a888c6d51c02444472552299ba20d6473547bb90aa1eea913c215056d489607e91208f971ecc3e552238e6e02e28a8c359017245440c8521f8172487c25052218172129c90fd0910e69487672583591ce5486e69681eaa4330c9c1cf521780be034c0468073242b3084396521386b209f2908c08704f9483e0ae81571a9d483636a91fca417017c06d81c703d604dc904d17f0ed5481e36d910d01fe0704045912d1aa6353c0ac8d82a40b1f943d98732a4031e1c4018730a3fb086c1688292a233446403951fba3f6360c0af8cd4a3f7055c0aa8cdca1ff131428e90fea3bf42f42c051a18d4e1b0a8c4c86f0ff721a43fd485b90ba216a8b8c73d017126466e0912d1b291fa643487e8920747ec8b7890303ba44b44c88d952312377c0e380611ce61b6c36986d5034e00ac012802d01fe07049008e5322e2477c76191a108ea11fc2248eb2a3430af404380e12341477e24a86d70db2033c32480eb0cdd45c67398e53057a021c07086d3019a112475991fd05b238bc8b882110b9e09fc32187810c9e477a8fece731ca60af404380e123fa3b0a900d12d1b2a071c07080610da61b548f582930146033415d82d5088a3b0c759808923fb11fc8d0c2e70ca63afa8c4c9911ce61b4c36a81d1034e06ac01580ff1a62359c04180d7007a0234395872910ce21943c9877f23120a4c15d82d505ca3b0c32a908b1d6d462669880831ce6394c15e827f0422083c7178e0904c63a42885ce730da61b5c36a839f03a2069c0d5802b01fe34c46b3808301ae00f4046872b10ce1e4c17082bb057a0a4c7294991a25a1b4c36b86d90daa26448d0839f03a2069c0d5802b040a0adc882829293231a54344891b86820cea481d1fb22de370490291a11b760b0436b86d90736240c6db916723fa0ad46d982690422336413f80dd2215240e36b916f1b8248141cf891b1b7647ec16882d51b663744031920112060db45a4490385821b4c1bb8379120646244c85205923645bc34a868904ae480e1a08338a40337446dd86d30dae1b6436a908b1b9619ac754c65517dd246e8b791fb0dae3aa46d9891b23ff075c1cf4ea98dae3aa48fe8341073547f66e086d923420ad41318dbca3431b548fe8a6a923745bc36b839b073e0d041a6834b1b7645bc6e082c123f61b4c48d91a10ee621943c882e101ca26468458dca9237246c6dd916f1b820b048fd86d90daa0ddc18a8ac51322331c6bf814900560a4c6db82b522e208fc6e785fd195d246e6dd916f1b820b048fd86d90daa29ac48d8b5b17e20c546bf814900560a4c6db82b522e208fc6e785fd17bd468603186d5224609248d08db6a3fb2b141bb8a56a3f70dbc36a837115dd47e636b839aa3ef08141cf51f5a33a47ce2e791f185d2193c32151ef9d6611fc76151eb8daa47aa8f6c1db071d47ae148828f0056032488651e9807601d28f2c5fd20f544b60ec912ca3c700d401b8d31035e359a8eec2db0019354e0a9814f1aa606ac68851db88ce0292435c86d10d643ea3a1c74310ce1c7a8eccdb70c1637228ebc6d30dae1b648458495232719bc3245181a3020e3a8b7d16f2326003416d86d70db2475c249864904e2103c33751d7892a4756348868923a717d432651cf800e01d28e6c64f238b125432451bf81e246d624480cea33312542bc5193801a0b6c36b86d5074207541c7825b23231254326517781fe453a8b7c00d05b6078c8afc6d51dcd448603481df0652052241cd1e51afe07146c1463b9072018c39d8779017218ec127511590ca1dfa6eacdd523ae349274bc5890a29399e3698e5b2166396272ac8550eed390e6c68d5b19d237f60a781369be3037406b8ccc9bab0a9414d8dfc9a5b1dac610c8550e4120ee03191d48e13182c71b470182a607aa16fc6d308fe120471b90b31c69029e03080b922fa04fa006c70107ae308471b870d1076029c8e991151c46021c36990b31c6a120434486910bf2473c6c582df0db21b5c36a83911baa) (q (ReplayFast.packedGroup 6 0x84401d805f0efd34e6696924d0506123416f86d70db2120423c8d391bce0b6495291929bcf1b4c2468449075a0e8c0168029249a15e422284b1058e0214926805f1c763b34108803b00ea1c7443286ff0ee6006c89180f901f60c3c6b98da1029205a474f4d398da612349268579088a12c47834d2d8da64934141848d0af215ec22483ad0746111422590b305be0b1c0e6808500be02e439a873910ca215439487dd0f8a4aec763803b1cf6128469c829b01210a0e16f81cd249a017c369828308ea15e42bd8d2d1db23b7428885031b3a3bcc07d815702721d2443287671dee3bfc77d847b1dde422c0f88de69dff0b6491b4ef79b3a0b1c9648e369db30b7c1418d2d06b211dc21686d3249a11d42bc83750da61b5c36a8e3f0a060e7c103908b13c249fc0ab8efe9c7f0dd436986d725023b82696c6d3249a11d42bc857b039a017c23e84791dde422c2c48de71de6057c252c079085f34b40f8428385be0b1c0e6808500be02e439b873910ce21543af87810e9a10bc1418ed91dba14446ce80fb0a0604e40ab8ef2850710bc16f82c7010a073402f80b90e7221543a6873510ca1e441ba8ef7094a3c3c71f8283230a3b742888d9c9e1f0b6432492310c99129602f8eeb24be140c07d813902ae3c3a141c6d3249a3bdc2bc857b05be0b1c04281cd00be02e439c88550e9a1cdc43387810e6a21943ee835906ea1b5c71f8211050610ac8c2925f24e2190c32784a524fe4a06845839ea4ff175c6d0527180be4a4292fceeb0a2236b28c2c1cd010a4ada77bc491092a3baa217c2df058e02140e6805f01721cdc433875f0f0210bc76c873510ca1c741ac929b04fa0a6473f4ed986b20b1c0e6808524e110be36b86d91db210bc77d849505b2192494e866e9db30b7c1638085039a017c05c873910aa1ddc2178e37233a175477b442f85be0b1c04281cd00be02e439c88550f8a1cdc43387810ebe10bc95d4e0f890e125478342df839a021436986d505be109c859848d088a1124225802f075a383c905929305220a5476c91131cf63b1c23d803b1a7246149694ed9890211e476c9289255200ec90a8090a4171b4c246924d0af211142138e6708f212c472f4e0f8da6123422483ad074600a4859837500be482c906929324c602e439a873910ca215438e87c525524aec7078e34a4171b4c926848d0af215ec22483a3088a112c213805f1cce4aec3e087c510ca21543ee8739094202e472f82bb254a48ca16fc1cd0da646a4905925f0902472c23d847f24fe1444777920d2502422c16f83151bce48fc73f525fa4160b3c0e6808500be02e439c88550f8a1d3492f920d1cb64b1c731ce590a22363407d85030272055c731525fa4164afc96881cd059e021402f80b90e7221543a6925f1c7f017c71a85111b1603ec281813902ae38fa92fc2cf00be02e439c88550e9a1cd4432879106ea1b5494a80c51c1e14442818e8724be4b568a68290a4bf1ce442a87770e6a219438e805f04160854124831524be361a743c05f245e3a1c6c881570279383e39c88550eee1cd443287910e3a0b3c926805f0daa39ec9698295052200ac10582150492383c18783152482366c0a58148a5a70b3c1705295a49a1b6c36986d70db21b541478293052a009c10a82b925a612442bc80cf252a140c0748596a5a71cd44328791059e0b8473d52d1859e02140e6805f01721ce442a87770f8a0fc49678e3706b6092c00c83faa59f021402f80b90e724b3642a92b98f8a4ae2959c05f25654afe1678085039a017c05c873910aa1f1472d8e23259a396428892bea59b017c1d485db07f5482e8d486d31cd63bec9068e47259a472c23b85111e0e36b484580fb062a482c6fa52cd9cd64834723837524c60734042805f01721ce442a87c5258e3bac28892b71b594b1e1d492bb80be0fca8d4c1cd010a017c24a91a9241a0b6491b8e59258e4aec3e288550e7202e41608e4aa353493424a81cd258646a496385110a064af47118e631b1a4b2e0ab92c9862a4502963d2c51dba396423b928f1dc14b161f8847d08f2396c9478eeea5870b041658e26a353493424a81cd010a017c05c873910aa1f143bb92bb258239648d482d524794b0624a81cd010a144495e8e23257f4adc6c652bd8dae1b6416a8649252a19ba8d4c05f0daa38d472c82d523514aee02f925d25730ea41f9525d87e2396c947925ca56f03ec95ac315014d4ace2ed912e97ef1b5c36c86d5092e19543358bf7256318d45f752ad85364ab2957c4b5019d4ab693d92a6a55703747854ec38e1a3b0a954c05f23d23b62953c03501214a9624786d3089200a494bd2970c914a8e06e847d1e15463e23b805f231d0fd602f83f4a54303740698d288eff01d438e88650efe0a6413e529f81721cd443287dd09454a769268489253a033c035806d23a94a5636a8293004e4a5294ec3750dae03c41cf52978da64a5c22252958db21b541478293019e085494a529b80be473a94cc4890d221a2436a82db071e193419985f4a52f12dc067529581d60ae2949c6d505aa0a4c01786d3091e1122948c5cf225d497602f86d51cb63bbc90682d501be4972947c4890d221a2490682d523a54a3616a8292a4bb0a4c71b82150596384c05c803924b94a2e91b8e7aa513352c73b8f06a50f10bc939528580be002403952838e7e) (ReplayFast.packedGroup 6 0x17c05c873710ce1d7c39a88650fba1c7414184970dae1b643358d3906ae493488891a786b23bda888c6d31cd61954253857b0af11cfe24b86d70db20d6c335835707e20a0c042805f0d221a2493185f90e7e02e40e68ec3107239ca39fc73910aa1f1439f48398caa376a1adc357092e1b5c36c8839092e0d5c763924d0da60d6c0e685790af648da1adc08500be0d6c91c8bf6887f021402f923901721ce442a87c50e6e219c3af8275050648740cc801707e50d6e1ad843f25860afc717443f86b60d5c042805f017234b494982d5247a10fa696c08500be02e439a88650f22388c8f98bee86b739cc725929323510d5e24b82830da61b5c36c835b241a12541eb866b1a720d5c0e68ec31ca6123432a8c7d9d66182c63e435785060d6c906849507ae49f4042805f01721cd439b873910ca219c42a871d0ebe1f1469683571def0a0c042805f24a534e636986d5243a3a3c5e48bcf0c522f2a696c4970dae1b6433586d31c9639ac32a8c8518fa18d48c7848d1cb50d6e1f8849705061a4434486d70db2125433585f91a720d6c0e68ec31bb619546968e729bb71b4c6428c7d0c6a31da696c05f1c4e469c2ed8e1886b7125400684951a7234b413a808500be02e41f886890d2217e424b86d70db219ac6ed8e2f1c8e12341ac8ef706b638fa6edc08500be02e439b88670ebe1cd4432871d050606345f780750bb600147619229033134e69318d39013534b636c80cd0daa063424b84951a5a0a3c149821505720a54017808500be02e439a873910ca215438e87dd0f8a444492f8ddb258e3bea92fc6d3088e112c23084a30caa4aa2696c3f10d121a442fc86d70db219ac6968e6aa223389c8888e8f041a4aca8d3d24d019a1b541c7830f234e389a770c48909263b8292ec5790a5e1452731c05f1cc5495e1d49272a4a706640028074887f1ce442a87c50e6e219c3af918f07ea10fc7594df99bf202e28fdc2c5224547563698475249a15e48e591d51dc1475e3e1919390ce1f3a39fc05f0e7d2fbe02f80b90e6a219438e8075000e44ba39fc3f107e60fe41d183a9211a0d6c77d443f839a0a0c0428017075206641ac925c85070b7c92686d70daa0a0c39f82d707ae0e3c19391d707410a0e5f7925717de189421f82830da63ac492990b323dd2fbe5f782831d861cfc75d915d9d863b6616d924d0da61b5c845915c8e7f0a0c5f786d3249a15e439f843f0af601bc7588eb71db21c3c288908b23f607146ca80fb24ea450e3a4886522851cfe5f782832326497c761847b07ae39cc161873ea4bf125c763c6d70db23b1a8c9c28323263b0c23d800d24a7498c39f524b817245f409c5193892e2fbc36b86d924960aec8c9524b85062fbc24b843f0da63aec758873f216611dc7594ebb8dae1b6441cc2db23251cfe21f8283010a017c75885110a06365475d81cb02ae492a21fc6d3249a2fbc2bc8283010a017c21f873f10723b0c1eb84811ce63b6438782c3038a057c8bcc0b90e6a1ce443288550e3a1f14039800907e520e61f886d3249a15e414180850d121b5c36c869305b2192432691790b9e19bc8eb92a50b1220e428a92991ce648e49518eb28e7f10fc5f78283010a017c39f8ec309023c3c69c87c510aa1ce405c81c5001a1c3e369870e8e7f2fbc1f8843f21261cfc23e86d3249a15e414191d305b63adc75991d5896211128e9c3f123a942b685687c0a1271a4434482bb23a53b6675b85891d751cfe21f83f117de021402f873f17ef02e439a873910ca215438e87c524a60fca39fc2830da607148ea82db0e1f3adc8458dde887f1b4c9268bef0af215ec141808500be11e421f920d0e1e3b0c1eb8e531ce60b2432a84a70fc21f9442a87b30f8a1cfc1fc80b9031e2fda387c2d9212510fe23c86d3249a2fbc2bc857b0506021402f92371d8634e4387818f01723bdc21f470f8d120fc434885f91db21c3a91bc47900be424c15d82db05aa394c717821124620fcc1d183a9211a3aca918c7c10f92219440187dd0ef6129c125864f0b9e190a41cc18d0daa071441c8ddf23670ccc1c75179a41a1b4c2bc86890daa1a4c72f8e530b120e3c1998514a12711e4324864d0c9e3bce2e78ef29e1f12041f8805f1e1e0e8c1d4908d06b60fe2846c6d308913c3e24092ba8e1f12043878ef387f2424c253443f89020fc436987350e72219442a87dd0f8a12841f983f908960e8c21f835a97df0a0c248849517de00347584bef850612542438bef001a3ada5f7c283092a3b0c24684870dae1b6436a8ef30cd63c3c1eb8eb31ce6182c32a835717dd3c3e24a84870dae1b6433582831d863bcc164848d092211d4042818d00be1a4434486d50bf23c3c3058ef70172063c71f8bf30c5e2fba787c05f1cfe0d6c8d94ef78e7221543e292c69de712541418ef3241a0f5c7294ef3892a121c36b86d90cd60a0c761848d092211d4066818d0d221a2436a85f91a5a0a3c14a8ddb031e38fc76cc5db17ee389a71fc6d50e1e2fa26edcd39010a017c96791791cfd34e616182cd1c4d34b602f806f1c96388c2ed908c8eff00d41d4844f011e1cb442a87c525750a0e14182df81b6037406f86d31bb50a0e36982df058e0d641418427216612346968d390efe38fc766c6d70db2125c23d91131d8f0b648c9477f8da6123422483ad21663b1c0428e351cf6)))) (q (q (ReplayFast.packedGroup 6 0x121c707848d1b963bbc0d3860b00560a4c72f428388ea026c481805f0506021c05c873910aa1d346ed860b1c6e367431d8d6e9bb7017c6d68d7d0c76391a141c475019a017c03782831c4636340448315017245f47214d4b9b3a35bc0438037029e45aa0cac6d5019a1b4c92681a700560a4c07f80f5225a026c48186950d120cfc246819518eb073c6d68d9d0e13182c6c64195a466037c23a809b1206017c0ca8c75010e02e439c88550e9a1c2402f85db1b5a35f431dc3151bf906561f886890d2217e406f8475019a017c0ca8efb1c6e0a0c6ce8d6f0422021c31d4c7d9bea06ac6a5463b862a053c31d8b9698eb39ac2ed8e2296ab0b2c71147cf8136036c06980df1bd635040d58dca8e7f00dc93c45d787e60b7e8aa871c8507026c92686d30daa372472d91ad034d065602f80890e26463a04dc2df0136003404d86250e7e065404d84751d75026e36986d701364a0463a409b9a721f3c0ca847501360a0c36986950d121b5475b8ec706b238ec63e927f0bae0c5419f8b5498fb065423a8ec7013611f46f38eee8f9f1f3c69c8c75832a026c3698f07090211fc8ea90b31ddd1f3e0ca924d06b6394c3e78e67084e46a23e7d20b25890d6e23a92bc832b06541ad800c87af42cc2fc435b832a026c1ad8ed9086a38ea1adc35b07ae0af492681950daa0b6c1c7830f00be448c3b988650f22473417443d786b6026c0ca82db1db20f5a39fc37522b90f5e92686d5071e0c3c02f8e5f241a44ac1498e3b052a082c15f9162832b0d6c04d8283010a017c369873f07ae483493380b90e6e219c3af87cf18ea376c63e81951d863ac48598eb324e6005c0c941958e7e065263ecddb18ea026c39f808500be0d6c1eb920d24ce02e439b88670f9e1cd4432872905061b4c63e8eb71d86495c7598e7709064ab46984c7d9bb6026c39f808500be0d6c1eb920d24ce31f26edc3d7241a026c72f8d398da634b636b928098eb026c39f808500be0d6c1eb920d24ce02e439b88670ebe0b6463a8d2d1d6e12243268eff0b9e3c2c7584d2d85060656042819498eb0b649068e5f0912193477f85cf1e163962384c7091c8d0f5e04d873f07ae3baa21fc291052a0b9a1ebc09b0e7e021402f843f07ae48e405c873510ca1c7463a8d2d1d62101c8f48eac9a5b021402f8c7d81721cdc433875f0506065263ac09b0e7e021402f83d7247202e439a88650f2210fc770835b1c76084493891f087af026c39f843f1dc249341eb92bd1ca50f5e04d873f087e3b841ad82c107ad1cfe0e681c50e1d10fe21f873f24720d6c141808500be02e439b88670ebe31d4717819586b2065263ac73910aa1ddc39a88650f22122402f91f48e7f48e404d808500be38ec75b8211039a44bc2ea8f02887f0fc41ad843f09124a3c8498e53039a34b221fc35b01361b5471d8e5f1d6e0b2c16a828f039a3b521adc35b001a0d6c1ba809b1d0618948ae435b8506021402f8e73039a10fc74782cf01721cdc39c886710aa1d7c3c087cf0e9a0d6c73d83570e7e48349438e4a8e7f39cc0e6873f1c4d0d6e73981cd010a017c21f8e8f059e02e439c88550f8a026c63a920d06b531d67478e83090e3c3a21fce73039a026c7418489087e483416c835b251510fe04d8e83091239cc0e68283010a493402f92c301721cdc433875f257a48740ca435b887e392a04dc6d70db2125c04d847508f211ec23b91131d9a3aec337847b08f211dc889847505061b4c34a86890daa192416a8e6706b642cc2888eb31c6e0cfc6ce8359062a2d521adc47708f211ec88984750c861a4434485f486af1b4c8cf409b86ae003424b86d70db20d5c335809b0506021402f86d30daa31d41ad920d24fa31f40e680b90e7221543a68d390caa2f2c1ac8e629a730d5c1ad920d24fa021402f82830136125c36b86d90cd631d463e81cd01721cdc433875f0e6a219438e818d1bb50d6e63a84970dae1b641ab866b01360a0c69c8ef3039a072c1ad4ef78caa0ba2779c3571dd7498c042805f01721cd4432871d00ea021402f80b90e6e219c3af8283000a064a63ec6d31d863ac47298655216631f276ac295010a3a1e02f911c9bb748a477b4d398d221a2477585f9107131d624b86d70db20d5c335809b0506021402f8e731cf63a3c69c81cd059e483405c8e270e7221543a6873f8a22140c7434357892e0d5c24a8eba86af125c1ab8435892a3b1a1abc09b06ae07340e58eb106b714446ca43578136125c1ab849505060214926805f0da60d6c7588e2f21664af415f8eb31ca602e4108873724e2219c32686430ebe1f3c05f864f05ce0a5414d82971a62382402980a5089610d413b819486b7125c36b86d90cde0d6a1ebcd2d249a4af21adc08500be125c04d8357058202e439b88670ebe1cd4432871d234e026c24b8357092a192416a8d2c86af021492686d70db239cc73d81cd09264af477f8e4b1c4e4b0c10892710cde190a04dc49705061b4c34886890dae1b641f8835b0cd60d5c1eb809b0bf220e46ed8e270bb63b5463a4357892e1b5c36c835b0cd60d5c141924d00be1b4c39f920d1a7244440e68ec30af2195441c857b1de544461ad873f241a49f414184970dae1b643358d3906ae021402f86d301721cd439b886510ce1f743e791111d86394c32a9257094649ec759511186b61cfc906927d010a) (q (ReplayFast.packedGroup 6 0x370436986d5249a069c07f8d67029e39dc8f1890301120654717920d1ca6398c3058ec3050648ec0e38ddf092a422c763428388ea11f477f8eb0832b022404d80af1322370436986d5249a069c07f8d67029e39dc8f1883b0e3e219c3958195038e377c38781ab1a62113c0474195815e026c4c88dc10da61b5492681a701fe359c0a78e7710761c74432874901ea017c09c40af8136493402f86d3015e42cc0ca920d1cc60d5c14180a9016a07242468579211a111473d83a3089644b46dd8dc51ba236bc2c683f31b961f04848843e85071b4c859809b249a1b541f882831b890fc6369924d0daa0a0c1f8443f8caa128a1f8c09b00be36ec8b38dd101ba120405c873910aa1f14246908d07460fca1abc06b091e0b6494b8ec6832b1b4c05790b30136017c0ca80a9016a12348468e7b07460eb48968dc31b8a00ec2eb8074832b4b0c36980af2166109c04d924d0daa06541ab8dc51c6a037489681a701fe35b20cac0af0da6493436a81950507069c01690a2832b4b0c0ca84270136017c6e88dbb1b6645ec24080dd17de3864008824a832b1b4c859809b249a017c2479293211a00b41d6910d1b8636ec6e28db31b6e00ec06e80750e3a21943b9919d0baa373a057c09b120602bc1f8920d1bea44b463a80af07e248346fa86d30daa49340d380ff1cee44b4919819500be1b5c1418d9d1ade396c01b814f010e446405c84751d9a4a047774283815e0fc49068df50da61b5492681a701fe39dc896923300be1b5c0448283017211fc23b92811e0d0a0e04d8903241a0a0c02f873510ca1c7421f860b0e7e356a21fc73510ca1c7402f873f1af90fc60ca80af249a1b6c36986d70db21b5493183f1225a069c07f843f039e07246c88dad1b3636746c184910af2422c0d5850303fe19ac6d0846f1a2a369432a844f241e27ca21fc0af032a498c1f886d30daa49340d380ff1cee44b475b80af24c606541f8843f0c7611fc23b8d391e0d18ee8f580890da61b5492681a701fe03d473b912d00be02e439c88550e9a18ec04487508c77017c6c88d5f0c76389a21fc6d30daa49340d380ff01ea44b46eb8dda87e3026c6e88df51b7637246e28db3011211fc1f881cf0a2235fa1f8c0dd0136240c02f86d501721cd439c886510aa1c743c8877707e235fc18a8df90492189c105843e87e3037436a83f100564b521f8c06d0136017c1f8924100e236c4019803b042a00c41d58dc287e34934036805f0296052418791cf04910656057809b120606549068df5225a39dc63a8df50da61b5492681a701fe44b491983f12396017c3848d4b1cb51c2636986d5249a069c07a912d24660fc404d890300be1a243498089050602e439c88550e9a1c242bc85150b16481c09c4709a466017c04480b90e6a21943b3871d0136240c89682830da61b5492681a701fe121c6f387cf0efe182c6a981eb18f90a0e3848dac832b0fc405792630e9e44b41418e7b032a379a141c0af24c61d3c36986d5249a069c07f80f500561a248968e7707e21a4c141925c8ea30a5474342838daa033414982828e9f0fc434486910bf2472c04d86d30dae1b646e88dbb1b9236cc2ed874f039236bc845866b1b9638fc32a8379197d1d3e2ed808901364aac6dd40af8136493436986d5092a390c057806b1d8e0b6477f8dc5034e033c07f8eba815f390c24a924d0da61b546e6912d034e009407f8ead05aa1d3c05781cf039239ec6c88d4f1b1a360c28180370356369468a920f0536485a3a7c4951c863734896924d1cee1b4c36a81a7004a03fc75682d501ea4b0c02f87511c46362c6ac8e37010e053c09c87490e9e219441e871d0e7635cc05c4751892a1b4c92685790dae1b643a886431ccf12e43374751892a1b4c9268e431b9a44b473b86d5034e009407f8ead05aa03d4961805f0b9e399c8ce808704221dec93888030e4a1d446b98d9d062a04fa6b9c6d30dae11dc9408d729d5b493436b86d90c92033c75d866e9adb366c7568d6c9d771b6c75d4e679ab63ab46c64dcda586026c6dd8dc51b66037428885031afe37340e792ca9c87125492686db0da61b5473381a7004a03fc7218ec705b2033c75dc0f101d60702721c49507e2399c8968e7b1cee1b4c36a924d034e03fc96191d305aa390c75bce371b3a35bc756c315029e450273dd24d0da61a2434981cf0392360c2bc858b0a2939de06d80dd23364a82721c3a908fa022496186d30daa49340d380ff01ea44b402f80b90e6a1cdc39c886510ce215438e87030e9a1ddc7218e771b1649dc6ac4e778da61b5492681a701fe03d4896805f0422006c01b8d4f062a448a721c6d30daa49340d380ff225a356c6c68e431c45399e24a809b0da636ec6e482c10112399c76382d90c9a173c95181c9211636ba733c3a908fa026c6dd82c101ba49343698db323a60b546db82110af2399c2978dcc9ccf1b4c92685790af6026c02f83f30f8248c44328dcb0e3a422c03c815f1b5d398e91c92671c951f3e3e7805f1ab61cfc6c64d738f9e38ec6d08d731c87053c41d4dfda1463aca6edc05f1b5a39ac72381cf062a44d46ed4dd78da61b5492681a701fe03d4896809b1206017c044847f0c16388c6ad8d8d029e0c5409b874f107a1cec05c80db01a6375c0d58d249beb026c8ec4deb810e029a6f3c0cd0136240c92686d30daa) (ReplayFast.packedGroup 6 0x1b422e3c6a10b8d1f3e035907284c301ac13043678daa0d9a27cc6a309f1155e3698556829301a40a445c58d4217122e6c6a10b99172635085c88b971a842e544ff8d4613fa27dc6a309f513de35184f689fb1a8c27e46cb8d3e1b2a367c69f0d9d0da636a836886cb1b541b247c582d248923e0c06b20c1026e04d8d028f63026c67f47af813633ea3ccc09b19d91e1e04d8ce48f03026c670477f813633723bdc09b19a91dde04d8cd88ee7026c684477182be07b23afc06903a605bc0a44071a43601c23aec1d300d205948a5463b810a18ea252c57d0949164623485908e9f01a40e9816d02911d3631082b48d9314cc35a86c88e930b0407082e08e6f460c3c04731a41207aa03cc0dd00f11cae40187b08d031b841cd43558f661f42125c4b308d50656432875c8173448c13b9124808747e405c912d0136010c67f8eb31cfe367413382692586018471b8e13062a0834124877b10061cc48c581ab1a7a025604180d7054a00fc0464043831a240c89686950d121b64044873704ce09a419f8355231607440d582b9035247ac0ca824b00863754102910b01121b4c0e78095223a11d42bc40958d221a0436c85c701ca035c6908d411a8e347418a841514aa16d469a4043832a1b6415c83550d2a1a2419f80890da6389c6af8d291c02392c9178043053e08341248a510ef610ac40187310129092e1aa8d8b1b2236a46c38d151a9e375410680d7007a0234396872b10aa219c3b887770f2608d412585fb05c91cde04d86d719ea0e7c04481a9035644b404d86d319da33546f88ccd19a20b0403081cf007a1d34046872b10ce1cdc3a4908b1a051d3604d8295053647ac674473d805a0fba39ac09b19e110d636d86810d261054097841909ed0d5603080631b1502e604d80b906aa33641338dbc86ab02e404d835501721b5c21a8267073510d639a8359231602e4906809b0e7a10d43a6826319e11d3604d8ced0da61b6436a8ce1056a1d3a39fc06b03a60cac0a44435a13a10d239ec09b19da33fc36986d70db23434845866b0e991cd605c920d013633a41338e4e8e1f074c0674379805e0fba1aaccf504ce3a420c7c4030a2902e636986d70db202e46e08dc91b764b0c044918b2116372c23b80e5031e374433586551b7a37446d9806301363364348868904d236c42f88dcf041a174c65f912f06f238fa0c7c6d303ae12548d540b98da61b5c36c808501723acc7178e73231607941aa8ec323de422c387866b01ca063c39a8e90831f3b0c71786910d12072c6ca85110bf23ac441c85db031e38fa39ac09b19ea09a4704820d057e018c89785d31d7d0d560f28e2f1ce6026c67a81d70e1e0d5470482691d210d5636984950af215ec0728477057e018c042820d06aa072c6ca85111d620ea491883f286ab08340728477057e018c3a4912f0e6a173c43286430c9a1e4432782d524da0b9213ec2d50c9902e604286d3039a4b0c13e918b21160d5471b8e7f1df63bbc031847b01ca195405c873510ca49921aac27d06aa462a39dc657094d0d5636b86d90da6422c33592c3039a0214348868907361cec23f83550ebe17c48cb8773235e38ec174879910061cf439f87488ee71a4434082690db2171c1a683410ee633246598cbf174217f48dd83150a2236a23b9c6d50ee60ddc9588e3e8ee72e4c31a8b908ebf026c6728e051a06018c3a8c0b90caa446a1aac6d70db21b4c845866b0d221a2471385f11d16174c1aa8e3e8e9b026c36a8ce91a060d643058ea88e771b4c84581d7013634347478e471e0e09a423b80e51c421d3414b8e6b040a1cec2bc474f852e298a3a6d1571c8d1d1e2da8ca48e7f01848db85111b151cee03186d5019a383c1478295222d1ce6031824a84fb495436c827d05aa1b541478293042a0ae48c580e9004e033c141c49309121a4434486d70db219bc141454580c6496a13ed25525860734042809b0da61b642a28cff1c6e396c031821106b2462c13e849521161d1c15a82691d3509f672d8e7f013633fc36d86d30db21b5415b8d3d0536035c13e878110ce1cdc05c908b1dde11bc23c8a5f1dba114c76445458da634b42a245d78e7602e22a2c6d90bae151471183592316125439c8747056a09a471547399c4e388c71d86db0db21b5415b846f1a42113c14d8a5e8a8b175c96181cd010a1b64031918b092a151439c835904221d1c14a82b50e7e09f4134878710061cf474f874988ee38723a3c04901da1b6c34886890dae1b64052846b081619bc2fa86428e7f1b6415a82691cdd1ce696181cd010a392c72f80e50e7d151624a86d30af215ec03192c30db61b6436a82b708de1d1c1ac85451d06350414d8a6b14c610ac52f454580c6073404284770e9234a407280b9230a1ce468a8855257215123a4c47700c6073404280d9089e487a3a3d2c3039a02147258d251cbe035c39fc47701724b0439c92cd1cb11c2629785968baf4b0c0e68085013633946818ce919da018c072847706b2084405c87370e76219c41e875f0f021ebc13e829b199a175c0d98cd10c7703e40c845d7839a026c36d86d30dae12542bc92510b2e0c542838cd48a8315042cb43f1890a033a1abc493019d0a0e2fa8644832b065416382c51c5d06565aa8e52815f20f43a3409ba2de026c92686d30daa02bc6e081a7005a37f404d80af1322))) (q (ReplayFast.packedGroup 6 0x2466416861291c7133c27c48af8d7a051419d4879915e21e44a78e4312c2044404280890aca238c1b689190daa1bf410286e90d461a8449e896f1c6e131476687fd0a2e1fac2cb84ed09620f0c49448af90f2253c739898113120214044808712fa184441a88010a9521e643c8eff1ced21e672189610ab21b4c71d8ec7123221e4042808311c60dc44578eef034236fc68b8385070615bc04b80ce9dff26243538089010e25f431486111df720b443986ea9de725f4308c6290c213bbe1ba85590da606841b386871c753b0e102839c9c87390c761893c9dd720ac3e94e439c862624353812911123b8628f8edda17e1b1276cd0bd0d89390e761893d1c86147c87288889c873b0c49e811113121a9c43c80850112390c360885910ae21843cf87fb105e419c40682030a961bbc2c0894f06ea07942ad8125025a238c1b68919034206f42ab836906ce0bb434c82ff061a00c41b88227075a22bc4be82af1cc6172c4b74e43892e262435386c510b2215c41790670dd6189432889811c863b5637d86648407021404484c309a2080a766c085011238dc764c4c521de1ff2763c36d11c53b0e28c89890d4e3b0c3624ebb8112021c75d4ec38222022404388590fd220bc2758ebf8cee3aee309897c9d6f43cc4c44eb38df60e82758c8590d893ab637d86e89d5304b427e4e9f8b52169c0184e9b892e15fa748c089010e1842101c54d129d07e610181f9019d3a3e22b86510c213a2e04280890a953a1e04280890ab21584741c94f1cff38dc49e4e7b82fe06ea73bc9811ce7186c72f4e6f842a0a32735c08901063962731c089010e38fa72fc8af06e2238a72dc85b1061396624e84569ca7392c3fe4e4f8abe1ba2725c85b0d89391e24384bf019d390e04480870c2e25bc4be8e3f8b3a184a71dc6fd0dd138de262854c9c6b0b4c1b091ec9c5f018c3e491b92266470c00887389c4f03a40674e23a3a21f0a710c3a91c3b0fec70cc2df00e9384e0eb80f1238d1ca68b687289c1f00ec704c0dd00e90dfe8b8872b06fd38162b281c09c0300ec1fd8dfd85be01ca6fcc62108e137d606080bf0c9137c60e480709bcf073c18a81369bbf0524283818a9a1b0a5c1078d0c9bb717842f3869c8b5f16bc34e4dd78ad21ba26eac087058e45426e8c5d500ee373e89e87389b9b0c5407b883b228a04da6e5c40313f937264138dc58ffa151a6e1c4c50a8d370689e82489b7b00d42298dbb80e636de90a808e9b671c9c3f284a69b6307840a4470f80d21c3a6d7c0d3006a01ca6d6c2c9238536a61c280ce9b4b078c6c54da18a52133c3d54d9d8afa12826cdc3a507e5365639c801907f5364624a8d5a866f0cdc198869c9b1b0afc2e986530c79362e16d90a09b0f00ec0384d8388a6023a6bfc57d03d935f609c90a90e1535ce15886e89adf195c390c72100e935b615e86571acf1c849224d5f857e174c32990b10e71356e16d864a9ab31b7c1d04d53805609126a7c4e7023d352e32b82e89a8f45cc1744d41815e1c2a69ec30f014d34e61a881909a6b0e4c3744d3180ea44f441d4d2d807201d2694c5d51a4b0e941fd4d2181fa052268ec59b20f50d5e16d83569a2b12cc3374d0d857a478413f4d099caa1f82681c3dd0c3a43242e24839a2da20e267fcc2100e533ee38e924498fb03ac8ed43b1810e0a5c1078c7c875f0ec41d7869c999b037415e8039052e083c13f8ccd0f0533d6379909699e30e543744ced901a15fa674c2bf19cb035c01f82a518e933860468ccd0e5933761b6811c99b3052c9224cd58d7a0ce2668d1bd07f53336610807480f3017c03c40b980c602e2252c05f094931f615e91e698eb020c8c34b9180c644ba5aac0631bf1264626590c2886b012c21a443f81ca10fa436c089254521a60328e1890cf021c909486585820ba242ec08924e52156165918490a7020c90b485181ca427a426c6d521710a0e06682829097071c93a4841838e48fa1fac47907e920fe04192a6907b1a7c84c407580be01d203bc05f00ed01ce02f8072832302140c8424980c60922048c083012109fe043827e832702140c94199810a06621fbc06507ed0236041808c8867022421943f380ca0fca1fdc06507f50fe603283f8849f018c127424d80c6093209fc061027d04e603081388277018409d413d80c204f209bc061026d10c60448430811f020c04740938106024a419c49d08a910de04484368503021c1404197810a065a364c69f0d911cfe0b7873e904f2174428481f90ba207a3d4c85d0f51205642e88148fab21a43ea478b90d21e2a383c8550e0d203e42a88268e8b21543a247cd90ca49aa37fc8650dfd1ed643287cc8f4b1ed43d2478f8f6a1e3a3adc7b50eb52036407880c9003203c40047ef901e1fba3edc80f0fb520b642588329043212c41047d990961f6240bc84b102d1c464368710905721b4416481d90da20723d9c7b31081200e3d9882a8fef1ecc3fb47e58f661f923dfc7b30f7d0dce40183729053200c41f47f3900620a23dcc83d0fe51db641e876c8e07219c38147ad90ce1ee23b7c8670edd19f6429867c8e23213433e43738f5a0dca00dc71100351c2e385801a8e0f1c1c00d47038e06006a37fc6ff003501c606d805f00e1240e1ac81cd058e0dfa41dc06323f520e607d8061228d18ee0e2863a8fa347748af46d18d3e) (q (ReplayFast.packedGroup 6 0x4a262ad86e8a50f21840f2880d0b014a1630c84429c3b00640038e1ca4ff185c2e241358b3616da099c1350266452293ec71d23c345541f94e239c46023a1a2c6b7068a478293dc61f0dd149e608c84ee9c030e947005277a49e0b92936c0c7018601b4034926d0af149ce0368069099e1452938c533018e030c03680690af21ad4936c4d70a2945161279145027d49ae377926799da21d2486c55f034206ea440c90d1192046444052658c3e1732931c06d00d6497e2d285f4a4bb1c8c3e3928507e5496e15f8b9090d321a439c52578526495617c8366a4a70834928c2cd0e714936097856909ed46ce16b91b2a497030405f864ca4571184885c3ad0881219e16180d723851cbe1ac829b0e5e0644002801522151cbe3b2876324561cbc43380070119442e15e910aa47f0edc34e523d8aaa423a91cc05907de13d421146698cd21b7c3365237839e04fa919c1bd1c0a03fc0d35231891e0edc221522f905a1ffa914c3410739489642c88130b6d487e36a86e8a43b1aa43605217899e484e35e869ca41f18048d046798cf20c3287cc59d0b6d19d63008675102e16e433886790d861e8687c830c8ceb1e8442f830d0cea1b0a905c6df23ed48260ea90eea40f481c33b86731df73bec306470d9b221c32903d0910a8d480635386c089cb19dc27285bca3f71b9c0de81bb00a202928fcc5a50b8947d63ed8818a3e718a48f8c59d1cfe18328f7c6270b4618328f6c62101460ada8f4c3d307ca00c239ec01f0e79479e7f08feb0c163fca423c815108d478e35991e18dee1b2a8edc79f0619373e6e78074a3b3401c7b1829b202d47562999096a3a7419c376467d8cfa473e3f784e8a39b15ac23751cb810214d42018420a37b218c36251bb8a7213da8dbc6e7056d46be35c818ea35b158429388e29fab0ddc8364f5b853e0a5c7ad4f4f9e9e0a6c7ea51ab8b3a16e28d4c42b0a8d469e28d91a5898a13aa8cfc42b0c25467637381bca33704c418d5197806a388623e8e208e331aac18d86c50e32218a8c5c7ef10c241928c3c4d70aad461601a8073242a20fa8c1c1fd073945f641388708d9f1ad429b86cea2f744fc09b42218442088c34e516f8d3a088c1b5443788fa0ea41fd91d7086d458e23f915f8752176c1fd515d81f642e28abc6ad0dd945460ea80cea297075c06751479ec600f47c4486b90d6215a89ec4c50a9144d630085bf225f41e4361512b8b3a16f2892ce5b0c1d448e32d911b8e2a217a6fecdfd07e544667a281571e550c7e07880e91e850c5e18b8675063d435e35a90d6a22f0a5c9085113806a113c047510b8536442a888c057025d442e0469201242144262f58260a20f1d8c397808ea1fb072c07d81909a9f01146a750ef85a6033a864c72300e51d0e273874300e5430e07b80fb1e591d0e3a1811e88d311a4052861b098136ce6d98072a17b00dc03950b980c2492a858c05b0061428635d869c8e6f0af417087372421427e24085d107f542761b090c6a133183c849c37504ea0d92848c80110ea1ffc41686290c1a19c4375507387020be41b246378c6e1baa830c37721f93c3e2b580a303813bce226857e9d7f419c3754af595ea0dc45384e7795d20dc45324e73840e0e8272fc1e50b0126262cd85b8930b166c8d24981901a21d24bec34d0da125be2b084f6929f18a4376492987ba171237ac6f50d9107fe494894f03fe26144c480850112021c2a587ff105a25bc3798e7692df07fc364898492c317141dd84e8925307fc4c2869f0da6157c4948ebe927b20b430849299ce626044c486df125225bc779882d12fa21cc314898903fe26141a6839b0d960dd435286ec925339cc4c0855f131202240438e5f0c4225f44948611106a1f6c0ff89850112020c735845912c20eec1e1893d0a7e3c1e26884f69ce7157c3698e729d7f1bdc3744e7383fe261434f86f31ce61ba2743c0eb098139fe2db8dbf902a20c243cc0eb014913ee3ff87d908b107fe0ff897c8407216487941ff83fe25bc04480831cc620d43ed8dbf125239fc0ff896f1b7e24a4731883510021f6c743885910f226243538203220e022404184fb1d770eec22c4dbf9d0e21644c491a103fe25bc743886f13121a9c30089810c3212cc6df86689d0f07fc4b7882f1cc625f2741c7e9102616dc33b84e89cff24f41e1845887cf1fa427441ff9312022404381ff10b220bc75d896107ce1be473b43e790f207fc42c87fb1d7625847438ebf12520f9c4178ef30d421ba21f3c08501121b4c741894f07ce39fa75fc1ff10b220bc75f8ef39312022404386171ced3afe0ff88590ff63aec4b08e870faa1a8443c8089010611641dd8e3b1d07021404486930da613f47414ebb83fe21644178ebf07763bcc2e285991d753afe04481ff10b21fec43c8f07127a146441787e9010e3afc2744f07810a0224101854b129e156c1f084fc9e071bec33341ff93121a9c88381fe9de7262404480870c3a185c494898112fa39ac75bceeb0c2107fe0ff896110f2262435386c50a3224f4721c3e11113133c27d41ff90f2390c7818ef3127a3adc0ff851d11113bce1f084fe83ff21e40ff8ef29e0744244c44eff8df21ba2779c34b1ddf02040c54ec78df212e42cb4e438dce1b8474387ff100220b443a89890112021c7218e779de62602721c6a7097219946dfc6250dd5) (ReplayFast.packedGroup 6 0x48ca397c2c10e5d3d3e35790609bbf07846ef4dd5839a3752252c0df094931d606b8c749def17f49124ed18d5a4ada747c0df24b93a2e7ad8f4e90cf020c4334e6b81ca3bda3b8c0db0ee137360e78dcc9ccf11ec21f4dbd8d320d9a6c1c03f257934f603192ce9a2b18a4903495d8d46485a234c0eb08d1254e06c8d8292931be473349418c32345249bc0d91b79236e070886490bb11fc42e48cb8ac246ea45dc1dd25bd22b62b59290913f077c8d9483f8bf626223d8c2d922111ebe069883e8d9f1b5401380c505260094061910d22ce01a4033877b0eee03ec03687af00521b4c06384490f6211f4955806b0f0e0afc0e580431da2472469e838e869f0d3c367480b85a241fa29fc53f1016029244dc053048920f6100839e9057111422184d1075a13f2405c02100460a3406684428f1f176c434453f817e0304146802f08850abe157853f0a9d1b2624a82d5019d14fe1b8853f0d921b9c04280890106202c45d8617115a398c41a87db100211642a583bb078622943c7889e90171b2437380850112020c30f861b12ea398c41a87db100211642a583bb0786254c3c789408a7f262c30d88b4855f153c36486e7010a0224043853f107a152c4a8882b0fb2202c1b887d3116a06842b68963093a160c0f281bd055e025c04e8fb11f6612342344895893a15fa415c53f01121b2437386df010620aa41ec53f0d921b9c36f808901061ffc3ec882b9cd6115c4b184970a5e43523e9c36d12391e3645a861f12e114fe36483710a7e187c3c68089010e398c308897a8f1b1b241b8853f0c3e02140448083106a20b43ed880110e639ac22c84570a96125c3c686290fa625aa3c6c78d12d61bac94986a521be259a3c6c6e70dbe1f4c949882b0f1a4352415c56d12ad1f4e37386df0fa60f0c10289490a72165a29fc6e70dbe02240418087118a18a43088835105a1f6c4398e6b08ae22ac24b82050b2e14fc94988be8fa7231430f897a8f1b14fc4ae83c30a7624da364c6c90c3e18743e946c98d92249c310837111591b26364878d1056186441bc371117520ae3c687d386e2226a3c6c61b0c4224b2364c6df06e21e34310892b1cc620c442d86c9125e18048d089328f1b1b7c45a8e631062216c36488bf0c024684462466d85f20ce22a7c83711de19b43c688df0a9e233c310889511d2398c2ce8831260e232a2a7c78d11be0224041854f08ae1f4c415883c8a9f1e3446f883711de3a2c467849d0a9e236a745c66d106e23bc32b8621112a23a4731859d1062232e15188150b71153e2b6854e8f1b153c41b88ef0c3a23a4467878d106a1f6c735856d11b51e3641b88ef0112021c3c6454f9d1e236c46b88cb11a614e436f86e70a9e233c04480831d161ffc3ec8457092e4352745ce8b11ad153e74788db11ae232c4698539010a022430e87ab11be23a42618e63106a20042a748cb810a022471b87ff105a232c04280891c6e1ffc41687d9106e23bc3368083010e115c32a907d11d13a3e46b808501123a3c3ff854a9d1f20dc47787d9105a39ac465c8cf0c3a237c41ece6311d120de37380850112020c30c861711d2233c46f8e63106a1f6c400845907760f0c469883711ae15342618788906f1b9c474861711be398c41a87db0112020c30c88cf08b20f0c46983bb0f1f13443c4c52909ed19b636f80850112020c043878911de186c30c8617112a23a446788df1cc620dc41a878f0fb60aac1b7845708b2232c24b85b50cda40847db848f034211123c4c089010e23a43c6878911d220bc422865b0c5223e23c4c8e90dbe02240418087260e237c30f861d112a233c3c482ab044e3a3c0ff91ef0bfe20d447987db069a39ac41e88da9d1f187446780890106021c2d285c9077611643e9882b0f1b184447c47898112020c04387890f1a20ac3ed8e8ea60f17ec30081ff11e61ace35990dea60b19c43095179a2f2000c0098dfca607396c36253018d3217d297fc15325314bf606e8868a5f70e941fb52f9852e1d2297bc48f25eb0b5432348699c3a21a2979c49525e3078c2bc52ef8c0217fc5ee5041a08241343059006994718042ff8ca2a5db0f0c8954853806a214a6c5c06701ce362a253c57d094d4bae10682cb04914ba634e83af25cf16b401852e596724b8e1b68be2a0d31a9c83486eaa5c30dac1c750c58436431296fc48d0aaa15e2890c1052241191610982608c87190c0668644a45b48b40cc52218cae488296ec4530082036423c83a51b361f0c8dc87ad0fc20f2428d84a0a44b1aa42cd92250d854b6e2cd85fd25421b0a928c5db24a14b6626284e887cf13141f352d78e361baa96ac77504914b4e0f28584a5a3073c94c4cff99fe1daa967c08704221c0a966c56911c54b2e08f87450ec14b1e228808ea58b1a5c27e52c38baa0afc0708e2f07f6004c00c925aa58301b403586b90be94afe18a8840a57b0a9404852bb90be1b1a95cc20d04914ade31785dca56708445c84705858a1c12958c86b23414ab63b78792a557019c3cc52a9a2e60b82953c1c703e14a96012801d0d4604ba951c36d12414a863888856a53b16942e3529b8d2e1a2c28a529985964b222fbc6fb243d17ce2fb868b0be53eb60e38faca52f489436352958d72498a949c6a70dd54a4631080a308e54a3e106925aa517477c3634431875210c28aec1cb22b9))))) (q (q (q (ReplayFast.packedGroup 6 0x517e9a49452a8bb510c1b24289804e089414480cea8a7514ca234b978d4e1aac3548b96a8b72364a2352958c2e1a8436a929d252a1ae410c9446a8b31a8494a942ca8af168c313860ea8ab17d42f782590c91514e062828ca8a34fec0dd81bf0042513e10080a4a89b2c6457d90751655512e0ea81baa65f2d1c5918b0508564cbaa24d44306cd511ea218031288b06749fd544385fe0c04018536783520e7a238d36708e1510613a8368a1b343642a354298c521274a14543f875a110aa1ec6a727a61b1442b837120ce2aa4a1dc629252550e61f09432a86f10ac68a8371158d50d635086d505fe16a434e5433899e15a43c4543188563452a17c371155550b635c940ca4cf499c37550998b4618d484c9156a85714ec4be53b18ce60dd4307854904ea4ec2a14d2672525509e2678788a84b1b7c029883d0149508e353862f0bfe43029edc12927b5508635d825b0b4a17c2a0fc3711539507621593dea837063483a50d78b8a435c2e647a18f421b12a0cc4c309ed505e89191a0a82b133c29584f6a82718bc2ff8658a82303240f190d0a67b187499e53f584ea4fd29cbc38120e61af49cb540f83ca06eaa06c6d500620bfc9745399a0e60e049cc540b875a111a75fc6ad0c5e3afaa04c3711581501e1b88a9a973b1a9c3558b9ca80b044433a54038c4a199aa00c61b243d4fde36a93f6a7ff06341ba86ef2312152a9fed0c506c939fe2ce938f0bfa39fa9ecd3d927f70dac85b8366a7f31a8c30c85670bed4fde17c895ca7eb0dd41b451dfa3be1b129f9c5a90472171a9f8c61723f114f629e84f8a7df1ff4438854b26534ca487d53ed8c6a4e3c8989156a7d70dc454953e9962e4f7c58753e78df619ba9f2c371149d42fe85f9200a7c718348989292a25f44bc87c53e1831a0daa72dd38f0bfa396a9efd38f22624f2a9eed0f9239f473c40c482990521f229edc1fd03811f9e2ce8a7714a60f0c177871109ca1f9c27653d98d1e17ba9ebc11909d54f563538dc30a3220043fd8875100e1bac9c8857ea7a70dc455353d195360dc458f53cf96924f361b88ac4a7670dc456153a98daa420a30ac4c50b4618d4356938f0c2a20c4437882727661bb230ac5a3098a1fec417884f1c6e4ea430a53cb8c6a1ab437553c986e22a7a9e3c37115694f161778eb1909e3ac29e1c37115294f061e18e82952f0dc454b538784b64e1a9dfc6fb12814ef6262859d0d4e370c3fe87ff1002209c416887505da38fc84990faa77716749008859102620bc2dc829d1c7d4ee61b88acaa76f0dc455653b586e22a829d9c37505da0d929d4c27527514ec60c68368a75f370c54f53ad8a2e108a9d5c67f0d0617ba9d4c18d05da0daa9d3c6250cd14e9624b8668a74709d471f53838fe61f2289bd383103113961e1859d0616139497684e3226d4e2e1e1938aa743207442b51e58b361aa48f2539f85de1ac438850d78d32213229bc53721ad4e162d286bb27094e76561939b86e22d1a1a4c6f306914e66862866ca72f43141a0866c8d6f2d3c31a8b408ccb12cc33243498d6e0d228bad17514914e56598863516510d261a486caa3eb11648fa85bca6f71aa49bd5393951a0dc45885391892e1894335523f876a48fa9c7c5a30c6a18329c6c37115194e2e4188835102a1f6c97682a908b1433686685f4a7130be41c08366a70f1aec336521d8bfa48729c2c25b0be94e0e3f784eea703120c247866aa6ff47a42e244e58d8a216440987e909ca13a29bec48308854dee2fe86c2a6f31ae42f753778766122c22153758d360d9a9b9c23f05694dc635386ad194d4dbe0208c74a6db1ae42fc536ba0c613dc27c83ad024a00c298dd31b221d1c661778718a6d327248428ae0a6cf11242418472a6cb18a483443e98ace0fa47545363805600b414980cd08914d860fe8f0ea6bf0db45ea535d805a008c097535b86da2f0a5e7c36d179d4d660c681bca6af0bbc18653558d4e4d429a6c02926994d4e11382b8a6a3046487f532fa65e2d2a0fac1f5019d4c3e9878b38a69f066c0de4ead8d423ab29a6c0c708914d2e07881bca523168c3569290a693088c10a85c6a6432c249908b10a3df1aa498191eea68f1a9c28c8e531b854d162ff9343a6464aae9558870a683136c018533f8bfe487299ec3dd23f14cee31785ff221d4ce633d84eaa66f180432d52338c0248ca99ac48f0c914cce1ba86eca66321643615321a6422c5a997cb231a2a2d3a987d30f1b854cb642c86c6a6571464832532986ea06341b34ec99d92370a993c82f264b211432c53238d5a18bc37553219a2a2c4a98fcc570c5e313a98ec6290c6a314298dc6290c6a2cfa98cc03106024c5e26d869ca62b131471b90db09d14c4e7418858a623039494f530f8b3a246648c87fe8e2f1c5c277530d8a3213ba985c11913c14a469488614a613189c62a486b90d61b1230ac5a30c6a1852983c6290c0241a296fc629221d4b3e1ef8472a57b184431492b7905a21cc37652ab90b64682948c827106149760e880cea46721648d04e5b9cb64872912c23f0b9936fe6df85b8a42f1a9c83d520790b21b028ddc23f057146ce16a8668a2cf396c308510d881a17ca884c40b04dd437e0f2907f86ea0e7a83ec2d50c91418635386ab15c14086900906515c13ede40688349f67146428d89c69f631b3c7564f5b8aca) (q (ReplayFast.packedGroup 6 0x455ca1c814303420fac4508a8b28c24e2482a8519214a434c38d8b0715c212743558edc8e371a9c38d943aa1a74e245808b9d21a542960d094610abe2d34353871b168a43ec9e5929306ea429459f505595ee2c5c589849d28464154587515782860684a1c83eb1516157c58591570a2e14744de81fd09ae15d40dd81bd0aae049c43c9377088602941e980e70839455e0a181a122ae21c442d8a8b2712419456a515787d6050c4508a8b165a2caca1d8b3095170fac0a188a10342157c9c48a8b285e0dc45618a8115962b1c52d849d21ae21bc43a87d5101a160c0f281bd09ae022c2ab842708ad435e31486af0dd542961b483670c4a431434d868f0bf24ddc2ab4a8ba872050c0d0938907d62284a3090a506e22a2c28c8a7d21ae455c35586c510ae2184833880d287615fc24e8a82a2af2934a148a5ca1af29f4a308a5915921aac362885720ce43b494993cb06ea189455d836906ce431434785f094fb2e745608a7d21a7127476e4a8b952629cc547849d2846415454550a5828606841f588a128c20dc45568aa7155250ec438885b234217fc5529055880615d4779c6b928a922860d0855f114133b624684429143518430b927f28de0f941e9869b05fe0c0485284430aad0ef613a860e82870faca1c8143077a2be45848b1911422c8a4b0c861093a33b2450c519164a2284590849d12c22c74729c5a50d72100c725c5f526f2350616c91c492c3504c88d933e9143146446a8b1f0d42185c72585f70df60c1c0d68ad311422c749f883bb07ca0f4c83288590fd213a4261929491431bec31a907f1141233642f88210bbd2286353871b22ad0ef60a183bd168e0fac582842b11e22d3c99786171c964f7c0cd819d168216949f8929d07ca0f4c8f4821328d2516230ac18d1ca50f162d2893c877b0fac0a194390c2a3bcc8698519077a0f142159463169a12748f78b4308061ae46e185a50bea4de43fe90c505b2192499a885b20e612249b4853520a90f1628c84c5160e2c0c3149365252617fc437887515fe1fa43fd880d0b4a13ac4b0913d0b020444373818d281d0ef628c84c50d42185c37d85f7060e233421593d511ee23d447c8ae11c961aac0c6913d262a1ff41dd83c5077a216c3f588a1210a13ac17b82f51a820472466c519119a2b3c5838e4b031a462c89e92d910020eec43a93f127962bfa869d43915ee234458b842b27d24c849f886171c960f941e9818d2886517c2a5836510020dd443a90fa9de72c444738b011692131428c8ef3168a12742bf9423100e201459e87e90ff6419c2d284eb25b2258489e90fb02220eec373818d06ea1724a1281be9de7146430b86fb1c964f540c6913d0ffa1fec3f588071de64b6241ec83d019d1856a1c8b0b098a2cac57d842b1662434c59690d728c218541ba93ed16524bcc49e461596560da48688367218a0b54176868f0be2185459450d796560634848944ca1a72cac46c86171c9606340ce944d0ffe20b49c78b2927e24a7411c91e8a14304648d34e4b8c2e3716a3790d705fe0c048f448a58d724e32450d0d70b8a06342cc90d320e90c1e9c4838128e5050e1f58143279250e41b88a9115020c1c56544c78806108a183cac3085650dc6e186170df64f7c3ff8abd0fb247e41dd8455092e19ba10bc2550be9050ea1c83eb042e4f0c1b88a8515360c1c52882ef0d56050a1ced26f0b01050e28c86c510ae419c42c882f0fd21e7c45088a514ea0d44550839d0cee131c2648143261a0c341dd83c51b8a18d43148a9927e22a726e2c60f0dda0b1c1f3c20f0e0e1e0c908414389862a8408c89a50a6a4f2c54c85a508061ae49bc8515028646621cec7e9109e13ac27485990b46044408c83bb153226948fc93f103fa17243738a9d038218a49999424860f50e41b88a850a322a6c36a82f920e62a8413a90c50d4e0c1c261867721422a6431a93030c1d0c1e35385190d8a0dc41c0885910ae1fa42758119060e269438883430b4619b435d8a98842f0fac10b839d06e21464262930528fa0f9c215934714ba1aac7258dc487cf0dc428c8b9d158a392c362880910b24a441f3530586e21464262938920e6063413a9475158a2a0c21590750ffa1ffc725882d260952162d285c8a52314647799346927b100c9bc439d898a4f4c1b88a77155a10ac3539351134e07f41ce8a5305de185455285a52352200443a840326f218949494615898a185413a9290873b4e241c09073068606341ce82751c6e1bec3ff893d1551520e35d938ca903185c94e53ff8c2e17329c6c4030be9085ea409439271a10ac9f586a71a2a4f7c1b88a8f1516227430b93f1253a0f941e994472886517c10b93ff06c95206a1c837114e551fe3ec87eca8fb131428c8371149a2a0c53e82ef0d5618269a38e4b0d8a21c442c86eb0c12213a385c1910ec61c2aa27c1bb289e06faa3ac51928e951ee2629074a8f31274a3bc6290cb151d63538e52a8e706b41cf5471809e09baa37d461109a171a850c6a10b4a4282a31c42b268d394e729913ca24b09042e64929a24a1b0a1f5c61d07d611c6a30892887d718740d083eb28c624a21f5c56b0c3a008c04f83eb08e151b61b88a86a8d7310c28f8a04a8d31ae42bc8509092a17e2a33c62920d9519617786ab0631518e0ce819b034216a42d390a50af1518634c85a927f5) (ReplayFast.packedGroup 6 0x2a1452882ef0d8a215c83384e514ea4efca1d8a9c89cb1b1442c87e90786139427746ed84462c2428c8223163e1674154836504ea4314376920110b2215c41790670c1e42643128b1d080617ca376c5fd163a1ae486642a986ea0aa437186dd0dda4b7c88793d50c4a3c0a376c385070623542fe8601163a2c84781863f21ee19ba154ca3b0552480496f885927aa3a0ca4483c315f10aa635386011642522457c83c30d8a216442b88130faa419c97686ed055218949d2845aa75f0d049cc50df868221aa865d0df0b0124661898b2090d71bec1cd47598d4e21aa35bd0e105121d649cb86a3099e432c35b93af031a0dc45618a5b0b3a1abc48c827506ca0dd4377886f0ff6152c2158da1150124668988ac727f22a0421589190a954ebe1b3836b22de0dd413a86a50d721bbc4378371105e2b0c55e938d8c6a4cfa35bc6a3099e432c5a38adf0d5e1adc0c6938d04ea0d941ba86ef10de1fec2a5842b1b422c129c6cb470b3a2b7c898938d169620d49fc8801160a4e6e215854a8d6f2d1c1b3836b22de0dd413a86b90d6e4ec29c6cb4715be1674309913108562d2c9fc8b04a1974ee45a74759a1c2088c37fd461153d18b629488e28c571aec12d83178b560bde1ff85f485eb10cc24e844d1dee18f20b0c42b27dd04ce14490cb04464e5c9e785190b3a4e2c9b68371164a23d447c8ae12042131494a86ab10b2217c42b886127ba2c1c38890790fd21fec41787150f4e1d641dd83c1078e15ac17a82f705460a74275884d0e061bfc99f8b4d0e3e1dd43a0862b0c5a189c32f849f00ea1ce408e8133244605840e48316a6db16749c5860106e24db29c5caa1098a4c3a9b6cb25169a4a5437d8941160d4c3e52493c514b9432e9f58b16909b1864259846b084e151a413c2db05ae17ca2fcd48926ee4f62188c6fb073d0a26a3e90e128be4384a2383111596291c561859d05121a6c343868f0d320be452d85f9153e131433287fd106221c49d7938d08562b1ca448a808bf34384561859d159606842af8557282215d421393df157a209c868836905aa09d486291310bf22b1ca449376904f22f41ba838321da033c43790cb04021f5454081bd0786022c22c4289a1c22b0c5658223153e1314144818d227a1ff43ff88010fd620b443a90a1213226c455e866514b60e041a186bb27f9199617786af104d0a269c4836714b60dd417786af22fa43b2111c1a106d621349fd90c503420dac111802f06ce0e142af84d70aea155c14490cb08850c46a23831105f21a1c176869b21c252341b890e1168e2b7c2ce86af0cca2c8c26288270ffa20c44388547271a10ac5a59489160919968708b470b3a06842af8557282215d4213866527162c12332c8f1219652240678b4b07065104898431386963aca188d44721c2523c9cd90e1291a050c2ce831106e24e240c6907304ea2c8c987913d08561ffc582882d0c1e1894314866516950c46870948d06e21674870814315be2c8c35784c52922063489e91890ffa1ffc4008375104e20b443a836506220c4c84c90d70dd609d48628b4116961894987842b160a52243418d890a224db2a48c59d06ce0dac1ba8275261e44c49d8842b1696189458286658df61864332548fa91a4e6c2ce837103420dac86293fb109a157ca4790d303fa06f429f9186a91f06849c48adf06d6088c13a8367070a157c86582890872155c342948922622d2aa46c371169d44de1e1913725d9522e0f4929ea31344f48c490eca26318a486b91310c1d522637d942ea90f2a241b88b0ca8fb43840a19475956a0dc459c547381ca1cdaa37c4c5278936fe3008dbea8d30204210546186e22c8a95dc8172575508e9e08858a19b100c86685f2a7170f0c9c58613053a508a6dfcdbf108a204c41791ab053a4cfaa2fcaab06e22cbaa2cc37116154f1635593c4a89b0d0c9fe5447a1c22a441b88b14a88b12f433450798d8241e48d5542f8c324ea2a14c2750c25474e5518371164d210e8e98842a84b2a9c1b88b2aa8470a848fa541f86e22cb29fec2f927fa19b2a0bd3c3163150560159444a81f1fec2a453338abe068421d93332885475637b91d4a8130d341cd4a97952e2c6a9f6cab706e22cea6a9c0571aa54fa62ec91aaa7ab507c59053c986e22c929d8d33f22621bc287ac6b50a6643d29d1c56928294d66a048b44a60b4d64982538d8b3a18a437893b10dd54d960c685489b7f167432d8299054636fc99f52b7a56e4cfe2ce860ea2df1b548b793fa883b059c20e53358876510a999c127013e06fa231c46303794c861b88ab2a62b16aca23416f82d205bc0dd523f891e48fc22452af89564aba986d22f0c194c16852913ca60710ac22a529588560f0c96c93150fda063441693a306d5455e28a84910af1434e010802b21a511c60dd81bd07d70144097414382860684238814328720fac0d094610abe1a8436a86b5069e135c2ba869d0aae0c048ab506ba0d61b12948c4d907fa0ee20a1d0e1028549be2468444a3df136434e51a7890611128c5c629282d455e221802321a704bca2750a58ffa1fac96c4e7ba89e371602a81be9517098c2fa48a187ca17220c1c1831cf511c630e847087d7050c0d0943907d6228454590a516962cbc582849d162a2d1c4788b4f27122b7c86b8875101a15fc2c18fb303ca37141a58d58a14b))) (q (ReplayFast.packedGroup 6 0x157c34d8557084e397c0fe85750d321a3c7fe8dbf1cb60d2c7598b3f08065152973c85910ae20bc83392e71c7d3ff62af81a103fa06ec0938111037a1a6c2ab88f7162e4ccc1898b0710f214fc5a69137093a0a741518ffc9cbf11c472f880710122014417885b20ce38fc9b492e7a7ea43ea95dc5692467145c9398ebb89f213dc0968e7f87a200c2455d38b1525229e0fe83129057131475846ed8c022d32277c82b09de0a242b4859d02660be4870837114b622f454f8acb0d5e3684540943708564f7c77d86ed157920ae09990e109de2c8c17c8adf11e20a242b4859d169e1abc6d0932f160a10ac9ef8b411df61bb6312862d0d6f1bec18082ff0d3204b4018840527b20d7c9b344ef851215a409982ff0d3643840d085570aea0bd409684ef0ad20dc445e84ca89df15a447884cb8a524daa17ac56909fa06fc230882a826704cc27793d3272e1bb426786b70b3a04cc111856909de50541b888a711562a545298aad0d560bbc73f91a1225e216442b83bb102620bc42787a709ee132c266851705ea10ac53b93f9287939fe45484cf0ad21a8c36a85fd154a1ae4294869d11c613dc2d5812d281926ae35c869d0f0716ac973424b8c320f6c12546ed89de04cc9e982230dda167414484ef02664edc353946d278613141b89201272e07f4529831305de2aa442792328ddb088c14484ef02661bb4a3686a70d8a3aeca0b46ed89de04cc9db42178b5a085a277c13316564aec2b486a3135613bc09994150daa23641118b190dda145c26788e309ee04b41dd87831652368473f842b15f51bb695d822302661a8c27789ab0d4e505426790e5272e1b1442c8857105e419c84c86ed16514aee0998b2b09de26ac0998b0b147a4aec982c51d137a07f46df831316594ba60d08366a57704cc2778a3d135636fc59686fb12822bec94a822316314806543851d134d26b61dd9418935704cc59844ef82660a868708b2e82671adc15084ef0a3e14640998371135a439454641338d6e13bc28c851f0a2e0a840998371135643940fe921d0c0243de955943a9357505436a887b13461a8c2b484cf11c613dc09683bb1dee26ac3c1c6b925d104ce35b84ef0a3e0a84099837121ca26ca277c2a109de1adc3c190f706e24aec87281fd151a13142a492010c020c4c56052bb86e222c445a86a7135a1b1442b886110b61524833880d27de132c87d86eb0afe160423d82cf01c6079c941939706aa432c219844b14f943de3c193cd05411e0e15084ef0d6e16743c1930706e243dc87281fd243a13149e2915707021af4a26521d86262a3a87bd39715771a9c87b84c3098a45bc36286a30daa216442b885b219620bc83393ef1172426487d842b15760dd453f86b906ca0fa411093150d3945be4d18a8f221e293a8abc31314b1443e8659084a1ef1a9c460c5490d891e0e15084ef0d6e04cc872837113664e5c46288c10b3a297498790850996133442c8857102620bc3d382f50856368454142f58b3a0d443068e3f04ea0b241b2837528ca084490887831caa1c1c38282310bfa2622150c6b70542147c28c82f5138626968728b1085eb13bc17a86b70542147c28c89a50a2e50544fc81fd21ca36fc866c313162536fe3148dbe93f326e443e86a30ad2133c4718da109ee04b44db83bb07a210ac73f942d13810bd635b82a10a3e04cc87289c8854313bc35b82a113f20bd44e181fd21ca11b458892011d7713142a442f58d4e23944748ad110ae218442d854920ce20349f784cb21f61bac2c0857f08ee0b3c0f481e725060d543d982f495a342149cb8ada8a93216442b87fb20ce4ca42a449f985422d22236c60106262d12150c6b7054211b40fe8a49260e0c4c522446d854213bc35b899b14924c1c522846d27f228dc21593ef10b642149cb8a3288db4e5c568442d948a522451b42a1885a439421684ef0d6e0a849cb93070d4e235498386a708da133c35186d5138a421442c885710b620bc83393ef213243ec2158b3f06ea2c0c35c836507d21a7411085ab28a5235656e846da1961b12150d397085a15a42ce84ef0d6e133c57093690d56216442f87d5105e1c542368b4d27f22c1c21586130a520a8475d84f688db133c2b486a30b3a18046df862711aa44bc5a1829d05460eec35c8e3f0cbe13f48b784270856125c0d7846d160d10b627786b702664c1c9cb8ad1085a07f4866442d95a207f41899307162623bc47589f9277a4a5421690f710b2215c43087fb20ce203489e90fb0b0215fc0e2837b01c64a7a87bc56b243a2cfc29a84030102108421183bb08ce4c12568d30721ee2b4456e9295277e2b3a87bd0f720ca432e37d885710c2419c40690cb21f543de9838b1311de23ac4e293bd252a4214216885910ae21843fd9067101a44f487d85810afe07141bd948aa19b0c4c56e49f996264a5458149a5947243944cd46158eb20dd430a836689df088c9e8939709dd235695d85b889df235411184ef0d46133c87286b7282a4ed41b88a51134a421442c8857105e419c84c86ed153123569cb8223163e13bc35184cf164a43944dd86b7282a2b4c842885910ae20bc8339099163a1bb635c916f03360524294915689df088c35b81330dda13bc28b851f0a3227e454281fd045a0d2c04083130316501461944ef84464f449cb86b702661a9c376822306e2) (q (ReplayFast.packedGroup 6 0x45c2b481150a2e13e427b812d03220dc44548e7e8323045c099869b0ad2045428b84f9025a13dc00d82ff07a2516a08ac1150452045c2b4859d003604cc17c869b03220dc44548a53152a2ab435586c510b220bc9838aa927f229dc215938f0c1a2a9431285290d6e13e20c8c115032208a208ac229022e006c09982f9147a2b5459886ab022a1b1442c882f163236fc59693f915f649bc2158e3f053214a480f4115803604cc08a8229a1c2006ca2f411784520a2400d813305f21a1c17681170b3a0dc45438a53152a2ab435584c50fce213ca448859241e2aa208bc22906e2157c099869b0342155c213868f022e145c93682890b3a006c17c869914a62ab490086ab1df64f7c9998625154a4ddc2f74229822e0a2400d8a3d16164c1459841178512006c09982f9022e08a42ce8371150e294ca378a948453045c1448191803604cc17c869b0342157c2ab842706e2294c55686ab1cbd045e144859d003604cc17c868705da28f456a8b0b16621aac08b8b19098a36fc33e941f0786522457d41178512006c099811585f22b543558b310b3a0bfc34c86870d3606842af8557084e4c1c77d8b2d0c4a17e49ca401b82660c0417f869b21c2064400d8569022a145c27c84f7025204b408b851f07a2222ca214117931a39fa08ac1330322006c08a811705f22e741b88ac50d8a432c6d08a7c822f04540c890e12765045600d819121c22d1c5a490e513862b4443090cb101a2d142bf8da1093a2c0200dc1910512006c28c9392803704cc17c828903222e741a8801b04520dc454d8ac5116a22c45468a57098a4f14362859f0b42216442b87e90ff6419c96c84eb227a43ec1e38115022d08a609981910512006c34d81a10abe155c17c8b9d06020dc456288b30d8a215c4309067101a43ec2c0837503ca0da423881bd04074ccc29f401b82660be41448191173a0bb41a888e911ca2d245888203163e131400d81fd08da408442c88570fd21fec4278e8320ce13ac89e859f0b420f1c87d80f9022f0734385401b826606445888203163e131414482f9169223944748b9d05da270c568885910ae432c87f93470fd2213c8338b450226045c96c859f0b424a4c318801b07860d54219420382660644588828905f2239c34d81a10abe155c10181fd266611b458094232041080e18089c308e24a1c568419182660be418082ff0d321a3c34d84ef05ea080c114856924660dc422a86a703224c1c36290cb14b106462ce86a706a24f14362930710b2215c43087fb105e419c4068e63083a133431b929321f616042bf90cb0c7234640e480e3117222dc91191590322152c213842b07aa29fa20ec5691146107222ad0e50ad216749da89b314ba1aac84288590faa20bc2658ac927f22a0c215860d0c4a14a433484f7092e0eec22a44cb8c0244bc1dd87888453080c277813305f208a428f851906e22a4c4d18a4f03fa4874300822fa556435a114c20305ea13bc2ce813305f21a1c176837111561a9c114842d03fa455a114c59d0d4e4f14117930703fa48742628228885b29445279351133908be2ce86a7278a4c1c11484c522dd08a65428a9d09ca522453a420382660c0417f868f0d36080c95d813305f213bc17a820306020bfc34c82ed0d3608a45248a33260e10b2114c20321ca0bd4277813305f20c0417f869905da1a6c114822f0d4e2354216c6a721ca16741a8842d0996216442b886121961fec4279067101a23b44e288ef11d6133487d93cb0c6e16041bd81c9167e07a42eb87630322152c213842b16060f561f4803107aa438a265d0e509c2421429489f8885b26ec8878b20845f16745929369169a216443093f9105e2034583857f0856125c9d3860c845316743008dbf204223e459288f515c2216443086ab109e203483c912f0afe08a4117849d132110762948eba840713bc101851f0a3228e458b89b91b7e07f4866420385ea13bc09982f90d0e0bb420e82031476292451c93bd260e10ac216420383fa167426586a71b7e246486684c5109e080a265c59d164a2b8458b84c50d56213c42c83130dda408220ec2f509de167409982f905da10744618a331336421498384ca918713bc09982ed05f2167417a841d0d4e36fc36284cb8d4e2164865884f16261314590441d95c21aac5928b1726d2131495042f589de04cc17f868f0d3606842af85570aea107417a812d1b96132c28b927326d5132e0d0855f0aae109c1b88ffd0abe230c2654dcb8d3615d40d0855f0aae0bd409690e5084e167418082ff0d1e4aec6e593e327be4b9c98386251cb6421443e84ca9cb70be44638ad90d6e2b726e5c55f11ee132a20ec1a10abe04cc34d8557084e15d42bb84ef05f20c043478e5b20aa145c28f851924da372c0fe9333037606f42219377024e0eb428a88790839372e0a48a050a2a4f7c6e550558342157c34d8557084e0be4180905503fa0dc4987915794ba4c1c8ab530f8342157c34d8557084e0bb435586c525ce2a4c46184e526662a0a82ac47103ca08041b88581100e201441790671c7e09d41b48375070643ec46180ce9ffb1a9c72fd2e70d89396e0d0855f02661a6c2ab842709de0be472d8a49147228cc973932a9cb7157c0d081330d36155c27786990d1e396c28b851f0a3249b44dc933303fa0c4c82a4e5b82660c0417c84ef0342) (ReplayFast.packedGroup 6 0x8ea783c55b1e0d39ce030916484f31bf473940b984f202e2668c5db19a249427b4c1c711e93d863bc872300e6001c39c4dfd82a63a3c854884b002e00146fe4f5d810a4572554caa900353d5e201853508452d6e5ad836d15b53d4612c85f09e4317149f991e89e3f025c15c4f1d8192032c324433d828e0cf278cc6410cd13bfe346868f021d3b6607380a49d77169c1ec85c48e5f035c3974dc38abe370a758c159029a3c7273fc6990d160cea298c5312535397e8ac871e8bd317a434e4e5b840a38126e5c4c509d9370e2ab857503ba033a2d4c6bb0be908ee2d4823b0b8d36a69a4829298fb07440d34bfb838206f407f9110973b01640974b53918200c258fc031033a512258cc6bd23dd2b468528dc29577147c5fd4aa98daa1bb2552c6b9262d2a7630b85c69537078c1b34a8f8da62a3a54aca951ffe3d7414f8fd6952b2a5414b82a51ead2a567a8829b1fa12a3e4268a8d89ae484a542c37520d929f67ed8f61054a40524a9c04112a50a4610a829094eb0764082814894a3076c0d348d58d9e06f40e088d501fe45dc02c8043149f0eb401849f98d4e3b624ddc4470b4e0eb42e5499186e20db4532498d86de0db452448e391c63db478c81531ed1246609c800f0f9923d607b813891d714644eb48e391c63c7c0ac8f9a91c705340a78f2084ff182c13f48d5805e00ac36981a7229e032c8468042876b0ed422048c385b61932460c55f09be067c45ccced0aad22de9c0844491671a3c931944291631aec426869c915740547ed82972009228e35e9316909b0bec426488b80aa31f2426c2fd006120ae32686688fcf1a9c83547898d4e4b5a252c15f09491c2e35e84db05fa1a72384c56920c600c409284f88ddb159477f46b78146473231cc51916a5185603291788c131ea443841fb8202040c34e41f583f607d20bdc1bf222206f40bd81be8bf315ac6fc45a181fe06f22a4c1070a29150604b81bc89df4aac94944e5870636a2265c5651c7512fe00e802900ce01b41f7842088cb006c2b280990a2e1bf41029242840712fc4a740998daa006c2b280990d461bf437484650c46080c00d82050aca3b1a232c01b0a721b5400d85650d461bf437482050b2e119426784f687d336c428a42a98d360fa40d082a888c71a9c3558ba088ab17f43008b3e8407080c04c431384ea0c4a216c1a10aad0f5634684f68627109c30942a98d364cd42ab42898b3a1832111c4b90845080e29c801a81334e5c1ea80990406006c37e8205051215949c9822306020c4c1544223973a4f4426288c1279d026600d86fd0aca1b5404c868706021ba4a17822287ab4e5c101801b0dfa081414485650daa4e4c5ce93590c021b0442c87e90ff6115434d86870dd2188c1ea93d1098a13ac088842c88ab4d649c9809927a213145ce86010d8215249e7442d840a159422a441da0fe4ac2101c01b040a159420e8202855311c41af839e84071b5400d85650dfa0aa434386e905f20bb434d859d040a0a2431183d5040610b445584ef0d4e20aa216c6fd040a13941b884c50896167423186a71d610aa62ce801b0dfa08141448099085a4e5c15488ab0d4e132a154c0990036150415485a10d4e18522d0c01b0132150415484c5252a15949b6837120424f74583885907761fec42642a9a7921bf4102837105520e7a2a0c5410adf1a9c37e8205099515061b88b16885b02642ce801b0dfa08141448565272e080c2a0938b09de1a9c94a84c50ade4f145268191085915be9838a448a8302649cb820300361bf410284e50a8215bc6df859f86e22b722b7c37115c1150694a86ab06e21854231c6fd040a15942318b0689cb0dc459084e51649080e2ce8203151e4c1c455446d870248a2101c37108da2c4a04cc1a10132080a277ca9d15421396300907f25bd132e362839f10ae0dd483386ee897f424c99f446d9b7e2c5a144c01b05120d5610285650839088e10286f90aca06848fd84711d6612fc111428986aa1a1c00d85650daa0a243118e3a88c714bc9214455a6ca06ea1eac1a108c6155a1aac35507aa4e7220ec52f1d8d0f5600d828906aa15b41ea86ff252a2a041b88b0487ab0a241aa801b0ada159436a8c59180630d421582290dfa14bc25c84ad0c46111477886e886ab1bd400d42ff958e08b45a542898512006a17ac81326490a2625882298dfa08142b287088447060c2cb420380361bf4102856527f651440de802110f20e842cb817f21a502660d0836707060e1400d81a127f60264013856f019d06462588540828715a427c4115a45e41d200dc01b0286474c0a1801b022a2ac41b88b34822b088c347869b032215a408a851711c613dc939812d07a2510a08ac143022a006c9f686a70d8a215c865906728764c8459b41918286088c176811500364fb41018191152e521c26282288407050c08a801b0322050c00d811504464fb435386c50d36157c0d085570602215c4309067101a1bbc2c0837503ca0da48688471037a031410142298d4e1822111d39702860a2408a801b21ca08a40a1801b022a0a241118a9727da1a9c87286c510ae432c833943b166e0dc455d42898446045400d814327da064454b86a70c2a521a114c51f13520dc44df41918a32521a099c51f13f5045e2b4862c822b050c00d90e128e9006e00d9425003604cc18082ff0d36)))) (q (q (ReplayFast.packedGroup 6 0x16427b52bb8c52183a955d16f267d4a8e24a9228a54318742e6529588be014443c52878ad213f2938c5fb0c5e1ab4860526385aa46fa929c2cb04990ee621d83b8a4870afc919c5d500250c5e35c8217062e00c2917c4810f1d414e0698074a0a30d0412d826c9ff3159c27f4ff79fea3fdc82885db20b13fd68298ff50ba23fe2829c5d50ba6414a668c481041a0e94668522985b619220f7c1ef0eda1e5a911c0350119487607d8138a42703ec0c9428b84420a2a67fc48d0aaa442a0f9ccff03e5483e2a1940aa4030a6c15e82e0a3df0db411951dfa49e0b828edc3a908fa0fea78bc483287d3ac6522836d14d9225e44b8eb11e2d45e68b988da8ea30b0c3a8516f841e0a5c39b43b19e6e3cc41d88f34a2cb00bc0168303075d04de0e39143026d45760a68f38a2af105420b8596a29f1efc399508983c242226bfc0e31afd43a6025812e9c5f174c929877d1006180a009ce2f07f6004c869c019172120a61d68cec8c7b20a431e50cb88f615fa68ec6171e050c760308063063929fe36f82b494f7186c15a46318c621baa53bc4e5073529ce2ab848d075a1394a244a4d828a06224d0c6a91a3922ce06e927700e90de602d8379048922668708a8111321a2c35c8a7b0bfa17fc53c8a7f0c2e49fc1f08a73116614644a48a769167438454088990d7229ec2fe8a790bfe29fc30b8a830cfe1a2486586ed14ed22668708a81146e22648698a7f0c0217fc53c8a7b0d42169420185f5042e096c52682ef0d5643a436c88b3022207ec8f485c9044e099418684210f4a145c8de48b3a1d21b9c459862d14e522ce8708a8121a629fc2ff8a7b0806180453c85a50bea096c52686ab146e0bbc45985c9044e099421085170a6a1b144d088590232476a459d0e90db2438454090d314fe17fc53d84030c0229e42d28a37042e1a8444c83e507a647a426d88b2a1d328dc8708a8121a629fc2ff8a7b0806180453c85a50bea1a8444c91f91e42171c1f283d309b6098c132873511671a7445990e2a1a7438454090d314f617f48748a78a21f185c9f350fb88ee128a874ca370d42185c55490e386da297a869d0e11502226420190e90d2e2a0c869863f0c82438c28b852f21f5438e28a81e1019e12f403f8422a1a72a0c20190e90be60964a2290e11502226486980cf0ae6078494d851721c543a620190e1150228dc2f785f50c4a091c12d8a83149a0bbc8878a7321d21e22887c6a7099e14a428a81312526182418e50ff80b6091287dd0cb14ed43a628c851d14ee268425c8f5781023d5a865d0cb21e5438e53b8669092e27e64fc857ea1a7121c33450d18d5218d437543b78d2e155c1db8ceca19b45f4377508d891a11024d1d08d134e14644d150a595222aac28d89b0a11b147c28e8a86a0d718bc2ff8fd4a0ab18a417a91aa908f196442385b6a07718a48978289089a1962810d06309ed20864108872a00b18a440b4fff8df6520433786670b9a122432682d91ffb10541374fdb89b614527d2c5eb08413d9e359834d068a3c963e0826c9d0f0d0c72fc1fd0731205e2ce8817105a3f6c2dc4a858c522a141cf4dbba64e18324c3c05b149d25a622f8e8692cb186c2fb495f8bb6174c81d495b857e4bf249dc8130fd216fc49ac30b09d9248687484e8922f0a1400d491383a203c46c94901836e1ba2476c0e505ca128c3f2879a91c700dc07c80db0326397c03948e188f2366a46ec0ef00ce078c8e348d988fa0ea41f948d188a236ea3a1c0370e8523261d284e70791225e0ac81531ecd224e036806b0be522360d093748d6b157c0d081828a7b0dc444b452d8ad204a429e450587c249fa0c3c6cf0dd1030e35a81870a0a23c435a868d018e030c0148da10af20db429689208a0b061c35c86bd0d1a031c06180290a0a22346d0857906da14b448b488d830e1af435c8505018e030c2948da10af23c1c1dd83e11dee1a34063802906da244c296c443085914163d080c7018623dc47085050a5a15e478383bb07c23bdc46e4505918e21f428f908510ae419c99190cb11d9061e35e86b50f42031c0618579030e231c478850511ed220e0f289348a0b234428c868f0eb20dd41bb92e91191061e06380c30a0a15e435c86bd0d1e1e840c388e31106261c480893b0a321d641ba837725d2245a441c6a500d2019c4af888d0312220c4ad85191e4a23647d2488d8d4a0d2c44188930a321e24362862f219622324afc6a503ca07f44adc883126b14648ef48e38f42061c28286a500d2019c012801d0296147c09786c5250e238a0c3c0c7018614142bc86b50d1e1e840348067128624d40c3888f0232146c47192a31f0e0e44974418780d2019c0fe8186926b01a40338025003a04bc0fe88fd8696062246cc0db1153071c0f5876b184245fc039800502711e863d088fd00d6019c442c34104e11e86036806b00ce1e84210826f077623644b4895f24e225941b88ef7115208fc4ad47a1a4e225944b4895f0d5201ac03385170a6a14a4442893504de089c46c811905de1e824b4d27112ca01b403492c12536145c4b44fdba67e089c7ebc27505693f4630d8f029f37187c96285ca92d301b403585f30c4a1e244b44f6d83c617dc1c74e8f88f23a3a735c2c31cd53da60a68f688bf3028c2fc442d8abe10b2125c5670495362e0f18d8a9b07035c6c1423b8c3e) (q (ReplayFast.packedGroup 6 0x42ca5c8c653057e363423d8f431722001c1088f3505a623743908f129723194c2e982bf24b21ce2147c6530ba62e44043808500223cd47968d5f06c20b4c14a828e97230afc0318b9105ce082c1088295216e3cd29e8c5d31b9e4f42a1fc1c3287e125ca26831f1e5e0714a20544d891601b42e990ef1e6a08443828d5f22c20a5c38e8f3126ee117479e8e0f288f3c4ca22c2691e7150fe7a1843f1e7e50fc85954418aaa3cb2a1fcf43087e3cfc2aa8f2d039650b26e7c0030022373aa1ec44b26ed50de0e7942d8a223caa964cf2b22324b2221fce6b08f21e543cd91b90fca427c21f83a30752112c6768f40a8473cdc16180e5245e3ccca11942584c63ce2a11cf37058619540728f3100721c82a0fc47909023d0c7a48da5246212dc6fa5417a82e3cbc3af81051e5a0734a0cc3911e75505e0e28f2d282b0d2c53a54118ca63cdaa06c5db074a12041fd41ef8e9207240f75405812e07029fec51d0a3e30e2880cbc30a362f62287c5090a1e44029fdc64504e54fd68328b8ea14b2b2c556851915251c0606d87009347268c8524f93a7ea3e4c2288f42a7eb114c2268f40a7df17ac16c84930c994fa61d2909ea7c7071c09e44a788f2129a9eecf111dca176c72053d980b60fba8c2c0d323094d6e02a86a10d464d6a9e9c44d21f6182c3ef919308654d6e1d6935aa1f7113487d53d1859a2fba6d9c0df1b6538ce71985d30baa3ba2719ce450ba238ca902d20509454f3e27490670ce61baa9e6d08b25e60e7a9e4c25b04e14f0e29c8ec6a377187c8dd538588064e129b6c0e522dd4c36215930d0a8d3dc614f829b1ee1420e3109082a6d31a3c34c85eea687099c2fa53018d1e4c02999cf310b6a3cf28f9c25b0bea1a6419c446f88e611bc1dd842723e54cae0fe81291e1d33c6678828728b933c601881a528910aa636a86a303420aa40de8cf106cd3bbe29a8eeea4070f0c87c47f58fea2c52587c69f0d462d2c9958c5c93fb17f451149a188aa2ccc2ff8b368feb0f0c58244e381be0374740430981ee04ea178c1a12711046e4fe811105e24da427384e3161e046408d87f51342146408c84e309ce145c18492030d4e24ec99852038d424db450b43098d420c2450686a126864cd450d49a193fa0444178936909ce138c587811902361fd428b86a1143e4db44d08a268feb145c350869f143a1fd49b68a250b36480c51685b71022419c9918a30a407145c3728ed3266607046f7857d1e024ca420a92031dca341c77a93bd80ee4ee616f88d8a6673b4c9a486a10cfe1a8c371868503ae4ccc99293bf1e064ca420a873d05b222141f447f58d3e284c99a869f0d4228745878a2d127621143fa5375814627d23fac69f0a2e223c5098a3126da4dd42928a2505761fd431791730cb2196c9dbc37125b703941704b0f8a2e1a8434f8fb3161e2ce4597933526da2d2c5a08b4f0b3616dc75fcebf10212c3e28b86a10a3a4edc4df49fda6d20bc428b869f0d4627f44dc8b150a3e2c2c99a936d162e2c4c9a18b0e93fb4da417885170d421a7c35192db13f6280c9b689a113f94b6e178815d1d4a0bc468382690616386a4d0c30b134116ee16d81d7237d0c262cd86a90d864b6c42c8309102616ea9dbc69f138e4db477b89c0a7670b3415f8e8ca74b08349c7c2bf0e714e0616f8076a6b711841f75329880e3b4a901c48d08c2442a711c0d911b2113c711510b8dca1a8435183ad22160fbc2aa8dc4a2fb073c47a4e5181be48d2178c5170d421a7c9b4936d02660bc46e8938126513746350869f0d46314a178d38f0576145c9b681330cfe1a1c36e86e3266a19bc333862505aa0b6c16c836526b637441788e5124064e92728c69f0a36046459742f18d421a7c3518a03138e289450e8a3113ca138c2cd86ad0dd60bc48be4dd19c5a39441088eab080e10547578cf302ba00dc6e8535b8d3e1a8c273935b16294e9634f86a316de31841bb8bc2a71f145c9b68133274a4e3c28b93492666075c36e934783c60e7a999d3472666033a9d2c517268e4dd69ba857103f14dd69a386e50dba165c2b9906e82671a84099851d274a4cd49ba8a17274f17fc50d53a58a3a146450785fd141904ce35086a326ca4cd49ca85fd026630e29cacc3b0a3e27f29c0d381167217ec5a55393938e08b450e4a0f8a321474507538f8d421a7c3518c530d3e4e047d98b2ea6eb4d9430085fd26e94e2e28c851d1421314e6258c5d0bf6314a9c0c6a10d3e4ca408c8a2d0bf628729bac51d14454db69a386a10d0619fc3518685080617bc2fa851504b60b640f084950292007c01680cf00fe108c21092af07dd4dae1a58270a6d30204088851726cf0d2c0fe818aa6cb1a8435193650bfe180462253658d421a8c9accc490bfa31429a4c6dd0dc64cba9a3c67f0d0a01a4036851484af095c13853358dc62522999c6dd0dc612bc337532f897a19ba995c11914594ca634f8a2502322d02993c641237d4c9636e86e30cdd4c86320866691930114464475181ca1d4298bd3e9129d24a62d186270bfe24a26ebc6a31bad4c567419206a61f0a1c1b55307847e4c1630f85c69537077454d4f1b8396071478d501d88f211ec80e4ce58582339297ec02f004e0084a2e51dfa3be4902973c6bd028a1452944c6a30da64a22810c56920413b660248ed8a5af46b42b08527258b) (ReplayFast.packedGroup 6 0x9409b8dd5019e03443cb8f3b0bda3ccc0848107287a00b46888d0f118619242e78ddb0c9e3cfc8af8f410892110c9428551089612dc7b68f43061e11e42518d090499457e01281371baa033c06885ed1e660414796943d08fa004c0e28f2f282221a47894dd5a95a1e5c79d8dd51e720ca4a0b4dd588ea17b47998063020a3cb4042943d22e2470c89991b9092a3d246ea848b1e7e176ca1f847507f537560828f2d010a50f423a85ed1e66018c24a8f49238646e47a0849122be3cfa3cbd4b5092a1e5c3b194b5296e041479683750bda3ccc0848107005634446878dd50b9e376c79f94b9039a50f407a802d06b24acc918c19908fa150c2248f409bab52d4a5b81051e5a17b47998063020e04240128137019e48c41ba80f5005652c46ea8f34a463344468785111e7e11e47a1923108fa3d02918c64b096e48c4289869c8f2f041ca5a81051e5a0734042943d0bda3ccc03194b70bae11d43cb877906ea00ac79b82e90c9e192c2e78705297352c479a54b7804a04dc0688855019e12247a154b5804a04dca5a94a781a22154a5380cea96b3d240828f2d039a17b47998063010a50f4a5990d3a38646e42888f3f0bb6434c1fd54b3820e041424090b51e7d52c61b382928bdb51442f654a5807249822f6c109020e00ac6888d0f04c2529479f85e58bca17b434e54a59a1e34440848107005609842f48f49294a4ccc789848728463d0aa56c855294f121c7a154a59a1e34440848107005609842f48f49004a04dc06794a51e26517c0778f42a94b009409b80cf01a2343c6888109020e00ac13085e91e9212042e781051e5a0214a1e8f0b004a04dc06781c51e5e508c18f54a39e860c7c0778f2f1e26054c92243f1804a03bc1f8543da87a3d241618f36a87b125415d802b287a0a4ca51543d85760094a1e802d003e3444687944309b619342f4c5e30bd150f6a478f32a7c712547a452ff87223cba038c153038e001403842cf88f60b3c8e151438f963cf47c988e11e7d3e4e2be88551e8e195ca1e84a88943215424b8f411f2611dc2504e738baa3d1a717c0db02be01ca13fc77d22c21f2c38e83fb001201da0e8c2c904fd04dea538f4310aa04dc97f8f12826f074479f9145294a3ccca538f4303c63cec0f08f2b062a075c79781dd218621542be8155026d34a60aa8f4490ab037c07194ac83a352c4a538f4308f252947998063038607447a281d71e5e038c0f181dd1e763cb486182cb062a02148e18e732372054c78984171e8e34a479e41d1a94e3d0c23c94a51e66450c7978e2f03a207547898f2d1e76037c42a5143a94e3d0c0e180e30afa05548a18155294a3ccc9f181e32965529e79b8f47294e3c4ca088f2f294a3ccc0e182bf01c2103c20a8f3f1e7a17541d28013296a1df43e583f6a5d70c5497554a7a5fe036ca5353d1a27e4912166c2cd27a14bfea528f33038607840f181d71e564bfc79d54b5816e529479985d5049a07840f18f2b29670c5479d52ffa5fe3cbaa52d4a5294f075c79754a5a94e52940a994b183c23caaa57c0e101ba52b679794111e25529679c8267294942561619094a94b078c0eb94a51e5d52ae97d8f3c8f671f343c887b2a953120423d8f3f081a3d0aa53d3331e2552960648f3723bf3c4c79d82c101b6509479891df052a0a5c79a821b05191ece84a8f3686af01b406790ef05ae3cd47998f37010e08441ab80dd0f66496a055c0ab0b9e1f04a51cf35057a3cda055c0ab1c4200e4a4954a185b2124c323544d9e7a0e94a26545fa8b63cdaa08ce2f2667099c79c52ad88223cfa92cc0e50cae43ea717ce2f00ce49647a192ad1e6a0b5470952ad9e663d1c9568f3f0baa504479e87050efa1f2c97d52ada4b2103c7a15259a82238bc7a3945f1e7e496479a8f331e8e3cdc0728657288a08441628f3d1e624ccc023829728a64ab411a4e2f9c5e50467a3841508163d0ca2f8f3e9c5f3d1c7998f49282251147175411a8223d1a717cf31266638ba92cc49301da019c16a914aa28b10447a243578baa174c79f83571e91093e0e78061062a45148e180a71caa00541275145801e00448a250af8caa039415d82d705a63ccc79a92591e621c148579452a93f021c108925aa623195498841f1a93607c2a4ec1c703923cac1998f3a8a1f344468784790a1e3cfaa4dc14b02a605247955499857a0a5c8ef48a385ae3444687802b0216526434e88a30d720982a4cc02b05ae178ca238260a92f4554a2387cf0f823cfc2e783f8a92b11ec7a154939e72098c7984919a88a3cc23eec7e10fba45fc48c549183920b043e6548f857e3cda858c3af216152360358d111a1e49040398f310066084c01d8031075e3cf2a45cf3906563caaa43c5071e8951f6076831f1e2651be01c9460a8db0054124546181be01d29c1d38307f5517e076806728c20ea47a0946d28be123ca3785d51e660b648a5546f88f20fe2a30d46128db3d2421f8f36a8c311e41f9945f81da019c3e49133092a517a39dc0e50e75517e0eb80cf05760b5416c8f351e6608442ea8738a8b710fc7a35453852e0b92a28c32b1e7151362e89333213e4e0e9c18602a88f0c9c79c52b3810e4aca92cd259288d51061fd943f8032494292cc0e5216f0b349174f179e7a363622e8f169723155485947b38152174c382877d0f662e443058f41287e))) (q (ReplayFast.packedGroup 6 0x176c1278f3b05a63cdc79a90af0e0a3d0c3be87cb22c650347a090871e790a4e0538f3302123caca1e80f505b60b5479d8f35039e0c546f5419f814e3ccc09f8f2d02123caca1e80f50aaa3d0404485e7033e3d2416d8f3b039e4ad20cfc5e7027e3cb42aa8f410a86029c799813b1e7e0424795943d0bb6093c21b8f3b0c160b4c79a40a7814e0b4479a8087287a3cdca5781091e56018416b8f3b039e470c8bf80f5033e3cbc85c884b22ba099c789419fa8223c4c05382d91e9204fc796813b1e7e508c0cf908b1e85029e09f8f2d021a042c0848f2b287a03d40158d111a1e0a3c1bf8f490bd20a4c130830f014e073c4518f3a86ff0dfc09d945f1e7d0dfe14781091e56009409b8f431c26121c79780cf038e03bc789815302763cfca1e8614852704fc796802d0056021c0448f3505263d021acc5db00250a4e2478293034a112209fc37f1e7600941f8813f0212063477f813b1e7e0d6423e8f41283e17d21acc37f1e763cdc1ac8025026e04240c6802d003e1794187838f288612822f2c085027e3ccc0848f2b03963cdca5783f10b9e50f45aa437f9e6e04fc79981091e560c541bf43f187e23d2424a8f3706b20fc47a48137004a492c067437f86b252bc09f8f3300561cac2f2837f1e6a0d44149472b82763cfc0848f2b004a04dc23a8479019e3d0c077831f1e264afc7974359a95e0fc47a4813f1e6604240c68eff1e56072c09d8f3f287a03d409b82db05aa3cec79a831506b21e5c2f2819908f2150c7a1919909b63a5a1f8c13f1e66042479581cb02763cfca1e85db09021ec479b94af0e560c541f88f3a8f630a3c09d8f3f090204fc79985db02123cac0e5808500c250f48b8928322661f2ca20472b82763cfc24081091e56072ca1e8085027e3ccc2ed8b54851f009409b94a6827f179c0c6828f0e56042479581cb010a04ec79f943d027e3d2479c82671e8e3c4c2e88f0a827f02140848f2b039650f4030818d051e1cac2eb90a901ea00ac16c8261061e04fa395c13b1e7e042401584811e920b6413082fd0943136c087428f831a042409d828f0e563d0c25082d70bce042479581cb01ea009409b8489237e033c79794a301de1c74789916d24e91cae79b85e702123cac0e5808502763cfc030943d08f245c48b98d4b1e8d179ea578f3686ff04247958085039650f4030837e8bcb04247958085039650f403091710e56240a250c18d02763cfc0848f2b004a04dc14782d9094211d423c80cf1e860c7c0778f2f1e6e3c4c2f0c15323bd1286084813b031a0a3c16c94b70b9e042479581cb010a04ec79f943d1e72099c7858f12851f3bfc9b485ef0d2e043a09dc1091e560184a1e8d111a1e12843d8813b1e6617ac7a48f47051e3cb404281cb0f66128409d8f3304b2009409b80d110aa033c2428f42851f042c08685e4827704ec0848f2b062a0a3c79d8f39038e4bfa147cf37051e3c4c3d884a10b9e50f4a578dcf17dd0fc61698f371e6a52bc959428f8276042479590b51baa04dc25087b102123caca088f2f038e35b41f88f4310aa173c6888d0f1e7209a479b8f311e8e4a3c14780851e923cb42f385e121b935b62e7825905a63cdc7998f35295e527a3d8c7b11e2604ec0848f2b1ada42d679d83151bab4ccc7994d6d8f623c4c23a8025026e01fc06782db1e92103ca4a47b182760c3c0848f2b005635b488c815329523ce47978f490f62457a6b6cd6d015a49126b6c0b502123cac07a871d22da04e2250c1091e5603d42508f43081a103c78991191ada02d40568139227e43226b6cf37092212847a1840f1e263d1c0848f2b004a04dca578dd5038e073c7978f3b063e36941ab8f48894304ec18781091e56140c2508f13223242d40e781cb1e763cb479b8e351e6a3c4c42a8d6d1e8d42d6281810909423c4c88c88551e5603d4694d3d1027112862818f4502123cac07a9411081634a47978f3d038e15f409c87530fca3cdc7c984a09bab0424795943d01ea42d409c8dd5217142d609d830f02123cac88c815308123ce47978f3d007642d48afcf33062a506285ad43d0f823cd404392608277042409d90a90e4642d47898f3721a6446420491439c1e3cf2869d4af248943262068407223248d479e50b582761d4c3f29411081e102c2088f2f1e863cf47a2857d0942450c79b4f6d9c12001c124413b82123cac7b681c71e5e504409d8f12896f12dc7a4413b82123cac07a8503223204ea7b6c1091e5603d409f4d29a82210446948f2e9bab42a400190c88f2f1d8472a82110eeb0c541244109821217b62888f3e821304243cb8f4905b23ccc2f682d51e6a0844a1e8e730e7117b608487971e920b647998063020a3cb416d8f3b05aa3cd41ac8f37295e17b40668085287a03d401687751caa456491891c28f2f3cdc3cb8f1300be041479694af0bda0214a1e94b322e245cca578d09a12a3d1a3cbc1051e5a04243cb8f3305ae3cec1688f3506b252bc8b782651e610b361668f468f2f52cca5785ed00c604147968085287a434a2f6c109019a02fc0828f2d287a009405480b5038a07347978f3b1b4a504416b8f491e263ccc2f6922f1e7d17b609b84b786ae3d1a084c10502123cfc08390b4821304247a48025026e375406780d10bda3ccc0828f2d287a176c24084b71e5e071400944b781a250449178f128213) (q (ReplayFast.packedGroup 6 0x2c478994af00be021c8e1824d81623c4c79b82d31e660d647a18c2106fe3cf40098f3f081209321bfc03b28c10d661ab80131e7e01b479b82d31e660afc0588f13295e017c09b848506fe033c16a8f35010e0ec48e18c2106b10ec61bf80131e7e01b42428137019e0b6ca1b8f3a86ff3d240098f3f1e6e0b4c79980b11e2652bc206824d1e8e1e5484a4325814e04dc0a58149064a3ce21abc0131e7e01b479b82d31e660afc0588f13295e04dc23a835706fe07c488c8f3b21de3cd41f88f4307623d242038f3d007601cc38e8f4722c2174c38243f19e6e0b4c79982bf295e02c4789835706fe07c479d80131e7e01b423d8da51e910ec679b82d31e660afca5780b11e260d5c1bf81f11e76004c79f806d1b490dfe00985031e7d0d6670784071e790d5e2f6801386ae02d4009435785a63ccc7398f37057e02c478994af10d1004e1ac8069002611f41ab8f4080273cdc1698f33057e52bc009435786ae3d0c09b8d931e6e0b4c79982bf01623c4ca57922f1e923d1c16a85d51e6a1c143be91610f961c741fb80091c110d661ab8f431e6e0b4c79982bf01623c4ca578f2b1e720d642e7837f1e9221a40849419062a494c3bc916121521c7491b80051c110dfe0588f131e6e0b4c79982bf295e48ba1accf3705a63ccc15f94af06fe3d24240835886ff3cac1ab8f431e6e0b4c79982bf01623c4ca5781371e8e17544ad886d1e8204241bf8f350e0a458438e92451c1e44642098f3c86ff498c97b80290cc6250467643579e6e0b4c79982bf01623c4ca5784791ce621a2194c05f17ed0b4e16982d91e923cdc1948f4301623c4ca2d8f3f080604fa194c2d305a23cd416c8f491e6e52bc0588f131e8e194ca128f311a1a0b3430587951e8230846c6914285a70b4c7a1806b026e471a169c06b1e6e04dc7a380cf09223cfc21f93e2859b0af4a294171a9363cba058cf37288a05c47a4806701623d0c0778137059a12140678f311baa3d1c32982bb295e504479785d3041a1ce46af8e55052e1e5479a88db05a63cea0b8c06701623d0c0778137059a121406794af014e0b6416a82db1e663cd479d94451e6209b41d8916f01720c3c18a8f2b02e20522166c0b11e8603bca088f2f00ce04dc79f82cd06523d2424480cf05b20b5416d8f331e6a3cec3828e550f2a4be448c43299e7e02c47a18f470ca6511420a944c859b03bc7a38067026e17542e88f331e920b648da40b19baa3d1c0588f2b059a17b4167c2bf08f2175439d87e1237239546ca40b1857e52bc7a394111e5e071c0588f3f08f248ca058c2cf228a02c4a088f2f038e3d1c32b94af00ce01fc194847b08ee3d247a08da51f263cec8bc87e286530afc03192208163504479781c7057e018ca578f47016210447a281550fba1cea167d4111e5e071c7a3857d1e8a0b3c058850325863cfa167d4111e5e071ca2294111e5e15f47a294af1e8e3cc410692ad08f2175492d42cda8223cbc2be9486852711e4692413f8a063d14248806b00be04dc79b85111e5644648698c21052604fc067429390aa0b5c16882d91e763cd47a481cf010e0b3a038c293293a0c3c79b94af014e3ce4195832d06463caca46807122f50a4e0a9948a827f0a4c28b80a7026e3cdc79c813d029644641958148827b098c798872522e6029c1668f3b027a3cac195873f027e0724797413d8e3a0b3479d82631e621c948b9916d039e04fc187813c827f034405f813f04c21f042878f35063e4be479742cd84c63cc406883270f820b1ea4c8f348527524c147c039049f034403a424d857e52bc0538137184239549228f6d02964464187814883e33cac0e792c8833f173c6c694aa827f017c3e086451e6a3cc404382c7007245aa09dc4071e7a1034789806d014e04dc799948f02763d2479b82711c1e1c748b0813f1e76067c79792631e6a20ec18783150ebe3caa0cfd4af03921444964413f826e01b424282db019e12f42018d90827704ec7a0806d1e66523c78984071e7a121424b813708fe04fc06780d1063e09c41668f2f0392071c0e28f3b1e563cb41949414827f3d1c79985d308fe3c4c09b80bf06ae3cec79b8271295e383c166871d039e4584795824d061e505a09dcf33080e3cf409d8f491e6e3d1c78994af1c1e1c948b99094827701b409b813b255e4dda09dcf13080e3cf479b8e0f0e3a458416d82d51e763cd441d8315285904267978f13027e3cdc0848153015a02d4053813700d601b47998f3f10824afc23e830f1e763d04922872302760e3c3b690c31e5a0d440f8857b033d04fe7978f131e6e04fc799824f1e2604242f0424f9e5e3c4c09f8f3308ea04dc08480cf049e0a3c45d8f4108fa3cfc2f584bd1ab50a3e09b810921863cb40cf8351288e0e3a127c13720dd04fe0848153015a02d405b80a7026e210495f830f1e760e3c1a8813f21863cb40cf857b1c8e07c46c8876d0b9e3d820cfc0b525e6150c916884a827f11d409b80cf1a22343c1af813b1e8211f479f85091bb6492a09dce5b1175042616c82db1e664afc79d40a7805a04ec79f813f1e5a029c23a847d08f23d047a18555088212c445d40a7833e0a3c0538f3302763cfc0848f2b287a093c79781c7002739cc009424f82763cfc0538f331e6e50447898e7312b5067e0538f3302763cfc0848f2b287a067c2f382931e92) (ReplayFast.packedGroup 6 0xe04457c2f9115d24661b68a6e920707f41d048a185e6213a434cebf13111c0623c84a28c9b01041e4914f011d14c628f90f28a030464544432180ca1c02079c2db03c621a40de81c101fe14c46d283210d461b749518eb30a02391c2cb80f302fe43a2280c2db10d2078c0de92a31d6646640d08ee6864314c46d282db03c621a40de81c101fe45dc190838f03420d7c97986fd11461f7435c88a10a021a72190c869037a070407f838114a214c46d29177092a37d416d86fb1d661ba4190864d11422a32471cb4b06da2fd2298c869037a07040368067005221a40f182db092a14c48cc86490df6240c9528fb10cc2185c30c9239083d14c6036806911c614c496088a29207078c16d81a1071e0d0c1d048e390d2007407f82db092a04bc9e186489147125446148a18f0637d4025866101e5140628084bb0b2d21b623c8dfc90d3157c2b292f290ab056c6bf484782b6353a420c15911c520e61ee92a08bb3435c2ec90f88fbb1bf490f47cf8c524cfa3d9c34323051ec607c87428f2f518423c927c8efb06f402881ba8ef3015c02981be8e7f386446c473b84fa230c1b2472b8c364a220c7c535031d1c4e04082728e0b18048364701a7d2120438946b78082035488381928d4b127432c467990261e7c33c85b88bdb14d4a3445e787024e24082891a8bcb3c849f98e9f23d244922f0c6fb0c3619ba287c3c30b6d13ae2d288a0887f10fc35386a918f61aac5bc84b78806128612d85f2891716ac20285ee887f1a9c634843f0d4e2c9435383711542112630d8948888319cc275443f8d4e1aac5bc83410d4e1aa463d86ab16f21a9421f92a323e510fe35386a9080631ea21bc40324bd0fc65638aab093a2a021d8c48322710d66507939486af12348a5401180223d7c7a982971eb10cee36f839a865b12c484d432993d227ac28c89f4864b1a3434d833a86471bf4761431f81060af414d82e685a710ac848854a858f17ec2cd8846851f2cf42ff8b44829301ac0a4424f87b63fe2126c61f0b95092696c854703e30eec21385f8833f0db4585417186ea4ac209fc56909f2104c943413d8c3604ee37d8dd6826f0dbc57441098daa375a05dc6210d6d02c634c868b067102ae30f823f2539029e061926c80e30b6c8a8401380ce105c38440118022400414f8fd880230a9414d8fd2801f1b840e04003814e0c3c0388f33027a3cac0588f1300223cbc0a98003016e004c0688f3701e60af40078f351e7e1f0405585cf1e82380478b40a780e23ccc09e8f2b01623c4c0088f2f02a6000c00980d1014e04dc79b82bd05823cd479d821b248a02ec38e88391e5902ee1b0909d034e157ca024071a91e000a008c0031e6e0b0479d82bd1e6a0b0c7a482bf1e6602dc00894970e3900460098f3700060afc799947d2925003e00182c11e760af479a82c31e920afc79994470f9d000e09e801301a202c47898003001e3cfc038831f00223ccc28181f128323ce2038c0030162004c0798f2f001e3cfc09d9493027a3cac0588f1302a63cdc00980d124820b1c39291731e6e01c4001800f1e7e004c06887cf1a123d22038c003061e01c4799800f1e7e02d409e8f2b002603440588f132282140c88c4071802602c47898011063e01c47974011801e3cfc0588f1308f63d242f5813e801f04f47958013016211e42408f43063e04247a44003800602c4789813d1e56003c79c815325fd003e001813d1e5602c478982d30e46003c3b68f2f038e1c02007c3911e71000e79b801301a202c4789805f027a3cac79d81cf0006470c72a87cd0e3a003c79983151ed9003e007813d1e563cec0e780b11e26017c00980d100061f3438e80111e7a05c401980391e62084c00980bf017602c478980a704c2173c0188a4f07563d044368f3e82e304f47958f3b039e02c4789805f0026034400187cd0e3a0922008c0b11e2600ec00980d101623c4c053813706fe01cc18f81708007004c79d80111e5e0c7c0588f13000603446b78f46802302c47898003027a3cac0a98df0801f3cec0088f33033e003c001830f027a3cac124871d22da48da124c0b11e26093c009419f827a3cac0e7801301a202c4789805f0f9a1c743b38249033e0dfc79e4249827a3cac0e7801301623c4c18f87011e5d067e09e8f2b039e02c4789801301a202ec0538d111a1e3ce4191832d029252947984149842642c2008c13d1e563cec0e7801301a202c47899299061e04f47958f3b039e004c06880b11e2644640a98f2f063e3cdc0a48f3d08123cfc194800300223704704414980760dfc930871d00224584124413d8bda3cdc09e8f33057e052438e915522c239cc39c801907ed05260588f13002603440538137033e33640a4419f81623c4c00980d10176029c6888d0f0d7a142c1478075248a3cc401d8325043242c479e413d814e04dc09e9451029104f62f6814b002603440588f1319f6052c79b801301a202c478980a722aa3ce439f826301e623647988f412482067c09e401380263cfc248824c85a702c478990d31e6d09361268f3b06ae004c79f806d01623c4c09b8da5096d09361268013286e3cfa126c3591e6a0d5c0098f3f00da3cdc1698f33057e02c478994af00be04dc12691c301123d0424580cf05aa3d241d885cf1b9d0ec61698f3303fe174c7a3435986ae3cdc1698f33057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc40388090fd2216c36286730d56231c43f93d711f50076053806d00ce1084035826f068200a400e84b1004e0fbc35085c30b0e1bf40c3402784461bf4036806708420eec035826f044e1b3c01386a307c2158487f88811ae601b40358205241603cc2f98b9712da47944bc8972804b05ec012801d0a7a3cdc1a088c70d56260c42b886120ce203444e834b0a2e14a443e812f0a5e1e84355887700d2019c02e88f721da1bac2c0857f06fa432c3a888968a7b05ec43d806b00ce221429e806b00ce227429488fb04e201ac033834b10fe046413785e1044e08fc482867511fd22760368067084514f679b83410a7921ee036806710f6108a440c6cf1c76029a43dc17b0d56260c42c879f00da01ac0338029004a0074013852910f6107c137827107de089c122834b2222028c05d856b06da4d5c0df888103424d3243dc52902f61aac4c188590f3e01ac033826f04e2089c11f834b26ae0dc444e811910f5260e0368067275a1b120bdc98302f625da4c1c8f100d6019c137823f117b0dc445e417b80da01ac0338029004a007401385b10846107c137852921fe0fbc05180bb0ad6207c0bd483f93061ac447882ef111e3cbc41f89851036130c3d29357022204644a1852902853cde035806704e13cd637083a099771bf465d4f33a2c21c747044f3188f20fca4bfc5ff12fd2bbe2a1819292f34d144bc422380da019c111497f8d52189c577496d92fe44d44b64f2f8c0217ec4c149739dee25ca25fc06d00d6019c211826f096208fc25f4f2d815201ca795d13f11cd23362cd88cc9b8b189c32c4541840215021b1c0591b890a2e34e836305153c8621393de9e2f0434a274df59bea1962789c6a10daa50d498c4f0b8ca2195c8134effa3fa0ad2773c6dd07413b461b68a60876b154c24683b49d87418c27e4e97996a32c46568d1518e10f3627380450799137e26f8e969d7f063c26c93409d2f1374018432d8c420cb2739c1c71afd394e7e68fcb0bb63f02220c7e90881392e3618859105e2bbc14b860e92531aa44944e439c8607140e58f989c873eb47cb4d2982ae34a270cc08522a5380615f80dd000222ca6fec0dd24ee383a6fac44d0c1937ae1e188329bb7013c1f7495fa09a257c7f84dd588f64c426e8cf710005373e82e86532045370e6608cc90bf632d2563cc610a36328255acabd158e17ec55a4dc18a8642326cad0ab11cd35be01b80db02b201ca199cb55066535b66cd803b270110c621891d711b1357e30f8d5f047647a2526c53514991e5e1d287969abf171474f82430b99352e11d937e9a8308dc11e80308c9717ac25c864a9a4b133c4b74cfba056403432a902c9577147455d4c9f993e146c62e40c3818649ca5fbcbcd16930db459141ed838a07b20c7c6b9031d179e17e85e690830714420477585961dd2253c0e3094d2d1e06b9200968b185c7ff48d58daa2352232c5b108c902662d880988e5f0734397443188fa10c259ec62119f51cae37d872a89171ae42454b358bd65282595d3651ba12c4601a905292d3120c4b44b01891e41f256dc61b05712a8626792d683b3076488f4a4389ae370a4e1c0dd1c4106462b18190934b4fec13848e980ae43c20f6c0d503d9239e0e5921c91cb45fc72a946d1bcd208614d9222903f1554851481985aa39ba3c1c12d024a1e0a379c3c30a324c52377d3130d8d197e31294208c67186c6eb4631803618849d445378ad2439a091d0e10245127e10083a0851f1bec30b932e84673f4455085e0825708549464123968e2d24353812b1386048c1478b470466290c595851913490a3e37985368467048c5218b2b16922fdc7e885e10c4a125c933412b8246290c5958b490df604ac30d8fd10bc2189424b93cd0dd64a2443a8b11101a146c2bf412b94862fda091c233166a43845a38b451692290c59588e71ca62cf4147862f20d2145c28c851f1622270c72184cf07c2048c0958e9f21750fe62d2925f1a8217ba119cb4504662cf41fc8601093d097612e8224893f1acc5a343f9968a08cc59e86b90806392c2cc8819103e08cc59e840314862cac5a488e511d220444099067108a18c437786eb0cbe1894319849f09422b6c1be91c323720fe480d481994862fdc14a8b2b16922394474881f10222064833880d0c621bbc37582c10caa160c0e49126903f290c2db85b90776089c40f8529099e3c1c20d90890a29207e5218bf71622143c580849b8c42028c15c423394862cac5a485fb264618bc2cd9271104221bc43888730936204c40f8715131216dc2ef865b008e366c10687c30ede0a8c1194a4394861bd45a34a4394862d22634c6211bad2bbe89186c294870d546878c691486239c37e836f15de34241ba81e307061d6483785171a23159486a4d0fa56234361ba8d098dfa47da634cb45051e18046344cfb87ba489266ccbfb057131ee350927a98d302ac59a4bf794860dbc00d8aee97df187c9b94b7993d61f041b24b5596aa32f431a8cc296ab18a43178cb8866733046648627198d077e0ef83331a412aae30d823f290209f49b94aa1891221ac75980f100e12a361ee927e9043166c99188211da10bd631482f521f1210e4218658951318bc1634a818ace13da537c51501fa0fa2507cfbf1f3a054c79149eb85ae098208ac42b022a18324f4c62f0d49256e11391e49237) (q (ReplayFast.packedGroup 6 0x702576c031111e2c62526c1231f5a17fc57f842b163922661ac85ff1f61134e139832704dd0e261f085391196293c26984d51d7508861c4943904411c2e30f92248b9b187c2b287dc871329cc1c4450d8c3e38ea1c4c22107124e14286823f0b9a1c2c2ff87ee8b9b0884286823f07124e1463b85ff1531143611093850a1a22642ff85cd1072169c0918aff168650c458e87ef0c3e23042f247ef94820dbc00d8aec8b9b08849c288990bfe29341ac86bd06da2a6430f85cd0bca0eec5e58bbd24f21fbc43090f30bce2fb25dec61f0b9a0f947c98bbc9797187c2e683e51f26277a54cc37106da006c5344899871229347d88389044220e428685a71132187c2e685e507762a6458988c116423eb45684a998442226430f85e5071220e428685a7149a4e1435e836d1182314435485e713c62f049a88bca91330e243d0cc770e17291400d85c986de2bc2286c22110724e1435093070b920f941e987a10a1a17fc385837102462bfc58e943116851c2e44c8abf153250c455c450d84421a842e386d90d7a17241f283d30f2e1a74385867504a620e43d0844707124c1c52693850c863e642868c511fee31dc7d64fb1a71630fc28f8a009f5b2c0c091842b164131de1b8836d003629b2628cb3f18a232fc63b935514453e6611085c90d42171c36c870b0cea094c35e83e507a61e5c8c64ebb848208e4018430d8d8a21643f4879f26720c321fcd48507f2104c75d4f9782062e7275dd29d0dce1b7ca428ebb0b2d0fe694e86e70dbe52142cb840707f1293e2e485cd0d2e293a478c61f11e13e4e30f823b260a3d7c34585e69e8f02fc06684c09d7710241fc4e47803e0fb47a38ebb0d42171434b86910d16391a7b8c125250d0e261c482209edb02041a3827287130d04887838910d53d868d9828c9ebf19d444785c49eb3124c20f425f8d76190412f85f09ea7102c132925e9e931bec1ba94030fcd3d1e2e685c707da223a7a2c37116853d0e867870a93f7283428c89fa9e830f4438445598ab21ba279cc38121bd3a8e55f836f17d908867518f3904420e1c8c84f3f8df63cf62dd83a08443437c1104f3984423ce41c486689e77046459d4f398682088479bc6fb0676199a797c6fb23fd3c4e37d9321019d384e31f8e1287130e241c38ec29d8f1a8c34e86db09f104fe34b8783027d3b0e25784bd019d0e3614382b487170e2c1c680ce9d7f15a434b878309f1142634b85090bdd3aa696284f89d47088412d8341046609b49e485ad809a09142d68a8e9d3f1b9c37086669c8f23a427e4e2780b651c2709c641019d22be2b281f91d8d12de0f180ce844329cc25b88af0c0217f46498341149a288c709851f26ca314429484cf0d7a18042fe8569284e11541e883e306da1c247518be9044241ca709c4b7115e17f43008a4d144632fc353845526a20db463b82f117d13696213842c9227031c48980ce9b2707941cc4b538ad21a6c3cb83e31d5129de59d836d17c922be4578a73868232ea457c8af191617fc6448b2718fa0db45e848af915e2cdc5398ca50d52293450d851f0d7a0d0453b8c4926ca15a42678529284e3a8c1f183d10e120db4110907317c129de1b6935117c20bc46374a4d81020d1c0fe8a4c94e722bc59b8c7d14e522be45785ff14ee12de1a0825b151e2d4c25b4d5f868602049e44d4b95d60dbc51f4d418d4e3502457c3810bfe0d0463e8ca90d4e22bc50b851f1a831e243288edc99e315a454787830c5931f61c08341270d2d4e95180b0963f145c3f34a8f84b6520a53bcb3306da4bba539c36d17c1293e37384f694871364463420984120e8213cc34b04f1030e2b580c293571e9ca3249958776261e2938d24930b028c2b581bc9307061c3374979869608ca4bbc633003525ce13b933e92db031427c4943857a3f82013c027037d076e0ed944a922708242cb401d803a3b0a364c01d0d91241e00e925c89bf007426f4905803a3afa47fc01d1e2523a600e88e891f700746a048f7803a357a478c01d1a951e0e00e87828b7700742dd4233803a08ca1abc01d06ad231e00e89aa917b00746c948b1803a42c244ec01d130d01c600e8070907b007441e4897803a33c2449c01d11610aa600e82a8911f007474f488d803a408218bc01d062d221600e932691030074931487f803a517243ec01d14e521ee00e891290ef007453b45e5803a1792426c01d16a520fe00e8b1e83eb00740fa4809803a290a3d1c01d149d1e8600e8a8e89cb00742724709803a1c223cbc01d10991d4600e92ae8de70074a2146cf803a512233ac01d23d1161e00e92088a7b007487744bf803a389a0fcc01d03f1088e00e8e46830f0074709417b803a3692067c01d019d031e00e906e8063007401840c5803a418a061c01d01463c3c45685f9122606fa053c6770a1d01b61e186f30ce219cc8e785b680d74f0490340698a3a4f049964067911a10b202ec69b085900a61a58398804f31f40e0401da1c20072012c03b0f2d007600e806b00ce4daa00ec06b00ce09c4035806704de0d04113801d120e00940138943018601b4033806b04de089c0128421004e250c1f08977018e03141118995107e1924449402791e2138405384bf1179009644788f1004a125c28b8529128604649ab87a3101a14bc2bf87a0803b009400e852f0a52145c1a084970f42) (ReplayFast.packedGroup 6 0x20430083ff069607f41cc871304e208f411b889f12090586062852c807f1aac09d816103d22e4c2a4851f007e17f465b859d134229641b693c517962fa4261935905bb15a4294862d284e3aa409283d10de623ec018828706d606bc159403f827605840f485491726268409d8ca51956168c8428857273e130c16e8be1007e10b47908cb2807f0dc409d8cab194a168c8428859105e1fa43ea879f0a3e1afc63790a126b215a46d085290c5a509c60c81110776502c215935708b2407c309803f063b0af463a42dd86da11520f4c1610c0217fc62a906510ae419c65190d71951065e1b689a082c3065c09d84dd0d5608845258fb10d8a216442b88610fd21fec4179067101a25d42b0809906e616ac0b08a29140228bc2ce93c5098a0b7450441618d561b1442b87a705de0c7404c90670442292c201813b1796315c62f816105ba30ca0b0c6ab0d8a2184406885720ce216c31b858121da4a4c4fc81e703d20dec312929f26d205822d5ca11179630fa1b9c29506a22cb45898373169a1d942d58b2105bb157c2bb81a10aea150437580cf09ca189412c828505b916ae8d285810c7644f22b0c6ab027615841b68bc11796278a2b0c13b15e23d3c5a64197827613742e786ab044232ac6458a1b0c062cdc84288251046203c1b6885922b245543ca87e9105e2f8428f85cf0806292c62493d724f24284261867709924bec637842d032e06842138fb50c1a39ac76e44dd8c021aac2b089fb0d8a215c83384dd0d72100c30086ab0ac227ec362885720ce21643f483ff027616ac4e78b6916f632fc2af81a10aea1504a2a84e51b7932fe63990d718d92dee30090a11a8231325b4c6ab0d8a215c83386010246435c59d49cf8d72100c1ff813b18722c9c9a88119061a318c113855f0342126c2ba83b728a916ae30086ab13f61b1442b90670b560db45ef90d714ed16ae5758f4f14ed15861108a4a89bb286486b8a1e87ff006c6a543c5939e147428f8b6916f615847ec43b98b560ffc1e784dd077107d6040933d0a6a3d5c21b8403078a3d1c24482550bda07d40c4867493fb32cc2fe8cbe8d1b14bc37e868d1a2125d64c58e6312e9273629785650d421bf468182051a2232ec2b8856d097634240068d3509ca31ec8fd8a51003e03fc43c8e5a8a9327f450d42418a921a72103c24109d5064637e82070321272e4e685190a3e272a68ecb810a322db25c9cc8b0bfa324a5b3c221171617f45c941a389ca068a346c52f095a1bf425d86b908061a3428a858d073e1394914889f0be5115622a8b3687bf1ae41ef448b8806122c9bc929b028223ec7c943df880617b410b83cf07be00c40a0890492f32cb428c8b1290ff01fc24384c08313062c07e81888d1b1a3434b94548c9308845b6860116d115be24486488a0b0f849ff413b8a0a1784282813b0ade186c25984af0e563f4437d91a71bae230c02143d5857e22ca17bc3db08e504fe2f9910d0be2101c1ea413b8a0a1784282856f0c3612f409d823312f21bec7898569027e375c797868903b6049421a887f04c60bdc47d413b8a0a15bc30d86d502752bd620183168adf14141108af516ce15ba57ac61b015608fc9128bef0f823ff42f0456f8a0a178428284490442125c2578fd112f234747ff8e13172e230c362831110c2079440685850ade0db457a4e138c36139413e831106d206ac15b4d1d8a0a186c7e58f1296cf12f42f0487f9dfe09ba0d1c02d003e21fc36782850346033a57acb270bfa2ca2546c187073d1f9e969839e8adf2f442fe8bd28a0b15bc28287e70d42185c554898c8a0b185c2b4850507c2391c34b8f71111d1f9e2b786171292229c546856f0d42185c55486bf0fce268c2f2802d11820dc41b7812315c62b94573946315d127364e6851d16cd1f9e2b786a10c2e2aa41108e13172e1bec68e8625221e125c25788c3073e079436287e715ea21841bb880d0b0a39da57ac6a10c2e2aa45194a8d8ade15ac54686911d5915be2b78af51d4712e437c85391a212bd600d8e1315ea352a2b7ce130ade1be425c8205073e228c334456f9c2615bc00d8ea3156e0dbc5f24ea38bfa3a8a2b7cf37097215ba800c4c5235115be37c8d110a2e15ba79bce13114e3ffc00d8f369fff0d642fe89fa9e6f3cdc7ff837714b217f45de8aea9fff1f9c52c85fd0c6a2ef40914f37844228ca64bd3771b1a1082644cc4d0a3a287a513cc970a3e289a62acc890a3e285a5becc550a32325a5b5cb7d0a322daa4fdd3fd13f52bd62fe8a588c8b09cc138864505b20b5c79b4a4b8ad243947ec498d931a2bd2519ca4b06de0db45194fd98d72100c29484cf14de18b2756c6171d593f4e1b881229c270d5470944d989b20fa27e6cb850a322dc2709c22100363e647094fcb8df63f2a709c6fb08063f2c70985f30cd209647614f139e2618fc7814fcb83ee4d1a7e0c1f720fd352e5de8d4a9f3302fc05e8201071e0c4279ece9f0d023cf43374f9386961c4a38bc5b50e2d10de35c84369a4b51fc22c4aa1833a20fc1ca81ba94b32a643f748ff8b4a1ae42678527154234941ec88fe8b3f167c52c4f1d871e34225aecadd06da2d7263bc5c914892fb678e838e959b34444458e5a8e2f0c2c38b4a4b959a0dc45254bcb82321474362830d10b216d43f49278977b0db41b88a66963b081400d4b1983ea))) (q (ReplayFast.packedGroup 6 0x2d1400d803f18ee393c4c647ef8f421b0c42f871515b21a963f7836d06e2264454c8a6b0d4a297a3f7c123026e2a7435287ee9c9f048c09b94791539391e35085651c8e187c71d86912609391e01f83c51c2734241ba92b113191dee3bd80429be30dc46524ae786de2b9a5f3cbe7017e3c726eac569049a21fc7cd4c178a32305a642cc8525b2317a6e7c61f111e027415c4dc389be21f2531c36d14c521e6871889513211ad600d82050aca00b40d08471233a1df443c8cbb0d6a1a32652c36d14d52b661f09484912f157c01681a1076e09341f283d30cea225c379828703c60e0c9704a9d946e0dbc571427d9fa21784244827c8ddb185c35086ed0d222a7209bc13714791b068308ae10d82446ca3c4ad395aa2b745678ad9024632945694dbd86ea466a527c3e10a72293a0eec1dd019d2e2628c8b888ab31bf42ac4d9d812e4d2a029c779004e014c0d344738ea211ca6a0c7510845344630b8948997f282c21589f4996f3074638842b195916be10c85ae8ef31de4a274cab900e2252475c51f11d532962d18ca493b714744ed4ca9982a300c28d89f497832f5c5d88be100da2f02652c627085612746dd4825807e20945df46cd9d8619a229dc53b0d99328e2b980c6993f0f845274809901230aa645cc4b0a36323263dcdd11edd31d61dd8134942b166c2ef46398c722d5a502c6ab00d5196e9b6865a93ef27dc502806d1429315636288990d85122e8fe848a98a328ac51686291461069e0d38026986741247e481551f4d069e05280bd034d2e4e5c9931d263d2fb62fd881697971b4c7274b9398be4c2462d4b8fa6b231724fec9fd1b8528962fd8a2c86b30d6451245598da615624fec9fd0bfe1804654470d86661c325c4c51d14292e1e20b82708837033497844018802106a563cac714612dee64f8a2c90130f0c62e443d8aee10f44044b698786280a5b3c495019d2c7e37d8f3c886311442184aa58daa34243bdc9d100191dde0e281c70eee44b43bd4a4d8df63a7c521c3a10b760e6a517c6df23020cea21ec43d019d28a67f781571f39284650885d30baa40f2508cfe90ba23fca504c0dd05d2493c03949d185b62fb24e7c037006a000a104c6fd0411210e3148842939b411c81f860b2005081e103905f204a195482d40cd819a440a410c333104126b6369855f18f526ae9d086c2934b134445c83ad0aad25de75f93f692770db409149058abe06841db40a7814e24ea3acc59d225e1d648d548d59356215a1f3ce63051238fc16483e691a304c408747118b3a16dc4d68710918f0ddc96f48b989a222e2460c9b90a3226f244fc02d034211c243fc12d024a223a3d1c8ad0f4602ea436c0ab047e187c79282b484ef09dc9c6482597be01ac5d748218c86412a352c6270d491ec61b6916e8eb3089c1dd83128e873b0c33745ab81a616aa38dc6d512ed142635c85088e331b54727406d8a3201b238bc0d31041152607185488df3036c436468d8dfa3442324c4f31f2d18de37b9408805b00b4460462d8db623522b3c47727a50aa62b382a8863f035c18f4013809e004a2f4c2c31ba907ce06d81f28b57010446845a180761cfa2b8c0391be115be0ae87b08ac30384a4841ef81c207ba2a4c4791b3914b6246910a89bb05743a143138e9a0c4c2fc44d98df2500214ec29d200d122e94685f288ab01641f7443783f206ea202d1a1200a217a1bdc6d309ae231a181c02d080a1362112d343083d07d6201842110fe106a09dcb1306da2f0204dc36f06e22bc201fc03f013602041a581f504f204ea0fac23f04e504ee04d834b007e04ec3d085ff03ea296204dc09b027600fc181803f027608943d0870b047e026c1108bef0f8209bc2058417167a4c1c2d3823b0cea2304a0583e11132187c78f8699253604c453a81e10d9231442bc8ff5019a2934a5883750eb21c645d04225813604ec01f82250607190c4e642258bfe026c01f813b0442296411f870b17de0f843e0889904de105c20a8643040f3c2c6e7409b807e04ec055868d01361e820fdc2050aca168472d409b807e081c05586a10442006c04d948523f208e436c81fb00620c0c52141fb8dce00fc99e81fb02160404a2741fb807e4cf42d286a10d72065e37386d90d3a07ec78b409b807e02ac00d82070b4a0f4c04d80311d7609540cb822522124c0204dc03f01564cf409d809b0216040473d86e70dc24a742d2840326f210dc13192a30735026e01f85a50d42026c94e86d91549026e01f813b013507a60f48a3906de2b920f4c3711da1026e2d286a108061ae49bc843709b63d4c12c85e90ade1e6432b809a832f420488485f2807f04ec0cb81e9007e26841b6837b078b1bf42978d110ae212ec2728d0886f72fa42fe8be0832f00fc2b285ff0c02065c0f48ca30dfa0814684837507060e1465480c70c522c7c2cb4197827607a40cb92ee83d300fc09d868c807f04ec110803f03d22d9c5c087a106f6088456e8b8b16ce274428f8a4b0c9204642318717061907a601f813b044218042ff8b89170e0ffc0f4837b81020d2c1bd41e9844218042ff8b87078a1c6c5c7403f807e07a4040822103fa0d2c4d2827105ae0e620f4c03f03d204ec040834b0f420dee138825906f507a630083ff007e04ec0f4834b03fa0e641c1837b8a6a3d5c2b7848a86e718244a741e9807e) (q (ReplayFast.packedGroup 6 0x2702179c13705e60dc41b68a5f07f229b2179c137153a28cc1798f4f14690bce1fc809a84bb031c00d825c821306842af810884bb09741a58e5e84bb031c12e80c705e61afc51042f3827e031c179425d84ba0dc443f42f385e604dc180836f06da1b02180c5b11782127452f837115c50bce4fc813682130d9c1808470818f04fc37e8565040a042468482f30d4614e4951868d03c6003425d84ad018e139416b841d1eb635cc7fe9432883b00b478383d1082a23ec13742f3878a09e46848375256221e41b68a3d13cd09f63e291210375042610286fd027e16c4311827d1bae14e4084869312de15cc5f3862c84fb34241ba8279256220fc43c413f84fa15a437d88a70b7e0f4c09f872b0c3618cc45b804323ba0e3c0ed81250bc210d43b9413f84fa16fc1e986fb131a107413e85690b7e0f4c45386a72342215c3d38a330b023f541bb82f312b6189418c8669048e04fc8868ebe8b034684430880d03ca0f4c2c28371133e299428f85808b0b4684430880d0d4e26d45748ae3024628d428f912f277611342c2495b9faa0db4091836f22e916fe751827d84fa186c37d88a7149e17847e88625140a4684836885f10ae0dd440b9067062207dc440888514f6256c2df4a0593ee28e43558a050d6b1ad46144a4f889209f251ecbb500d22f1251ccb6500d22dc213ec35504fa0d5400d88a70d7e28e4510c9a306e20dbc5104a3986aa006c7cc86fb147228f43348f190c4a18fc0678fc120d928f600d8137092e42fa51cc01b07da468442b906721a229622c2c585026d09f613e887e946f36847e64a2195d214645724a058d86205c42f49bb81420ae24d2d1a110b2204c8d5859d10be1c544178a6d146a18a48c592bb045651cc32c4991a34221644098371024616748d58c770d4e18a472545bf944216fc64848e58e3e01da276c3c309d9234628f899b138a22e66df8122913f184c22690be912f186c2d3488f982e301243fcb31162e01b45834705892e17821a9c59d20c221e4361907b0c52462c42c885f0e0a20bc38a92bb0cb20d4c107947290f3272458b8069160d20fe1b8825c8fdf265477b464b85b2192a09bc991026d156e2ad89a48f67156c45c42cb862a0b2a16ec4cf05b910de2b28436851747ac145464b8926192a2b3c3a70acd1dee37e8acc8e1733c452542cb8596239235bc1c50d6d004e1e880128ddb06f40e080ff14a116962d28b028d8328f451b806d14711ad664e806d18b51a9628b851f144225dc52546758abe227a2f2c36d1751171e8d08859014e0db45dc45bf8a3e169a053c813014d169e949939113f11696596806d162514163148df484fb0dc413e44eb8a3e0fe624e89f887a71bec38d437b80da01ac3558b8484fb2ab4541806d1525029e1e180a684bb26cc52e8a831526147450241b1878616fa0d3c2db073d065e2438596821f043c0d885a5290a13ac94e86bb260a09f400d81a7225209741e986a10f2e065c33a435d8686240a0d3c6e70dbe1b641e986bb0b4a1a843d988930f2e19240cb8e7b06f6069a13ec6bb290208141fc41b183620f846ea81b10a0a00fc5278c9f0a2e09f211dc69710fe4a1a0d8c10f0682169c30f870b17de08ec1ae81b10161169e08785c7168a0e0489483410b4e00fc35f827319763b6400889a304f9171e08783410646006c1398681067601ec2e385e51cfe00b407e81d9289d18e606382288b4f3db4087459f8ad24f6a1f6cdf10245097617d825c816347f4982823b234602c21ecc8291e0d0e364dd804286bb0e1c1c08da884fb006c363885f0e2a1a943d0424d8702468a087d439021e09f41ae861f049a00fc1c683ed07b218e494e836d15a50f66087803f049a09f41c68b5b07b22d721f6c35d0c3e00b42f243d98d8e218440683d906da2d4444a8b5687b32b3c3608ad4871b043c13e835d0c3e093444b838d07b23f3494e934516d50f9613a892887b3043c126827d06ba225c1c6803f0d8e215c4309067101a0f64a1d8b85112a2d921eccb5f112a2dfa1c6cb6d17322d845c08ba128c62dd213ec27d06bb043c126801b1465093635085650dda1bf4126835d0c3e38ec90f89bb0ef50d7637682050dfa043c01f859f06ba0dc40918a8515c10d7652b8a8514b9093637e810f0d4215644d686b5146506c61f283d3107d043e08788790fde187c7238bef1b5203260649104821f1fbc30f86d5021e375c6ea83d907da0e3454c410f821e391c3f7887901562fbc3e0870b0c3e0ae40458bef04ea02ac01f86ab0d86215c3d388590faa0eec0d88929049a116422d842b093a3192126c85720ce50ec61241b18c3e0ae404e8bef050e1b5435586a102460bbc2f283d3260a09b4180819d107e1a5c69a83750372234418d410f9c8e1fbc43c86d50c3e1a840558bef05720a1c3e0809d021e487c0d8824d0b4e20fc69a886c824304840dd41b187a609b41c9883e821f187c13e82b9013a2fbc055803f0d561b0c42b87a70dc206e40db81b1073e0e841ba835d06963ec4550824d0d2e223c087813106360bbc091931b16992a867d886ab0d8621643f483bb2562321254cc5690e1200c427a8aa084fb520413e8a7a90f31fbc0168dcf26091fbe72386ab007e006c43c85050fdd21e6723801b0d5600fc361885f10c21c544068b4515321e841b683711322298428c88789533) (ReplayFast.packedGroup 6 0x146c5c140c786ee031c880821887b70ca4563421994620ddc4f2410b8d3a0864085889c87af0194044847d23850f2e15f92b884bf0a94170424b8bf60f2a096c1c1037a03fc874405390fe00a435d80290ad20f5c02984cf09ee4a1c096862b04b616a435188831125014e014825b04960f5c2f885a90926097c1d583db09a2135427884f307c6102c38488af0ad209bc11b801b00a50f6e014825b07ae16a43518e270756224c205877287af1a5c2b4878309fa0eec75f85170b324a5a125c02904961a5c1ed8783250d092e1ed86a304b61604349869b09a20f5c125458184b616a45408581110710443b945818d46160434e43d7a47e0f5a43fc22100510a4610a829109723d82148c01b052104562ce9075022a1ff43ff88150fb216dc328930290f30f0c97682270bc23f4453d8adb092e189413a808b267e3bac22d48698c4e2fb217bc4b105ed20fe20186b914dd20e64e38b2f0a362c52412c03f0d851f164e589d28ef3142c28982188e5700dc710471381ca0b9c94f829508963b62387cd730ef11b0630e9076864b033c38781d506491ad60e792608d4b20e408744f9852209b2062c4950d990076062801d082e13e2336d3931361007e015801f048918ce33989208b8b32dc74b423b87c208ec2e2462da1d646921dec3bd20e5179647d82b285fb1af417e45c78936043a2dfc27528ad16c62bf898126450bd645680bb0776109c56841f185ea07c46dd45a5800637441528f7a8b0b17ec434433d8d7a4e6217ec2fd0679093615b82b9042a093229cc5290a720e722c0c62b16a514e609683e3250d14265a585fb168112b62568a4706de2bca256c3711231107661683c318c10ff602b8244831f0ff428a4145828a063c26b832525e614221f6c28725f90f1e21e884c87830e04336439d9e82223209fc0a30ad63c3c09f81bc813f15ac04f92ce865b15ac78781bd01fe2e74196437b842a09121a9d21516210ca65c4946a805300fc0144171a65615ac05181bd0c4205c41944121833a0482034c1f706f500a60348da1005104fe07f8b9c805301a409f802906a615ac0fe81f70c42028c15c91ed044e08f411b83c110b2204c8d581230cf204440df839d033a245c3a887a28783468436386c30d5628da1cec8132356048c33c836d26162efa1bdc5e111023f421a9c0690052028c2b581bd02e201a401480a30ad61884194c2b907320d2c5fd41719c6a47b2014c029027e006c0fe8353065205c44c687a1132226944638a3286a7006c1f64029827e006c0b883ed0f4200a41ba9467131900a609f835300520ca21a9c13f02e21e8400d83ed00d215ac36383530c5226321a9c859102643e41dd885f0e2a20bc1448659084e125c23586df073d0ca635f89a306e20c06460851d0a3e2c2a12ecae7147505c69df8068827f01a42b5813f01461884102827919b104fe034813f0a2e12c4346413f8132384a063c8eb13b62ee2035c34b120501a6063806b027e05c412e8069111d09762b490e51fb250cc1dd8ef7144d01a628b8fcd0d561b0c42c841d13ee147c0348c4282e321fc59890e50a3e272209fc06b04ba05c409f8b0706da0b745da413f82e204fc06386c710c220340358329112a2e14355830119390ca62318cc5060344bc1dd943282e304fc06386c710b220bc035825d052a21fc0b88931180a2d9474186ab07820f1c1b68bb50d6a167483c93c5098613142648c0f1b4a0f9a0b8c6c710c220341bd8c5f112a310a035c25d027e01ac0b883290a3e439418089b705ba0db44ea4301a1ca147c2b491a110be1c54180836d06a61274a3c94130d4a292c4ef435385ba278a180c51f138a27a4180432984ba01ac16e835323422184406817106522254035856921ca0db49a28fd917590d4e8d083290213215c8338108865304fc12e806b06520b741b691a110b2204c525943318ea2fa2194c13f04ba01ac16e8add1e9e2bc20b8c0c7027e01ac8d0885720ce0ca41a985a5027e031c12e806b06520d4c16e817126bd0d4e8d0885710b2204c3538c9917020bbc2b485290e210ca6063813f2342215c8338b2d021350ec091406ba342215c3d3885f0e2a216435386bf027e031c1a9806b0a2e042428f8519073a1074194947913fd1076040936702223e4c1138678873b145c7d88d1d069607f404082ef073236f447e4109a342216435f8109073a2aec194834b03fa1c4c1138eef022219e21ced1a110b2029c61e8171a342217c38a8859105e1a9c81d41099826029c61f406b8a720d4c12e80c7095a04fc035839d083a43dc0b8810917fe468442c87e913e2428460441098342157c033810906d2150448b8356873b05c409f91a110b21fa4353839d180227cc8508c0b110604221ced1a110c2203442c882f0d4e4f0462b912f0d4e41e411385810dbe0e722c0c59d056a09d444f406ba34221642c091a110ae419c353858500d61696a1d8c108b0b50ec61e458198264f0461f453986a604fc06384ad0b0214e428f851906da275a2c0d1a110ae419c35385b106da2f04a1d88248a73171c2f2435384ba0a5409f80c706a612b61a581fd02e20e621a9c5a506a6048a20ec9612341097606383f902e20972179c39508e1097612e90e5018e0bcc1fcc01b13190bce09f80c700360bcc09b851f07f2234409b43f986e20db44cf43019fb2)))) (q (q (ReplayFast.packedGroup 6 0x3c8c1008fbf02163e7419885111fd23a3c3b68d7f038a3ebc1af8848821708047df800521521c8c923400584023efc0e380ef1fda03444258005085d03a615386990d1e1a6c0778fed1c5238ac7f280e91eaa364c7df80ed1e463f8c16085131fde1ad40e681cf1f5e3e742888fe90df236bc38e91551e6223641d18feb0bb6042c22581468df305740d48f768d6b3c8c01a808301a24982289cfe51b263efc7f182c101d23d540768f23006a020c06885070d6a3e72074c0ef1fda039c0748f231f7e072428584a51fdd142e28186f91fd110be2be815f085e38ba1d7c60310fe181a153c7a309523c8c1538fef01de3fb41d78fe70a1628a496e85111fd1142e44980bf1fc612a42858f22875f224c05f8fe309523c8c1d7850ba30a0a54152829b1f9e39bc7f043af912612a479182a71fde03bc7f68e291c5628a40ae8f7701fa144c28583af11d2051a449c0ef1fda112c22784531fd620a47f348438896113c45844a981ce3d540778fed11263f9c22982a71fde03b47df857d1fc603444a987330fca210c25448938f5e219e2058fe88f5f039c7aa82a71fde03bc7f687af1fce219c225844f10523faa433c0ef1fda11e40768fbf054e3fbc2a487e10fbe46e48e8886700120fca433c0e711263d523d7c0ed1f7e039c7aa80ef1fda034422980410a921f7c8e8808e854f03bc7f680d10a063fa44338f551fc60a9c7f3845300823fc432b87010fbe474444942a7882e219c7aa8f2311823f8c588871f23a20a9c3d741479fc63f3c0a392151b0523064338f5501de3fb42298b871fcd22de7d788b199fe3faa449c0d1011d219e0778fed0a063fa40738f2301d23efc37cc5070df23e72421c6571fe11e8e7aa80e704e1051e791946f1f9d03be07580ef1eaa3c8c3d18daf028e3fcc07580f11f7e210c0e480f31fc920668c28d83052a0a6c7e788191fc1210e391876d0f4603c47df80d103d51e8e0778f2301e23efc25ac15f141e11fe2838fee828f03bc79180eb1eaa00d407880d108fe3fbc0a380730a0e283a0a3c4b51fd212047f182c301de3c8c02f80eb1eaa020c0788fbf01a21c740a387cd038a3eba25ac47f081a3fba23fc0d101de03ac7aa80f11f7e3c8c01a8e2f0f461c7c8e88fe3017e1c5c0468fe1052a39ba0a3c71f23a21c740a38fe71fc60b0c0778f2300be03ac7aa8035010603c47df80d108fe15843e68fe5038e3e7404784511fd615540ec871706c23f8223fc48108fe3fa47f584b524791e8e39291731fc60b0c42141479fc60b0c0778f2300be03ac7aa8035010603c47df80d11c5238ac2038fe90902051c7f78e2f0e3a1c948aa85610f9a45cc7f281c5038e3ebc7ce87a31087097c7e747a3820a03bc07887a31bbe1af4198877911611e8e08285130a160fcc1d188e8828f03c47df814708df071c196c5071f39051e2038fe909023f8c16180ef1e46017c0758f55006a020c0788fbf01a202f44338c21247635bc0a58a0f065a3ddc0a384f4865b3efc7918a0f02b234847bb42f79af235dc3744191840a028c310856303220bdc19641f18b3a028c237849703e11e5e1ab818701751dfe11f810e8eef0884958412b893604ac8f6473b8f2e33522f3c7770efd0ce62f3889317d6032437d8339070a0e0c30d87428673179c0648fd106720324188889317d6122468481f711021cec1b4868703590ce606485e10bcd0b4e14282b68193210c2f382d31a12224c5f5828506d2068406442d3908632f44498beb0bce190c16980bd0196066c0fb8d09192a261461184c1093a0ce2169ccb905a61a6c6608cbd1182109c45b42d39086224c5f585e706ca0d9c143819d013e0b4c611409f8c421d4404f87a285a7210c4498beb25d231e41b3818d19820b4c65e433991262fac421819b06d20ce43e08b9506663fec827831503c23ea2460ccc1197a224c5f585e71a2a31e42af81a10a8222be2ba80ce908732f44498beb0bce0ce45ca837507060e1466086af1086329c65c894f10de20bc4608275257a4aec2cc8427197222bc611842b18f200b447848c197de179a45bc89317d6179c2168c792862308c457c7510175210e65e8cc106722e54357837516820bbc2f38cb916aa16744a792b710de09d4417884f0512130c42191ed1845210e213889317d610ac2168c788cb7253c4398715256e4c5c32d8842913f3b0c2f0489386da2d022f3cabd06e22d0219ccb4106720db45f541ad80360c440d6896486731af483993af050e0a5479c85e705f24e241c086d506820ce419986431d4e40b41cd86df0732406416081ab05723d94458826501ae40d479482e1249e383a447c6290dd5223635886ad1745176e2aa908c8b4b121c25b44f589ea2e72284c50916710fee35488cd26f509fe2d28c7a803312042ed827f24a20064003938107f5220e0438dac9073036c90d92468f8b194484f85d127061f2401487f30c0d1e0e6c580f28ee72e7c0148b8a8e131dac8bf88e68d770dc441c469d984630ac9918c2c8d2f0c4410080ce87831af41e04693807e41b2315c6a115d918268d08859105e1fec21592b10a8e152c1ba8677031a50a41b445c789ca06842a043198d5e0c6430490ec8b5308fc2e34581869a08ca27ecb1f0bed13ce08c913689e300fc90b43738d5e0dcc18c44d5807e462a249c9cf00e508663e289cb16de) (q (ReplayFast.packedGroup 6 0x3c8c7f68fbf016e3f9c0f683171ea907b6071807d006a36bc38f872323a21db4047911303da112c45b43179e4602f47f78fed035e3ebc0e284a4816f0eec05e8fed025201f405b8fbf062e3e740d981a91eaa3ebc4a9872911cd02de1dd80bd025202dc7ce8317884a059e07e804b02ce04ba05bc0b71e460a2e04081c7017a3fbc7f6812900fa43a407f8d7f0e123eba05bcfed017a3fbc2be80e300fa394405b8722849705ec7f940bd8a6a02f2074c4951fe60b0c7f140bd9fda04a403e824b1f7e038c05e8fe705163c8c208804b1fd20e9487480e901fa3ebc7218f9d0e1207aa149cd9511c10a2e03e80bd1fce01bc7df89371eaa06bc7d781c5051502f67df8293017a3e72149c4171e46038c03e88a884973fb41258fe7082e3fb479180df00fa06cc0d48f551f5e00d46d7871d0e3e06548e8808f2226112c7f584f5017a03d47ce81cb241e064a125c3171e4610447f48ff1074a11e40d98f550082114c4a980fb075e1cb414987bb04950c5e03e81b3126e3d52145c07d1b0e3c8a11cc1a91f5d04a60948271024a14a4368828b1b4250cc1e883e100b23fc47f78fed09c201f420583171fd20f741f48feb08863fc4247803f04720ccc7f943e980fa236422787c71eaa1ee40d985210afa3efa1eec9ed13ea17f44f743afa3721f847f180e50cae1c021afc35f274e28721afc5fd14490c7e01f8ff085170a2c18f8feb1fce0e9c270807d284e06e47aa804108a20f243db87bf22aa1c9c46c8daf06633fa42078f22863f0c7c7f7841904e10c7e6d0828b0a2e3c1c8d342a783663d52145c41504e108e67f88cf50be6284410ac03f067106d64738fae82a34ee46d7410b9eba3e72083c36d21f9029624484c080fb09c40528fed083202947f6807d1f7e16340528fed029610547f381071eaa01f47df810b1eee103c7f88fe9074a06a47d7943321d203d407e8f9d039605442a18193030e1d843b291b922e63f8c1fb8b4714220b547f04151814a3fb403e8fbf090e429a085cfef014a3fb420a8fe700fa3efc002811102a23e740e9888902161b842b581b51fd622f45268f46836b3fbc0838f550296114455d90971951042e0528fed029610540888fef02a23e747f381071eaa06fc0828a750782009c2a1840f1fd222ec2188fea820f02947f6807d1f7e06cc7bb81070896117c2338feb1fce0e9c0858f230832103c7f78fe908fa23248f087b6821701f47df81b3036a3dda083c07d1f7e06cc7bb8215021601f47df81b3014a3fb40a58005082a3b6420c88891fde3fc47f182330982041c24486531fe5042e03e8fbf036606dc0d580a51fda38a471585950b221c3c13640a5814a01f47df81b31eee042c10acf23036b053c0ae847f1f39042e052807d0216056e7f88fbf1fd211e40328fe301ca195c0ad8ff3142242543cd8803075d056e7f181ab1f5e021432b815b072a3f940e682c10e25056e6c5839a8217029403e8fbf04e210440d98f771fde05442888f9c817b03f427a40a59fc609c413680bd1f3a01f47df80a51fce105c7f781511eee102c7f4847900ca052c7f886571eaa38a471581a91f5e072c18f8fe1042a004c9ae810b1bb6112c42880fa821706d42e185c1260e1ba4148858f020f3ec43688b7a817b02947f3827102963f8c7f8865704da105c7f7804f092e38a471580bd020e170c2e08239260e0f847af810502161b4488781479f622dea085c3dd0aca513a083ce2b1c52052c0528fe704e209b405e8f55014a3f9c7f182711fe2195c2058fe908f23ddc01e80fb089609b420b8e231fd60eb496693d881f70364902808e817b013c07e812f0ef2004a052cff11eaa114c06c8fe30cae02f47d780fb014a128a07dc47908ee3fa45c88fea817b195c22980d900fa3efc00280a524b2399c2518feb1fe611d40388fe506ae0b543978fe0814b1f7c8e8895280fb052c03e8f23017a3e740aa814d1fde3ddc2088417009610647f48fe71fda0e940718ff101d23ebc07d80a51eaa114c4a980d10d6e1ccc76480ef9fc61f9492c40a5817a3e740a5814d1eee01f4791804b02aa3fbc20b8fe708323fb42088fe9074a038c0748faf01f6021423c81c700c203bc002844b014a3fc47f1826d0cae1c4c156894281df02147f88fe304da195c38984a305820af43ef8fe51fc2456410a82ad1a72431a074c0ff025e06bc2708f5501a3114c32640bd817a3ddc0ad847e817b01f4791814b000a012c07e90e9017a36c429d943307a23fc4110870b0e760ce40bd8a10817b102ca19407d83ca01bc25a402588223fa2002c0ef1fda01f47f3802509523c8c728871d22aa45b44708fe90a0614447f780051f3902de3b692a6804b00940768fbf0f5e3fa428185111fde05547ce402580fa3f9c0778fed1e4602dc0128fe8816f140c2888a2880fb03bc7f6807d016e02d423c8fe9081214447f78f9d08163c8c5148ff1054e1a64347869b01de3fb406880c1017a02fc7148f2301d23efc25f8f551fc600d432b8d29116603ec14a829b1f5e0a2c7f040e99e4603bc7f6857d01d21c8c3b6877081d3491c791407d81de3fb403e8fef082e3c8c28582011f7d01f607482a70a2e01f4791810b02be28a40ae8fbf06621d747bb407d8a2e0a9c347869b00fa102c28a407d854e1a3c34d8331020e144403e83e8821703a415380ef1fda) (ReplayFast.packedGroup 6 0x3da2068c0b71f7e07ac01240b7815a3ddc0548fe7008a00940028e291c5602dc7aa80d10906117c2c9840d09823fa420c8ff101f63fcc06a93e881f7198c330890081ab3c8c03e938081a33fb40548fe700fa035438e8e5101a23c8a06ac0a91fce00948aa88e10a063fa2068c0b71eaa02a47f3802500fa10447f481ab1f5e0a4c19640b7804a02dc20c8016816f022c0128f2301a6140c79180a91fce00940568f7700fa3fa4249871d22aa45b46cd80b511ea0cb2054c1ed1eaa005c2098024807b102c7f34025804a3d5401e80a3015a3ddc7f780251eaa00f42308fe709ce3fe406881e8807b20a47f383b5091a02b47bb80b71f5e03e40128f551fde01f47148e2b1a9e1d040ca803d1f7e06dc222802d076e150c0c980a90396073426e8f9d1fca3c8c19b874e807b02b47bb8fef016e3ebc07c807d1a9e1d1401e40d1816e00947aa8fef015a3ddc00280d50aa6154407d80d109ce3f9c02a887c81f703542a88553016e02b47bb80050066011443e8fe681a30d440568f77016e3ebc07c807d01a23efc965800506ae03542a18351015a3ddc05b8faf01f206640e683831fc9035624680251eaa3fbc0568f7724563f9c85983b1088a3fa47f6844b11921edc8aa88e081a303e4965863a816f00947aa81ab1f7e1554246922b1fce02dc7f68fef01a2112c40f80ad1eee139c02283a307660f247f487bb0fc21522068c55524dd02de0128f550aaa0ec2012c0ad0116009405b8faf1c0a22ea05bc0251f7e02b47bb80171fde03e40e2803d0e8a211c05b8fe70ed2421c8ac8aee807b1dac14540259fde02b47bb807d004a3c8c0698daf007a3ebc2b780d5002e06e47f3403d804a3c8c03e8fef007a3fa46d787230f721c7c3d6871d22aa02b47bb8555002e421c7f384e7074a366c97d8523079a12042fe83fa807b009479183b3054d0096012840f002d00967f780ad1eee01f400b84151fce3fc427380251f3a05b43688889007e280a012cfe9074a02b47bb84e700ca00f4041807d000a03dc0eb80251b364bec05a8a1111ea35f4364874b0ea63f843d687f7041e0f348f28522804b1f0c89d8d4e802f03447918017015a3ddc01280f91f5e3fb401e807d108605da012c0ad1eee00f403e80d11e4600946d740d1802e102c00b80d101f6112c41440fb9fda3fa423c80ad1eee00f407d811d9fe2195c7f140d1802e01f40568f77007a3fb47f5844f02ee3c8c7118866804b047442940179fda3f9c03e89371e4602b47bb80171fde00944a9872d2372238200bc9530e5a1d1406c84e71a9e005c06842a7815a3ddc01e807d1b5e05dc225908f0bb6150c06a8fae852311e422980fa83db118441440d5815a3ddc07c871d0e3e06548e88193000a07347f2848d0b0e035208ec71f22760dc408e41eb83d6106479141eb83d61c8c3b6807d08de07b20f5c0ad1ade3dda05bc0ad1eee03e403e8fef03d6353c05b8f228517071411cc07d03db06d47f141eb815a3ddc0e288551fda036c2b78fe7210e150c42041b98a86421a0dac0e103d505ae2078fe882cb00ec7174129882a3c8a06acfe1017b1c5c7f140b7882a3f9a056ccbb00fa04a405b80bd1fce05940b5844b08be3d5402081771e46059c7ce80ad011e1cb48bf88e711763eba056c0b700fa05ac225816508be3d5405e8fe7008205dc791840f1fd204a40b38f9d015a03546cd8fbf0f8e06a485481b482ef36bc0698db682d702dc0b28483025205ac7df827102ee4d74221416b816e05942418005098205ac7aa807d03723fbc20c8f2310a60a547f182a505363f3c1488fe0837302f409480b702ca120c00284c102d606e403e85170842059c7ce81c711763ebc473874b22b2484c0f0c54324dd06e60f2908f0abe48f40de416b8c9e02dc0b28483017a3f9c7148e2b00a206e494a81b3035e11a414a8fbf0dd23ebc0e28ff10cc63f8c0428ff301c20b0c6fe83210661059605e8fe7025205940b38f2300763fac03e816b1eaa36bc06984511b6d05ae0b281e11fde03f40b5812907d50786094816502ce02f428b8511084105967f581e102ca3fba0f0c0bd1fce02dc03e8419081a3c8c7f4847d1ad905967ce8feb017a3f9c05b807d02ca103c7f488d90f861f1c8e890a911ce3ebc0d481af1f7e3d5402080d5258d05967ce8feb1e4602f47f3803b00fa16ac7aa81b3035e3efc7d78f2b1c5d02f605b807d082a101c7918fe9017a3e746c68feb02a223647aa87c7215206bc0da40bd816e363405b84071fd21054791807d1fd602f40d781511ea902f60028129016e0a2c7df8faf038a101c7f48feb08fa105479180db00fa121c0f080cf0576185205bc1291fda02f47f780b71fce01640f6857d1f7e05947ce80bd1fde0a9c7f680b71fce07b42be8fbf0472075c094807d000a3fc4211817712fa06cc0d486491eaa3ebc8d780d91eba0d6415d8b6714210a9e7f680b71fce07b405e8fef0afa3efc18b823980fa11ec23c84991fe63fa47f1840b1e4601e438f91d110320a9a0f6c0b71fce3fb409481ed05163e7411c84791fd2102c138428b80b2059607e8165025d08e60f683171fd20a2c0e58238862f075c05b8fe71fda01f4002840b09223c8c06f80cf05763d7411c428b817a3fbc03e81390fe20c7c29241ed82523efc0f6816705163e7209cd15522da0fcc00b813883db))) (q (ReplayFast.packedGroup 6 0x13c4113905082a327244e3937b10b220bc091859d007e1aa483d822702a218d4307827514f64d144e24151938e266c014822123422164409882f024646ac1138341067a41444da8277138104e64e481298c52048a08fc6fd040a2a14091411d997e28aa085c385073d0416508895e814323ec15c8a7f01420a1c018405d80ba0daa04fc285013d03a6314856b0c4207c205bc6170d4213f2056c2b7037a0a1c05740a9815a31dc2d480a8815b02dc08280ad015102de04d810512f200fc36388590ff62c4c0748b21098a02da082c03f01d202a435086d50dfa1b047d68b4d0d4e026c5898b21098a436436140ef8d421432074c0e90ada2cb2074c0e90152043c2bd823f0f4103a605480ef01d103ee142838306d103e636982f9271241cc0d282870c56187412189ba81df187436986a1167a132c00d40e981522cf463b40a9966e03a459f937b10b2026c5898b3701de03a459f859b1026143c58186a9015103a607780e9165a2cdc297809b162603e44e2851d20920d0401440f9a3960eec5a686a701a903be43f8b3681d3026c58985190af62cdc014822100da1b1c5818859105e03a407783bb0246167418987a081df026c5898519166e00a411086ee81d3026c5898519166e00a411086c710b2204c11391ab0245026e0748b37013616a43d040e98052088404d8b2d21ca271428f86c710b2204c071d433077643e409140d5824600fc897409b81aa026c59b80290442261c1dd8b4d0d4e44bc09140d5967e0e243f78b36817b29cc014409b8b52291447f809a816f3eb42a340b586ea4952056cb3d0f4102a64178813007e048c3ac8a4508ca172203ec1fd02e101ce262824880cb1aa44d585de804700bc0118244807b26842844017807a1acc1a686f728b22a1c2c086cb002e1a2c9838c38807b3104012803d005230e201ecc4128b22a1c3bf9459167a2a1a012cc41004a067c79c8bb8804b30f41108c3f21ee310a00bcc3b188630fc00b93451881005e61d85fb0c5e1ab431b8b0b06ea0db432d8c3c80171aa4446400580163efc03980651fce005c2038fed004a3fac2278f5500fa00f479180df03563ebc23b800503ae124406785110576042a039c07d007a3c8c0568f77006e005c0328fe7080e3fb406f80730e4e1f940128feb08ee02a2032c0ad1eee00f4791803700fa23940568f7700ca3fbc273807d007a3c8c0128feb074e00dc0058fbf0f5a44ec1e484511eaa06ac0718d4e80cb140c00b403d802e102c0328fef007a3fb40128feb015a3ddc03e8fe7008a0e9c22684e707921ef43dc8ff1007e148a032c411002d00f6207801780163efc0128feb015a3ddc03e8fe908fa00f400b806502da10547f384191fde22242738d9b0f863fc4368913b1406353c11080f50e9d019679180ad1eee00dc0128feb1fd201f49de40179fda01940128feb1fd223643e587270016005c7aa8fed015a3ddc03e90bd02b63c8a054c11d094500f601e8f9d004a3fac7f480a911b102be1b091a2815302b47bb80251fd60ea423e807d000a1f0c3e39193215210cc18488e722fa0c3c7d78fe502f638d48f3403d815a3ddc7ce80251fd63fa423e807d007a3fb40548fe708a23d540578f23008a366c3e387cb21521c9c79688f4815f02b47bb80f7004a3fac23e800b1f7e01f40d584191f5e3fbc0e58d4f02721d02054cf9d007a3fb47f480a91eaa04a40128feb00fa0542054cf9d007a3fb40128feb1fd211f40058fbf015a3ddc03e81ab1f5e072c7f184151e4600dc06e807302721c7201ec0251fd6002c7df844f1eaa06ac7d7803d00cb03947f1403d83963fa40058fbf004a3fac01e917f07ae0aec0eb80e9097d00f60e580ad1eee01f447a400b816e002c7f780ad1eee00f479180371c5e1c8c3b680b5047100f60128feb001611f47f4847701a9002e01e8fe5039202dc7f780251fd602240568f7700163c8c01b80db015203ba005c03d1fca02f400580a901f1002e05b8fef004a3fac0568f77001601947f480fb1fda102c7f384e7089a02ba07dc06502d503e601e8fe5039200947f580890f9a1d9c11c40ef80be45a471740d5881e3fb2057c0251fd60e9c0568f77008a01f41e487bd015e047a05ec0e11fc500f605b8fef03ca00947f580ad000a078c01e84870a7a3f8405e8fe7074e0354791818b00be036c0b2871d18421ed40bd8ff3110621740e281c70a863ebc7ce81d9020a0e2c6d840d5800a035412540e381f23eba06ac0bd03c6001401e84870a7a3f8c7f082c9004a3fac3058fe71fe2194c0b593e90ba218f205ec03d025202b47bb803703c6001401e84870a7a3f8405b8fef1c5e1c7c8e880d5017a3d5206ac71f22761c7488a80ad1eee00dc0f18005090e14f47f080251fd601f4445817b0b4a0a547f991e705760744140801519b900f605b8fef015a3ddc03e80051fda15f40bd8ff3007a3c8c01b8db30caa3f8a01ec0b71fde3fb4002817b1fe6038c01e8fe9004a3fac1d48ff10ca2427c8dc87e1094d00f6002817b1fe6078c0128feb092214f47f08fe30caa159c01e40d191b615843c840b7816e3fa40128feb015a3ddc28388d901aa3e7205bc0251fd601f42048fe7081a3fb42088f231fe23944077872681530b047f1402581a23fb405b8fbf01523f9c01280ad1eee140c2838fe91f3a11e46cd80d5a156) (q (ReplayFast.packedGroup 6 0x45e027800304aa0964025801304ce0e6479a83cf006203260dd81db033a0e3a062c48d019d012e001801304ce099412c8255018a012c373833b1ab2076c0ef404b819232ec76c929d009600a44fd8f8714fa26a42808a3e809732ec4be8ed900961aec53e41039ac2358c37440c5997621b406286b9060503262b480c8818b01ec1ce8ddb03e9000e009826704ca1f04081821d04a2000c15a82b30dce0cec6ac81ab03b64b82001c28d0026099c00180291976031401f9048818b045c4fd4003851a1f04009826704ca25f400193bf049e03147c48f7f1efa3dcc14b8ab4818b0c4c0cf829d1fb9000e14687c10026099c132897d1db2000c13f8313018a21aa13fc0111ec6405c803914706390316081825104ce3acc07681d5018a033a001c27f1efe3df47b98003148e035c3d8428d8206094413393f3067635640ea81df963a0e3a081c7c10026099c132897d13d609841cd868110d60b6406486fd14fe077c352810283bf25f4081802913f63e1c189904882070ce4081804b833e012a081c8ab028e0f6c3178fdf20120a5c80c40c989fe013c4b6404b93463e1a009c26700260e640ef8d590096099406482b504361f041ce90e9020646ba064c2c904ca1a94009826704ca0e8437e824707320dd406482c900520b5c18c90e913f600ac14688aa86330994025839d0436368476c803f00210b26009826707421bf44be8101803612b2064c97d0192296c5238acb05de0c62064c97d0d4a00a437e82c9156e2a8c4d48a3f11aa14c2009c04b0026040c267812e8027099c0d9875d020209944be801321d232ec01591af0f822de413089eb05660b64435832d134608640a383db0022031c44c8e8b019218bc805432d856625f454a832d0d4a2082196c2c9095a00a45578ab714ce41ac559401384ce03b42b484f707a210541328c9f0f5604040d9897d197606a40fb801304aa094410d80cf06d60acc066886b0c861ecc223832d066200a401f904115610cc61f889cd15850cb6008837100790406025869b043a0404926804b0202004c097431f89ca0d9a18bc50f0cee13b2121c55f048615d42e342418272062e1b6818a8183136c12040bf817e030425e882a86270c2401e8119032a044408b4195832a2e3c62980290bfe3112184c35f1446285c182c60106710b2652a802914b501760d0805c854f048c01f91aa85430af410791168527185c3508aa8831743840b2c9e5007e05944ee89e513ce062c4f18d11039a05b44f0418b93ca062c42b906713ce50ec4f0418b93ce46844f2416593ca00fc4f381392342216440988570d4e0a4c4ea80a713ae15a44f0818b02ca0c140e685270e210a4e4f2803f13ce04e41b8899f2342216441788130d4e1d644f0429184421b0a0b2c16d13ca04e42bd829113c651e4a18884513b2204c0b286f7135a27742ce85b7014e0eec9d189d6852305b487a89e482db0a9c1508813007e0b2401491a12356217c11382910c36205c09c8f3920a218d40b64291852615ec14842c9852615ec164829180360a42164c2c90efe04e416482a70c3600fc2bd89ed06da277437d860907a6281c5e5855f005a0684342847101f615041ab842c85930a9c01f813906da2cf430d857b13ba468442b906707a61bec4fd85a6854f00fc8d0885720ce50ec01f82a702720a841498813135e286c01491ab044e0db40e889e2854f00fc8d0885720ce50ec14985a9135d0a86353803f26610a4e1b782950af60592148c15b133d05de01a8176836b07240da40d981b2444a145c6010cb1072e0e5921285030d0c48d427781522d2a125c6fd122509269fe8c8a8083010414842438aee15d40d080fb107908ee01c8f33079508e611091a083e317847e88489155507b61b681cc81c707ac59780e3165a04dc2d48b27038a00a20f5c0e3165a160409b40e3824607ac0718345165d038e0f68b2703d604dc35f803f01c618842028b3083db04dc0558b2903d604dc5f7834504ea24a459741eb826e07ac59381ed165e02ac5f783e5165107b609b81eb164e2fbc11f8f6683d700a415040738fd21fec0394137803604da071cafb165e088459886a72342035442c83c31026038c00b41d9899e14e20e8d38907020d0419d839903560ae20e6c1d117a2073409b886d0b520d345ec41d183a243845ec41d18052073609b81b9039a2f441a485a917b107360dc834917b208840e68e770bc23f443128bdb20da0dd48f2831117a607dc44241cd83722ba41168a65038b0d0411941b983720d145ec41b997ae08845ea90f717b50666110803d032a066419c419f9362291c08c8a90833304641af41958442314a0c9c371136105c60b889b0831746ac1b689e082e30dc409c416d86da277a0b5c25b0051059609c83710036267a0adc36d0271054650689ed112a286a09cc13902b6271c0a89439137d056ea1581398272145c0ad897d007e271a0adc9c902b6271409c851702ca2704356862f02d6145c4dc89bd12fa3eca0b5c68d092e43020b2c15b138a272435989c7025213ba09cd0e1138e00fc4e489c702b6271409c906882b7272487a89c702a226fc30b8d1102b608ec180415b8df643d44e38151137e43cc430880d1a2226f430b815b0bc2125c7a487e682b705444df86170d42266c1b78aa91369054635f802902a22704091859d1392) (ReplayFast.packedGroup 6 0x157c0d082af0bee345c3438dc71b6a1234974853f09ca0ab478f40bf90b21fec0568085011204dc0d48f39005202fc4a6413790b21fec41780ad03aa04dc01441d5810a021c4a680c512e24fe449390750cee467a09bc82f1cc63ce409b41a98ff6021404481a903d60db40ea41eb8ff6243c1b681a8820b07ac42c882f0faa02b408285a90525041647788370c3e02240418087167a24b44c584590c260eec2d1810483d71a8442c87fb010a02240f5891f0df6185c2a58bcb122107ae1b686a1015a1afc13b885906da1bec2a787fb010a02242a58bcb11ad075671b89108353021404481a881f303e442c81d503d602b40148971015a16a40ea41eb815a00a441787d50112020c04386110c2619dc4bd81eb0dfa25ac72c8b3d126507ae47c836d124a187c35087fb010a02242a6871912b10756056802910b220bc044808703aa18444bd882f010e515c0ff933d015a043c113882f010e022430888c5105e3a443ea878b0112020c04382ab0caa0dc422b88ce83ab3f4c45a41a991a638dc46b40f990b220bc07c8e631fa6216441780f91cc61fec0428089116a06a417889511c6e045c49f41a990b203e40a1c82f1cc604da07cc85903520754091885903521a843fd87d306e21e3445a80f912c615640a140f98ff61f540428089010639642a5892b01f225420efc23f03a1075641780ad010e24a4748865f03fd06a64b8897b015a022404391670471050e04280890a96254209bc93b1239031648a836d11bd02fe71b8938815b02fc37a898f11e6050c0628375017e15941028089010e0db4491838507020e0c4cc89090d5e4af44cb861b015a088c04b817b1da9031668480bf8112021405f90e112ae04dc4a28e37100221d44cc80c5112206a44918281121243b41ba81fd0622263c8488996835343841b688f2826f43844cc80bf21c223cc4ab80850112152c1b689230ffe20b404381a8818b031405f90e112ae0214044808711e604dc4a289990a961ffc416836d124606a61e989970c22263a09bc1190a363b32082d1f903fd031605f8967129625f428b81eb0a560d3c00b888702323b3205fc0c50dee1a7c05f40c591e604144c7855f12ce266404280890036068417880fb0a8224243578137132e25943438dc71536031209bc1a1133202140448083010e193c3148137257a24bc1ba80a300ce0da45808f4a828723cc1b888be826f022404180871d6e3962082c36d124502fe1578bca80a7014c05f40cd90b2204c1534053805208e442b906706e2033414a801b06de4a4c0918dbf0c6a2bc40298a58819b03340148295003608841b8813703d201b454e40cd8d7e02fc1b893bf117209da05fc29500360a544c6404d9ae2357432a8d7a80471bec8ff86968027004c01182330035008e25c801304121bec334849510ed004e01180bf009a08cc00985ad20a10136887841527e1004e01180bf0df6004c3338669067628bc20788268027008c05f82330df61904517866f082a4fc4009826d009a09140158af4802702fc0a58419002502fe01186fb04e24f2412c8a2f1e0619bc79f886a8047033439a886b1d661bec05f864504ae08cc0ea874304e20cbc19a81d504a6095c13986e30c2e008c87f85af064a1b347618f58819b1bec0a580cd04da004c20c81de819b03341198143277e3b640d482650df604140efc66f0cd2228c19d4105881e12bc08288c310d506a619c803f202e3d8c80391d9057a2d1c5348ab90f2a1e4c13d8e5523a21ce40028265012a3f72066d1e3069219144be86fb017e106433786691ab20cec06680708287431427c413583da038a092c54101f610f208bc10d1496077c09e810d286650ac08b80290666190c0928da128160ce400583bb052a04d42fd82dd11c504d62cd813520524164408881d142a177415f88d90f9245cc17082e301ca0b1a092c4cf0a5204940a1411783be04f429484cf028650aca1983e11b42049408b85c4824b0494a1983e307a23684086855b109a06bc0d481d90dbe0e7c71a85e4822f50cc1f0942b024a0f4416e8117043a09d447d82b4843b087c1b68277166624a409141d9a44e0ae208bc2dd1b4250cc1f081d9024a0f4410e81b30bca09d408b836d043f2f745f0892917bd087616e86df021a081e20d839e83b315cc8d6943307a214a431c868d024a23ec0ec841504a209ba0fac0310de64c3a0efd0e50a52043436a8da10da61b6ca13940b0086033434484cf0d2a1a44763883f11860032086c10d046e0762086c1df021a25740ec821f2361077e67885291b42133c36986db09ee502c02188a30019045e0918b3b16662c6ca0e8afc821b0bec0ec40cb8816105c7ed40c787da006a060cc351416146c633400384da000c139404b805227ea009c6fb0026012c3348267009f0e6c076817a8097004c37d81f704ce0e6c16b8ec280271bec00192190741000e13380030df60e84076839b05ae075411980cf163a0332001c00304ce012c12c801301820e6403f84b70196013a060c0ed03ee033c027c7510801004e025804f079e000c12a801314ea00c408691ae8027099c65d826712fa012c009804f022e093c1e782650ad6102c20a800304aa09640ef839b0d9e00c436b86dd093606fc0fb84bf03ea08640a383db0d72031c06085e319f507d624a82070f41077e0ea849b03bd))))) (q (q (q (ReplayFast.packedGroup 6 0x2d645758bc71776277435593508317072416081b50eda062a08fcd11023e02a20a2c22105221aa48d08145021a07747a28abe83bb051411086c70a2e46840868977131905160ee834314e6088436382910d5246840a28b7c83bb29cc11086c723420ca20cac6bf032907566478053155906565e2851d02c903460ca92d48107020c06841d381061c4a0e5c083064106ee04185e88353020c8a441a3810649820cac0830e05064e04192828317020c2eb41718106470a0adc0830e0d050e04182e6826f020c88e40af815e3a8208ec55f0342150459e89050c3e2fbc8dd823f050e02746e185ca820f187c59e838c820b031412e40f9806a0f52073cb1b06da2f1a064c119061903161b88a62817f02fc643897d017e14cc64340bf964a4ed401f80bf18e62cf405f877f18e502fe05f8227005207445e740bf805202fc42c86c70d8610fc28c810d186d02fe40991ab190102c6058829f054a3922058cdfb053637fa057c11b1ac101ee36e839e809334dc72b829b1cf100760e98880801f354c8884003822e003c1d086e121d203fc2a08049130a4d7422a80fd20e2044437e91d5046600748d7807b032a27f405280032029029618481471ffe09242fd8338800700f460c903307864dc40528cb104420c341138002814b195c3299043014a412a03dd0491866051c1ed8069268a0d6200ec08307421b8400790e901fe01244c2935d08aa1b7c66c80fd073247541198295082210646c5801d209a3f2480b8fa7208a0b0c23d80e100c2071c88e401d815a00748099019201e404480e85d1074a4e0c3e282211011007613b801d1f863f1c7e280e5015d007607082eb0f2a1e4c3cd91b922b21f9400e9039205e3e847dd90fb0396370481b401d91b200747d181071f7900764708fb91f3e40c46e081ca801f0e841cc86fd23aa08cc14a800f1f123dac7bf80e1003a01ec7c38419082e10447c28f811f06195c057c8e1215a0baa03dc147017e194c16d8f8a803b0e8403d86e1003901ee11b826d043629fa007c049001d007603d801c809321b45f7823f03be02c2007c00f00920e641d086df0dc2475411980c5015e0c4a062c3a10dc206ec1cc800f1f92405c07080c514ea3e9c0e3814d0e623da2062c3870702031413691fd14fd031605180e7009208dc13283c705fa2942057c1bb0d72100c4138217015e0ad41328af505fa0322007c00f074102fe0a3865711ba3e12056c0ad2032195c82340ad8ca2194c8094099890e0772044cad1190602243ec8459011620cc4168c7f18ce2c8c64386290c1a0a242cc8c7106e22a7c0fd88f081131fb427492d90ce631fc6438873111d01a609c806901120264268836d02ca10b429483d8813328ac04489f5013228b4505943114610266034808502720db41e9816481133684034c1710112109c0348b3d023a26b42af802d02b605940d082f300cd01a604c806904ea47b2034c099014615ac04484271bf204fc0f28069145a287405d8497010a284c5158a310f9e3edc2c140998112109c08e815b02ca135c21640698df6022409c8069023a090c0c540698c3647b42b580a300d23362044c171011228b404c8275140628ac0568a1d1c7e20c440a8879277e27d2056c61b0df60a3c47b802b0bc2199c25781a325190226515809904ea05c40428a03142604e40448831106a20543ed836d02ca02b414291bb143a02fc6f589f4817f15ac310849b17f6089c0fb912b077611ca056c0851426022c72c9374811328ac71f94570112287204cc171140604e404c8227015a28743a682b314fe27d404583c306da0c2c0b28243017d02b65f78170813305c45f78171140628ac09c8a1d0b3a0db40b291ed013227d430d83c3056e022c8fa4099943a41cc4e98a2b0b3a28c462886af1df5021637e8085013226b40b840999416026450180ad023a02146888a2d13ea28ac8009091146102661c48085818a265409c8085013206840c54099810a031426880ad0ab6232a042c0c5145628742ce82050aca02b44fa811d010a06f404591f5022e19b2042c0ad023a282c04c8a1d13ea0214515818d035e03e43fe87ff102a1f64416912b21f24c0c144866d0ca22b6c51640f9815a04742a58a0a818b02640888a1d040a159405689f51456280c1e180c5011606f40c6856d1416372c86d947a818b0264056935d08aa28744fa8a0307860444102857b017e00b41f590e9025e3d3478a803303e502fe4fa8a0b023a34946e54099945628741028565015a27d472d81bb0116063404c8117140615b4505811d078613eca3d4099840a396c0458a2b143a167405689f5027219b41b68165121a026408e851723ea1dec4448b68815b04e4042849b032502160b88085022202b40518e5a815b04e40c586d5015a20443fc89f5010a04440b886fd145615941028e5b03762434158818d1416375ca3d8a02810b089c37e813902b6059404280ad10361e94102846d26ae274a042c15b02ca1b540b885630dfa081404240ad815a2874515822722560eec4fa92ed130e280a056c17104821a842e6408981560ce2043c07305ea201c74d408598d2028c5fd4083815a020c41280ad0d4e23e405686a70d56242c1b680ad0d5207fc63e80ad0d4e2492041c859105e03e40828975017e020c0a180ad05e200a2041c0850112020c04380c5277e) (q (ReplayFast.packedGroup 6 0x33c2bd81f903861dc46f241ef8262006402c840701e2012406981c11c2239f469d8d2d242a02520e0c6e50d421a8c1d681c08263006402c840701e2012437286a10d4604c467e83ad26b611740e0c21d08aa0d8c43d81c080931a0c33f82d90bde0122098c13119d6121c10580eb1116130406782950af607e466d81ef03c633ca105c40719f2006466f8ceb1996025439691b911b104c62038cf90752121c00c8cdf19d603c402c844b08ce332c6c1872d2372427c8ed8d0b0b9e08e2080c5b51ba503ce66f85b519ed02c60588d271a360a5c69140498d3e1a8437182d1056a00fc55a82231d1a387c14b8e68803b1034078805900321b8c2c4801d04e6012416882b50201012633f86830bde1a8434f86e301e60c9c2d287c101d60ad401f8339156a02c402485d11a9103ce33f86830bde03cc080c69f007e0402079c6e305720ad4075821b0f82026492b401d81e20b6400e40f1803209ba00ec01d02f616ec07580f280b300640788059081a104c1098ed31a0e3a247728e090e3a455497d8d9b0b9e12046c88f1080b33c2468380f1003201647448e1b01ba00e403a871d0e3e45848e893a51c820b5c70d8e890b4a03ac04a8d4480b3006402c84070426341c74480dd00ea1c7c3b7871d222a173c0788e1b1d12134c13787c113d6399410582970261016668380190dca1b743718e891c36108477280dd0072046c39f82f71dea016410e425180ea38bc03b80d31bb205740d98d5c849f046c6ae424586a6360a10bce751cf237fc6688e2481a703740698d26826347bc15040f1890e006409882131da6341c7448e1b01ba085c078858d0982112c03a871f23a21eb46c18d4512d23bd41d383c9048a10342d08ee4848b1b9436e86e31e12139c121c1b305ed085e7448d070032386c06e8131042637bc03a872522e609bc7448ebd05821a1c97c874901ae399414a8d4505a2202c075809906cd072670b8d051d723b8c6f680dd0582072403a81a30e4a120423e91731e1a3bc497c92f71cc1084e10b8cf7008e337a0bac1b31a3504c620380191a0e3a2470d8ebd1dca037401c8131030e16347a380750896119c38f8d4523a2360a098cd0700723a241608def039204c423e8ef526b633946a241319a0e3a2406e81a2803b1b7454640198032101c10982630d3e19fc34185f5003a0ce432180799c664f7200ec2130032098c33f868300b6101c2fa821d007e190c7728ef51a0e3a247208f11276611f406e878e803305d410986830cfe01e45458213003201e4121869f0d46098c00e82210672095c88880fd04890076109869f00321a84131803d026201e4121801d044e1b9434386a304a60ce471982570912444400780fd01fe0a546ce8cd31b1e365c18f824e8263084c00c8079003a089c341867f0d3e04c41288cf904c617d412e8ce284871a8434f82430625094609882511d8a089c341867f0d3e098c2fa8e3104bb091412982598baa0ce2128c2270dca1a8434f86a30682090c1318313007a094c19c82572222003c07f82951b3a094212bcd6b0baa355a129cb2b0d421a7c01e8313172e0c32128c6870d3e0ce47198489063e093c73c85d51c49093e350869f01ba383c392917305d617ec971424584421a0c33f86870d3e098c2fa833f067238cc2448d5a80f3007400c82130d421a8c2068d051d0a3b3c06e8e0f0e4a45cc03c8d7504c6003c71e8295057e0b8203cc6a10d3e100c189401d8032084c28b842101ee007467b80790236333a03ccceb0d421a8c1319111001e338c07e8295057e334c0aa8cdb03664dbc665401d81ee1a843518157003a098c888800f01fa0a546c78d89057e01e200ec0f702be05740ab8d691a9a354413183911aae091435086870d3e1a8c20180a5007a2cac19c84b10ba630646bd836d078600741b28be2848b100c09940f78d421a7c201830880f303dc3ca8c2100f2383c0ab8d9681ef0374170401984261b9435086dd0d461b8c00c93291a0e3a2401d80dd01ee0bdc1318e41057e382439291730696453400741758696084a07bc019081a046c784401984261b9436e86e31a0e10847448ed31dca00ec1d280f705ee00646d3817504c6091438f8e08848b3a2406e8ee50dca1a0c33f86a30bea390485b8f11048a39946988d3d061e03d43af8a7508e1091624492f481ef3a2406e86a10d46098c0bf800f1c82444414a8e0901ea1c7c69e91d11cca02341568d4480333b94121801904c6390200cc14f1d12037485e871d22da03dc00c8de71e22364475e42438d0619fc545421d8d421a8c1d6845d07dd084e1098cef1d2609c475284071d2a08742e785d11d4e0906244823985b2191a10ece93080e3a5473680dd0dca1a8436e86a30dc608749ec83ad1d321cac8ed81030f964d74393814b00f1087673680dd1d26117410e91971d31088e34f83328427087c37286a10dba1a8c3718e6d19de3a9c161803b04e23a9410986531c1e22cc38e829522aa226c1fe93e91a56040c74a829b090a10347268ea105a2139c0ae8b191401087e36e8a42843b3a4c2338d2a842f00ec01c8e0a84132fe45fa862917e1064e3e581928407190c1998ea683ff146c04341fb898a43320f9c0e5017107b6314883110e2080a0f5c0ab17de16fc19c40d781ae097a0efc59b0b4632b20eec2270935012e08b804a836b) (ReplayFast.packedGroup 6 0xa64673403d801209ba008c0191d0233ac27180110e461db4004803d009239b4028869f0d421a0c74488a5061101460bf816902f23a146c78e731bb1012600c8e8119d6138c01e80491a4e004438f91d1126e05dc06c8e75089614b473e404980323a0467584e3007a3574008871d22da01246c788e71ed236e40d58dd880933574283811b1d0900f6008871f23a200f46ae815d029e3a142838d8e807b052c35086a326ba00f4693803512a6023c73a844b08a900f60a586a307d606cc07e8dd902a6363a008c6a10d460dfc73a8d2d162201d49228dff1a4e00dc0a58d5d001e4d7405184548013002400c803d1d0201640248011052e014472e40118032004427180090d421a7c01e8f0100b20124696872522e6098c74086a30dc6036c15c82b50f82134c1a381991d6a35c43a481b31bd1016600c8e9d007b0044004805900be023401e805186821f0201ec0b101d600f41a586a10d3e1a8c18483131aaa06cc028812f1ba603f40a98d84807b00fc350869f007a1a8c1168cb10cae03c41a3832b0332037c18440f1807e1a7c350803d045a32c432b86511d1a0b64130802b06961a8434f86a306260fac6ae40eb9d12386c14b8e64811b017c02c80190022138c00486e306821f0415a80db1d12386c0468e6481bf35746c781b302a6376206dc6a10d3e00fc55a408d9a5a0af4392917325b5017e02c8009002200642718e6d1c060a8c696872522e639b41758e6d0caa190c75340598012098c752803f0d3e080a008c01104c633ba008c0091a0e00fc34f86a119d6006468086571962264c01e80e50dc609cc66f80f305fe08b415c82b526b61f0467e84d3065611dc6798cd30582073c0a140098012341c00c801100b200242e786e31e02036c78885eb1dca107c752826300bd004602c80090032023400885eb1e023c4406dc0db1c36098c75240db8072195416182a31165004600c808d09c6095402c80090b9e1a847808ee52756107c23c8625077643fc70e8e1b0072382438e871f22aa1dbc8ed8ef526b643147328011199a47c411a408d8012341a02fc2b91c364d6c01c8e091dea0b7c8c7405980123a2200ec1cf02e1002600e800904c639b200ec01d001233ac00c8e810b9e37fca37872504b61fcc02c401d801233ac00c8e8101be173c37186511d1a17ac73c841f003a098c6ff946f00721c7c71091d11cfa4d6c69382b9218a02c4046401d9cda00262e78019003a002432986571e0a17ac00c8edf083e138c02480391a5a388438f8eed23a24d6c04a8d3e801300742e7801904b6017c16180db04c6016427185cf1046200c8aa872700ea34b400480491c3e0fd42f58e0c81b7017c16185cf003a006412d8e9d01b63a9c41188030bd645543938e9528c200241fa405f8b9e007400c825b00bd036e2e7805880bf138c02a80598c0e00a43014055901e49a2024ce1504c63a7200ec25b0d3e0064680865704ee03942e782470d42007402484630052180c5c5880f0d8a1e5442b87a710ca5192024cd050032340432b86a10d3e1b8c3038cb110464554677826319be03cc17f8409057233e49ad91db19f9007600c8517098d006600e80490842100c00c80590092015467580f304de1a8434f803f1962194c1208d0a80ab007402c80490842006410986a10d3e1a8c02a8e851bfe39d42da82510e4a1fcc139826f00be00fc65880db0696029206dc69f007e0ce435089fd0c9618bc746405f8b9e036a02ac01904de0064024821301ba016403a87250fe6007402a85cf1f4a017c3298e1f1dae16d406dc03f0c09017e2e7860702d6180a02ac0190092084c06e805900ea1c948b9909500b200fc34f86a100aa0074024842100321a8c02f80db05a21f047b68ca30149036e34f86a119621b8c15a82ff166a387a02fc05900321a7c069805f0482387a069c5fb0609017e02c869f0d4200f41b6805900321a7c350827300aa012410980dd00ea1c7488a801d0842121434386a30542017c16887c104420c9c7b6832b17c6029407b83670976055c0af89071b01017e1208e6880ab0064024821301ba016403a87250fe645cc00e84211c2e3b3c2da80f100aa017c3298b351e19017e350869f19620b3411087c11cc101562e78fa50c06194c7864049803a016400c840701e2012402a8e171a0a3a1477180391c121c748aa805f1de20ea44e1909f0b9e061c7868d910391017e9ad845d0381015600c8059080e03c4024813100aa017c0e180db030e376202fc01901a6016420380eb0d421a8c0d1873d00aa04c4078804901ba017c01c873f0316121c04c84370981062e07586a3173a06cc0a58de30ae21694757405f81ba03ac02f840700921a8c706847d0e7e00dc6aa8b9d0366052c6e9818b0b4a381a069c0550262006420380d3038607bc7068d1b006a1cfa0f7c0d30072382438f91d10e7e025469b41c3803207ba0d1c0550262006402c840701e2012400e844b0956119c6a080d30386068c0f7ce791bfe00e439f41a381a607bc7068d1b08fa00d40d189c305860b042e78e1f1b22381a0f7c0391c121c7c8e88d831a6e270c2e785d10c8e352202ac13100320154225845d08ce384473e82451a750156098801900b2101c07880490d421a8c0f780eb26b6015476d8e111cfa0fbc01c8e0907461c7439191550eda427c77c84890982))) (q (ReplayFast.packedGroup 6 0x141328e030b6a00fc6584007843e000437286dd009e165a000c00700021b7437193252692121c00f8666800f000400486830cfe003c2fa864f0d3e001c6798e711d5e38b406e82bf1d7a175419c82210052015430140078d0e001c1b3800100121a0c33f800f0bea1b9435086dd0d3e1a8c37186850cde199c4a489410c4a00442bb85571d86109c9be8c970a2e141c29a833f26ba069c0f2826f037e089c0458019002a0ce200cc789007e00a49458c8e802b1a8434f81df002a00641bb93df173500669ef8bf0802b1a8434f86a3185a32d420e91f48023000437186dd250219ba003c00700021b74371866f0cce12f416a8098800f0024341867f001e17d434f800719f2338c00c8d06800f0004004800f0dc6193c37286a10dba1a8c0088007097a12cc04c8413057609bc1bc8295056e06bc00a88b3006e355c17b82571c0100561278e8480230004992800100121a0c33f800f0bea005434f84bd01320aec0088e791d12389400cc5d50429005601b803b006a35a40d78d3280230374000864f0e41003e0008007097a121c36e86e3002100260078ceb09220004327867f0d0e1b7434f86a30dc619bc3338949097a1034288801f1a0a334c679801919c60cfc18a8219029609c4165879511b6336c0eb888102f2002467340118cce007c16c8983073d003e24880010c9e1b743718511000e12f420684070cce003c00f80111d5639d46cb80dd02ae4b449228e310e4a0b648b9898311b63782008c511000e1034203800f0022363c0ab8491000212f437186dd0cce007c738803b00ee1c748b69161003238946f380150ee9004601d84910002001c25e86e30dba199c00f80dd002201d200fc2db096d00463928511000e1034203800f0022006600086e30dba4fbc33340118076000432780111b1238b40ab82c1141100468b980dd0002193c15f82e8801f000437186dd0cce12f43278ecf1d0a383c06e872502f645cc4328eb8801337346674007a64a000602c80070032000427180110012007c007803700ea1c948b980330cae37bc7208159057e4edc09c40338d421a0c34f8f01114a0c4a007c01f000e0064000801100121a8c01e800f1bd235c488880fd1b3e071c0a98838801f1b9435086dd0d461b8c32b86551bde0bdc7208f112222003c5fd80fd012e369c95f817b1d79007e00080110012006400f8e39007235c401981b31c2a33a469f40398072006400f86a10d3e0c4c780403980121a0c452403389c61a84351800f03660a540248d3e803f002434188a50022001c32a86570066006400084e30012007c02b80750e3a1c948b091730c86391470f82bf041a08ec187839101ae3b0402f92eb009a36ac283811b1e19007e37286dd0dc63904788801f0e3a2c4403a8d45006e090a00fd1610dca1b7437181d71b22125475e803905ee00dc03a872522e6007c187883b25ea399200fc1d7057e1a8410082e10d920a54732801f042236c43ba8da680731a8436e86a30dc6003c0d982b705aa20f2019c00904e1001e0208ee700821a7c13b80190002138c00880090d421b743518033057e0d041a5839f05d21dcc1ba879505de308472a8d2d00ea001c01b803b271e4d5c358879d0f4e0c6c9248dd31aa237849ae800f027e4f62019c4e31c721a0c36e834b073e00cc03a872522e639ac72288a51b2100ce35086a3006600dc01d80350072355c7188d1f1bee04bc0d7800f130a1cf2020c0190002138c00880090d421a7c020834107221dcc0418295011a38b416082e90f2a30845888075006e016a046c6a1057e0ba43ca8c211caa34b45888075000e00dc02f8d551aca007c18a875f1a99020e27186e50dba1b8c1758795184239545888075000e00dc02d8e0100be359418a82f71a9a144412b405f8eba06cc68987751a5d016e68f81b31aad015e01b8035007205d46aa4049806a3382020c0190002138c008800904d6001415f80410296359a020c69f04ee1b9436e86e30082040c01b837107a9010635086a300ae04bc00f81b3052a03e4695400199de0d2c02d8ccf000233dc008800919c60afc03180191a020394351935d0082342c23d805f089611342298cfd199642342ed83eb0366150c66b80f501fa3c6c70c404180320124351869f0082140c6828229028d010600c8d010012338c0318011000233dc024805b199e33bc341867f19f2089423c80411b22332c67981b30106336a02fc0490022002467182bf0032340407284a31a8e1f8a02dc69f00b21a8402d83131a0d016e0248059161e016c28b80090d421a0c33f85f11a0e18943c4887f1965016e08d8d0480b300249b54051841a018c350869f0d460c2c57b8afd02721fd457f84e7022603440d48b0706fa4cea024c0110032012468040018032340400880010093195c6834001802200f402d8049199601440048ce3057e006468080e50d421a8c172879323a2016411b80010896113c39e889d19f9000637180490032340400880e5007a332c02d80510012338c15f82e50f2647443cd87e500b20adc47680911cce11dc0008d0b19fa173c97b40598d421a8c1bc844b01250146350829505360dec67340499a0e012400c8d0126b633f423b803d0022002467182bf01ca1a84351865711da0b94225879527b246e41d58cf90baa476a024c03d00b60044350829506f6) (q (ReplayFast.packedGroup 6 0x2dda001c00318ce2c8c1b683c51799000e05f8b23001e303400a8c710af60db45e6801d18fe007c641849d20aa034c00181fd006615a47ec40038dfe02fc0078c0d002a31c4591801d16ee0db45e68c7f003e320c24e905501a60bbc2bd80190dc2000c1cc834b1fb200ce0348b23002a31c40078c0d186a0304279400386ea0e4c1b9824704e2020400140198dfe003c606801518e21abc1cf8375129e21bc08b88130031007e5918b770daa1bfc00a8c71001e303409e8c3525da206c3d293570232229c034401d98fe003c606801d19061274591801518e202fc1b68bcd20aa31f4069401d80022c8c1b68bcd0dfe1bec183896480334bb461a401580021bfc30f800f181a2fdc36a81f118fe320c2658c67093a08fc8dd81eb011620d43ed845b07764992007c019179a003c641801502563f4200cc001001e5224641401586de2a7a007c00f18e22cf437f400f8dfe028c31082b70c42028c00780d3017e15ac13a8015179a0a1463f859d257620c440a8019002211ca00cc62101460eec9a985bc802b0d4409591fd0be642cc05d84070bf1003e0078bf6802307dc9a7400f88ca02fc0748c7e801328ec0298b1a800f03a423240018d0a1b8c351869f0dba19fc3728001000e002428b80810022103c9d5800e8023001c341893d0002001c36e86e30cd6020400880090d421a7c00a8e8d1dae3c147888ea70cae04cc1348cb10b6a387a00ac0090d46000404080070dba1b8c335869f06662e4c099851d1d12465478040118002001c20593ab0012145c372867f0dba1a7c35186e30d0a0204007c5150236059c6bd8d6b05ee04cc0074009800e1b7437186670012001c00086a10d0619fc34f86a300223c2404081671d4235d413385f106250046000801504d2004200ac007000210449d581730dca1a8436e869f0d461b8c752831302ce040a008c0010822105c003801500223c4200ac007000210449d58417083205cc350869f0d460c4c133816700f201346aa87471ad100460008ee51da6386c1338cd11c81002600386dd0dc6199c004867f0d0a145400480111bda075c00080ed0d3e3c2403786a10816124420780cf002a2cac040831306123a840b182690eae1d6c00c84412379005600386830cfe3d42008c00700123c347428f090ca6368c03082c30002071c008840b081e3b3c77e847b0376114c0e98d4280233c240038f0d0d3e3b8c9d585d1042900262978008801f174419c4009801e001c9d580010dc61b7433384190012105c00881e5002a3c446d38e891e023b947698ea500c20b0c072847911c20e448dc801d1d79005634f86a3000201bc350831316560c244fe81630eae1d543ad844120ce218c3758c550665004600393ab0dc61b7433380010dca1a8c0088033003e3b2c73a8d971bc23b1432a8479058601840e380148067001c0008e8d1e0a36ac7538df31dd2039423c81c704ce490c722401f8002007c736826704d2085a00fc69f0d420c2416186530066038400f8d990ba2072c0f38c92806700046f48de31bba11e41d285d104d204049c1401f80c2194c16180010dca1a8c07081c703963b7c23d801583a604b2008c0071e22369c7448f011dca3b4c6f782c308f6018407288e1038e064a007c4110001001e000800704d2000400886dd0dc6106433784170822001c0c2800f002a1b9435086830cfe1a7c351822506263a2470d801f033e03ac97b82a508d63b646a2401f8002004436e86e3083219bc00786a10d3e001c0c28683082e19fc208822506263a241338e41057e3b9476983a5008a00545878f0108f2039470d82b5115a4bdc028844d1de90046007811b1e1200540038001003e00cc13380108067046c007401f801e0054000840f0816046c00cc6dd0dc619bc350869f1d0a385c77e8ecf0cae16d465840119c7a3c24341867f0d3e3b8c2fa8258801f00540038019001e0004371801f0d4643a407f807f0d3e1a1c0bd801106ce06cc15c84ac803f00040038267002a1b94341867f0dba1a7c37182f71aea10642088417044a095c19c400f8002061400740198012006400086e50d4601fc09686e305721a7c0eb817b0d9202c468489a280331a7c00a800900d2001c00086a10d061a8c37182670032007c01980351aaa16d41248949114a190a01ac1b3002100ce00086e50dba1a8c37182f70366059c6f781551b4d006600086e50cfe1b7435186e300320bdc87481670195007e00086a31ad206cc0b38de102aa365a00cc001000e099c28b80150dca1a84341867f0dba1a7c35186e3082a102c33785f5014a0ce42cb81b304ad00563128015007e13ba00ac6e3000e0004008826901da075c36482b503021a8c3508015191221fc07589b30a3a2a4a00ac6e3000e0004008826901da075c36482b50d4200547428e171cc20a5c55b887f1e11005637180070002004413480ed03ae1b2415a849503ca1a84341869f0b16033c0ea82d908324f9c94588a513f90046000878300f5003e0be8d74800f000473680071d4a003c20c8411082e3a7474a8e9301ca195c47087c9237245cc3f087010896114c6958ed9052a0baa007c00101023a8475280010d4219fc34f86a30d0a02bc87480fd0a2a46bc2079325014900260408000800f3a94736821f1d3a4cd42bd80010d421a7c32b80070822105c74a8e93059e) (ReplayFast.packedGroup 6 0xdb435f81651b4220bc4098221178a065408c84410eb22fca019c51900e500b6014814510b2204c002849b044e0a9a002c005005200b40198f39194a048a019cfd3005b0014014802d1e7202f40298039149100b601480050682004c05e8053003b229c0b689a6800b00b40148005003a31f4758401d800a00a40a28859003a00b4564882f1a324cfc13a90731d6100760168ac1000b00b401480050066012c63e8a6a800b00b40148221028a217c38a801d008619640028629238231f401c401d805a00a40a28859102608842e78989003a00ca021c00506da010a025c36d0009010e0148341005a051442c882f1026088419e8a7114d646ac3e7936d09a900e61b68a70800b00a41a0802d14924d14520825b18fa001451a81230052051442f871510b220bc110830f28ee1f3c0f984d4805b00a41b8802d0072048c3148627168631f44c6403986e202a2016c3710d7e09dc014814510be1c5499b828b01ca21641b8882f1026048c1538973255500ae35386ab14b9009e5cf8b9b28622d8a006c01f0daa1b5c369800d03fa0d74103400d804e1b6415a920d09360034016826c801b009c36c8039056a1b6c36b86d507420e7c8ad91a3001a1f444e885e1005610d40ed4039804e1b6415a920d09361b5c14a87990e6a1e043c38063057e083401685e7073e472400681370a8a0d6a016c6d3072249bc02140278dae01ac36b802704ca09a41d0839b093e00341418070804f1cd401680430da649bc36d86d30daa368405191ed26c64444013402d8db61b4c36a83910dda025c0bd800c803f1bf400f89ad167a159407781f10c3e1bd4016929d021e1c34083402d847e007e08b8279040a1bf48ad85650892007c55280391a120f140f1838f05ae09ba00fccbb04ce09a422482790aca0814684827d069a1bf48ad81912546078c37e8565040a01fc8ab83750a5e1a340cb824b081e1394413801f26ba43a49be802d0006012c01f92b1005229da025c085007a0ce41998ff70096394c7d5815520bd012e0698c1b0856330a00fc2050096021401e83390666007c069831310123e3a00fc01f1ca605347d5404b807e4ac4014801f189a3cec50f403da5ca012c59c806128ea323459c803d00d2000c08b805b1896092402f80658e0a014201ec281171a000c87281fd18961314032801b00de1bec01e806680df32d465680031962171486b898510de0634a07404d8c321bec01b404ba8ea01bc97286210146013464681a10552261402581fd143901be2af8b3909ae0db45f181a1085a049467640598df60162036c55f034210b407d854106ae19d2033c1fd00ce171437d831102160e0c44f406783fa157c486802d0342049c09281f480cb2ce4030d3c7009b29cc5c68565052a06446568c1d16720bbc9728351009a32c465a8d0906ea15b40018cb70c521abc1b9894f257a21bc4388211058a1fec41787a92422183418d87850cee1d8c87e907480bf17146588c1d093a32d42af81a1120a461c2ba93770b623bcc19c404b8af6012c2b5805b0146000c00881a101f615044c280cf072a10e4033405b83fe312a02cc61b009d015e2b580a300221b5401d8365018e027a01dc6210ac600ea01cc03917f5015641788130b3a141487c40518a3604643164001800206b2027c0011795013600084d880970004318404980021f72022c00122c901060009082807b0004a17403b800238ea01cc0011ae500de00086e8806b27e44c6401d8b46051442f8715061e24a43138dc512fe083c03280e5003900ce55c8ac1268a2b1200fcf8d1ef23e447ba8cd11f29007605c873680330464220830c802b43cc9fa400f93da258450640098df6225a001d0e1001e00540738003017e00a41a0800906460dd43bb4009800600540078019018a002200cc0030052088400c80e3003a089c24d8af900da045c584401d800600a406681448033000c014814510b2204c11080150032089c1b691ab1791006600180290442005424d836d039a2e9c0368117176d005600086d5001e000c05f801d002a00fc8d0885910260064014907307020d040e882f91d0e1af47a182850782089c11e810d029204bc15391ab1862030c0538c088033000c05f803f2342215c833801d001e31ac9e58c6c802b003c001801505f2006200ec00f00060074000800318fa00a40078c6d007e2dcc36a80bf003e0a1401984cb045e31bc4b288a71d3e012c31f8f49004500ce00180bf2342215c833800f0065007e00180bf2342215c833885f0e2a21643cf800f003e00ce30d90d718dd007e00091ed180e2c6c26582b518c6089ca3c935718de229c09e8a07023230ba00ecc7d003300a454b4015801e000c05f803f00362c748d086fd10b2215c236882f20ce00a4635909918d9003e00185a9001e041414993d4801f000c2d48003007e02fc082801b163a1bf408f8a85280d000e00086ff1646000c113800f1906186c15a82b906da2f3437d86d5050a24040858742801f000c05f864f002a31c4591822b0462089c37f800f181a255400c85b50b66034c8288f9316ee01a417786af06da2f3463f8629022e0f1461a8c670182022424e92790cfa10a43f684c902b61f6438a872d08b6025432e401980061bfc00a8c71001e303400c83c3022e30d200cc0bf002a31c411386ff16922f340e88c7f0bb2)))) (q (q (ReplayFast.packedGroup 6 0x3322011c005185900860028bf8803b00146504019800a318200bc005176500560028bc2802700145a74011800a2e7a007c00518b90006002800f000a005461380110006004c00f8c9b0246000403480191986127402880168033001400080690022000c009801f1936048c37d871b00ca3162000c06b000a07f400880130002000c37086fb0242007400c818d004231642cf809d02c100860028cc70d5e048c262913d0ffa200433288750b321bac312893d0665006600c83750dc207f41b3877d0d361a3c379839902de060c0c74019800a1bec0fe86e102420074009801f193600546138cc3093a00440018cc70246000417786af21da21bc3ea8019031a06f429b877d01163164018845708b607ec21383bb0b324a4200cc0050022000c00980010032331a00ec0050022000c009801f0002331c010802f018e07d41ba818d0033462400bc11718b1005600280130daa0004187807d002a01a2000c00517360a0403493890702048c00880030026007c0008c9b1986045c62c805103fe12746134015800a004400180130076368464d81ff18b1004600a80130abe068407d8541002e027400888ae802f0054009801700ba10b414384de802f00140098015034203ec02c91c50abe1504661801f1936005c01e8cc7091a0d5c18f8985184e4ddc24e927126d20ce200bc015023a004a00ac005001d004e002939c801f24ec5f84009800a2d3c0948276800b002400780050b520e2400d4005801e002400286fb1d461c6a002c009022e003c00485691b4200143118048800b0024007939721ca00246d080050026005456b809b15fa04e4355849d1dc100560048da1002600149f68371156626a42758a78802700148e9400f801e50e4004400f8072045c004c0130b5200740098009000a00a44fd800d001e15ac24d804d044e00fc363885910ae419c00a8019189a3124a1d8c46802b00740148005143e28340b68a18801f001400e802913f6008c00a8145002e003c50d4017802a051442b90670052008c42c802b105e001400e89fb0026002400b82f105f231f401a8c47004a42646224017828a21844068005005a06e200ac023000a007401489fb002a21640198017143600d462440178066001400e802913f60054430880d10b2008c00b803502a1005e002801d005227ec00a8861101a005c44a8bfc806b1fa4009801d001204649eb91a5098601b400140338052008c002801d13f600540158861101a04d4016cbab112a2f82015c36d0011008e002801d0026002430d86fb009e08cc2f08341265e12bc011836d0369008e30d800d0df600dc272839f004606dc1694029803e004a00ec013069607f401f814b052a020479390171f92491c41c80dd0e4a02cc9544013803a011c009401d80120dc40148009006600fc00e8519008e1afc85289a3154e0db41a5822f039a02dc3d0401d806600a4352822700121aac023837106da032401f83f9005a08bc00e87a0805300fc015814500120db4023802d06e200d442b9067006600a4a1d87a0806b011c1fc402b80124f9401986a5044e011c004837114ba294c01591a10a32216400c830d133a044401a4047808e00244c6804b06e24e5c52e404b806600fc02580090d561a94361822710b21e7c1b89357023209e44d9404b80124fac023c03f1a1d00ce01983c5007300146a54035810214d49b340338012001400d8bbc801300d401985a900120f144c64035801200cc2d483f8801300cc2d480350012004e00d81e88013002400940358012004c0048035015100ce00480a9000a2c3459d8033006b038c28c810921e500ce00480051676004e05481230c523434349400986aa038c4538301001216a4149910f092e00d2004c8a70272004c1a080e3000a2cec00a885720ce00241ff402d82460dc400d8a6a80531bec0f886170036013c6818003026a0db45358a6114e2518c52f4025800a007c6478003195e051442c836d0ff62f949c4810d031a3134a3d8033183d00160028029021a00a4012814510b21fa44098221005a0c5c1e1850f036219c418580d4805b011c01c802d000a012c0a2885720ce07445d78bb128762ed2025c02d0442051442c8813004a011c3fd822723562ebc9c4818d227a012a023c02d004a011c0a288591026088449d920306da2c1a023c93b0072051442b906706da50ec0544025804a00b401c8c01008e2e941b68af6808f3014353814510b60be40f68bfe804b00e40a28859105e00940238c570b3a0bc4001919f04ea41ca023c025008e012e1788002808f009417c8351028a216441787fb1026088400282950096014c4a38c5b0b3a43e4215919f008e0efc13a83e706d61334a0d4053828a217c38a885904424d1402a8c7d189d012e0a28859102608848d585b91312313c2cc8a8e804b00e40a2885f0e2a088400286bf0276007c012804b162e51e4091404b828a217c38a8221007204ec35f8005003e00941b68bc528f22efa01cc1c5000900b601c800526c200140168029028a216405182210c4204449a98678807300b4014814510b208840028039009604440ee8678809715ac05181bf0087066c0ce80a30c4247b40ec809e807300146d0802d0052051442c836d105e204c11086bf02ca00e43538759008619e408c8bbe808707740024039805a00a40a28859000a) (q (ReplayFast.packedGroup 5 0x643ff882d009e41ca00cc013031a4e6c0004013822e0be402e819d031a000c005803d00260e0402b401385f200e489e87ff100220b443a8001006200dc3e790930de1000e02e8019004a004c0014019805a008c00e800b007a000400381170032012426293030fae20543f5893525d90096014818d005a0094005803d0002045c0118019009200ca016c043005715ac4c280fb0a821e5a005c00b004f004c014800381f615040158003019d002e0f8801f000e000459e8117001600b4215801d27be009a016c031004602ac314804d0096168c356886f00b220bc1de400b803e045c59e81f10002001c005842b005e00e4011805100a60a0401a86af015601342d180588017007c08b8b3d03c2001c0f8800b20e64e24142819b238a00b42439057015600ea005c0010156013401d85a300164f7c02c930d098a006202cc03500720bbc262884f10de012a00ec025093a0072027c05b000100fe00f83c50dea011a01bc0310c52008a019c4c5022900b62a18578800715d4001402b8aee000a014c1a10005004e2af80028013017c027400780c6004c0048003003e038c0038000801300fc01480330c42002405191ed03b2100c2454009800200fc3698029006615743108037001200ac0d286d30aba188401b83b900b100ae2ae918680130024016803d0026109c144882d10e601849c490d70055018621d8060807f00a40198621002600b401e804d000221a403240098c9e0022014c64f089601a4004801f01c6112c03386d3002600b401e8117005200fc26b806b112a201c40287e9279d01ae20186b90a2e3ecc8d792e7028217b47c98045808a23ea034c033005a00f4009804d003e038c24e927080cf193c20186b90aea2414a2a402d80ba09dc0558013009a0004016806590e64c8a016c23f0c3e20b47eb9456800f50c40198b3d00ca00a4262803d0b3a001c01586af21ae44c443782750ff6213c450913d05da4f840164007807a50c401986211a2a109c00385f901d2028c8e6812b080e1284069400780ca00a401e94310066001c04380d307be3eca032d4311b4200ca031c05d04ed01860d2805880bf011c02ecfd100ba178437d861b095e230c188800d006e47fc0db8881236d017637d861b0bc23f4499784af0c82033c0bd91fe80b7167413a919e80b31884050402781560132002c005004d00f6002803c80ab00141044053800a01a2027c00511c5013600283388097001434e4049800a1072023c005095900fe00287f4807700141994039800a300a01ac00516c500ce0028b0480630014615402f800a3052016c00515e500ae0028ade8053001458a4025800a) (ReplayFast.packedGroup 3 0xe5c2c280e92096013488680ac80271884051834b03fa01f412683988013073424e8016800b001400440118fd232aa007d42b022e002e0238005807e006c001c01f004e01740008019000a004c001800b27120042005c0310856002c01e859d0d5e003c33d82ed0a8e0d9c400837510ea43b200cc01300550016009802b0006004c0008629001600f42ce9431022e00e4262800504ea44c49d880b500690016327836906d60dd417682f9219a1abc0024013801600f4001818d00ba004c00380010b3a010c00080050d5e0bbc007943121ae21bc3fd8117227a00e2007c031085637242628117001d004e005803d0026))) (q (ReplayFast.packedGroup 2 0xf0c544804d0022014c1a581fd07320dd435c80130a2e02046af8f93239606240224013878615fc319926a802300f4005800306da005400080170786001400f81cd0a36004493c4001807a002c001836d002a008400f81cd000a193c0068041014615ac24d91ed044e004c0298bfb0a36000402a812b23fa) (q (ReplayFast.packedGroup 1 0x14005801f00060db40e68021002a000459e823f0156002402685b10a363e4c02940018016000c1b680150042007c0e68005001a00f400080170012) (ReplayFast.packedGroup 0 0x4384007800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40890 : (runProg 6 (evenMask 217) (s40890,get4 s40890 0) p40890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h107 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R (R Z7641 u88 88) u116 116),(R u1 Z3 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4865,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1797 100),Z5714,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2677,(R Z6360 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3994,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1047,Z5266,Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6514 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5369 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u107 Z2216 107) 111),Z6010,(R u111 (R u107 Z2216 107) 111),(R u111 (R u107 Z2216 107) 111)⟩,⟨Z3318,(R Z6682 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z589,Z4699,Z589,Z589⟩,⟨(R u96 Z1580 96),Z5491,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6174,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3519,(R Z7129 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3789,(R (R Z7721 u88 88) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4894 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5744,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2818 126),Z6400,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4221,Z292,Z292⟩,⟨(R u30 Z1084 30),(R Z5291 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2052 u36 36),(R Z5852 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4414,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1368,(R Z5394 u90 90),Z1368,Z1368⟩,⟨(R (R Z2264 u36 36) u43 43),Z6052,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3353,Z6789,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),Z4773,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5507 u127 127),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u57 Z2516 57),Z6216,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R (R Z7757 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5203 u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u69 69),Z5772,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2858,(R Z6442 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z322 71),(R Z4249 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5307 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R Z5868 u127 127),Z2080,Z2080⟩,⟨(R (R Z3092 u58 58) u64 64),Z6598,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4579,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5410 u90 90),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u100 Z2286 100),Z6084,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3412,Z6895,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4794 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1720,Z5548,Z1720,Z1720⟩,⟨Z2596,Z6260,Z2596,Z2596⟩,⟨Z3642,(R Z7421 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5225,Z969,Z969⟩,⟨Z1957,(R Z5788 u127 127),Z1957,Z1957⟩,⟨Z2907,Z6478,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z342 7),(R Z4294 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5326 u90 90) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z6636,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4655,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1487,Z5461,Z1487,Z1487⟩,⟨(R u126 Z2386 126),(R Z6130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z6997 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4822 u117 117),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1752 100),Z5574,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2651,Z6318,Z2651,Z2651⟩,⟨Z3691,(R Z7568 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R Z7651 u28 28),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),Z4880,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1846 100),(R Z5728 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2731,Z6368,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4031,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z5271,Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z5838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),(R (R Z6526 u88 88) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4363,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z5374 u90 90),Z1296,Z1296⟩,⟨(R u111 (R u107 Z2226 107) 111),(R Z6024 u116 116),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3322,(R Z6694 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z597,(R Z4707 u127 127),Z597,Z597⟩,⟨(R u96 Z1585 96),(R Z5495 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2485 111),Z6182,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3527,(R (R Z7135 u28 28) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R (R Z7732 u88 88) u116 116),(R u65 Z27 65)⟩,⟨Z871,(R Z4898 u117 117),Z871,Z871⟩,⟨Z1877,(R (R Z5749 u117 117) u127 127),Z1877,Z1877⟩,⟨Z2827,(R Z6410 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),Z4226,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1093 30),Z5295,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2056 u36 36),(R Z5856 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4535,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1373,(R Z5398 u90 90),Z1373,Z1373⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6060 u88 88),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3372,(R Z6847 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z679 78),Z4778,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1672 1),Z5535,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6228 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7286,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R (R Z7764 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z5207 u90 90) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5776,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6450 u88 88),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4258 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5311 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R Z5872 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3118 u116 116),Z6608,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z540,(R Z4587 u127 127),Z540,Z540⟩,⟨(R u84 Z1429 84),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6098,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3422,Z6900,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4798 u90 90) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u36 36),(R Z5562 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2610 u116 116),Z6272,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,(R (R Z7451 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),Z5230,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1966,(R Z5822 u127 127),Z1966,Z1966⟩,⟨(R (R Z2927 u88 88) u116 116),Z6490,(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4299 u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5333 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5984,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6650,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z575,(R Z4670 u127 127),Z575,Z575⟩,⟨(R Z1497 u94 94),Z5467,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6138,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3470,Z7049,Z3470,Z3470⟩⟩,⟨⟨Z776,Z4849,Z776,Z776⟩,⟨Z1756,Z5578,Z1756,Z1756⟩,⟨Z2657,Z6330,Z2657,Z2657⟩,⟨Z3708,(R Z7590 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z7690 u28 28) u88 88),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4886,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1853 100),(R Z5734 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6378,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4043,Z270,Z270⟩,⟨(R (R Z1074 u69 69) u117 117),Z5275,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5843 u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2958 121),(R Z6536 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨Z1352,(R (R Z5378 u90 90) u117 117),Z1352,Z1352⟩,⟨(R u111 (R u107 Z2233 107) 111),Z6032,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3327,(R Z6710 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4718 u117 117) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u96 Z1638 96),(R Z5499 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,(R Z6192 u88 88),Z2495,Z2495⟩,⟨Z3545,(R Z7156 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R Z7742 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,(R Z4903 u127 127),Z884,Z884⟩,⟨Z1893,(R Z5764 u117 117),Z1893,Z1893⟩,⟨Z2833,Z6418,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z310 7),(R Z4237 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,(R Z5299 u117 117),Z1121,Z1121⟩,⟨(R u100 Z2067 100),Z5860,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3033 57),Z6576,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4549 u127 127),Z493,Z493⟩,⟨Z1379,(R (R Z5402 u90 90) u127 127),Z1379,Z1379⟩,⟨(R u107 Z2275 107),Z6068,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z687 78),Z4782,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1695 65),Z5539,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6240,Z2560,Z2560⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z7821 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z944 84),Z5214,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,Z5780,Z1931,Z1931⟩,⟨Z2884,Z6458,Z2884,Z2884⟩⟩,⟨⟨Z334,(R Z4274 u90 90),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5317 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5960,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3123 u116 116),Z6616,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z550,(R Z4635 u117 117),Z550,Z550⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R u111 Z2323 111),Z6110,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3428,Z6955,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),Z4810,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1740 100),Z5566,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2619,Z6292,Z2619,Z2619⟩,⟨Z3670,Z7508,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5234 u127 127),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1975,Z5826,Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6498 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4306 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R Z5337 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z5992 u28 28),Z2164,Z2164⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6658,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z580,(R Z4679 u117 117),Z580,Z580⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5472 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u111 (R u107 Z2432 107) 111),Z6150,(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,⟨Z3491,(R Z7084 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z783 u32 32),(R Z4855 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R Z5582 u117 117),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z6344 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3725,(R (R Z7595 u28 28) u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R (R Z7696 u28 28) u88 88),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4890 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1862 100),Z5738,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2812 126),Z6388,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4210,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u30 Z1078 30),Z5287,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2032,(R Z5847 u117 117),Z2032,Z2032⟩,⟨(R u121 Z2962 121),(R Z6546 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,Z4403,Z456,Z456⟩,⟨(R Z1363 u28 28),(R Z5390 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,⟨Z3339,Z6744,Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z4731 u127 127),Z625,Z625⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5503 u117 117),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3550,Z7189,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R Z7749 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z5198 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,Z5768,Z1899,Z1899⟩,⟨Z2840,Z6430,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),Z4242,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5303 u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2073 100),(R Z5864 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6586,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4567,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R Z5406 u90 90),Z1389,Z1389⟩,⟨(R u100 Z2279 100),Z6076,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3385,(R Z6891 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),(R Z4789 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5544,Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6250 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3633,(R Z7354 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R Z7842 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),Z5219,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6468,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4286 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5322 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5968,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),Z6628,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,(R Z4647 u127 127),Z557,Z557⟩,⟨Z1461,Z5425,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6120,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R Z6980 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),Z4818,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5570,Z1746,Z1746⟩,⟨Z2631,(R Z6306 u88 88),Z2631,Z2631⟩,⟨Z3675,(R (R Z7520 u88 88) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3955,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6506 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4311 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5365 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨(R u126 Z3304 126),Z6670,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z584,(R Z4690 u127 127),Z584,Z584⟩,⟨Z1569,(R Z5487 u127 127),Z1569,Z1569⟩,⟨(R (R u111 Z2451 111) u127 127),(R Z6164 u116 116),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3503,(R Z7105 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z788 78),Z4860,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5586 u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,⟨Z3733,Z7622,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7647 u28 28),(R u1 Z4 1)⟩,⟨(R u78 Z799 78),Z4866,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5715,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6362 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5267 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5835,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6516 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4355 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),(R Z5370 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 (R u107 Z2220 107) 111),Z6012,(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,⟨Z3319,(R Z6684 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z591,Z4702,Z591,Z591⟩,⟨(R u96 Z1581 96),Z5492,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6176,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7723 u88 88),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4895,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5745,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2821 u117 117),Z6404,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u78 Z293 78),Z4222,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u30 Z1087 30),Z5292,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2053 u36 36),(R Z5853 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z470,Z4415,Z470,Z470⟩,⟨Z1369,(R Z5395 u90 90),Z1369,Z1369⟩,⟨(R (R Z2266 u36 36) u43 43),Z6054,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3355,(R Z6808 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z637,Z4774,Z637,Z637⟩,⟨Z1659,(R Z5508 u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R Z7759 u28 28),(R u1 Z43 1)⟩,⟨Z909,(R (R Z5204 u90 90) u117 117),Z909,Z909⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5773 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6444 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4250 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5869 u117 117),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6600,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4582,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 Z1426 96),(R (R Z5411 u90 90) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2295,Z6086,Z2295,Z2295⟩,⟨Z3413,Z6896,Z3413,Z3413⟩⟩,⟨⟨Z705,(R (R Z4795 u90 90) u117 117),Z705,Z705⟩,⟨Z1729,Z5549,Z1729,Z1729⟩,⟨Z2605,Z6264,Z2605,Z2605⟩,⟨Z3644,(R Z7445 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),Z5227,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1960,Z5817,Z1960,Z1960⟩,⟨Z2912,Z6480,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z343 7),(R Z4295 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5329 u90 90),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2140,Z5978,Z2140,Z2140⟩,⟨(R u126 Z3204 126),Z6638,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4659 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u126 Z2388 126),(R Z6132 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R (R Z6999 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4823,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1753 100),Z5575,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,Z6322,Z2652,Z2652⟩,⟨Z3694,(R (R Z7578 u28 28) u88 88),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,Z7659,(R u1 Z9 1)⟩,⟨Z811,Z4881,Z811,Z811⟩,⟨(R u100 Z1848 100),Z5729,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2735,Z6370,Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4034 u117 117),Z247,Z247⟩,⟨(R Z1070 u69 69),Z5272,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z5840,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R (R Z6528 u88 88) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),(R Z5375 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u111 (R u107 Z2228 107) 111),Z6026,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3323,(R Z6696 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z598,(R Z4711 u117 117),Z598,Z598⟩,⟨Z1590,Z5496,Z1590,Z1590⟩,⟨(R u111 Z2487 111),Z6184,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3528,(R Z7136 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7736 u28 28),(R u65 Z31 65)⟩,⟨Z873,(R Z4899 u117 117),Z873,Z873⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨Z2828,(R Z6412 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1099 u54 54),Z5296,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2057 100),(R Z5857 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3022 57),Z6570,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z481,(R Z4539 u117 117),Z481,Z481⟩,⟨Z1375,(R (R Z5399 u90 90) u117 117),Z1375,Z1375⟩,⟨(R u107 Z2271 107),(R Z6062 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z680 78),Z4779,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),Z5536,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6230,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7292 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7765 u28 28),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z5208,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R Z2876 u127 127),(R Z6452 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4259 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u116 116),Z6610,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z546,Z4623,Z546,Z546⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5415 u90 90),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6100,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3424,Z6931,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z4803,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),Z5563,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2611,Z6276,Z2611,Z2611⟩,⟨Z3651,(R Z7472 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5231 u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1971,Z5823,Z1971,Z1971⟩,⟨(R Z2928 u88 88),Z6492,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4301 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5334 u90 90),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5986 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6652,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z576,(R Z4671 u127 127),Z576,Z576⟩,⟨(R Z1498 u94 94),Z5468,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6142,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4852,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1757,Z5579,Z1757,Z1757⟩,⟨Z2658,Z6332,Z2658,Z2658⟩,⟨Z3710,(R Z7591 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7692 u28 28) u88 88),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1855 100),Z5735,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6380,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4046 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5276 u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z5844,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z6538 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z444,Z4398,Z444,Z444⟩,⟨Z1353,(R Z5379 u90 90),Z1353,Z1353⟩,⟨(R u111 (R u107 Z2234 107) 111),Z6034,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩,⟨⟨(R Z621 u14 14),Z4721,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u96 Z1639 96),Z5500,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2498,(R Z6196 u28 28),Z2498,Z2498⟩,⟨Z3546,Z7158,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7744 u28 28),Z35⟩,⟨(R Z885 u20 20),(R Z5193 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,Z5765,Z1894,Z1894⟩,⟨Z2834,Z6422,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R Z4238 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5300,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2068 100),(R Z5861 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,(R Z4551 u127 127),Z496,Z496⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6070,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),(R Z4783 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2564,Z6244,Z2564,Z2564⟩,⟨Z3613,Z7338,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,Z7822,(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5215,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨Z2885,Z6460,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),(R Z4275 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5319 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z551,Z4639,Z551,Z551⟩,⟨(R u30 Z1449 30),Z5421,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u111 Z2332 111),Z6112,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3430,(R Z6957 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),Z4811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1741 100),Z5567,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2620,Z6294,Z2620,Z2620⟩,⟨Z3671,(R Z7510 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3884,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5258,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1976,(R Z5827 u127 127),Z1976,Z1976⟩,⟨(R u57 Z2940 57),(R Z6500 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4307 u90 90),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u57 Z1248 57),(R Z5338 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5994,Z2171,Z2171⟩,⟨(R u126 Z3301 126),Z6660,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z581,Z4682,Z581,Z581⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5482,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨(R u111 (R u107 Z2434 107) 111),Z6152,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,⟨Z3498,(R Z7085 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4856,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5583 u117 117) u127 127),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2662 u116 116),Z6346,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3729,(R Z7596 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R (R Z7716 u88 88) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4891,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5740,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z6394 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨Z1079,(R Z5288 u117 117),Z1079,Z1079⟩,⟨Z2038,(R Z5848 u117 117),Z2038,Z2038⟩,⟨(R u121 Z2963 121),(R Z6548 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,(R Z4406 u117 117),Z460,Z460⟩,⟨(R Z1364 u28 28),(R Z5391 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,Z6046,Z2255,Z2255⟩,⟨Z3341,Z6749,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z628 78),(R Z4768 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5504 u117 117),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,Z7198,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R (R Z7752 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z897,(R Z5200 u90 90),Z897,Z897⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,⟨Z2842,Z6432,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),Z4243,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u100 Z2074 100),(R (R Z5865 u117 117) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3059 121),Z6588,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4570,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1390,(R (R Z5407 u90 90) u127 127),Z1390,Z1390⟩,⟨(R u100 Z2282 100),Z6078,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4791 u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1712,Z5545,Z1712,Z1712⟩,⟨(R Z2584 u58 58),(R Z6252 u88 88),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3635,(R Z7355 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7844 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z5220,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5785 u117 117) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6472,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4287 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5970,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),Z6630,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z559,Z4650,Z559,Z559⟩,⟨Z1464,(R Z5427 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2380 126),Z6124,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R Z6983 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z4819,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1749 100),(R Z5571 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,(R Z6308 u88 88),Z2632,Z2632⟩,⟨Z3677,(R Z7527 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3982,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1041,Z5263,Z1041,Z1041⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6508 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z6004,Z2186,Z2186⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6672,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z585,(R Z4691 u127 127),Z585,Z585⟩,⟨Z1571,Z5488,Z1571,Z1571⟩,⟨Z2454,Z6166,Z2454,Z2454⟩,⟨Z3505,(R Z7107 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z795 78),Z4862,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1791 u43 43),Z5710,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2667,Z6354,Z2667,Z2667⟩,⟨Z3735,Z7626,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z7648 u28 28),(R u1 Z5 1)⟩,⟨(R u96 (R u78 Z800 78) 96),(R Z4867 u127 127),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u107 Z1805 107),(R Z5716 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6364 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5269,Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z5836 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z6518 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4358,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1293 30),(R Z5371 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u111 (R u107 Z2221 107) 111),Z6014,(R u111 (R u107 Z2221 107) 111),(R u111 (R u107 Z2221 107) 111)⟩,⟨Z3320,Z6686,Z3320,Z3320⟩⟩,⟨⟨Z592,Z4703,Z592,Z592⟩,⟨(R u96 Z1582 96),(R Z5493 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6178,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,(R Z7132 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z7728 u88 88) u116 116),(R u65 Z25 65)⟩,⟨Z859,Z4896,Z859,Z859⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5746 u127 127),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2825,(R Z6406 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R Z296 u69 69),Z4223,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z5293,Z1088,Z1088⟩,⟨Z2054,Z5854,Z2054,Z2054⟩,⟨Z3018,(R (R Z6562 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z473 78),(R Z4419 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1370,(R (R Z5396 u90 90) u127 127),Z1370,Z1370⟩,⟨(R (R Z2267 u36 36) u43 43),Z6056,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3357,(R Z6844 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z644,Z4776,Z644,Z644⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6220,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7253 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R (R Z7761 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z5205 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5774,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6446,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4251 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R Z5870 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6602,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4583,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1427 96),(R (R Z5412 u90 90) u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2313,(R Z6094 u116 116),Z2313,Z2313⟩,⟨Z3415,Z6897,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R Z4796 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,(R Z5550 u127 127),Z1730,Z1730⟩,⟨(R Z2607 u116 116),Z6268,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,(R Z7446 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5228,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨(R Z2925 u116 116),(R Z6486 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4297 u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5330 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z6646 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z573,Z4666,Z573,Z573⟩,⟨(R Z1495 u94 94),(R Z5463 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6134,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3447,(R Z7000 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z758,Z4824,Z758,Z758⟩,⟨(R u100 Z1754 100),(R Z5576 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2655,Z6326,Z2655,Z2655⟩,⟨Z3696,(R Z7588 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R (R Z7688 u28 28) u88 88),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z4883,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1849 100),Z5730,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6374,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),Z4038,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5273 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5841,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),(R Z6530 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4382,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5376 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2230 107),Z6028,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3324,Z6698,Z3324,Z3324⟩⟩,⟨⟨Z599,(R Z4714 u117 117),Z599,Z599⟩,⟨Z1591,Z5497,Z1591,Z1591⟩,⟨(R u111 Z2489 111),Z6188,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3533,(R Z7150 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R Z7740 u28 28),(R u65 Z32 65)⟩,⟨Z882,Z4901,Z882,Z882⟩,⟨Z1885,(R Z5752 u127 127),Z1885,Z1885⟩,⟨Z2829,Z6414,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5297 u127 127),Z1108,Z1108⟩,⟨(R u100 Z2061 100),(R Z5858 u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3029 57),Z6572,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4543,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1376,(R Z5400 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2272 107),(R Z6064 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,Z6885,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z682 78),(R Z4780 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1692 65),Z5537,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3603,Z7294,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R (R Z7768 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z5211,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5778 u127 127),Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6454 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4270 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5313 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z5956,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3120,Z6612,Z3120,Z3120⟩⟩,⟨⟨Z547,Z4627,Z547,Z547⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5416 u90 90) u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6102,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6938,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4806,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1736 u36 36),Z5564,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2612 u116 116),Z6280,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,(R Z7488 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5232,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1972,(R Z5824 u117 117),Z1972,Z1972⟩,⟨(R (R Z2929 u88 88) u116 116),(R (R Z6494 u28 28) u88 88),(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4302 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5335 u90 90),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5988 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6654,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4674,Z577,Z577⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5470,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 (R u107 Z2428 107) 111),Z6144,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,⟨Z3472,Z7078,Z3472,Z3472⟩⟩,⟨⟨(R Z780 u14 14),Z4853,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1758,(R Z5580 u127 127),Z1758,Z1758⟩,⟨Z2659,Z6334,Z2659,Z2659⟩,⟨Z3712,(R Z7592 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R (R Z7693 u28 28) u88 88),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4888 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1857 100),Z5736,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2745 u61 61),Z6382,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4191 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5845,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2960 121),(R Z6542 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z450,Z4399,Z450,Z450⟩,⟨Z1358,(R Z5380 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2239 107),Z6036,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3335,Z6723,Z3335,Z3335⟩⟩,⟨⟨(R Z623 u14 14),Z4722,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u96 Z1642 96),Z5501,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2500,Z6200,Z2500,Z2500⟩,⟨Z3547,(R Z7172 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R Z7747 u28 28),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5194 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,Z5766,Z1895,Z1895⟩,⟨Z2836,Z6424,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R Z4239 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5301,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2069 100),(R Z5862 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6582,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z499,Z4562,Z499,Z499⟩,⟨Z1385,(R (R Z5404 u90 90) u117 117),Z1385,Z1385⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6072,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),(R Z4785 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1703 65),(R Z5541 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6246,Z2576,Z2576⟩,⟨Z3620,(R Z7346 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7833,(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5216,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5782 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z6464,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R Z4282 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5320 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5964,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6624 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z553,Z4641,Z553,Z553⟩,⟨(R u30 Z1450 30),Z5423,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u111 Z2336 111),Z6114,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3432,(R Z6961 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u71 Z739 71),Z4815,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R Z5568 u117 117),Z1743,Z1743⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z3672,(R Z7513 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3885,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z5260,Z1023,Z1023⟩,⟨Z1977,(R Z5828 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6502 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R (R Z4309 u90 90) u127 127),Z387,Z387⟩,⟨(R u57 Z1250 57),(R (R Z5339 u90 90) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,Z5996,Z2177,Z2177⟩,⟨(R u126 Z3302 126),(R Z6666 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z582,Z4683,Z582,Z582⟩,⟨Z1553,Z5485,Z1553,Z1553⟩,⟨(R u111 (R u107 Z2438 107) 111),Z6154,(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,⟨Z3500,(R Z7093 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z785 78),Z4857,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1788 u36 36),Z5584,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2663 u116 116),Z6348,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3730,Z7612,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7717 u88 88),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1866 100),Z5741,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2815 126),(R Z6396 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4214,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1081 30),Z5289,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,(R (R Z5849 u117 117) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2964 121),(R Z6550 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4407 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5392 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,Z6048,Z2258,Z2258⟩,⟨Z3351,(R Z6753 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z631 78),Z4769,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5505 u117 117) u127 127),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7753 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5201 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R Z5770 u117 117),Z1908,Z1908⟩,⟨Z2848,Z6434,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),Z4246,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2075 100),Z5866,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6594 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4571,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,(R (R Z5408 u90 90) u117 117),Z1391,Z1391⟩,⟨(R u100 Z2283 100),Z6080,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3388,Z6893,Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4792 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1717,Z5546,Z1717,Z1717⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6256 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3637,(R Z7357 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7845,Z88⟩,⟨Z958,(R Z5221 u127 127),Z958,Z958⟩,⟨Z1951,Z5786,Z1951,Z1951⟩,⟨(R (R Z2902 u54 54) u64 64),Z6474,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4290 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u88 88),(R Z5324 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6632,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z561,Z4651,Z561,Z561⟩,⟨Z1484,Z5428,Z1484,Z1484⟩,⟨(R u126 Z2382 126),(R Z6126 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,(R Z6988 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4820,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1750 100),Z5572,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2634,(R Z6310 u28 28),Z2634,Z2634⟩,⟨Z3689,(R (R Z7529 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3986 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1044,(R Z5264 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z5832 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6510 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5367 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6674,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z586,(R Z4695 u117 117),Z586,Z586⟩,⟨Z1572,Z5489,Z1572,Z1572⟩,⟨Z2472,Z6168,Z2472,Z2472⟩,⟨Z3506,(R Z7108 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4863,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5711,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2668,Z6356,Z2668,Z2668⟩,⟨Z3737,(R Z7638 u88 88),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R (R Z7650 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z803 96),Z4877,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1845 100),Z5726,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6366,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5270,Z1054,Z1054⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5837 u127 127),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2953 121),(R Z6520 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1294 30),(R (R Z5372 u90 90) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u111 (R u107 Z2222 107) 111),(R Z6022 u116 116),(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,⟨Z3321,Z6688,Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4706 u127 127),Z594,Z594⟩,⟨(R u96 Z1584 96),Z5494,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2482 111),Z6180,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3524,(R Z7133 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7729 u88 88),(R u65 Z26 65)⟩,⟨Z864,(R Z4897 u127 127),Z864,Z864⟩,⟨Z1871,(R Z5748 u117 117),Z1871,Z1871⟩,⟨Z2826,(R Z6408 u88 88),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z303 7),Z4225,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u30 Z1090 30),(R Z5294 u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2055 u36 36),Z5855,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3019 57),(R Z6566 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4531,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1372,(R Z5397 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2269 107),(R Z6058 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3359,(R (R Z6846 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z651 u69 69),Z4777,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6226 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R Z7255 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R Z7762 u28 28),(R u1 Z45 1)⟩,⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5775 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2874 u117 117),Z6448,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4254 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6604,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4585 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1428 84),(R (R Z5413 u90 90) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6096 u116 116),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3417,(R Z6899 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R Z4797 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,Z5560,Z1732,Z1732⟩,⟨(R Z2608 u116 116),Z6270,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,(R Z7448 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5229,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6488 u116 116),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4298 u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u32 32),(R Z5332 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨(R u126 Z3207 126),(R Z6648 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z574,Z4667,Z574,Z574⟩,⟨(R Z1496 u94 94),Z5466,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7042 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z765,(R Z4825 u127 127),Z765,Z765⟩,⟨Z1755,(R Z5577 u117 117),Z1755,Z1755⟩,⟨Z2656,Z6328,Z2656,Z2656⟩,⟨Z3707,(R Z7589 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7689 u28 28) u88 88),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),(R Z5731 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6376,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),Z4042,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5274,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5842 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6532 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4383,Z436,Z436⟩,⟨Z1341,(R Z5377 u90 90),Z1341,Z1341⟩,⟨(R u111 (R u107 Z2232 107) 111),Z6030,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,⟨Z3326,Z6700,Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z4715 u117 117),Z615,Z615⟩,⟨(R Z1605 u127 127),(R Z5498 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u111 Z2490 111),(R Z6190 u88 88),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3534,Z7151,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7741 u28 28),(R u65 Z33 65)⟩,⟨Z883,(R Z4902 u127 127),Z883,Z883⟩,⟨Z1888,Z5762,Z1888,Z1888⟩,⟨Z2830,Z6416,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),Z4235,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1112,Z5298,Z1112,Z1112⟩,⟨(R u100 Z2062 100),(R (R Z5859 u117 117) u127 127),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3031 57),Z6574,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4547,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,(R Z5401 u90 90),Z1378,Z1378⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6066,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3376,Z6886,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),Z4781,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R Z5538 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6236,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7790,(R u65 Z65 65)⟩,⟨Z943,Z5212,Z943,Z943⟩,⟨Z1928,(R Z5779 u117 117),Z1928,Z1928⟩,⟨Z2878,(R Z6456 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4271 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1149 7),(R Z5316 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5958,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3121 u116 116),Z6614,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z548,Z4631,Z548,Z548⟩,⟨(R u96 Z1439 96),(R (R Z5417 u90 90) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6104,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4807,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),(R Z5565 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,(R Z6288 u116 116),Z2613,Z2613⟩,⟨Z3663,(R Z7491 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5233,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1974,Z5825,Z1974,Z1974⟩,⟨(R (R Z2930 u88 88) u116 116),(R (R Z6496 u28 28) u88 88),(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4303 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5336 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5990 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6656,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4675,Z578,Z578⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5471,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u111 Z2429 111),Z6148,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4854,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1763,(R Z5581 u117 117),Z1763,Z1763⟩,⟨(R Z2660 u116 116),(R Z6342 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,(R Z7593 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R (R Z7695 u28 28) u88 88) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),(R Z5737 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),Z6386,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4194,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨Z2030,(R Z5846 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z6544 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨(R Z1362 u28 28),(R (R Z5381 u90 90) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,Z6038,Z2242,Z2242⟩,⟨Z3337,(R Z6737 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z624 u14 14),Z4723,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u96 Z1651 96),(R Z5502 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2506,Z6202,Z2506,Z2506⟩,⟨Z3548,Z7175,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z7748 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5197 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R Z5767 u127 127),Z1897,Z1897⟩,⟨Z2839,Z6428,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),Z4241,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5302 u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2072,(R Z5863 u117 117),Z2072,Z2072⟩,⟨(R u121 Z3048 121),Z6584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4563,Z514,Z514⟩,⟨Z1386,(R Z5405 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2278 107),Z6074,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3384,(R Z6890 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z693 78),(R Z4788 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1704 65),Z5543,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6248,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3632,(R (R Z7351 u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7836,(R u65 Z69 65)⟩,⟨(R u84 Z948 84),(R Z5218 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,Z6466,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5321 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5966,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),Z6626,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,Z4643,Z555,Z555⟩,⟨(R u30 Z1455 30),Z5424,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2346,Z6118,Z2346,Z2346⟩,⟨Z3433,Z6978,Z3433,Z3433⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4816,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1744,Z5569,Z1744,Z1744⟩,⟨Z2626,Z6304,Z2626,Z2626⟩,⟨Z3674,(R Z7518 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3911 u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5829,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6504 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4310 u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5363 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2183,Z5998,Z2183,Z2183⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z6668 u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z583,Z4686,Z583,Z583⟩,⟨Z1566,Z5486,Z1566,Z1566⟩,⟨(R u111 (R u107 Z2440 107) 111),(R Z6162 u116 116),(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z4858 u127 127),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5585 u127 127),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R Z2664 u116 116),Z6350,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3732,(R Z7621 u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7719 u88 88),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4893 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5742 u127 127),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u126 Z2816 126),Z6398,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4215,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨Z2050,Z5850,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4411,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1366 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨Z3352,Z6760,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),Z4770,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5506,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u57 Z2515 57),Z6214,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,(R Z7249 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z7754 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z5202 u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1918 u117 117),Z5771,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2857,Z6436,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),Z4247,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5306 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z5867 u127 127),Z2076,Z2076⟩,⟨Z3071,(R Z6596 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),(R Z4575 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R Z5409 u90 90),Z1393,Z1393⟩,⟨(R u100 Z2285 100),Z6082,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3390,Z6894,Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4793 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1718,(R Z5547 u117 117),Z1718,Z1718⟩,⟨(R (R Z2586 u54 54) u58 58),Z6258,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3641,(R Z7413 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R Z7851 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z5224,Z961,Z961⟩,⟨Z1954,(R Z5787 u127 127),Z1954,Z1954⟩,⟨(R (R Z2904 u54 54) u64 64),Z6476,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4291 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5325 u90 90),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6634,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z564,Z4654,Z564,Z564⟩,⟨Z1485,(R Z5460 u117 117),Z1485,Z1485⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6128 u88 88),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3443,(R (R Z6990 u88 88) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z4821,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1751 100),(R Z5573 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2635,Z6316,Z2635,Z2635⟩,⟨Z3690,(R Z7530 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3990,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1046,Z5265,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6512 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4346,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5368 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z6008,Z2188,Z2188⟩,⟨Z3317,Z6676,Z3317,Z3317⟩⟩,⟨⟨Z588,Z4698,Z588,Z588⟩,⟨(R Z1574 u32 32),(R Z5490 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6172,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3517,(R (R Z7118 u28 28) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z797 78),(R Z4864 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1794 100),(R Z5713 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,(R Z6358 u88 88),Z2671,Z2671⟩,⟨Z3738,(R Z7639 u88 88),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40890 ok40890)
