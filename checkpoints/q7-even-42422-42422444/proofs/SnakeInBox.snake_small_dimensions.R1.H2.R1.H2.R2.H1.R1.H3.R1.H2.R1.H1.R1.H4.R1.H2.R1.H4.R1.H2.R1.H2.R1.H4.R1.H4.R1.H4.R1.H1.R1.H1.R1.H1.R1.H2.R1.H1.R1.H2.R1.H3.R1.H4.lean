import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s25148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201415704) (lf 90117) (lf 90117)) (node (lf 15302172834) (lf 15033253984) (lf 15302172834) (lf 15302172834)) (node (lf 1728707) (lf 101166210547750) (lf 1728707) (lf 1728707)) (lf 3260711)) (node (node (lf 1155211) (lf 13422362668) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 828755799051681800) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140202833862815) (lf 3277151)) (node (node (lf 12013756563) (lf 15033172020) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 1044936278015803404) (lf 15235375299) (lf 15235375299)) (lf 66527500509225) (lf 1138728)) (node (node (lf 1319061) (lf 119860189937736) (lf 1319061) (lf 1319061)) (node (lf 99740291233317385788735498) (lf 6272640667264605274138) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007707) (lf 14630871130))) (node (node (node (lf 1597579) (lf 125351036928040) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 139654620758136) (lf 57727112241189) (lf 57727112241189)) (node (lf 14967005335) (lf 1044936280029069354) (lf 14967005335) (lf 14967005335)) (lf 3309873)) (node (node (lf 647179) (lf 14630469676) (lf 647179) (lf 647179)) (node (lf 3959857203) (lf 8781532959386884407304) (lf 3959857203) (lf 3959857203)) (lf 15101313184) (lf 3391851)) (node (node (lf 10256524826167014998022) (lf 13422362682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840344261) (lf 720657310145576980) (lf 125907840344261) (lf 125907840344261)) (lf 7315742797) (lf 9328656436)) (node (node (lf 10805829783) (lf 9371900864724097204300) (lf 10805829783) (lf 10805829783)) (node (lf 114362968260804) (lf 6494001599448057430048) (lf 114362968260804) (lf 114362968260804)) (lf 3260675) (lf 83566776352792))) (node (node (node (lf 10000343173) (lf 1117009263874179112) (lf 10000343173) (lf 10000343173)) (node (lf 11678343306) (lf 6051198663690790535176) (lf 11678343306) (lf 11678343306)) (node (lf 12691900407449987383320) (lf 8560145030894435418160) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3506497)) (node (node (lf 927837191354318986) (lf 17046683692) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 104465954128022) (lf 7231790286609372577804) (lf 104465954128022) (lf 104465954128022)) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 18143619751945) (lf 136347495776314) (lf 18143619751945) (lf 18143619751945)) (node (lf 1892553) (lf 855785094202769428) (lf 1892553) (lf 1892553)) (lf 139654017433774) (lf 126453166161978)) (node (node (lf 10625756967207516225552) (lf 1117004865827848268) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1695947) (lf 765702102512386084) (lf 1695947) (lf 1695947)) (lf 3162383) (lf 1008889885857579032))) (node (node (node (lf 79791760605864921497911300) (lf 123151745187884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 6493974564656153624584) (lf 3154468903) (lf 3154468903)) (node (lf 6510321755) (lf 1071984267011932264) (lf 6510321755) (lf 6510321755)) (lf 3260753)) (node (node (lf 10805715081) (lf 981896874993221684) (lf 10805715081) (lf 10805715081)) (node (lf 17114325151) (lf 6272613637970259607564) (lf 17114325151) (lf 17114325151)) (lf 128108608643239) (lf 83567178874887)) (node (node (lf 828746454143238280) (lf 868416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14027399365) (lf 7674593214670058078230) (lf 14027399365) (lf 14027399365)) (lf 958565) (lf 1117002668079775816)) (node (node (lf 12013838499) (lf 136353669906516) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556937) (lf 7674728330355460833316) (lf 123709085556937) (lf 123709085556937)) (lf 3408153) (lf 8412634115505134338072)))) (node (node (node (node (lf 155659) (lf 4295327784) (lf 155659) (lf 155659)) (node (lf 15302172804) (lf 139653010145376) (lf 15302172804) (lf 15302172804)) (node (lf 1744981) (lf 855775194571587622) (lf 1744981) (lf 1744981)) (lf 3424553)) (node (node (lf 1155085) (lf 981896874993221676) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 7674638242969750470664) (lf 35737416622121) (lf 35737416622121)) (lf 17114587295) (lf 3440993)) (node (node (lf 46732801155093) (lf 1117018059967332404) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042054213) (lf 5903633724897170210836) (lf 55531042054213) (lf 55531042054213)) (lf 128108608659657) (lf 3892674571)) (node (node (lf 1302559) (lf 9150593976835685220424) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 828755800259641370) (lf 981897982089117834) (lf 981897982089117834)) (lf 1711434936395595868) (lf 1144039659006836836))) (node (node (node (lf 873787397950750852) (lf 125351036977192) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26940786647049) (lf 101166210785318) (lf 26940786647049) (lf 26940786647049)) (node (lf 53332287332425) (lf 936842186887659562) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 647215) (lf 15033172012) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 1044909887320686600) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1859683) (lf 3162479)) (node (node (lf 1252017190627065862) (lf 13690830906) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 117111747289221) (lf 7674584206371291693076) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005) (lf 425995)) (node (node (lf 12819095707) (lf 119860458373196) (lf 12819095707) (lf 12819095707)) (node (lf 114362968211596) (lf 7231979448788838760480) (lf 114362968211596) (lf 114362968211596)) (lf 3514795) (lf 83569997578264))) (node (node (node (lf 11074117765) (lf 15033172008) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 7674512142180183867400) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961290) (lf 8560226095687728234544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195205)) (node (node (lf 3288473613) (lf 7114014772) (lf 3288473613) (lf 3288473613)) (node (lf 16644513944) (lf 8191020978444014092300) (lf 16644513944) (lf 16644513944)) (lf 128108474425541) (lf 3219847)) (node (node (lf 10330573015638421454868) (lf 13422362688) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1646665) (lf 8560145015501272629268) (lf 1646665) (lf 1646665)) (lf 974947) (lf 136348770959418)) (node (node (lf 123705863954585) (lf 981901274113589332) (lf 123705863954585) (lf 123705863954585)) (node (lf 1958095) (lf 7231916400593078714404) (lf 1958095) (lf 1958095)) (lf 3293455) (lf 1008889885857628184))) (node (node (node (lf 110511187370117) (lf 139646432870444) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 828752500516749320) (lf 7449468967) (lf 7449468967)) (lf 6510321741) (lf 3424597)) (node (node (lf 14027071633) (lf 1117004865827602484) (lf 14027071633) (lf 14027071633)) (node (lf 175926223028256) (lf 828753600296828940) (lf 175926223028256) (lf 175926223028256)) (lf 16040911075) (lf 1026904287253135384)) (node (node (lf 50031738740763) (lf 7822338331533634011208) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027399305) (lf 7231916392896497319958) (lf 14027399305) (lf 14027399305)) (lf 8121147495) (lf 1035940073810214988)) (node (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322191048) (lf 8781695104366632828964) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3195163) (lf 8412670144302153367576)))) (node (node (node (node (lf 548899) (lf 360488) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 136354743648356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632852) (lf 936839987864404006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195179)) (node (node (lf 13758505101) (lf 1144026463994478636) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 101164197281800) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332690018337) (lf 3375461)) (node (node (lf 117108257235091) (lf 868404) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681115941660810297348) (lf 7010438369321756573716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108541542600) (lf 116553870049291)) (node (node (lf 6375612447) (lf 13422641224) (lf 6375612447) (lf 6375612447)) (node (lf 42336231399437) (lf 7231916395095520575514) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902398014) (lf 868363))) (node (node (node (lf 2483101701) (lf 109958276907048) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 96765278355504) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 48933972287513) (lf 909828291610361904) (lf 48933972287513) (lf 48933972287513)) (lf 3391803)) (node (node (lf 1433745) (lf 1117018059967332396) (lf 1433745) (lf 1433745)) (node (lf 12416606375) (lf 5682263784414951669772) (lf 12416606375) (lf 12416606375)) (lf 15369789635) (lf 3309935)) (node (node (lf 1302679) (lf 1144030862041055290) (lf 1302679) (lf 1302679)) (node (lf 7822338331541218279556) (lf 7010510426915794632724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13503516619794991923246) (lf 139647305891892)) (node (node (lf 14966841503) (lf 1008918473831350348) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 6494001601647080685604) (lf 7449747535) (lf 7449747535)) (lf 3260681) (lf 918817891967926296))) (node (node (node (lf 13221798021) (lf 1144039658134208552) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 6124994647185017716744) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610245066907) (lf 936853188446388286) (lf 122610245066907) (lf 122610245066907)) (lf 3408201)) (node (node (lf 5435957257) (lf 918844280247222324) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957843482) (lf 6125012663782550487052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 127558718603428) (lf 3441021)) (node (node (lf 88520954929289) (lf 14227767360) (lf 88520954929289) (lf 88520954929289)) (node (lf 57730333745221) (lf 8560226080294565445652) (lf 57730333745221) (lf 57730333745221)) (lf 1007667) (lf 125353654517824)) (node (node (lf 123705863905425) (lf 1008922871877861460) (lf 123705863905425) (lf 123705863905425)) (node (lf 53331750395977) (lf 8191147092427720228900) (lf 53331750395977) (lf 53331750395977)) (lf 3227925) (lf 10201071640))) (node (node (node (lf 109960827576452) (lf 475180) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 8560027915313891016712) (lf 12819243183) (lf 12819243183)) (lf 69825364451359) (lf 3227993)) (node (node (lf 1543675923) (lf 1035944469373550644) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 765688908372852748) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 1143997876691730443)) (node (node (lf 981871590588432522) (lf 112163608428616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 128106595131529) (lf 1044936278686892054) (lf 128106595131529) (lf 128106595131529)) (lf 1693419988264583272) (lf 981901276328181844)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (node (lf 1008921229322158224) (lf 7010555472807673069606) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211553) (lf 119856968712216)))) (node (node (node (node (lf 1335429) (lf 123151745187880) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (node (lf 117112082825364) (lf 828759099868315690) (lf 117112082825364) (lf 117112082825364)) (lf 3178801)) (node (node (lf 385041) (lf 14227767340) (lf 385041) (lf 385041)) (node (lf 11879694480) (lf 7453367386077380771848) (lf 11879694480) (lf 11879694480)) (lf 12986944728738600517664) (lf 3539301)) (node (node (lf 117108257235077) (lf 524346) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289283) (lf 6051252713483388846100) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 1138732)) (node (node (lf 4228112407) (lf 8043735291414593568844) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082885) (lf 936833390794637338) (lf 114912724082885) (lf 114912724082885)) (lf 17114579134) (lf 16644137080))) (node (node (node (lf 4630618117) (lf 1008918473160097832) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 7453115184498247565320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769369) (lf 7453340386469849055280) (lf 66526963769369) (lf 66526963769369)) (lf 3309887)) (node (node (lf 1695883) (lf 868396) (lf 1695883) (lf 1695883)) (node (lf 12416508055) (lf 6272559594774731063308) (lf 12416508055) (lf 12416508055)) (lf 1035953273856082082) (lf 3375481)) (node (node (lf 48929945346069) (lf 1117015860944044090) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172896167501956) (lf 828759098391920660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 140203773452463) (lf 116553870163979)) (node (node (lf 35736342700049) (lf 125358016593996) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027448523) (lf 747687704002871332) (lf 14027448523) (lf 14027448523)) (lf 3195149) (lf 10200907800))) (node (node (node (lf 1122313) (lf 16643981352) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 6272586614173472079880) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244826) (lf 1044946176573243466) (lf 122060489244826) (lf 122060489244826)) (lf 3342667)) (node (node (lf 9731940489) (lf 13422362676) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956063) (lf 8191048000041778364428) (lf 69823350956063) (lf 69823350956063)) (lf 1892455) (lf 3359103)) (node (node (lf 101715094446217) (lf 15033172032) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852041) (lf 720658409657204758) (lf 48933703852041) (lf 48933703852041)) (lf 1859763) (lf 1008916274136809479)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (node (lf 12396644407632502259728) (lf 1044936279626416164) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927) (lf 8412616101106624823320))) (node (node (node (lf 106507) (lf 918844280247222316) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 7231871349203642138632) (lf 16040452267) (lf 16040452267)) (lf 140202833862875) (lf 3440987)) (node (node (lf 10403094675) (lf 1008926169741606964) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 792710506137124876) (lf 1663171) (lf 1663171)) (lf 66527500754985) (lf 123151745089543)) (node (node (lf 10403094669) (lf 954873079279550536) (lf 10403094669) (lf 10403094669)) (node (lf 58829979623499) (lf 1044917583902081046) (lf 58829979623499) (lf 58829979623499)) (lf 2039992) (lf 1144030862041055243)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698586323) (lf 855785095410728998) (lf 14698586323) (lf 14698586323)) (lf 3227941) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 1117015860944126048) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 999900283486847014) (lf 1728659) (lf 1728659)) (lf 3309863)) (node (node (lf 1269899) (lf 1117002666804314156) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7674611221371986198536) (lf 1450033) (lf 1450033)) (lf 17114587355) (lf 3318163)) (node (node (lf 14161240211) (lf 1117015860944044084) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 855760900920426508) (lf 1613893) (lf 1613893)) (lf 13282128667113555558440) (lf 139646432772107)) (node (node (lf 1319053) (lf 8412724213885960978504) (lf 1319053) (lf 1319053)) (node (lf 8043708269824413548682) (lf 828753601236353050) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007675) (lf 1117012563684425818))) (node (node (node (lf 1335443) (lf 7114014760) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 74775045799944) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728663) (lf 1071957877793341482) (lf 1728663) (lf 1728663)) (lf 3326257)) (node (node (lf 385031) (lf 1026943867054456876) (lf 385031) (lf 385031)) (node (lf 3557187603) (lf 7674755336560062316552) (lf 3557187603) (lf 3557187603)) (lf 123709957996704) (lf 3441003)) (node (node (lf 10256524826167014998022) (lf 981896874993221690) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377215173) (lf 6125057704176870785044) (lf 125908377215173) (lf 125908377215173)) (lf 7315742765) (lf 109960491499572)) (node (node (lf 12819112095) (lf 8265123241897275113548) (lf 12819112095) (lf 12819112095)) (node (lf 936861435992506508) (lf 828753601639006240) (lf 936861435992506508) (lf 936861435992506508)) (lf 3318163) (lf 900803493189976088))) (node (node (node (lf 11074084997) (lf 1008926169741606952) (lf 11074084997) (lf 11074084997)) (node (lf 11476942986) (lf 6124985639985762959368) (lf 11476942986) (lf 11476942986)) (node (lf 1794139) (lf 7674728336952530599984) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 1187857) (lf 4295442484) (lf 1187857) (lf 1187857)) (node (lf 101167016493206) (lf 7453151215494289850380) (lf 101167016493206) (lf 101167016493206)) (lf 107598678058756990325784612) (lf 3506553)) (node (node (lf 48930482233365) (lf 139646433312826) (lf 48930482233365) (lf 48930482233365)) (node (lf 1892547) (lf 1044936278552674324) (lf 1892547) (lf 1892547)) (lf 1144045712428351662) (lf 9329000506)) (node (node (lf 87046201075363972919787536) (lf 1144026463994724428) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14966972619) (lf 8560054952304818077732) (lf 14966972619) (lf 14966972619)) (lf 3211535) (lf 1026904284635496472))) (node (node (node (lf 79791760605869319544422404) (lf 7113965612) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 720650713075810312) (lf 4228243499) (lf 4228243499)) (node (lf 6241869909) (lf 882809986475393086) (lf 6241869909) (lf 6241869909)) (lf 3293521)) (node (node (lf 11879456905) (lf 1008918473160097844) (lf 11879456905) (lf 11879456905)) (node (lf 139650795946142) (lf 7010501415318493364236) (lf 139650795946142) (lf 139650795946142)) (lf 16040927463) (lf 900803497686532120)) (node (node (lf 828750302635278472) (lf 136347495776320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15638012101) (lf 747680007421476886) (lf 15638012101) (lf 15638012101)) (lf 958549) (lf 954875280517398604)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (node (lf 114912724066449) (lf 936838888352776228) (lf 114912724066449) (lf 114912724066449)) (lf 3424537) (lf 112160387203096)))) (node (node (node (node (lf 286731) (lf 123151745122344) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 8560145025396877279270) (lf 51133264076869) (lf 51133264076869)) (lf 3457321)) (node (node (lf 9887652990688889487364) (lf 1008918473160097836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 792708307113869320) (lf 35737416605737) (lf 35737416605737)) (lf 9371954918371161129118) (lf 3490145)) (node (node (lf 10182836929063844724740) (lf 1144039658134208564) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55531042086981) (lf 6051207677487115059220) (lf 55531042086981) (lf 55531042086981)) (lf 136904835915977) (lf 4295327755)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 7453250302382673575962) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 15435874315))) (node (node (node (lf 1089541) (lf 524328) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 101166210834470) (lf 57727649128485) (lf 57727649128485)) (node (lf 66526963769429) (lf 999892582073565226) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 81605370723245044590002182) (lf 1117015860944044076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 1071931485487562760) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6913040483) (lf 3244399)) (node (node (lf 10671562903) (lf 1008922871206674490) (lf 10671562903) (lf 10671562903)) (node (lf 125907840311429) (lf 738671708655091732) (lf 125907840311429) (lf 125907840311429)) (lf 1957999) (lf 1138740)) (node (node (lf 14966579355) (lf 9150566957436944203852) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 855771896036704288) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 10200875032))) (node (node (node (lf 13221601413) (lf 1117015860944044072) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 666607517547266056) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961242) (lf 1044931877553242160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227973)) (node (node (lf 5435957261) (lf 475188) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 8559955859918876213260) (lf 34638576050203) (lf 34638576050203)) (lf 125909316706469) (lf 3375485)) (node (node (lf 10330573015638421438472) (lf 981896874993221696) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933703852101) (lf 7674728321559367811092) (lf 48933703852101) (lf 48933703852101)) (lf 974931) (lf 139646432919563)) (node (node (lf 10805780625) (lf 119860995244116) (lf 10805780625) (lf 10805780625)) (node (lf 16040845519) (lf 7453277329477995986980) (lf 16040845519) (lf 16040845519)) (lf 3326223) (lf 83569997725720))) (node (node (node (lf 110511187435657) (lf 116553870164012) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600047) (lf 7231862342004387381256) (lf 7449600047) (lf 7449600047)) (lf 6241820749) (lf 3490133)) (node (node (lf 14027202705) (lf 1144026463994478644) (lf 14027202705) (lf 14027202705)) (node (lf 175926222913568) (lf 828755799320117260) (lf 175926222913568) (lf 175926222913568)) (lf 15504007335) (lf 83569997447179)) (node (node (lf 10404224882845061103626) (lf 8043699260418551283784) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15638012041) (lf 7674638250666331865110) (lf 15638012041) (lf 15638012041)) (lf 8523800679) (lf 112159515033676)) (node (node (lf 12013887651) (lf 9150593986731289870426) (lf 12013887651) (lf 12013887651)) (node (lf 8265082710607389065360) (lf 828755801064947750) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3244315) (lf 8486457120597125791768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495268392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 139653278580836) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 117112149942421) (lf 8191291208715307974694) (lf 117112149942421) (lf 117112149942421)) (lf 3326251)) (node (node (lf 13758472325) (lf 1008922871206674476) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681310224) (lf 1044936277747367944) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332689952801) (lf 3391845)) (node (node (lf 14295408787) (lf 139646433312820) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115943860034904068) (lf 675621313871790100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 136355080093896) (lf 123151745122315)) (node (node (lf 2080595991) (lf 1144024264971468872) (lf 2080595991) (lf 2080595991)) (node (lf 51132458688525) (lf 792718202718519322) (lf 51132458688525) (lf 51132458688525)) (lf 140203773386943) (lf 1138794))) (node (node (node (lf 4630585349) (lf 13422362664) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 5460866824533992112136) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 66526426865689) (lf 101166881636400) (lf 66526426865689) (lf 66526426865689)) (lf 3440955)) (node (node (lf 1695889) (lf 1144039658134208556) (lf 1695889) (lf 1695889)) (node (lf 12416606359) (lf 5903624713299868942348) (lf 12416606359) (lf 12416606359)) (lf 15369789603) (lf 3342703)) (node (node (lf 1253401) (lf 1008926169741606970) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 7674593213570546450452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13503584176538449985582) (lf 4295442443)) (node (node (lf 8191210140627843104918) (lf 123158993305676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6375989323) (lf 828753601907441700) (lf 6375989323) (lf 6375989323)) (lf 3293449) (lf 981868287690637336))) (node (node (node (lf 73735) (lf 15435874344) (lf 73735) (lf 73735)) (node (lf 11068532857727317475340) (lf 6493929528659879837704) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610245001371) (lf 104465953390654) (lf 122610245001371) (lf 122610245001371)) (lf 3162443)) (node (node (lf 3288604689) (lf 954873077803057204) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 6272586616372495335436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1044961022799544484) (lf 3473789)) (node (node (lf 101715094462601) (lf 1008926169741606976) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166948361) (lf 6272586621870053474326) (lf 48933166948361) (lf 48933166948361)) (lf 811059) (lf 524299)) (node (node (lf 1008894837821472912) (lf 123159530176596) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 101553310987325458780586000) (lf 8560081973902582349860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277077) (lf 7527172385566955733016))) (node (node (node (lf 109961364447364) (lf 125351036977196) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040468655) (lf 8781388844198808289288) (lf 16040468655) (lf 16040468655)) (lf 12913153249393756454942) (lf 3277145)) (node (node (lf 1812111379) (lf 14227767348) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 8560054939110678544396) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 9328492584)) (node (node (lf 10805797013) (lf 9371864833728054919240) (lf 10805797013) (lf 10805797013)) (node (lf 128107132035209) (lf 855766398478565398) (lf 128107132035209) (lf 128107132035209)) (lf 1693419988264583256) (lf 14227767307)) (node (node (lf 29140078338083) (lf 14630600794) (lf 29140078338083) (lf 29140078338083)) (node (lf 1008921229187940496) (lf 7674638259462424887334) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244321) (lf 8412724187497681911832)))) (node (node (node (node (lf 1597573) (lf 426024) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 139653412798566) (lf 126455515504802) (lf 126455515504802)) (node (lf 117112082825364) (lf 7010555475006696325162) (lf 117112082825364) (lf 117112082825364)) (lf 3211569)) (node (node (lf 647185) (lf 1117009263874179116) (lf 647185) (lf 647185)) (node (lf 11879694480) (lf 7674728314962298044424) (lf 11879694480) (lf 11879694480)) (lf 12986944727638820388896) (lf 3408231)) (node (node (lf 14295408773) (lf 136347495432250) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311491) (lf 7010483405318030360596) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133265261609002) (lf 139646432804875)) (node (node (lf 6375596055) (lf 8265096220299510841420) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082829) (lf 6125057710773940551712) (lf 114912724082829) (lf 114912724082829)) (lf 140203706269886) (lf 17046683659))) (node (node (node (lf 4630683653) (lf 13690830888) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 7674476113383164837896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426767385) (lf 7674701315354766327856) (lf 66526426767385) (lf 66526426767385)) (lf 3350935)) (node (node (lf 1433759) (lf 136347495776300) (lf 1433759) (lf 1433759)) (node (lf 12819259559) (lf 6493920523659648335884) (lf 12819259559) (lf 12819259559)) (lf 1876069) (lf 3408249)) (node (node (lf 18143619768329) (lf 125351439925306) (lf 18143619768329) (lf 18143619768329)) (node (lf 1646787) (lf 7010555462912068419604) (lf 1646787) (lf 1646787)) (lf 139654017630414) (lf 119852807700491)) (node (node (lf 53330676293657) (lf 126457528238156) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712335) (lf 8560036937906308562980) (lf 1712335) (lf 1712335)) (lf 3244301) (lf 1143997876691894296))) (node (node (node (lf 40134926082057) (lf 17046683688) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 7453178234893030866952) (lf 3288719399) (lf 3288719399)) (node (lf 122060489179290) (lf 127555697705048) (lf 122060489179290) (lf 122060489179290)) (lf 3178833)) (node (node (lf 10805715085) (lf 1117002666804314164) (lf 10805715085) (lf 10805715085)) (node (lf 69823216705567) (lf 8559982881516640485388) (lf 69823216705567) (lf 69823216705567)) (lf 61029942616103) (lf 3383707)) (node (node (lf 101715631349897) (lf 1117015860944044096) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729796874249) (lf 7010501420816051503126) (lf 57729796874249) (lf 57729796874249)) (lf 1728691) (lf 1008916277022687304)) (node (node (lf 2886000675) (lf 9371981933915436531796) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632368042000) (lf 7674701308757696561188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3277079) (lf 109961363914776))) (node (node (node (lf 221195) (lf 954873077803057196) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 7674593206973476683784) (lf 12819226791) (lf 12819226791)) (lf 17114603743) (lf 3490139)) (node (node (lf 12013707411) (lf 14630469684) (lf 12013707411) (lf 12013707411)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (lf 66527500738633) (lf 125353654517800)) (node (node (lf 1269909) (lf 116561655005256) (lf 1269909) (lf 1269909)) (node (lf 99739700883462732043010058) (lf 6272613645666841002010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712007864) (lf 1008926172627337306)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 882806693175001126) (lf 14295916739) (lf 14295916739)) (lf 3162407) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 1144037459111002208) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569923) (lf 1044936279760633894) (lf 14698569923) (lf 14698569923)) (lf 3326247)) (node (node (lf 1400971) (lf 1144024264971190316) (lf 1400971) (lf 1400971)) (node (lf 26941189365801) (lf 828759097586614280) (lf 26941189365801) (lf 26941189365801)) (lf 14967070879) (lf 3342687)) (node (node (lf 7748434236364146507923) (lf 1144037459110920244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 8560145011103226118156) (lf 46734412161093) (lf 46734412161093)) (lf 13282196222757367775272) (lf 3490021387)) (node (node (lf 1220749) (lf 1008916274808094792) (lf 1220749) (lf 1220749)) (node (lf 927853687049044106) (lf 7453232287984164061210) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007725) (lf 1026943869671735392))) (node (node (node (lf 1597587) (lf 475176) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 792721503602212896) (lf 57727649128487) (lf 57727649128487)) (node (lf 1826967) (lf 909820589123387434) (lf 1826967) (lf 1826967)) (lf 3375413)) (node (node (lf 385055) (lf 1035951066443415596) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 936823495189987336) (lf 1466531) (lf 1466531)) (lf 123709957996704) (lf 3457387)) (node (node (lf 1252013892092182534) (lf 1008918473160097850) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 125907571875973) (lf 6493992585651732906004) (lf 125907571875973) (lf 125907571875973)) (lf 7315693645) (lf 125353654517812)) (node (node (lf 14966595743) (lf 8486484170782192386124) (lf 14966595743) (lf 14966595743)) (node (lf 114362968260748) (lf 7674593220167616217120) (lf 114362968260748) (lf 114362968260748)) (lf 3350935) (lf 1008889885857480728))) (node (node (node (lf 13221568645) (lf 14630469672) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 6493920521460625080328) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133398212635) (lf 882802289893998640) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 1140957193) (lf 116553870164020) (lf 1140957193) (lf 1140957193)) (node (lf 104465551376534) (lf 7674512144379207122956) (lf 104465551376534) (lf 104465551376534)) (lf 107598678076771388835266596) (lf 3539321)) (node (node (lf 48929945329673) (lf 16643981370) (lf 48929945329673) (lf 48929945329673)) (node (lf 1892559) (lf 7231979442191768993812) (lf 1892559) (lf 1892559)) (lf 1144045712428351662) (lf 475147)) (node (node (lf 10805829785) (lf 139651667968076) (lf 10805829785) (lf 10805829785)) (node (lf 16040714443) (lf 828759099465662500) (lf 16040714443) (lf 16040714443)) (lf 3244303) (lf 10200973336))) (node (node (node (lf 79791760605869320014209030) (lf 426028) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 6125057697579801018376) (lf 7449468971) (lf 7449468971)) (node (lf 6241869901) (lf 936853182003937342) (lf 6241869901) (lf 6241869901)) (lf 3342673)) (node (node (lf 14026940553) (lf 112157300195380) (lf 14026940553) (lf 14026940553)) (node (lf 35738356162593) (lf 738667310608580620) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777063) (lf 981868290979348504)) (node (node (lf 828750302635262088) (lf 16643981376) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13490495625) (lf 7453250300183650320406) (lf 13490495625) (lf 13490495625)) (lf 958517) (lf 981896878281670732)) (node (node (lf 11476983971) (lf 8486511200076538052698) (lf 11476983971) (lf 11476983971)) (node (lf 123709085556881) (lf 8191291207615796346916) (lf 123709085556881) (lf 123709085556881)) (lf 3490073) (lf 9371864807339775852568)))) (node (node (node (node (lf 286739) (lf 125351036813352) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 9371981942711529554020) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933972254741) (lf 7674728331454972461094) (lf 48933972254741) (lf 48933972254741)) (lf 3522857)) (node (node (lf 9887797105876965343236) (lf 13690830892) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 8560081958509419560968) (lf 35737416605713) (lf 35737416605713)) (lf 1843297) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 15435874356) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 6124994653782087483412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136904835899593) (lf 109960491499564)) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921925) (lf 765696604954247194) (lf 44535388921925) (lf 44535388921925)) (lf 69826438225983) (lf 15436177510))) (node (node (node (lf 872488965) (lf 954873077803057192) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 91267720216614) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287332377) (lf 855785096081817648) (lf 53332287332377) (lf 53332287332377)) (lf 3522869)) (node (node (lf 1187979) (lf 1035953265466703916) (lf 1187979) (lf 1187979)) (node (lf 1387172460461588500) (lf 8781695088973470040072) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 7181475939) (lf 3260783)) (node (node (lf 1253527) (lf 116555346772026) (lf 1253527) (lf 1253527)) (node (lf 125908377182341) (lf 6494001592850987663380) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 136348770959412)) (node (node (lf 12819095703) (lf 9371927886321861476428) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 936836689329520672) (lf 5436465227) (lf 5436465227)) (lf 3211529) (lf 83566373732376))) (node (node (node (lf 11074183301) (lf 15301640232) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 5903633718300100444168) (lf 59926672416781) (lf 59926672416781)) (node (lf 104576584816600607743361050) (lf 1071953475720118320) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260741)) (node (node (lf 2214731785) (lf 125351036977204) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 8781316788803793485836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 128108474179749) (lf 3391869)) (node (node (lf 88520954929301) (lf 1008918473160097856) (lf 88520954929301) (lf 88520954929301)) (node (lf 57729796874309) (lf 7674755343157132083220) (lf 57729796874309) (lf 57729796874309)) (lf 974899) (lf 109955995140103)) (node (node (lf 15100813465) (lf 9371927890719907987540) (lf 15100813465) (lf 15100813465)) (node (lf 1712209) (lf 7674638258362913259556) (lf 1712209) (lf 1712209)) (lf 3178773) (lf 10201022488))) (node (node (node (lf 83572548509828) (lf 125351036928044) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879702699) (lf 7674584199774221926408) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3539285)) (node (node (lf 7674638256168252833928) (lf 1008922871206674484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1597507) (lf 7010528436916257636364) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 83572212711448)) (node (node (lf 10404368998033136959498) (lf 8265060189303468556360) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 128107132035269) (lf 792716003695263766) (lf 128107132035269) (lf 128107132035269)) (lf 2039929) (lf 13691347020)) (node (node (lf 15235113123) (lf 9371954915616207143002) (lf 15235113123) (lf 15235113123)) (node (lf 941365585509941392) (lf 7453250308979743342630) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277083) (lf 116558433779736)))) (node (node (node (node (lf 1138821) (lf 139646432804904) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 15435907174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295908548) (lf 8560226090190170095654) (lf 14295908548) (lf 14295908548)) (lf 3391789)) (node (node (lf 918813498284261508) (lf 1035944469373550636) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450158) (lf 1071957875511640072) (lf 1450158) (lf 1450158)) (lf 53332287299617) (lf 3424613)) (node (node (lf 10268876933) (lf 16643981364) (lf 10268876933) (lf 10268876933)) (node (lf 117111478853827) (lf 6493947549655459119124) (lf 117111478853827) (lf 117111478853827)) (lf 136355080077512) (lf 125353654517804)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (node (lf 59928551710733) (lf 1044936278955327514) (lf 59928551710733) (lf 59928551710733)) (lf 17114710238) (lf 136348770959466))) (node (node (node (lf 1409392645) (lf 1117002666804314152) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503907) (lf 828739306377019400) (lf 25841543503907) (lf 25841543503907)) (node (lf 66526963769417) (lf 1044936280431722544) (lf 66526963769417) (lf 66526963769417)) (lf 3162431)) (node (node (lf 1302667) (lf 15435874348) (lf 1302667) (lf 1302667)) (node (lf 12819308711) (lf 6051198665889813790732) (lf 12819308711) (lf 12819308711)) (lf 15504007363) (lf 3482023)) (node (node (lf 18143619768341) (lf 14630469690) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670170696942895236) (lf 747678907909849108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538181550126) (lf 109955995090955)) (node (node (lf 1318945) (lf 9150593979034708475980) (lf 1318945) (lf 1318945)) (node (lf 7449731147) (lf 7010510435711887654948) (lf 7449731147) (lf 7449731147)) (lf 3326217) (lf 1008889885857513496))) (node (node (node (lf 188423) (lf 1144040757645852712) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 7231799291609604079624) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410684874907) (lf 999903583229689918) (lf 120410684874907) (lf 120410684874907)) (lf 3195211)) (node (node (lf 5436088337) (lf 1008916274136809524) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 7010456379322219577356) (lf 1564735) (lf 1564735)) (lf 125909249589412) (lf 3506557)) (node (node (lf 88520954912905) (lf 14630469696) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259970569) (lf 7453178242589612261398) (lf 57729259970569) (lf 57729259970569)) (lf 679987) (lf 918844280247222279)) (node (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (node (lf 12396576851988690042896) (lf 8781442902787499622436) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162391) (lf 7822320290746845429784))) (node (node (node (lf 109961364504713) (lf 524332) (lf 109961364504713) (lf 109961364504713)) (node (lf 11745452199) (lf 6494001586253917896712) (lf 11745452199) (lf 11745452199)) (lf 12913288357932668928030) (lf 3342681)) (node (node (lf 1812127763) (lf 1117009263874179124) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 7010555458514021908492) (lf 14161584323) (lf 14161584323)) (lf 57731273498665) (lf 9328558120)) (node (node (lf 10805797005) (lf 8265096218100487585864) (lf 10805797005) (lf 10805797005)) (node (lf 1044949476249731208) (lf 8560145016600784257046) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1693419988130267224) (lf 14228217940)) (node (node (lf 29140078370853) (lf 1144034160576118874) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107603027) (lf 792724799788285990) (lf 6107603027) (lf 6107603027)) (lf 3277089) (lf 8486511163792654336024)))) (node (node (node (node (lf 1204363) (lf 136347495333928) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 16643981418) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295793812) (lf 792726998811541546) (lf 14295793812) (lf 14295793812)) (lf 3244337)) (node (node (lf 253963) (lf 1144030862041055276) (lf 253963) (lf 253963)) (node (lf 1450128) (lf 882780299661443080) (lf 1450128) (lf 1450128)) (lf 123710025113761) (lf 3342697)) (node (node (lf 954846693886673028) (lf 954873077803057210) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182403) (lf 7231844334202947633172) (lf 125908377182403) (lf 125908377182403)) (lf 109412288167125515646877738) (lf 9328607284)) (node (node (lf 6375858207) (lf 954875278302806092) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 6493992592248802672672) (lf 112713566560397) (lf 112713566560397)) (lf 3187075) (lf 83565836828696))) (node (node (node (lf 4630814725) (lf 1117004865827602472) (lf 4630814725) (lf 4630814725)) (node (lf 95668988559498) (lf 5534689829625983565832) (lf 95668988559498) (lf 95668988559498)) (node (lf 12691792317210304249880) (lf 855780692129726512) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3408193)) (node (node (lf 1695903) (lf 139646433312812) (lf 1695903) (lf 1695903)) (node (lf 12819259543) (lf 828743704692031500) (lf 12819259543) (lf 12819259543)) (lf 57731139018789) (lf 3424633)) (node (node (lf 48930482233367) (lf 15435874362) (lf 48930482233367) (lf 48930482233367)) (node (lf 1695945) (lf 7674638249566820237332) (lf 1695945) (lf 1695945)) (lf 139654017630382) (lf 119856096297018)) (node (node (lf 10625612834976808763408) (lf 9371981929517390020684) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14966989007) (lf 828755800930730020) (lf 14966989007) (lf 14966989007)) (lf 3260685) (lf 900803493190074392))) (node (node (node (lf 79790579942186610048679940) (lf 4295393324) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 6051252706886319079432) (lf 4228259887) (lf 4228259887)) (node (lf 120410617757850) (lf 130854232637528) (lf 120410617757850) (lf 120410617757850)) (lf 3211601)) (node (node (lf 11879456909) (lf 1144024264971190324) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719620923834398) (lf 8781343810401557757964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 13208400242012188368994) (lf 3539327)) (node (node (lf 720660063086346376) (lf 15301640256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57730333745161) (lf 7674584207470803320854) (lf 57730333745161) (lf 57730333745161)) (lf 15168323762) (lf 1026930675532202056)) (node (node (lf 11208532131) (lf 14227947604) (lf 11208532131) (lf 11208532131)) (node (lf 123709085573325) (lf 855774095059959844) (lf 123709085573325) (lf 123709085573325)) (lf 3293463) (lf 9150485864056349065240))) (node (node (node (lf 352267) (lf 981894675969933356) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 747672310840082440) (lf 16040452263) (lf 16040452263)) (lf 15101321375) (lf 3162463)) (node (node (lf 14161191059) (lf 1026943867054456884) (lf 14161191059) (lf 14161191059)) (node (lf 1859779) (lf 855785093665898508) (lf 1859779) (lf 1859779)) (lf 66527500738601) (lf 327687)) (node (node (lf 1269901) (lf 9150539933640156676168) (lf 1269901) (lf 1269901)) (node (lf 99740291179273090748661770) (lf 7453205266386399789082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1040507) (lf 1035947770391609434)) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295916691) (lf 909828290939273254) (lf 14295916691) (lf 14295916691)) (lf 3211559) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 3892674600) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 136354475212896) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569875) (lf 1071957877524906022) (lf 14698569875) (lf 14698569875)) (lf 3408169)) (node (node (lf 1663115) (lf 954875276826345516) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 7231916385199915925512) (lf 35737416622125) (lf 35737416622125)) (lf 17114587343) (lf 3408225)) (node (node (lf 1220629) (lf 15301640244) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 936825694213242892) (lf 55530505183301) (lf 55530505183301)) (lf 136904835916005) (lf 9328558124)) (node (node (lf 87971266199692) (lf 123158724870216) (lf 87971266199692) (lf 87971266199692)) (node (lf 981897982156300426) (lf 6494019610548032061466) (lf 981897982156300426) (lf 981897982156300426)) (lf 893021) (lf 15301959780))) (node (node (node (lf 1597603) (lf 136347495383080) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 792723702625468452) (lf 57727112241161) (lf 57727112241161)) (node (lf 14899888278) (lf 8560199070791429079082) (lf 14899888278) (lf 14899888278)) (lf 3391797)) (node (node (lf 647199) (lf 123152416636972) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 8560226073697495678984) (lf 1466515) (lf 1466515)) (lf 15101198496) (lf 3506539)) (node (node (lf 1252017190694215686) (lf 1035940071326974010) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 125908377247941) (lf 7010501419716539875348) (lf 125908377247941) (lf 125908377247941)) (lf 7315693613) (lf 126453166161972)) (node (node (lf 10671579287) (lf 981896876067078220) (lf 10671579287) (lf 10671579287)) (node (lf 112713499443340) (lf 7010555469509138186272) (lf 112713499443340) (lf 112713499443340)) (lf 3449251) (lf 1026904284635398168))) (node (node (node (lf 10000375941) (lf 1026943867054456872) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 7231790284410349322248) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 936845485422542896) (lf 52232909840411) (lf 52232909840411)) (lf 3178821)) (node (node (lf 2214731789) (lf 119852807700532) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 666609716570521612) (lf 16711622809) (lf 16711622809)) (lf 107598678076773038304034852) (lf 3187075)) (node (node (lf 48930482233353) (lf 17046683706) (lf 48930482233353) (lf 48930482233353)) (node (lf 126457663258818) (lf 855765298966937620) (lf 126457663258818) (lf 126457663258818)) (lf 1007735) (lf 1138746)) (node (node (lf 15100813471) (lf 8265123246295321624660) (lf 15100813471) (lf 15100813471)) (node (lf 1827023) (lf 7010555471708161441828) (lf 1827023) (lf 1827023)) (lf 3260687) (lf 954846689523875864))) (node (node (node (lf 110510650499205) (lf 136347495333932) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 6493992579054663139336) (lf 4228243495) (lf 4228243495)) (node (lf 6510321749) (lf 1044939574134636606) (lf 6510321749) (lf 6510321749)) (lf 3391829)) (node (node (lf 11879587985) (lf 13690830900) (lf 11879587985) (lf 11879587985)) (node (lf 175926223028272) (lf 8560027917512914272268) (lf 175926223028272) (lf 175926223028272)) (lf 15638257831) (lf 1008889888743620632)) (node (node (lf 1269787) (lf 17046683712) (lf 1269787) (lf 1269787)) (node (lf 15638077641) (lf 7010555464011580047382) (lf 15638077641) (lf 15638077641)) (lf 8523817079) (lf 1008918476045942860)) (node (node (lf 12013854883) (lf 1008926170412744794) (lf 12013854883) (lf 12013854883)) (node (lf 123709085524113) (lf 8560226089090658467876) (lf 123709085524113) (lf 123709085524113)) (lf 3162395) (lf 8265096191712208519192)))) (node (node (node (node (lf 548883) (lf 7113900072) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 15301689444) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 102762974726248130400632900) (lf 882796792335859750) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162411)) (node (node (lf 81000834017446539126980612) (lf 1117004865827602476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 8781442887394336833544) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332690018385) (lf 3539297)) (node (node (lf 10268876947) (lf 1144040757645852724) (lf 10268876947) (lf 10268876947)) (node (lf 97926681079912863791333380) (lf 6493929535256949604372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355080093924) (lf 112159514787884)) (node (node (lf 4228128799) (lf 9371981927318366765128) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921869) (lf 7010555466210603302938) (lf 44535388921869) (lf 44535388921869)) (lf 14093884496544902529086) (lf 1144040758518464614))) (node (node (node (lf 1409359877) (lf 1008916274136809512) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 101166881873968) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526426865737) (lf 882806693846089776) (lf 66526426865737) (lf 66526426865737)) (lf 3359035)) (node (node (lf 1302673) (lf 15301640236) (lf 1302673) (lf 1302673)) (node (lf 12819308723) (lf 5534689831825006821388) (lf 12819308723) (lf 12819308723)) (lf 15504023779) (lf 3285391)) (node (node (lf 1237139) (lf 14227767354) (lf 1237139) (lf 1237139)) (node (lf 8412670172896167502018) (lf 828753600833699860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503584176538450182190) (lf 139646432870411)) (node (node (lf 14966579351) (lf 8486511192379956658252) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 1044923081460219936) (lf 6376005711) (lf 6376005711)) (lf 3227913) (lf 83567179038744))) (node (node (node (lf 13221666949) (lf 1117018059967332392) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 6051207670890045292552) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610245066955) (lf 8781695110963702595632) (lf 122610245066955) (lf 122610245066955)) (lf 3342661)) (node (node (lf 3288473609) (lf 524340) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 6272568601973985820684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 127558718603460) (lf 3416479)) (node (node (lf 84122774184073) (lf 1117004865827602496) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120437257) (lf 936830092259754004) (lf 44535120437257) (lf 44535120437257)) (lf 1007699) (lf 123151745286151)) (node (node (lf 15100813457) (lf 8486511196778003169364) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412365) (lf 792723700276658212) (lf 53331750412365) (lf 53331750412365)) (lf 3195157) (lf 1116976278525132824))) (node (node (node (lf 900803498022609028) (lf 7114014764) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702695) (lf 738665111585325064) (lf 11879702695) (lf 11879702695)) (lf 69825498701915) (lf 3178841)) (node (node (lf 1204243) (lf 1026937269984591924) (lf 1204243) (lf 1204243)) (node (lf 5033730115) (lf 7453250294686092181516) (lf 5033730115) (lf 5033730115)) (lf 1071984270166999206) (lf 10200743947)) (node (node (lf 14698111123) (lf 8412634141893413404744) (lf 14698111123) (lf 14698111123)) (node (lf 114912455598217) (lf 855785094336987158) (lf 114912455598217) (lf 114912455598217)) (lf 13872496543863466164312) (lf 1117004867103031372)) (node (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1008921229322190992) (lf 828759099599880230) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178785) (lf 9150539907251877609496)))) (node (node (node (node (lf 1204357) (lf 4295393320) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1144040757645885542) (lf 15503515811) (lf 15503515811)) (node (lf 14295908500) (lf 1044926379995103270) (lf 14295908500) (lf 14295908500)) (lf 3457325)) (node (node (lf 253969) (lf 116555346772012) (lf 253969) (lf 253969)) (node (lf 11879694480) (lf 7231979435594699227144) (lf 11879694480) (lf 11879694480)) (lf 12986944728738600517712) (lf 3457381)) (node (node (lf 14295441557) (lf 17046683700) (lf 14295441557) (lf 14295441557)) (node (lf 125907571876035) (lf 7453178241490100633620) (lf 125907571876035) (lf 125907571876035)) (lf 61030211084331) (lf 360459)) (node (node (lf 6375596059) (lf 139651399532616) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 909811793030365210) (lf 44535388872717) (lf 44535388872717)) (lf 17114710206) (lf 16643981323))) (node (node (node (lf 2483134469) (lf 981896874993221672) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 7231754255613330292744) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287234073) (lf 7231979457584931782704) (lf 53332287234073) (lf 53332287234073)) (lf 3244351)) (node (node (lf 1433739) (lf 1144040757645852716) (lf 1433739) (lf 1433739)) (node (lf 12819308695) (lf 6124985642184786214924) (lf 12819308695) (lf 12819308695)) (lf 15504007331) (lf 3252619)) (node (node (lf 13745439023113) (lf 15033172026) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 828755799856988180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773452495) (lf 112159514787898)) (node (node (lf 35736342749209) (lf 9371954907919625748556) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449862223) (lf 7674593222366639472676) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 1026904284635430936))) (node (node (node (lf 319495) (lf 868392) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 675614716802023432) (lf 1433647) (lf 1433647)) (node (lf 122060489244874) (lf 1044942878038360132) (lf 122060489244874) (lf 122060489244874)) (lf 3244363)) (node (node (lf 5436219409) (lf 1035937872303685684) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956091) (lf 7453178237092054122508) (lf 69823350956091) (lf 69823350956091)) (lf 127558718357668) (lf 3539325)) (node (node (lf 101715631349909) (lf 1117012562409111616) (lf 101715631349909) (lf 101715631349909)) (node (lf 57730333810761) (lf 7674566193072293806102) (lf 57730333810761) (lf 57730333810761)) (lf 1859795) (lf 954873077803057159)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632502292496) (lf 101166076330020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543) (lf 8265042148516679974936))) (node (node (node (lf 1138699) (lf 136347495432236) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 828753600028393480) (lf 12819226795) (lf 12819226795)) (lf 15101321435) (lf 3359067)) (node (node (lf 10134659219) (lf 1144030862041055284) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 7231916387398939181068) (lf 15235326147) (lf 15235326147)) (lf 66527500755017) (lf 4295294987)) (node (node (lf 1319067) (lf 8412670170690432434248) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 936831191771381782) (lf 1663051) (lf 1663051)) (lf 2040040) (lf 1117009265149542484)) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (node (lf 1745107) (lf 8560081975002093977638) (lf 1745107) (lf 1745107)) (lf 3326241) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 139646432870440) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 17046683754) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827027) (lf 8560081977201117233194) (lf 1827027) (lf 1827027)) (lf 3260721)) (node (node (lf 385035) (lf 1008926169741606956) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 8191237149027105013768) (lf 1466419) (lf 1466419)) (lf 15101313232) (lf 3359083)) (node (node (lf 1237015) (lf 1008916274136809530) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 7674566191972782178324) (lf 117111747322053) (lf 117111747322053)) (lf 7315742821) (lf 4295393291)) (node (node (lf 10805829787) (lf 116561923440716) (lf 10805829787) (lf 10805829787)) (node (lf 114912724033677) (lf 7674584212968361459744) (lf 114912724033677) (lf 114912724033677)) (lf 3252619) (lf 83566373699608))) (node (node (node (lf 9463472261) (lf 14227767336) (lf 9463472261) (lf 9463472261)) (node (lf 95668988559498) (lf 5903624711100845686792) (lf 95668988559498) (lf 95668988559498)) (node (lf 12691900403601361141784) (lf 8191210149419573297200) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3440961)) (node (node (lf 1695919) (lf 16643981356) (lf 1695919) (lf 1695919)) (node (lf 104465954128038) (lf 7010429357724455305228) (lf 104465954128038) (lf 104465954128038)) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 48929945346057) (lf 868410) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503843529) (lf 792714904183635988) (lf 15503843529) (lf 15503843529)) (lf 131407076245678) (lf 125353654517818)) (node (node (lf 10625756950164884619280) (lf 13691076684) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16040730831) (lf 7010528450110397169700) (lf 16040730831) (lf 16040730831)) (lf 3326221) (lf 954846689523826712))) (node (node (node (lf 79791760533807327459983364) (lf 112155286732844) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 6125039683181291503624) (lf 7449485359) (lf 7449485359)) (node (lf 999919527894007962) (lf 1044957171689521246) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244369)) (node (node (lf 14026940557) (lf 954875276826345524) (lf 14026940557) (lf 14026940557)) (node (lf 17114325167) (lf 6051252709085342334988) (lf 17114325167) (lf 17114325167)) (lf 15638257891) (lf 83565836697611)) (node (node (lf 828750302635278484) (lf 15435874368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 99135754527527676485861384) (lf 828753600967917590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 991349) (lf 13422911560)) (node (node (lf 11476967587) (lf 1144030862041235540) (lf 11476967587) (lf 11476967587)) (node (lf 123709085573321) (lf 8560145024297365651492) (lf 123709085573321) (lf 123709085573321)) (lf 3326231) (lf 7822338305145354944536))) (node (node (node (lf 614411) (lf 1008916274136809516) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 8560036922513145774088) (lf 16040583343) (lf 16040583343)) (lf 140202833862863) (lf 3211615)) (node (node (lf 10403111059) (lf 1035951066443415604) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 936849886958714892) (lf 14161633475) (lf 14161633475)) (lf 57731139051561) (lf 327691)) (node (node (lf 10805747853) (lf 981894677043822664) (lf 10805747853) (lf 10805747853)) (node (lf 99740291233317385855918090) (lf 6493992588950267789338) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1007723) (lf 119856096428122)) (node (node (lf 11074289796) (lf 9371981940512506298464) (lf 11074289796) (lf 11074289796)) (node (lf 1794259) (lf 936849888703545382) (lf 1794259) (lf 1794259)) (lf 3227943) (lf 9371981900930087698456))))))
set_option maxRecDepth 524288 in
private def p25148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2560408094870b021c1c2423f810a08fa120c0850481090e0428242992b010c64a4d2d81ca34b20a8c03f02a136c603d8db49b2b12541ac8d949acb18ac30bc6b50c2d0a3e12e80d305ca0a3a697c19500ae359231ccd2f0d0618e232cc63b0cb132fe0218cbe9a7b01046d845e78d8e179a68bc0790192092c01b808a8b83034c03f8d3d092a345c2e0412181e204d40904d5d81c635726ddc0dd0535171e0d080c0815702ac2e386af0d0211ca63cc08518f132060228c809b73010c0384db78b8e02aa69ec3ad1a79327e0218c9e9b6b03cc0b54d0381d6340a6d9c0eb1b3d36c60a7806c9a9300fc6a44daf84e60a6a2e9c6af0ba5343602980ab00a634326d6c2e5037936ae13f8d4a9b530f240604da787160fb267bc26119ed36960a381be8cab1b2432a4da3810a09b40604387810e0e1a6d0c0530156170436385ab00c2001467c4d9f877a03022eacd170ba90e2604383889b3b196c1ec4d9b90a6215c296885a9b3309bc0604d97869e0f4a6cac0651b27350c0e14d91810e0ee407580c09b1f00b40474d8d891a11d22e4c0ab0b921a0c35885349b1702cc14d45c58b8a02aa6c4c65b07a9150613f85409b0f09e42a045c58b8a16bc03045cb8b9602aa091c0530276048a1c0c519070136162498d6c9b0716bc32f4d0b8276342a6c0c5c1015533e667c82109aff014c10f803100b935f62d7861c8b3b014c02f859d0b5535ee09d80cd0446096c3014d7980a600cc1aa805e9aef0b941494d0789260f62301c0531a5e1a0c301820f001a00146834d2f80a616cc2ee8d2e9aeb014c09d81269a2702ac68981c29ae702bc05d829a9ae317642f5423d810a08f2325c6b70c9535be02481df03fd170e2e180aa991f02ac64783d29adb02ac1ec8c8f991e17026b5c157059135a602980c50116017c6b3c5af0b75359607a81209aab157c6aa460985160baa2d3c5a70c11358e16b82e68c631b3c3184d0b80a603340c68d0a9ac317642f94d5f8cca18ec2df4d5d84de0a6a6adc6bd0c7d16962d286649ab315c46abc5890d761b3c3664d0b837a342c2f9460b8d6a182a2b9c55f07ea10cc23185728b5316a43354d558ace15c235ec6bf0d79354e2e480aa8ccf1b3c3334d518aca0a841554d4f85420aa26a6c4f318ed1b6636d86d90b21173e2e786c90b590546070815100d9352e1df80c08c1f1b1c3074d4981b201b26a3c3691a8b00fc67445ff8d6e17fa6a1c5f30b5f1adc2d74d4180aa048a69fc13b0379188602a86209a7b035c055462f8db618ba30dc565055233742b846118c22186c1484cb7808232da2dcc6c90b71167e05585c50b3e17fc1094d3b8d92184269bc0571a6d169605585a50b9534e62e280aa9a6f076c1084d358a5a2002699c8571a6308dc4124d2f80ba000c0904d2d8086327230dc6c90c3534ae020806c9a53021c1dc80c09a4f349c05545d98d6e1762693c5d90d6e1712310c0ab0b8a167c2ec81288b47168c3104d258d8e1752691c1f910c9344602a8d109a430174679c0ab19e616aa2f6c6af0bd9347e1b580709a070eec0604cfd80ae33f405545fb9a0617ea68ec1930241346e13d82c28b3b16742ea81229a331b1c2fd45e98d9217a268bc59d1a2b17bc0df4cfd99fa1722689ccf30bdd344607a8d0f815634362e28d0b8b3e17640914d0982b201b22edc5db0d5e1802683c12100ba34162ea8d038d8e16aa680c5f119ff1b242e74209810a0822652c087194933f61078cfb8b46180a350c6cf0d4133e630180ab0b461722104c277048108061008019041105c6041817099ef076c107417181fe05c267ac0ab0c3233ce36385c099e309ec677c1dd043533b62b3858f18da15ba675c01b004e07fa642c045190933a606c80708d971b2c2c44ce7810605c2637c56718dd33961a383c7084d338e05e82e299c30c7c20a4ccd999a18ba0f3c1e703d21572361c50b0aed15ce208866b0ae616a62d486c299bf02441d445918ace1642663ccc70c5d337635d86278d9e189a66dcca7005133660dd82e899af125c66ac6670d9e1a1a669c3f719a3045c20b45918afa16422d3c5a70c7d333e36c8ccd8db61892654c2ab0c53162465486289997157c2b946698d7e19a22f2c5a90bc9332602682028cef1b6c33b4cc78db61ae2662c6bf0c51330e011802509710fce13a823e87d30fa405983f2998302140ef8277047d08f60ef823c997f038c0364cbd85f2322a65dc08707820be41c44cb9852217ec36386188c6b1b1c31a4cb781c205540374cb58d5e176a659c3471963137c2ae4caf817200a2656c561098e32ae2c4869519531afc3684ca783c2078c2ae4ca587860e22651c3cb018132862ab8426993f03840ad806c8cfb1b1c33e4c9d86e601c264dc49d19330ef41f84c978af2145264ac0e300e1324e1b880709923039c14d4c8f8d8e196a646c2730a85322e04383c1070531fe04382f318fd32261dd8361190f0bc41a34c7d877631f2642c0e506de01c2641c3bb06d20d1a640c0e506de01ba63fc39907720e0a63ec36907e131ee2c482e70d9a1b3c31e444988ca16041bc85210892162433b86db0d9531e613c824098ef157c2b884c118eb1aec349c6cf0d2531ce12885890c2e1ad43694c7187be0f9c0604c6f8ae2163c636c6b918d71b6c36c43fd87f60ff40144c698a46215a2b7c55f0add) (q (ReplayFast.packedGroup 6 0x3b2a766c4690b4119b620882ab0c5a19b2765c3f908b93b2600a8ec7803e07fa762c02d00b93b0e257855c9d83021c04183ff0906117a75fc5830d513af63c985230e311e1e3c3851f0f253aee23d84a09d730fc41d24eb7854232a275ac08701060ffc22e4eb3805a017c6b386b28b5316a42084eb1816e02b414b46698cd21682335c66b081d3abe13a81e5043535a66b48d789d5b09bc6774eab80960252127c5650c4e1aa412782ac8c5f148c11b86cb059b18bc16641ed83d607b42ae4d5380fa09646a94e1185e23842754ce4b07113a9e1178c049d4b099c0ce8d389d4704fc0934ea1891e11d274fc0e71d3b068c0604e9b81ce06940604e9987760fb274bc26d0479372e614826d188d1b660708dca8d731b6435c4c7598ea15c2262c4ad09893a561c7838d15813a4e563813f155d3a461e485949d1f03a406d8ac49d1b14643084e8b805a0e3c0464e89888e0dea743c04d02393a1628c837c9baf00ec6eb4e838a3214ca740c08504ee030273fc40d0879173e1a9840d0b9e017a73ec0f101ea2ac22e7c5cf021939ee0808ce69a1f01546874e7980a213341024e7780a200a211cc25903b2091411c4e75817e02cc10d801900e10ce61e083389a4f063469381269ce7037404a4295853a02c414a4e71998a18fa737c915103613f44834e6d895613022b9c5670ae539ae1fc841486730be41a3432f865e006c19c4e6981be0252369c04b073a0bcc198466b8cd61b4a733c46f08c21262732c3f9082d38fe28f8e3e9cc70fe420d4e6185ae0b4272fc3231cbb0fdc20c46a58da21a9428e4e5b87ee105a72cc32709a918ce3198cc51aa1395e09682c09cab04b42134e53896600a233cc07b00fe11341fa86790cd319a42084e518ace332a727c27705c5393625984b10051392e1ff8458889b118c2264e499ab60ba20e7c1cf038e0302723c5890a8e332a722cd570add390e15082d29c7f01fc03e8e3e9c83355c6654e3f895a1472226c3f5089938f603f83b50d1938ee04080db018138e600b81fe9c6f06940748d9e9c6b00cc067822f06aa0182719c273077e14fa718c3ff08ad38be0718c93808a324a716c1991a8138ae1ff847708ad38a60658039072e023a308c2450c21389e0d181d29c4b13a42ae4e2388f6127a710c2b31c3f0bf470ec2fb0ab9386e2fd82109c3334bc2ed820e9c2f0eec1a34e1587ee10526bfc1d71b9e35fa709c0eb053538461b183469c1f0ebc3464e0d88f61662705c02d069e0e5c704c05f1c0f359c0464e0581c634260208d0899fb09840ed807d19f9380e2ec81269c0311842d04dff84e232426fec2651a7105ae16582630bce183c0b5800d047505ae165819502d536ce13881b11b6537ee0d88ca299c30fdc6704dab835a36aa6fcc4d9068d37de0df808d0b7217c26fac2f5066937ce15e855c9be3096c26d8530994709fc6514def8ba216ea6f6c5db042537ae15082cc9bd30e5c0464c9d81ca32726f3c0270409379668c8cf69bc712540df4de187760faa6efc5d91a3937761ac80649bb712440df8d619ac235026ecc25b09b632e41084d158d1a34526c4c68d1b11375e206810c9ae335046b8816c840f329c1034dd58bf633da6e9c5af00c137461e48c869b03033c1ac8d809b9f16ac6e6cd19041d372e021806c9b5309fc6d44dc986d236e26e3c2f106c60cd26e2ccab0989370e6928d1c9b8303f42ae4dbf81be0e7c04a4dbd85e20cd26dac5d91a81184612c81d90c2208e217ac2f705ea15726cbc1970d19365602e8d8f9a0a34726c0c3b107a935ee23d85949aef01746b4c5ab1a4a35020aac0e102aa34aa683c6d30d16125a67cc601196a04a2676c5ff19ed31be09d8d1c8db7176409446d781ea04a236ac0531b291b3e02b8cf88b3f015c2cf46cd81a2365a364c3af1a0d1b1e12e8d76870301fc1c046bf80f235a235bc57d18dd04860c681208247063409146b5831a35ea359c0791b1d1ac602681fe8d5f15f4676406180a6018202ec05300b9018e029806280bf014c02f406580a6019228ec57f0a39146e2bf851a8987158426144c58ac213120b5c07b02d5083e02b820e811f01e4047423980fa08e20b6c07b02d9022e03c808a86fb01fc1be421580ae0852108c0570421084e02b821282530154094412580aa0492093c055024d0dee03f837a86ff01fc1bf408d80f20232155c56505550ab62b282ac8823158c20842a98aca0aa211dc07d047515c62af8570859b160c166444d8b021132225c58108950b4e2c182d285a3160c16842cf8b060b3a2bac55f0ae9103e2b1840e8b1f15f42c744c78ac2131a25fc561097d13062b084c08bc71afc2f146958d7e1a52354c6cf0d99185636786148ce31adc33845f98d6e17e22e8c6b70ba11a363638d808ca71b1c35446458d8e194a321c6450c8518b6322862c8c1b1914306468b8d1a1a2a33dc68d0cf519ae346866a8d4b1ad435246978d6a1a5a34fc6db0d3d18ee31d86b28d3b18ec34e46858c761a1233ac63b0ce9199631d86648c9f18ec32746838d061ac2340c6af0d0119ce35786728beb1abc2fa46498d9219222c4c6d70b111b4e36a85888d9b1b342c446d18da616222d0c6d10b11004e2d0801299ef015c67b4d1d81ea015468e4db1831636c26a7c5651a9d0fce04283f298fb039463e4c9b81d2326a1c1c0870705) (ReplayFast.packedGroup 6 0x217e291852110bd3ef62158ef99df23ef22fcc5250bf13fae2b28e409fd30be41e083849fcf32ac2604fdd816202cc7ee498387120ee41d447f39fce260c21d87f29fcf10d421c87d89fcb00941c44f479e8e135a7f1c1a905c53f8607280709fbf009400d811c8803100401441c5838a030275bc301071137ae2c185651d6d331e16b8d55198e37aa66ecd5119ba35527eec23f004e0e227edc42b085e26127ecc42b085e261a667cccf0b1d3ba61908ee89f7b332c35d86270cce3ef27ebc0e907e13cfe79f85749f7f15f47df4f4b8d52168435d8cc51e9615c27eac3c51dcb3b941c44fd38a5a27627e8cf430d753f3e201855c8d5f14b43574fcd8aae04bc0824e439ce20baa6c4c0d71b1133367218ccd1a9d1ae635c8cca9f970f8424f4fc9864213527e3c62d05553f1666282aa9f87157c2b188f49f83067c0604fbf8d521aec6aa4d2780aa349a779c57d0d521aec77946a58ac215fc28f86a49f7b10442aa82aa8d4b12b43524fbb8afa159c7204d579aae15d2464c5830afe23227dcc4290856236a489c57d0afe244a7dbc9071f6b147c4884f1f81a23c7a3a3c4390e8d376e0c88dda853b037414e46d581a21b527c4c0d11f113dd61e28ea88bf313cc2fc4af5818e3dd2571caf515c53ece1ff8e549f63035c1494ea580ae3a926d2c0cd1b493a861d78ea09c33099c70c4dd9844a3762651c08119453d7601b8f5c9f5f07342504de9819637a274fc2711d3d3eb601a808a9c17032c70546c981aa1b22363c0d30d8d0e061da83808d7f00b435f46b78abe1ada101c051040514f60d5853c9ec700d47b14fab84e63242262c51f098919e62318678824301540904d1f81c6347a359c0c50d6511460d584509f5301ec03e8e429f4f02c4059823f004e0e127d2c3cb04f203027d1c5070aed3e8627a81f70a4e39b27cfc023002e08127cece1f1c2d3e6e09d8f449f33156c1614f979a0a017a147c245051d3e561e282790a7d3e4e1e581b10b26122a724c1db1c913e4662c8c610a3230827c7cf8f141e14944df4f8f8a42147c4dc4f8d81c60a6a7c5c425058511460818450994703646514f8986b212541ec4f878bb6049a674c03f06e633a27c2c1d704ce083a101c4cd03be080a7c1c55d05ea3e0625b80289e2f138c78b43f383ca0fca22ac10308aa339a7bfc03d069a12f41874f7d8b2a0b8a29ec3c308a6122a29dc53b017e14f27bdc1e704de086a7bcc04506e201ba781c525097d17e62b484ab1e0615c20fec5bb0bf207f27bbc46307ea103a7b9c46307ea3dca7bac0351bed3d3e0eb8f4e9ee306347b84d61831a35827b9c667081d3dc60698d0e9edf156c1624f6d81e235027b5c19b1a813da61cc8c7f1ecf39941984f6581e238b27b1c0c701193d862e885ea9bdf00d40638dee9ebf155c20d4f5d8496023a360c6c10ae93d6e2d283d69eb3075c1074f578c5a0ab27aac57119ba0aaa625c0cf0446096c3468d0f0b56000c02e4c1783b61b3a5bccc1716f21ad46254f539dae131a69bc2611a6d35fe10f8d7e9ea316e40464f4f843a3c927a6c13d031a070a551caa3072228ea767c4631d9d3b6e76d8d509e9715341554f49895a147c2604a8d895e134253fca8d14fd3d1e28a8513095e13527a2c2670c053d0e31382ac962704ec5894f4184ce349a688c1931a213cfe35d8f3d8c4e0aa279dc1f91a9d3b7e76f85749bdf02346f7810c9e73119c24c4f37861e19242d64f35843a087c5454f339dae0aa26becd7d05213cc611181451649294e5298139148933e667c82149e5f0b9c796c6430db92a3610e8a8c9e5703c46874f298446087c5e24f279a0a049a792c25b0d9d3c8e0eb826904213c8620a811c9e3f0f4c6e9cdd30cbd3c7601f80d900dd3c6e32586569e3332bc1a34f1787920d1a78ac4e719dd3c4e1ce8f0d85e60e0a228c45119cd3c2e2418ce68daf064c36b4ee588020c042ae4ee388a632f2724c26104291dd60cc81288e8f06ec72485748c5f15a42af8e0d1af611ec13f862f1c4a24f43a3892f0a6e0b84060893f0e32248421787751e1624a23bac54b0a8e11ac2908ee48e3331c424f462f8ad218bc50a862f1c1a35ec13f85370f263b8a317cd7b08f618bc1df849e8c5f38342a6855f0a8e0b543ba862f0e323c32788c0e909411dd66bd8e0d08f615a471287751da33b446bd8e2b078a3c32787c3c506020e12786ce0d1af609fc771c1cf1d75389623d8d7b1c1a3b8c24f82bd07ee10547128c888eeb09fc786846508c6267c3ba89d905c214dc0e784a307ca0302786c27f13e2272c3c082e10a6e11ac06089a91e170f94784c1cf09453c1e34f86249e0b086c00f80c09e071aec34984be9e030fdc2ae4eff808201ca77ec5110aed3bee25684be9df3152c2a6866c9def0ffc19c84569deb068c7404ef38ace15ba774c4af1dd13bc618b8325005118a62b286289ddf2fac5fe8519180d3bb62d08cc50551386e70d80609dd73084580824718693ba628484ce9dcf092c5754ee5860a19aa771c3f708f6109a770c3e1094d3b7e35d86271aa135866b081c29dbb0aac76dc62d0d8a332a76cc4c11daf1a5c3154af58492091457a46298c52353a76ac6bb0c4e353a571cae3048e2f1a37ac6f503ea07ec37d46f58dea07dc3924ed3895a1302768c087010611e422d4ecf87ea1042765c0870106))) (q (q (ReplayFast.packedGroup 6 0x25606c80948eb7238447c46e788c611ac3b246e38dce10d421c86e28dcf1b9c21d875a9e0f17a42d64ee78d763dcc431496da05e119c235896c9c97045c0e684a1030e114420b4ccf85ae333c6a74251846e094260dc477128605dc250494388ee392a28dc23720f23c1c28d493383ea4202492c5830afe250a491c92312661194492492388c211a44914bc1834641dc0e94bbf85ae42025dec2d711e92bb660c8ee717792b8e5718c1b15da092c5df491f810e247a578cae5183a2be41248bce95cb2b94122824b15e12b9657282471781422e0ac82c8a1130afc81982c8a10f312c81c506582de4192842c0bf1b1537a601c8de8a07f077c1214ef38ab2078481f4e398352339a590c0231c71247e1798028923b247448f842f12552476215891c9627157c7794a5794ae2c845898a4a96b33504004868c8f8f10ac3e34a5794c6295c0a08b5894c704d409b8a6285ff0bfc1c14a17952230cc1118c008893112450b4fc38aca3f0a5d7c27b04352de61e3834695532ebc5bc8aa8a1070b5c174508191ea39c46a74caf85961e82203c40702de32bc81b845c995f115c22c838502de32ba83fcc4b0ab941f6078818d1a1d41ee0dd86089e5307d46664c6d98da29a47948bb2923b10d448e507983ea353a83bc0b1015e0b8a43dc87f085621ea625c2a5189536fe0258dbe9137220c4558429113541ae66982c88a8b02c4059854498db41dc8354c4b854e00a21f5c3bd07d5275613e821a92eb27543ea843912e92756219842b0fad26262b38c6c92fb015c62547dd93121f744be89d4a0ef08a410e8a76a0eb2a4c61a8223180941ce77890678806419a838c3fd0052044c20b506f9262353c47b506d82122c82835cbef1e522a126e0c04f0239072e07d8dc0838b072c0e24ff79fee2fbc1138a84a0d3074c0c350359daa35524d9c9b308ce40d2833c2a70ab9419620384589fef08941178a769db3239c1e888d893433fdc4d04405880a0e12225c1fb1db10fd61fa846308953d4e7a982a8a0c713cc48650618a2a316a27dc4fb09fa20ca82fc56713f1277e2be857f13bd41764e58465133d3cb627e882a8d97118c450444b88961b2a1f2cf2d0b1d0f761f283dd018126c623289b09fd73fac2604f818aba12d625a8f80a0b710ac47946b98ace1ae282ccd5f07a5415e06b83d48d831a5c360505588721fb2829c30b061225c2421c83908ca210a40ac1fb1029414623388f2902b2054434504f88ce04247ab504d826e2db276ecedd0a46147c457504b895a146a799c2c70af10a36233828c8f3f07dc3cf4ed39e663b4a4f9c5810afe27ca824ce710555411e1e585989f8b0c7c7e250458032008c08e504389e215da820c047023940fe267805103fd40f6286857698db332c636858e92fb10dc4be4fed886223527ddc55f1f7519de0dd8fed0b11112e33b844aa0773bc4267428d88c2272a143c28d050e36da4d9c9b313a5237e234846711bd26ce23589b2a0730ffc2ae503787860e1281ac469133d268e2198ef8933b12bc269499988da1662472c1bb05d5225e4d18998910f10d44bd486390c614a4290889690c72674291888690bf217c4728862a06704b416249c78032009c198499b884215724ccc99b08d211844cc499b933611944e34f739ee64032818c54b0cd540be4b4846912e927d62bf89f49c83391c31682a90aa2153472048a7914e1484291888a914f26c429488a6a05b4044354498993121f72815c42b085e10cc3eb502993ba148c44c49c98b0215fc4e45027909214044c349838036024c1958982931310b421889889f73108c16248f585160b9a3fcc7f911b6240c21488f48ff31fe47dc843511a51fe646a842f11d91f763fc87dd08521fba75cc081010e02b405c8eb8a04b03a466f5023870e40861e183c50b29407e40d850111b1407627c890c9aaf157c6ab48e58a522392470c46908c2238280dc4b303dd32a62b28ca89c8f1b14723498393060e9a80cc10d1a0206fa80bc2f30709405650f85231181404e67083f0937f26fc2908523111940464f985231141270650e8523117d22ee45d85210a46223a45dc8bb0a522702807c5070af540364df852113513cbe797858ea01707d415450098a4622a2803cca703fd27d62be858113e9401631e82eaa007092c15649bf937e14a445c5001864e10527ffc2f319153b765078527117126b64d685470aa23b727fec3271c2931de63b86bb0aa63cf27f5c54d1e65269e2348461134d3f1608b841c93d73b5c73649b583f607e440549ab9356119423089b4935727ac23489aa93db12dc2ae49b783f607e440948f991c6119447c49ad8abe3f124a6c94d08c211a44d649538abe39024a6c9b708ca27b24a5c94b129a11944a9494b88c211a44a54e458abe39127e2cfeb0b4215347e24fd1999607c47e849bd8ace15a44de484783ea211a262cff109893b6676c82ac9ff70fe44e6c051009a106a4d0c9cd08ca268263ac51f18ea3bea7fcc6971f4120260fd81f91011104608484109fe718b47f94ff788c611ac4d6463f8d2a18fa7fac05106693fce2a682a89fdf14847f749a388c611ac23389a29df3042477c4eed8aca3bb240ac1f91029353625585691a9923fe21588fe9ca7135c268832b1ca53fc676b82ac9fdf15f42b38fea9fdb190c304466b8ac619aa7abcf570b11) (ReplayFast.packedGroup 6 0xae455e4d9f856a2af264fc3650ef5305e03e8c1692f3327c55e46dd8732405a34ec0d303221b3a297c52f157234dc302863b0a621464561859188a632ea297c3c703623a040708ab30a0b06348804097812e136c1128d370c0a18ec282851922122b0a282c2d509b608943b2825b1be214bc1d583b1076e0ed45628ac9158614140ed8ab904ee38dc6cf8ab314663764109450585f22b2426d852b044a13c412d820b0422181434e85050b2228cc1b48c83083e13bc563841712f23ada2c8c6050d3a14142c886dd0c8617fc30e829305d237663028d190d3a16ac28290db028e1ae2367c4db044a1b3c03e820915711b3e12d86cf1e9e076c55a8cc115712ec626d8e1b176137261e084db044a3a0455c81db1a6e376468c82450b562ad47f48399158238d46e48a32a21332ec8879109157d443e0ce81951592114c5585109a2122ac40c98197221b2abc885c425159144262298ac90336441e5579105856e2af2881cab301da063c6fd8abe9c3700040058e1aa203109455750ff955e43f67498602a1f70b9455f502b81c62296452807492eb006c64e46ad84d60ec41a3842509b22b24563858d033a14d475086810d5922960a98abc8fcf0d8c78b47dd8fba25d4815843b086a1f9a44ac8a50856225287cc41f03cd2c2609f8145028e2c2269fc0cd1a7d41d662582c0969b41d45a68391158941d61cb838d1585374e0688dd317b1418e2ec81209fef006c1a34fdb87622b8a759c0c51d653d7e1c68bd90a323a0e32e865506f92f661c690b8976309a41138da095c703441ac83d91b06017a53ac39b1fd129c61328e8294d329a45ec8c05043e2a4a534ca71044e08845344a71976608b453b41c983921282532cff720e925de5388a75176229945388a751762299a414c4bd12ed205e40b8809105129d6538822b045a088453a4a65844a29923c6c0e30ef70114038477181c601d23b2c76506823d7c38084f90f191d963af87651ebd1d0e2c1857f0e851dae16b8ae28ecf020404181868e6f1cdc11b876a874f0c9c1d347658a021c0239ec5810b061cf23b1c7630ece11843b2476388ca11a43bd46e78dce1dc423287629f8f0c8c70a4f5f89e215dc3cc477788d611943bb4f3d85423f6a5d8c227045e08b45d84eb99d720c841d3477f8e7a08dc3bf4ae3810202145714bf78102021455c8ab5048a2aea3c1cab5097a2b023bbc7771d961e0a4f3c3271ebe39624d8cefb18ea1a642a68fc689fb13f45fb49a7934e26c44f34f03890616521f2c2d707ca420a6f3c2d71e06420a4dad063120d23f679e8553098521862d58d250249206640c88fd03ee2182451cde70669211e4da8847114543de2a982a8a193432402f50498a4e4122098c131084d43d612d8210a1e716e47b149cf81a240123f5c9cf08721faa3fac42b08661fd2878c42b08661fda877c1d1094d33d606b8cf4a09307ec63b4bf783f231da47cc8f900510f2e1e59048977712242cc4a7f87fe0bfa538cbbb14fe29c25ddcbbb0446087c5e94bbb977608a45fb41c189260702876c1dd19914066078818d20313c6e177837d1e360c3a04ac03f012943ae72d804f082932e62b185650f7d032612580c9197143a607c80fd08b141a6042827920d1439e13382129e6f00cc17783911e6e43960628060a08f14ec823853ea1c7438c5ec8c35043a3012871d0e3045608845f750e3978a08945d94f119e22127a870c01b00e1437627990dd10b1437e427881d03f6204a484c1f503ee2422279d0df109a13cc42950df89f213f450550dd942213d450c41fd89fe284201bc037049607f47ae50cb8062432a86dc22f00c943661119002a1af079c10d408b805a022a86acca71991434e07a816ca1a307b411f50cf8786114c78650cd83ca139410d50cb84520172864c5b10ce610f2863c02d00bd431605780bd07d9405e1dc9016a187168c3634fb180fa01ec5694cf584be33d47d850c18c9e16fa85fc04303fd378e06a8de2a17b010408e4d8b81c2074a281c4db1e46181434e8502991b09cc6c58c8ca1770bcc81b4feb88f2116263bcc770a923faa63bcc770ae135f60678d7d00c142e61d683d48603155c22c845d060240da85bc3c3070542d62ad8426a16711cc0b685e90cfd42c61fe8414a15f014448f50ad890638c2855c8572153148441d403d85de00f400945c580a61712853c4e71c213dfe1c68f7ea14b066c7b64d9f81ca06c46cf50a381c2129a850c08504ea030284fc0f3031605b2704c3530722382284ec491032236922e7c02f0b9d426e206830c9e073c0c31e499985aa266284cc0cf00c13ef62338fbca12f11a43544f038c620b3e15082ce995732ac78145a98b5215ba84ac4ed13a93ec612f8fb0a097147c8254efb8a3e3bea651c1b119453d760648f5c9f5b031c7d649258afa24926dac1391b693d0602b8f409e63087c7985005869e00cc02f50038c0216c402e80050421344603d8d109c87010c66d424d849a400a127ce431aa109362c2824d049e4012801c6a90b4218f4662900305d5424e23285a0a123165413f8598a11f0104037508d8a72165a840c04f066141a60748d4aa09309cc74d4fdba092420a4e8c50110ad25e623b8fdb12f210d44e8502f808a01ca1d3c081010e0e9a672c12f19c93dce09782c291f3312c7e748e18106020405680b520d1)) (q (ReplayFast.packedGroup 6 0x349e04d80a903662adc0c480bd08da0ecc56182f921fe069c7544d0d81a6033c64ccab30db228ca637c189035a06a46378aae8527097c14947a1819e432a31dc05d00c603441aa8ac50c6b3224560429b8342067c5578d1d156107a60d181ad03522acc31d8aae836737643d081b3017607a410d8d5d09d62aec55e8acd04be1b64559829b03120ad41588abf0aba0b9436386190c6a0b742c6841f1591201e273821a8f432abc14d8189017628cc6b487a1019a2b1c7518cb50b62019402e835d00621e965658f15156906ce84a80af003206cc3d2806c8367201c5198aaf036a04ec563815d0365201e0ee81e515720a6c0578ab3033e068c5588abf059636bc55c8ab51576091440347a19566068c55f81a51592067c55887a1212a2b341db826b1932033c69347a19566068c55f819f15620a6c05e80bb016a079455c82cb038a1e82637ce7d1a811e960998aaf0db22acc14d818902be0ad455f81e9212a2b346ae826b1576034c17282931c06187214dc7a5146635a414d47a58f4a139c6374caf827a2b1a637c2171596357455d822b217e2ad23d2c0bb19de086c55a802722322b2c1158d5d15750a6e0c480bb14660a6c677821b1d5e2ad46e48ab90452444c566807d04ca2aec5578abd056a384c6868ac51566441c068819f1cfa343a14dc29b09ce2b2a14dca33015e02ec117828f85362aea0d9ca330312077455a80311b9206cc55f81a3035a06a45598aaf1cfa03346bb41b3946607746e481e5157206cc559819f195e2ac20d9c1e515720b5451981dd1b922ad401880cd00ba16cc2d1828f15761e946378ac9159606bc0d98aae8f4b12443d284ed1c1a32326e4cab5045a31bc5654d95958e35a451986d9156604f455781a7030d35a65638e93028e06845594d279ae62aea686c1b3159628cc0668abf017631bc566826b09ce086c7578ab921f201f456483b71a4d31be05e80bb0c0b139429f41b3946606cc5668c6f045a181455a4c6f946603340c48c6f156a00c4890805c98df06cc3028acc8c7731bc55841b39466033455f81890c7606cc55881ab159216346b986391575247e8658ab48c730334172822f0c720b72302c0bb09da33ba0d9c1b5023e059c0d990f901ea18ec5198c9907620ed45628ac30c0a0be40c48765146635a456080511912247c62584eb1f9d326607a807b0312343231dc0bd015e28cc04c826504d6097c55c8abf15763bd40d681a915662abc558813b1d2e181655a8031045a365204bc76501823a0412b827b04e22ae455b8abb00fa076c64c8211019e3c9430280970c760d6c6f88ac50a323724561512b81a21712894cd9f157d3eae12e826b15762b3407583bf1b313d3e07385c69d6f0eb46d4c2ef06f9320e13e83c90a7d1b666d48abd02b615dc16446d786d243846414503956e36a456580e10dae2b3436c8abb1d6e32fc03a806d156a0d2402282210a051b6675b8da91596089407080750db20d241b28ab50a071e0c28146d7956e36a45658f4f1576089436b8ab91d6e1b6455a824510213d3e13980e1053537b66f681269b530dac6d449799c3e0d1a36bc3c901c2021477a8279157e03042e38267033e2abc55886d70bba33ec4bc81d7041e08747d58aba9b5303847a74d5384fe3c5c1e48021018132663b284db1b522b324bcc97915691ab656683b101ae136412b80bf06821ab455780550332362455b82751572354c34185310a6a14642c68ac31592326465d4d898332015467c8d390c4217fc006821499f300240058cf88d5b0d0c3564c998686449c2128477155e40dc26c8453156244a455d8ac700fa095c058838b1b123264562512984ae09bc55b81db225136260c9805501ae36247ad84371a2144a610a85db0dad449e56680b107620edc1da8ac515922b0c1a08cbb08ee3262892c25922470914148510b81d62b141d7910aa24334146ba5107875e43e45644fdd85060f340da80ed223a441a6c2c3af1b090aee22881b1078e3a040618fdd1576038c74b8a33156a04ec15d8d7f156d0aee75782bb223f13ac2ae511d81c62aec1b5902b1596089488dcd9f156d40ae0708ab300d62b1c09e87aa9fbb0f1c0d88e8120562b0c2298fdca0572b1c02a813d0b8125d607283691f0e40ac26c84db190625d4565502b9e4636e455a4c8f86d203940388a7f80862ad410e8abb20562abc55e80e300ea056c559818d0266088456581d700ae0114560801b1e2e2b341348a7f158a385c26c8f87042929fe557818d00ea04cc56380d5191e0d2c24a83b115860f046888ab116b20f4c1c58ee314fe109a5acc65f0cb617645ac4c8f875a01fc06a836b192601d40388ac11d2a006c78b8acd22322adc02b8269157a054c5638aaf092a0d2c0c68c8ea2330dac2738e75068d445e07180c0a22b063c12e868c8bf701f41318d38842717ec1095113843e2af415c8ab6a2230bd473b50cd84ae096412d825f15722adc8668acca21f0ec456641e983ba079400c8ab5101601c41b58acb03d20d9426987831aba203655c8ab515760914406480b83d2079455c81f10166038407280e315760914405836b06ca2b2c2698783101b08ac406480b83ca2ae41228ac7158a2acc24a8027068e43e427384a5159608ac405510986e601d280bc0d100c13d3e03a8eb782b62af271bc0d707b1386e0cc8aaf1bb3) (ReplayFast.packedGroup 6 0x28cc0768ac1028e40142d885b50bea199436a8087220637ec87d81c28dab07a41e68ac3169a0eb41e9461f879a0f2414181f10c3e0dac2718e1115821b540438bf707462d3438746d5836a0f3414191030da9187e565822b0eca187c55f8fdd1bf5187e24a81e905ca1b1c30f85f51e9a440236ac1b5079a0a0c51980ed0452051c6fd90fb0da922961e4812304e6445c00a87651a3e2b2a406c07f075e07a41e486d91566048c09e8f41157e09fc2e08abb01c6445c6a987651595170609e80570322096c2e04755888611ca31dc2731a95141610e8225156a34b4565450385723a4a242c0cd028e017a15dc2730a7d0836106801b05762b2c64e845f8036347c55d90cd0db22acc06982f9158601fc1788ac1158a0e8c5a683ad158e12541a583d30eaa196c282868c8577083417c82f115820aec1d18b4d158a0d344b842bb841a0394870420d878e1b645598b79084a2b1c557820d156e13b42738acd15961d9417d82bb08be2b1215dc3b105750bee091825704be0bea22fcacb0eca048c0728c851b7242846cc899d0f06203215dc18d00aa07a424a835716b20f62106c425155e107c5bc86d915660834562845f03d2121456584df09c62b341348d1105762ac453f808320fd121622f820d158a0f1c36c8ab302461d9414782bb04ae096c17dd11715750aee5bc84d9084a2abc0c682fb157e07a460b8d1115720aec558445f841a2b1436c8ab3084a2abc0c68b7909b202a41d88acd1e2e2b2c1478dec85f73e1c873428f8442089455a8c951575083636c8ab3078e1094557818d16f2136409180e502562b3478b8acb0eca030409382790bba2ae467d8e4882571b645598aaf031a323c4ba4123841a28cc095834902462b140578ac70ef60d2c560420d8256048c562819f86b22b1a0c4d005158104ae5638123158a04ac1d78ac903622afc0d78aaf034a2acc0d58e7d03d2125409e828f1ac104ae0918ac50312067c559812b157e06b40d481b1155e39f45648caf1a82177c0d9c6650d9104ae0918ac503d204ac106819f156606cc55b80570312099c6db85f505f62abc0d78ac909260a3c6ca81c2851f02bc05d82e5051d0bee0d98ab702462b140f482671b1108360918ac503d206cc55b807b013e2ac40d381a9155e362455f419f82462b140f481b3156e062428181a1033e068c5198aaf156239f455f807b04ce35a468741e981a2035464c412b89b2048c56281b3156e083451986d9156604ac1b5836515962b0456384db092a2b340f48123158a06cc55b805703120bec22f8db70d1a1a0432d83d3071632f4221848508e62b2222fc2f903662adc1338abf035206c47ba42fb82462b140d98ab700ae062405d8ac3169a0bbc1e9865f0cb6192c3468f7f04c22ad411e8ab882571b645598123158a06cc55b80bd015e0d1c19c801b05e20bec56183a300de01fc74a813302562abc7a08abf035206c4558845f1592111c4b5420d8c7606cc55b8267041a31ba31dc4d903662adc05e8ac71ad218ec5608e111596089c6bb80011c0518ee6b48123158a06cc55b8057031240142d58d250d1a01ec0048ab11a82069c55741e980fa01fc55c8f951585048e0d98ab7015e048c51981e9159618ec1108ab5114a36e231dc63b114b048c1b48a328c77048c51980af00e2006c00b8db903d22b2c6428783016a4314729884c83d3048c51986d9156606cc55b8d731576096c069812314660dcc05781e9053704cc03a41e9824628cc1b988a51592349c31d807b00122ac40d381a9155e0a6c0f448a5914a06bc55748a583562ac40d88abf03662adc697829b8bb62afc0d98ab7024628cc6968ab501763e1410e829a8c77048c519837303662adc02b81891b6e32d4452863b155d229605788a49b93054c03a463b824628cc36c8ab303662adc0f48e7d03523d0455f41e983123502091c63b157e068c0d681a915662abc73e81e9196a048a0f4c1e9159618ec55f81b1159237240d68aaf035239f40d18ab3019a38646938ab100f606cc55b8057031238cc6db4d27876e0ecc5668d27158538ce0d98ab70176096c14d4e1986920db456080331f2e3daa31dc0bb0c760a6a693c2f91e2d18ee6b4863b155e068455980cd035e2b240d98ab70312088c1728d27038612445634d278c762abc0d08ab3019a069c558807b035e2b240d98ab704ce015c0c485ef1a4e1a3231dcd6903662adc05d863b04460a6a31dc1b3156e062405d8f45019e0a6e7098aba83d306cc55b822703d2033455981a1033e068c5578ab1157e35a414d8e190bba32d40028cfb0b6218ec26c90e698df2afc6e48c6f1a0a01920f4cd6903d137260d181ad156604ec55741e99b922b0c03f81e9158e35de0d98ab7044e35dc564835d00ca16ac2d78d251d4a31bc55f4dc983662adc11381e9031237241a48361158200cc6f88acd1c06096c55d83411c65380e6b481b3156e015c0c48d2100f62ac40d390fe9be3089c1348bb09b9306cc55b822701760ce426c8dc9158200cc1aa80610b56346469b8ab919760ffc8684dc9817a02bc6d741e983662adc11380bd015e026c6bb8ac907662b0c0f4834906aa2b046d7c39907d907a604d81e90b5635a40324d7783662adc0c481af036206945578d77157d07a6692809b03662adc0c481e9157e349c56481af034a2abc6bbcf9b1565)))) (q (q (ReplayFast.packedGroup 6 0x15c686812b159602845638357027a2d6471b412b82562b140a98aaf05362b341b584e31e2e0ce4013845f158642545648ab7101a2b1a14dc29b1576433436c8ab302a62abc0c6836b157a29fc55b85c100fe2b0c19c84d919f117061b58153155e170456486d5158d17060958ac503d20ec40a98aaf00aa0a6c55d90cd0db22acc0c685cb0d0a2af453f8ab709263d6c1c585c10c3e2b0a2e0c29b157604ac5628153155e1b6455985c1158d29fe88c82b11c3d0a6e7178ac101c61b64559812b158a0dac038829b00362b1c24a834b041a44642528a7e825713c41098acd02a60dcc072829b00e2006c88c812a94ff20bc53f8ab682a72af41b581531b9201cc05984230566006c6594cfb957634341e483c1159a2b0c10d81dd03ca2ad455c822b1d1911c62388806824f048c1e3812704de32647824127958e0d641e38abb084a43e45578e931af216ac692821b04f6049c0cc8abe993b0d4c5634c9981ce2acc0758a71958a1e8e55e82b9056a2abc64c8abe8c77096c2d785ff1b41181668683d88a872b040198359079a088c02c8dd31586150c1ba83388a8716d433285ab1a4a0d6411183c1067238445608d2f159210945578ea3014e064c00e8ab08a0b2abc0cc90fe85bb0d4c56083bb1c2104ae0958ab68427150c5638acb09b214140728a330bb62aec1df8abd0c0a0b7455b822304b62acc686814714e2084c03245438a0a039451985db15762b2c1df8abd0c0a0b7455b82231566150c563814706ce144c16387a28a8729c456342dd816213942a182b905ba2aba282cac715962af42ed8abb0a0a18ec5198605156634341df814714e201942d985a3193a0efc09181030181327613f8d908c7732741b9801b1e2d14161df81230c762adc1118505146518161df81230db203a4519860504462adc31dc27d09ca3c12302cac71a1a0efc31d8cfb157216ac6f28ab704fa181267dc6d914660efc538806500c23a4c015803300622b0455a82b306da133472d8df494e30d4c56084e31c2118ee09190688bbb0bc43f345db84e6384a0c4cce7156104a609190a1157216cc2d185ab0ca6014c3b280c11b3209f413d8abb159a2afc686822f076a38f414982d914e10496075863a8207001400f801500421d9456584e306ce3c6204dc2b11579007601981e91ba60f54561838b1dc500160978aaf1ac203bc00283ab078e0f041dd8ac915862b140cd807f03d21882002c01701360014562801d1fc228ca00ec01d15763434012809b068e13640978d61158e3a4c0928cb50b62436455b84e715960d7486d401d800a2b14012809b068e0074091810301d6340c31d9126800b009404d834709b204bc5578d6103d204a45648ac70daa28cc2ed81251d260d6455d85dd196a062467d85b1156e017c00282148dab1b64106813d1565176e563812f1ac204942ee8cb51d2633ec1ac85b11af2368455b412983d2009404d834709b2100c0978aaf1ac203bc0cd83af0c4201ec67c8ab1156e040488f409b825e0d240948cb50b62176c519809b156e062455d8d0d0daa2b147498d799a1a401486d8ac10eab429c56546d586ce0d847498acb1af22b020c4c0230246040c1378d948137176c5198129196a16c42ee8cfb069235846d081891576026c08145db8252177c3328349003a1b641b4836515662b145608ac7092a1b543aa8abb020622948874189869204bc6b085db044e2b2c1b383631d26062456245db8bb601826d0c22312ea176e002820e825304bc5578129031a2acc36c8a33024b04bc55780ef1d260492094c12f155e03bc0944103825e2abc02a8d6101de0094081827304de09c41368acd156e2afc55c819900fa1b6c69c81e9158a176c1b38acb09b6392467d83690bba28cc7498e2c8bb70d1c26c87750bb63922081c12f155e35840778025003a048c0608d03222e030c0738ac514662acc09d818d1a82343c65a807b000216c4558805f0202040c1a4835b19662b2a6cac637159a13b410d4d918d8e2afa6bbcda10b8a37c426c8033159638445604d69824608941138abb222e28ca6b0cd6104ae008c11f8ab904c644a26b0cab704ae098455c8023047d354e8828e929a970adc55f4d2f8692123c1d78d278cca38da68fcd831c6d264e0cd819d155e26168828abe92ff123c1d78ae2923f014c24783af03d21a3432d86cd0daa0e2c65e8443015511c687c8ac9158e123c56681e51572009c00c8471068e429c1a48ac10b4a32ec1ff81e68b4b0ec41e68ac3169a1b5428c82ef1d0511c65668ab904ca01f40f480b307820cf4561851908e201c45194471891e0ec40298359130a35ec715899312fe0f6423885a48c7306446c2463787620ed45628d9115850b762c58ab3031a030c0568abb04fa048c02c813b01da2af415a8abf1f560b9431c82dd159618dc27285af19de247a64cc1990276326489081e9195f067c02f4c99833201540f48001000600c46a08ab50bb23ab42768acd191f0ec41358d3898df2afc5fbc1951562063c0bb8ab292eb088c84c496b8cbe1b223aac685069212540f483db15920ebc0c8870f87a60e2c30fc75519790f6e560849507b60dac3878a33159a00cc0a38fda87b70be41a4849503d20f341ba8e3707b60ec41c58acd1e1e32f430f8ab50086421a387c349092a06d40f483cd07920a0c1b584e31c22) (q (ReplayFast.packedGroup 6 0x346401985ab193a25d2081c28f00422adc12d80a11466088c6868123075604a42828e93157e3a0455c8153158a040c0b58acd19120ed45608ac300660ce402e83670b562b2c68c84db1a6d054e0a98ac9051e008455b825b1a1a028451982230252141455f83b1075a2b3456180871bf505ae0918103159a0ed456191271a51040e0a98ac9051e008455b825b1a1a028451982230252141455f81031bf5054e1478021156e096c68680a11466088c0948505157e048c1d783b707662b145668ac304fe34a2094c0a114660a3c0108ab7044600140918423084a2b1c56483af076e0ecc5628acd1586084c08182f91a520d7413c8ab919ee34642d589751c6a00ac5608c4b1f06322204dc3b904210086094809b158a008413a8ab904fa2b3405f80a11466054c85384e715820ce40f48ac282a704a4147809b158a02845198acb045e0d6c4194129804209f4566828f01362b1413a8ab900fa09ec55f8257016e34340508a33069204a455a815306920ec468680a114660a0c0ee80a114660014015803300522b0418b820482a70284519828f0042095c13a8ab901362b1403e822f1596028451984e702a6049c564409b80420a3c0508a33013605ac1178367159505ae12b827d159a09d455c827b157e0a441a480bf1a1a0284519816b05b616ac032850315790b6e03e8d0d014228cc02981230c1e1914329868d222a14cc0ce81951566162c16d8ac915621274245823b0a7a110c0088381158505ae12b827d159a09d455c827b157e0a440508a33076a0edc5618ac906ce0d845658ac11c6a16ac0b5859115610a460508a331a1a0d2428c8ac30dba2b0401980610b66168c6988290825300c411480610b66168c892409b804209d455c827d159a0a3c68680a11466026c565822f02522ad430891250a32187456185af0dba38d45604129851e026c56580a1146608bc00281dd025242bc5608355106504a60ee828f014228cc0108257017e02dc0028ac3025238d4560805105e200a204dc4e71c2e0bf404d8e1c8507386c2e2402185062b1409183bb018200843b28acb09ce0d9c70b4283851e0a0c091834d15961d940608cfb014228cc565835b051e08bc19f8832869b139c23884e702460f24782428f852a2aea108c36d1b5d08363d18ab283d314641e683b500660d3c5a68f1b097614420a9c36315822b1c1a480a11466264c48f412b808a01b2050c1e9159a08340508153156a04ac55b880b13a904ae0958acb03d22b344528abb02a62ad411582110cbe17fc12d8f5882a702840958acb03d22b344528abb041a039456280b11a1a1b64559804319de2adc02b825b044a084433185a30d8e054c55f8aaf031a447419c8073158604cc1d68b58842302840958acb03d22b344528abb041a03945628d0d07921b64559828f068e0d2481586c9221902860958acb03d22b344528abb041a03945628d0d0eca001426c84ed156e096c11280a10c3a188c2ff8665042207540eb8ab5008600a4147c2f105f22b04561834d17b102860f48acd114a2aec0958acb09da2adc112820d01ca2b1436c8ab302a62abc5638495014108360f48acd079204ac56587650246030436c8ab303d22b3413f8abf04f22ae44528abb02562b2c13e8ab7044a1b1c676861c83d304ac5658765000a083426c84db156e3abc55c828f158a07a41d883db156a010c0ee8cef005202c417682f105f20bec5608ac306923d7a1edc12b1596083426d8ab709b20f6c058880b04350f6e0958acb041a13641478ac5076207a426d8ab71d5e2ae413287650db22acc09182fb06920d945608ac7092a0f642d286630782168c6cc8abb0456448a17dc0711cea3fda147c0e50dad08360958acb041a02cc1dd83c1158a2b0c1478abb05f60cfc64a877b15820e8c74a899d0f060d344b742fb841a0eec56286d915660f1c5648493094a27f2147c20d07822b0c03f86d915660f1c564819107762b1424981e9075602cc12f828f10a61bf419f8f5b0ef63a52147c283016602fc0958acb044a08ac55b8ab519f60cfc6dc420d82562b2c106828f157608941158ab7156a0a6e0ee90be851f08340958acb0eca0bec36c8ab30246038c6d191171b322ae41388ab700fa076c55f8057051e063c1b48ac5042a07a42ff8c8e841b04ac565876502460a6c55b820d1576038c6cc420d85362adc36c8ab307b62b246cf8abf031e0b941068ac50762117a106c0e506d201d4099820c88bf2b1437f86fd19e90f6e0958acb0eca0bec36c8ab322520edc2c686c70a6a194c30c429b82562b2c3b282fb0db22acc1ed8ac90322117c55f852f1576343414d86c68a5f0f6c564845f157e163436c8ab303220edc0958acb0eca0bec09180e31b462ae469b8c170c0207a43408ac506d236341f8445f876e04ac56587650db22acc091869d157609c488b43db82562b2c3b282fb0db22acc1ed80a7031e062c55f852f15610f6e0958acb0eca0bec36c8ab3052a2aec686829b0d8e054c55f8aaf0d9e0ec45628ac706d21b5214dc05702562b2c3b280050c3a18642ff8e3d04223c8c56181d5156a0be4021802882a71b6455986c71309028605086d91566063412d805702562b2c686876506ae361456486d520560d940a983b1075a2b345618dfb07b62afc861866282a7096c02b8d6c81431b64559818d04b6) (ReplayFast.packedGroup 6 0x2abc0c68ab31d1e02840cf8a3282d7002c0108aaf031a2acc74780c3014228cc0cf8064812f025c55d8021155e02844be8a3282530084557800b01860284519809d0c05025e0068021155e002c06180a11466039c559818d0c0500360108aaf0016030c05980b1015a02845198053044635a410f8abb15962ad407580e7158a2acc09d818d012e1a342d5800d0006343a04bc021155e002c0738ab3031a0284519813b0251003600580c3014232bc519400980422abc55f81990016030c0508a33000a003455b818900fa01fc0048ab9158607940ed8ac1215e2ad404b8ac51d1e03ac5598abb027607a204bc00500fa2ae40f2807f158642bc55a8009000200845578097157605ac2d58d250ee905ae0508a330452002c06180b302d601820f4cd411a0a432a0edc189001200040108aaf0332002c06180a11466076c55d80eb01ce2b14559834f027616720edc18900fe2b0c03e8ab900120084557800b014228cc0ed8e8f15660b9468541db8016030c0508a33069e076c2da866507aa0e2c7d341db801602c405081e9146506260108aaf0332002c06180b1014228cc029868d0b5617bc0ed809703122aec56081e982a638d411487a483b700845578199001602845198ac51d1e03ac5598abb05ca34fa0c4c021155e06640508a330016030c05980ad000a025c55d8abd056205a455a8031045217140b5c35b0ea905a60ee9110812f002c0508a3301ce0832006c021155e2afc0cc800b018602cc0508a3300a6025c7a28d7f044e088c55a8acb157603ac56281290d1a34e468785ab0bfe00348028215158213647084129801603ac5628021155e030c0508a3300fa002455c8d41040632d456085b12009025e0508a331d26008600580a1146600840738ab3012e051c56340979bb22adc0b48097001600840738ab30186028451980530252087c55a8abd056e2afc0c782670d1a01f474b8ab882d3002c88580208253376455b80971a3233dc55c867d001600840738ab301d62b1406180a114663a5c55a8d7f1f0a442c0528269157e2b3483b85930b162b242498474812f002c0508a330042025c64c8ab6812f19bc2d5800b0042039c55980eb158a030c0508a33012e089c10f8acb156a2b1c1ac8147092a1214802843d00562b042048103899a371a04bc00b0042039c55980eb158a030c0508a33158e0d640a3806480432b1c55d8dd9156e096c0508a330446002c061809706b20d745628e8f1596008455982dd0bea051c26c9002812f10945648ac7014228cc55d8dd9156e002c061863b0be6197c0108ac5075e123c1ec4021884a2b245638abb014228cc00580c301d22acc0a381910922070c55e82e51a95002e0058021078e264c564402182522b140508a33051e008455b82231a1a048c0b48abf1d022ae404b84d91a6e34642d58ac71aa6377204bc169157e002c0948ac502060284519828f00422adc1118d0d024605ac557819303362ac456480831bf62b1c7498acd06b2025c0328acb1c22150a0b5c129158a040c0108ab7051e02845198425158e2b241ac848f0c76197c302416997ee002e0948ac502060a3c0108ab704b6028451982231a1a05a45608033069e054c2e285ab001637320b4c16b157202140948ac502060a3c0108ab704b602845198d0d00a6048c17881691a7201fc56183c11d02030455f8279159a1ab403f8ac30782008455b8e110f16136c565416982d62ae40428129158a0a3c091816903120d1c74080c1157e09e4356418982d62ae409181db157e06242c58e4e83130a3c0108ab704b634340508a3300a6040c1e08ac300fe172c3428129158a0f1c0c48ac883b70a3c0108ab704b634340508a3300a6040c1e08ac300fe172c34283c7159204a456283c9159a16340c4cea1158d05ae081828f00422adc0508a330446343467e4169814228cc1478021156e0d2431d415380660d3c80b412982060a3c0108ab704b6028451982231a1a014c09183bb0252084c3b280c104f22ae403e81531a72305c2d784d91c6a18d20a9c1290776048c1098765018209fc637412987760284519828f00422adc111812302d631bc7408ab9025233b432b412982a60eec0b484d9068e0bb40948ac3159a048c0b58c6f1d022ae428c81031b4e0df20b4c12915862b341dd812302a605ac6378e81157214640108ab703b6040c147825b014228cc11180051a6e17f469d865504760fb41c5837f088605a40c4416b82522b0c03f81e9051e008455b825b1a1a04a4561807f014228cc0818acd0776088c6bb816b1596136416e8ac683d3040c1478021156e096c0508a33044634342cf416b82522b0c03f8acd0776040c1478021156e096c0508a330446343409184db012e31bc2cf415382522b0c03f8acd0776040c1478021156e096c0508a3304463434091834906ce18ec6bb8acb0c3a1aac26d8097052614d416c8abe82532b34081828f00422adc12d80a11466088c6868129157e054c19c834906ce2b2c2828bb1084a0674564415389b20d04010828f159a04a455f8103156e096c0508a33044634346c48aaf084a2b1c564819d02a62b2c1ae8bb082a704a455f8103051e34340108ab704b63624557842305f20eec65982b3157904a61dd8103014228cc1478021156e088c0918e81012e2ae45658367067213641088d371582))) (q (q (ReplayFast.packedGroup 6 0x7342534ae792f62b9c821898108c6262c44088d90a4e07ec564845e95cf25ec4c081fd132a262c2318ac91322147c2608d570c5e3f62010c0211af52b5e2b484c0959b221480588dc9597120c2cc4ac98b062482563c31908292b1610b84ee85b70b6c51b45a98a8e153c2d44ac382123b6a560cb2d148a087c5924a51a09a2cfa527ca51043a293a55fc145027e2c3a55ec44302d92aee23b8ef6957339a40c34ab78b02424a55acd8f0cad2ace29284ab195529f61148a7c95630c842674aaf8396104c3024a99896607742684a7f871e1aca423c04100e12066423881889f7020c7e041fd83fa13ec4c58501109907f64ca81fd10b1281e5038fd913a513ae022836500e20bc41b28045015a02cc6258347042e13ac47c4a7188a6339a227c07900fe2b5a17fc44f07860bfa4b3c8c10516259a531c5190cd1298614588be94bf0eb41c783d31abe023a47cce1d11f10c46206803b06212976215883e94b325747968964947b132c83941d187620f62076c1d101d928ce84f8f0700b916362c6879a870b0f141c242fb86d64464273802705f602c410d49ed810a3e924f5c07b1b2d130e25581f9098521fe217842b10fd26660fd8628902b205440f81f703f221a202ec02f019a050402e45938b2628824c9c1f91e7613d44f5498588f21662261c4f50985234e80085571cb11ef63de88d31fda23b23dec7bd0f8210a43df48c78b02160c46348d3886e10b4469497d85e225d608c834692df157c7a5491f8b2e275481948a58a122a323fac2d70fe92036343863d037633644cc849888fb11f4098480b827a28f23fac2e91ab635523f5c8f3086223623f3c93f0a4224a23d2c5591f991e8e6ef85f28f072e4c1658c1c8dbb02dc62586dc82070144081475586ce3c5a38cc07b088e0ecc05546dd9a3641d236cc0c51d8918861da86208daf039488440218b32388c0108eba8dab11dc1ff84268c3f0a840fc861e8d6b1564153903a84cf2e1c5bd8b8116a61ad452c426384ce098c5f546b985ae1ae2367c55b21a104662438e908223044408c80288c07062c301402181d20082148c03305211b1e0c68d7484a3148c12846ad819e436a355c3b120ad005e01180168d3b088c7534669871a3ada018c35b0061150e075854283d312340f444ed89da320a32bc0c5218d194e01690e48c7f0f146c3463b8272429231bc0791f6118d61fb90ea82e3069c0b8462381e236d230fc51f1da518762b28e40880f157c7234017802e101a30cc13914c5184615289ec8c1f0d846f04605809a336a301c0c7037d022e123808a8c0313bc1a345ff877236ba018c031045a405a2e7c1a91d0109e613c823c8b9704f46ed45c9833a16342e444b58236044c25a45c187c20c841d045b388ce40c412245a59f4218fc30441ef842e07ba2d1c55f1f7d00861df80208b3f059c4a1459d9e220fb424f4593943214b450e4543877e0fc2064c21d0191056e0ad80748a7b07d40fb89068a6f039c0e9427b85820b0c13d90d682772e8c5af813b14ed14d65f582cb17f114ce2b186688a5f0fdc72d8415009e0bc4199450586063852281c52b1e0513062af8d58891707e422f447f89063eca23ac039061a4304046445f8aca1b442c486970c5a117a238c52703f61a4c313845fa1ee1302200c565209d0fd676a8e5087b7028427743d5a0a625ec183899e875706340df437f8286378a1bec1431bad0d361508f52867f11fc17ec5370b290b7619084d680130ed400442db95360e3c54c42d9809e3f7c19a42bf8046009c4e38e5306690a4e1d9849108e50a461a9828fa13a350c24242838286378c6808dd684ff03cc2e7427587663a22134c0fd080108460fc8211055909162158e44847708ec1228a61043e2e82122c229043a297a11dcb9d14ba088c5cd4215808601ca109ce4d09a5084676b84c283d307a482f420d8562085c7e7911084073834170847b0e3107a631789e883b71fd43f5400d801a2bec573824515e5067e1f083a8831326a429289ee82d706ac673412981ea35c2093d02501d242bc1d241238b02158c1fa40a18ab20afa04bc3af033a1a32010c27f1d3900761ce8ffe801b003460f824917a5003612582471785002e06a8e0e80130bbc7424005800a002455b825b051d00260048ab3000a002c05680a11466048c6cf8abf04ba3eac5388aba8013002c0738abb000a097455f825b2235001600280a700422abc00580c3016602c405680a11466002455b800d07620eb45668ac305f200740738ab30276180c6b48acb0fce2b048909004803b00140048ab7014e0084557800b018602845198abb044643f2006c021155e002c0508a33158a3a3c0758ab30d6a2aea004c0a700422abc00580c3014228cc0048ab5001a2b1474780eb15662aec09d8f27219500360508a33075e0ec45648acd09da049a004c00b016200240ee8021014228cc10d84ed159a0ec47478e9302ba1eaa004c1dd001602c40508a330436002455d822f1e2a2b2a004c00b0162048c31b84ed159900160028ab71b3e0022002c00d000a2ad40eb8dcf000a2ad40508a3300620034010800b01863a4c02e4005804202845198e93001a04a404b816b0b6a19940058021155e06345598e8f03362b240c98ab1001a02b40508a33000a107c0c4819f003a2b020cfc05105e2336a0c4c00b0042) (ReplayFast.packedGroup 6 0xba406081b500d6057249dc4f300d2041435a866b16a6262c19085410c3a07c43b28325062e312c55184b3123d221e0968ca109a11ad608280690eca1ad4101ce0d05be080a35ac6b5110719ac5a9898b110620fc77c87aa8d6b19ac0828069067a1ad440fce0d1af60b7c29f46b5947a07c43358b5313161ad42a0861c89f320ac27c895e8a83150427c90aa8d6b01a4082847f09e613c426784b305ba260c0ff466b868204122a0ca150a4226ea109c1130236084a280c40319c904164c684f30eca04141fb861115ce0ff618e83fc82d30c9c267410582d2409c280810482d301a43b287d2820b0414578830302d225b44df89530a9619ac30e883f051b07d444c41698afe274456441058eca13cc8138af1095e419c278832b063624ec8438c4b20fe00a40f88169051a0d142118ac503be3b941628f931c7218740829011171a30942238c2a8a033f6444344819fd238aa1fac8010a461ee2106d0f120aa274a034c06909e61d947e383f70c6a263420a84af063a41fa091c46b1351041608285011322248411b8880820b34cc4084069841a01a427c810513b2286c2b384f9121a048c3fe84811279048e2be898d09f22434279812d0daa27c42318115137622d40fa85290c5224f208accbb0b8104160348501020a0d0446c410589e613c425780690a8214041a0897b0fb6265c21981090ace0412034c56d07ea20fc03487ab086614ec6cd82c918b904167e884d080d31ad41fa8069024613cc42b84cb0962155c4c6820d0eca13c40968ca10daa32ec23685c12152268440f8e43022a04124d0c7650f4b043c30241238d6a13cc03483f5131a083440d876509e2133c1908857024607344c6812d06ca0572091d0a9207227d40f8855f020e0ab4312862d18d616244d0856702460b542c7d03320ce05a2091cd9b0b1d01a61fa8069041a263409686d509e613c416e885721521d942688ca11c9a11b408787a5022b059c41f8123108901a6106898d09e213cc192806909a6155c08a881e8d6b0fd44c684f30eca13c415286b4903f0dd40968e55093a05721fac3410a821eac55c881f03e20fd22a0c4f3157213c425784cf00a23bcc0ff8a99158a281c2a0903290ab03f46e0481f886610ec416420d903e08344c68fc709e5207e42a81f1041a262c40f4855841a263442a836514792156106898d09e621547e3898b931628e652e8848931713e44c4c9fd0856276242ac4f3041a26347e3885487eb206c42d83f5104921561068b3f10a9207e5a9881e90ab15b442a82c909e613c4106898d05ba2d4c4c582d5131213e450a89bb14363fbc486498990b6366c4c4498b89e613c4106898d05ba28e45a98ac30606262a561c4d30ab240ca42aca39041a26342798b5309e229a416e89bf10a928f627984f109ad21562af89250d521aec6658fbb10a928e6106898d09e61d9451c81dd147a2b0a4c5c925137e3eec4c54ac3841a13c44c68ac306e928e627984f1153213c4106898d15860dd4757821b04de02c418184f309e208344c682dd16a626fc755892512a6152c51c48558ad22152561cac3041a2cfe59f8b53969a13e44ec846713f92cfe0f8820d103f2cfc40f4ac3841a263427984f105ba2b0c54c821a910713e43fe890d13b2220c4fe4b4d9092119c41f4b3f89f224f448683f51435207e40f8b2d98d22042561c0b1017e0fba4c6cac3106613e44c64ac38a0213dc429481f8c3a3eec40f420d868a2ae467584f3095e1d942788b2d158601441068ef320fe13bc211854105892cb655c8ceb164213cc257876509e22bc40288ef320fe05a42118f9895e313cc573c4af158713c42674ab989e612bc551c4f109a125b64b68501107320e441f43fd895e0cb41fe4a399f762bc4335889c940f12bc1e48ac4933310d4503447d87ee11f24c5c9530a9615a433589da914f229c215886292e3312c780493b8eca13c426b831b1ca5241666181ca890f0b8424348d79cca235c7354315862a41c23b0c5830ec1058e0af8163022a01c241cc46708d620e2475c3f90ab9236e475846912091c3687580288837010420d43fd87fa41fa25fc2df0181072619f84bf039231c438648d7862a044246ac11f029123466a78e711ac513ce2b681fd068213ca441c4671df11d862bf893a8ebb04d480c448188662b0a0f6c1ed0485072624081c88e4708dc825469fa08e165a348c6910d3e412a386d0ef01810b6e16d8aa3071a0e5c51c44878902166217ec48705f91b0671c8bbb19cd0cce1998f33129225c44c5892111b21f6c4c381bb110207ec6a786270c7a182441944bf85be4232199c3330eca1d843ae872320921c32199c1fd1332334c4cc83f7132a25c4199845b930e10e43ed4333933225c44c584170236041c20a8333165a12fa199c33308b60bd414f88d0897f0fdc08d8113082a0c0c18c8c4b0aba3e0c25488d7097e1b0444148d1959215d46ab86bb0c4e0aac46a846911a1235e46b8c771329220e44188da92e338944cc48d791b6353446b488383f6220a228ce4b19a2045c0e68e5d094e1284025839f08a22ae23e9c47b004111e618587d2877f35ec23d8e23077e167222dc52512e1101623c8feb080a116a4ccc97b15ce24844c589871102149c2338ac913322362596c51f13212c96335854b12a52b9e7688ae695f73cec76b8fa095e7)) (q (ReplayFast.packedGroup 6 0x59c5bd82cf0a810efe4df8069081e0efc23f87de881f262c17ac92d1365084e27c88ff1aad07be2ba86bb0cce26742074123935a224200bc3bf132100360068fc7024601a42af89bf002e07bc51e889713e616842608cc50a9a15a446f88952016214a0f7c12300d215d435e8449137e22344d98d570c3a07d44114017824601a400b89b3114d005e49289bf10f9003600681230ada144c00b84d70c6a33442ab84d0802f15b4289800d024626fc034857503de1aec35e82130c4e0cb418e8c4b002e27cc2a54017802e3934475400d801a15b47a3400d8246264414a856d0a26048c4e3824306060bd4034857509a61af4446800d0da642b231ac6e3138509ee097827a8a97157c6ab89230eb6222483c883689a715d477387de8893221c42f88c91aad0bd62a581230892134c70a86e31cb60cb418e811305e9134e0918069131618d449184d312960b5c4a6463580d2048c224801703de269472685750d76189c2af8f01134e0a7c73181070556222a2a5ccd30893048c03489bf124a264443e4123903e048c7e381231c2a396c31a831d02261124240c01f1e31112618e82f59896393417a4123927a01a44df8925024624b449d4123924a26fc03481cd0902048c23684a08247157c09185a30982152c2b489bd089207a24efc0cb14bd24f60348925137e355c496c481024515be4948465126913e62af84f90d7615bc2a3903089f3199c27c48ff8b0615fc49648e385ae24f2453c8e3114e23fa4c0cd570a8e260247fc8ff098126062b786bb1c8a260454c89de945b02fc67149e58aae279420c440782e2101a4c5c9bf1315270e1fb831d19ca269e196831d12e1268641c841490fb26cc6ab41ef937e07ba41cc4af07fa07ac0f646af90de20e20f7cecb0e8626820f6c2a503dd07ae10483f3048607b40f58fb889a7269c4a686af10f9084e2698557042610624cdc12d02bd0b064cd82c0935b14a4460488b9192217c480909711cd2226445846908c2222241dc84908d220ea454c85f11f62adc473454190be239c479846b0a81227e66987da911b13cc4df855f11523b34446488b913e2adc445499f864614224cec54f1aad1426284899c90df2f5c54882291865116e437845a8dcf1b9c3e9498d920210d446c49818abe1aa4589857f1385218e2af898110c6267c55b89ca93033ddc4d48981135a2282207c40f10c62c4c4f144f989f21aa23e0c7c1131a10cc4bd44d38a26134a511c42f1eed276e45484671131253e4a7885883b7355c56b81da92af28c451182231459253e53089648d231a447a44379929e258c1bc895686370c6c7a34843809239ca3e3c4390f8d20de41b88428f9310cc3e4485390a621244ed883e86170c2c559483788c211a441b4b8d8ac237124a0c5830afe25025c3cc790412165a5c0c02904d203dc213493b95ae168c49d4b7b925211ac4974b63926e119c497487590ea149c4ae4b59986e103459d4b25964a22fa23cc7d508f21f621b6c36d094d2b2656484a096a7278c7e989dc8fc71f8c29287fa967f15847f348ff8afa23fa57fcaff0f712c962938a1095ff149c3fd4af19892305410e8be695cf108c1614ac9877a0fb2521c21f18210a061a282809483290410e8a4285030a040604ac5980204fc5af4ac3a25617140628afe94fb29f479a8a6f04462f3a53ecbf514fa2ee2528c04f066904de09b822314a104de59a813716c5228e26688a29573031c6894aa38102021c1d1460b8c1608ca4d7c607046526467ec89908dab04b436a4991932225ea091c12320b925c67268970934b0cb408d8e6290fb21f44d28461135d1ece3d984650f61238e2b4856711c52a661828ac894bb351453b4a3d9fd242b23b1cecb0ec5281e2918864940b0c0c7a347c1931a1f6a3dfc7bf08561f024f3c9e71cb2279608d81131c992026404881703ee21724edc569048927462918874903f1f4c05c881e935b14a423583050a811d7606a875c912703144d641d181ae0742045c0c501150afe00f82be813f027c44941c181aa070242ac41310a9235e76588d6802f009400b444f80f6113a126c5650499032612d80c88b6710ac2d949c980a634824ddc3ad1ebd049e0488126848b119c12249ad8072382244dc19721650afe00c82be85270644149427f828a09fa449c09d19f121fe06991148017064400541c18322070201ec07f007918a62c1862890f7226c43d887f086a224a2d4c0691aae16a44e447df80d227cc44b8d56860f0c2418387de85eb157417a8413210126863b18d56933301a426049918ada26624c6c42f08761fb24c5c9251aad048e231812292db0edc055416f82de250a4a9d05b12010c7e18f83a89047160c2bf88229277276c21987fe91ff15fc4ef842b1409238e4ed842b13fd237e47f88f0910f237c476846b11c517261db85c891070134014487d88ca11a44f2487990f2119443e486f887610d43fb46b58b0615fc49f466b83ea20ca2a0cb2509f3153c20744f38b0615fc4374489994a1652203ce7b058904160148e4d1c3901a60348105203a206a101c69f0912165a082c341203e01a627981051f8e041403487650406101c441448984fa0b12203c1050cd601a419e881f0cd6262c5a9806909f20414096833d09e61ad4190876509e215044d6861d080e041c0f88643110e122449d82d505be) (ReplayFast.packedGroup 6 0x2d8c233825116990a8e14581f50b0e1aec36286150c4e0a8c12a446793ba119c50047dd88fe0d043ee480b8346074a151d00b055a0a8c14586430c1a23d430482330282063c6f7846715e920262b28ebe8a8b033468a43958a8a01d20adc0e102b50e4e6088c4704462a92143c83d11d207d4447423588a642da0f9c5bd07260e541d9807f018e3eb46db81bd03e608d41438c728fd301f46fe47e19c9a133a3efc0f30ebf111c44d466ba1be19ac48489b710cd19ae427890911610c6e2b6831b00190cce3af899500d21d7c4ca87df132e236449082a1066607c46a78f3f0c5a1b142b8862f130e264421c889e866724843af87df132e236419989950cd600341508d4f1e7e18b436288d30ae218bc4c8466b910219ac46c47df92921d7c4ca8d550d8a190c4198881177a24823edc5891fe613023afc75f12411f662338109085a20342fec6270cce17f23afcf330fb6236444082a10ebe261c419900b0c4e18f483d89488ebf252441988d90ebe38944cb82d7126622023afc75f0fb21f4c4cb47d991b23ccc3ed897b02123544313863d10662ef4440451b8a46146a2fec2ab0aaa1042128c28b03ea09446b29078867f1dfc4ae429b91420a2c4224065819a01920ebc1331a920cfc40581d705361f7c40482b9102e096c10e8f590bfa16e468b8b030286001214dc13305360dac10a429b90160cfc40f829b0fc21f6440747e185360cfc3f08d09015a319c09e8b7501ee38842118e428fc31f8414dc81f10160cfc115822503ae1fa414d88168fd32ed415c87e883af0cfc0eb908a903f207c0eb813310461f846338041027a2dd421180f71e41208e0348858903f04cc40f47d9843a1f62405c1331016207e1b2902e90170cfc099880b1c0a038c65f807510460cfc3ef82b9102e20240eb881f06d61f8240fc4f1103d208e63181431689207e0348221097a135c427480b867e075c09981b5101630f415c814317e22cec77f8d0901ee02b40728c3b092a0dac21284231c423104252860500d2212c1108bc6901730f409e8b668fb308945ef433f826635246298143027a2d045b78eff1a7a02c407180e518a20d241a084250846435c19f41d78266075c629814316823bfc1b5857a867f30b457e8bf918aa01e419f41d79016075c099834104290cfe02b825b067d075e821880b09b204cc6a481d70a163bfc03a87df01c60ae440b881f02861f6458180c917b9207e0028b3b01922c9a40bcc0902862cc20ebc80b09b204cc6a48b0517be075c62080c9101f302c633813d05722dd20ebce050fc103260eb80c9043a43d2405c133101601d41b58576901704cc059880a89f313e440b88cd03ea21ca405c57706d63fdc039480997ba050c59347e9964e04d45ad437186e240ba3f0cc6702862d223efc7df026a04f45a347df9622050c5b947d98a1601d461e80e102862e9a3e5c41f19651f26034856709811f1e2b28f56863f0f8418f47c18842329a3dfc41f194d1b361d6838d0d991ece019805f139e03345d2479f8f3e1ecc3d741a3834606942cc47b9828a3cc409f8b0c8c33295c58487b90c32050c52647b99612202c51f47b385161ee23d6c899051625423cfc28b0fa11e7603a86d7214514de29b80bb19211e5603a80e521451e4e13885968d6f01a435b441b80de3de420d476d8eca021c0428f910f2914863b685210f251dfe426828b115d1b7619283170dba3bc22abc557096209ee625827b00511b7609782a70dba086a3adcd4507451cde2378cd71d9d1c6638c8e6682230cec088471999aa3b3a371ce6b0426270a1fcc3f91ff6401a369c9d112c1145648d825112c5143e86e850f17a507f614a81fd0a2a2f4a357cfc5135518e682889008c6b256423389508ac30a2c43241fb922207e42b041f783ee348c40841f783ee07ec40d43158ab60a9487583148b93149c4084561922207ec40745018a021e740fc87ac854f0a9c7b9454b8b0615fc3e5430b8ac211ac185432987f641c4194811b0839150629381fb167d14060fd879e89f312ec4044315862a42c2269c04506690f8e1f18cde89a33f9467344b78f7e10cc21c88ec88f31f1c3e4892a88930fe430888d6859f0b3c483440f8fc21fa418287d8860f0c1c23c440592de151c2a88f5487fb009428041ed896e07b21fdc3fb158d0f9e0cb8718877f09ac2e4433f81aa18e217ac2ef13750b3611b82cc859f149447341efa0922042076c1f5115d005e1f3806b01d900360068017133e0b3c0f782f5067e0fdc4d0433f9c4a1b8a17ac00d002e267c1678069137e0cfc4f982f4867f0034109801685eb15d435d86270d7a38942a542cf80d2003400b81ef0ada0b244df82cf042627d414a83f7134202140408e5b020e0bd419f8aed0efe119439b433f90f210ec3d942f58b4625bc39842cf8ada003400b81ef05920a5470a8839205e21bc619808501022b9437942139d960fe4735861107f907be6698017801a229400b87c1001a12bc26a856d002e0b24006829503de01a481782130d5e0c0c167421380d20c0c4df821283df00341a08069002e1f0417a81ee802f00341a0833f002e0cfc4df8069124a0efc4968990877f157c2d185a1098233142a689e3085e2b34419433f801a22941df41ef937e26040f742cf8aea1aec33386bd10c60cfc2ba86bb0cce18c44c2840505aa))))) (q (q (q (ReplayFast.packedGroup 6 0x34942fa842518022d7c1c28d1d17f22e0c7b28199165e02a4071c173174502a624a8da4802f16fc0008bfb01be2ffc06180d901c22ba45d1842518022d7c24a84e90b7a17d41d5400181be2ffc00080a9014e0ec460385dd084a300400b80e314ee2b1411e40e397f203bc07180e106ca2fbc5d182e5129108f6005855b01de02cc05780b1015a29dc11e8ba31c763a6c5748bef14ca00b46be824721a22faa11eca7701be2ffc24a823d00cb29dc077865700ca2ba406e8a64802f037c5ff8001084a2d7c60083b1180e177460280ef04f629dc5628017070a2e8c2ef84950cea01a4220400198020004005827b14ee0edc15e8ac48b8b0bc462543b78002002c53b83b7057a2d7a1dbc0df17fe005c5d183850bbe19947c44385802e1b1c5d14017801603bc05980af016238ec57486570b56349400b8b5f1a3a2e0c73d84831fc5005e15e800a800302cc05880ad17f2000457480171746038474d8bef04ba0e140cc8284870b29dc0168bef00f2002c07780c30b8a1a7463681e11cf1005e5fc8c01076e29dc0718bef05ca09740c7800115d203bc06f8bff092a0e1403c8ab90e9e1d3400b86e0876f063c0008ae901de037c5ff802d1802125413cc485047b16c42fa8da4800303bc06f8bff0186036406e80db14ee2fbc5d182e5031e300413c8001047909e624a81471b26121211ec05310fe18d2005cf8b001503ae13c80ad0166002c05880eb17463a6c5f783b714ee03bc2ea8eb30496091c11e8bb28bab002c2dfc3b714ee109456242798016037c5ff838b071e0e5c5fe90bb17f503ae1db8a77005a300400580ef01be2ffc24a8485028e16b42d885b90bea180c5c185bf17f609e41c5838f01d516fe1db8a77180200b407784850b5a16e4274c0df1bd22ffa1dbc0d915d2037c5ff827b17f60e5c60080e11746125400580ef018637a42de85bf0bea19941e980a71bc60e1609e8285884a2d7a13dc0ef06ca0cca13cc0c30119054e5c180eba19e2ff2005c0df17fe300c033800a8157300c033c48f180100c61c58397070a0bcc5fd400b81be2ffc60183af001600c45fe82f901562ba406c80dd14ee2fbc12f825900ce301c5f5865f070a16bc1ce827917f631b40a940ab9806037c5ff83af01d616ec2df85af0cca019c5f780e701c602ac53b40eb9806002c0188bfd05f202b40758a7701c603845f78ba304be09646038beb070a0e2c65d8f5d1ec62ecc59790e903be220a075c03117fa037c5ff83af04f62fbc07380ea84f70be4077825f00ce301c32f83850b5e0e2c32982850d6503ae0188bfd014a037c5ff83af01de030c05585ab0b6a19f4332870e81572e8c01680ef01d500c606f8bff075e03bc055865f0cba16bc32586550b7200c45f780dd01ce038c5748ba314ee00b4075c485180100c607780df17fe097412f825917f2301c5f5803115d20e3c7ae8bb303be37a45fd85dd00a203ac53b80e104f60edc5d1427b816602b4178836500520d1c27481ca81d71a74329403197d6037c5ff80d914ee03ac602803119822eca075cc0701de037c5ff84f10bba2fec019838d02a60bbc334830f04521a42055c0ef01be2ffc06183d3071e2ba406e8e3717dd002e06f8bff18060ebc0308ae901b2037406d8bef00ce29dc5d180df17fe03bc06183e900a6197c32d85af0016000402f406781de037c71b8bfe80c3037c5ff8c03075e03bc061807900c22d7c02a819b0155018606f8bff18060ebc07780c3016602c40568067174603847a78a7717de014c01680eb17fa0be42ea89eb170609ec68f806084f729dc0168bef01de037c5ff80c3015a1a7463686390cae16b42da85b90cca02340e8827a8c7303fc2118c010c0a051459745d5805a03bc06f8bff018616ac32d806107a6074434e827b872e301c2ee8bfa81d729dc0168bef01be2ffc1d780ef01620e3c4ef8f1f048e08f463640679806064403c80df17fe0ebc07780c300ce02ae34680ab0cb6110c1e9838b071e03aa033c1b501de037c056805314ee038c2ea836b00ce129437c90e306820cec2118ca704f51756252875881df037c5ff80b3069230041ac834b06ae29dc5fd8c0501c6036407082f10bba2fbc5748ba3180e125412f8639180617540c88cb301de108c02a8b5e8c73037c5ff8c0106b229dc0718bef06ae30141a58bfb0bba301c12f83b101c22e8c24a80d915d201e4061842516be015409e818d1a29175606f8bff18020d2c5fd835914ee011417880ad189503be06f8bff075e01e40618f5b01560e2c1c7844301d732f45fe40e58baa048206fc0c301d6037c0728ae914ee00b40778c070c72203402f86d9142e205e1a9835d17f61774602480d8b5a16e40778c0701ca29dc06f8ae901d62fbc68b808b1019203e7598f5d048e20365d987bf84f22faa31cc0e514ee03a45d183e9828e3002077cc0101d6039406f8ae901d22e8c0778bfb14ee00b41a9848507d216b42dc8bef0162022c11ec23d17d50fa62d685b917de345c5d943b79ec62cba077c36101d62fbc12f80e514ee037c574802d00f203a45d18c01028e0edc2128b5f01de0ed45fe839918fe11dc1f440ef831a0bc406180ad13923dc463680ef0f7e39da1dbc0e514ee03a45d18c01028e03ac5f7825f00a6037c57480790186300c24883b70322345231ac65b1f11119e31c89db0c6a) (q (ReplayFast.packedGroup 6 0xd2400180a517f602a4061838b07362ba401c80df01cf195c0628e068187000c06180a9980200040548d3d014a039c5748a7717f605fc5d1829101dd039e00080a91a7a029453b8bfb17fa005c44940af84ae0302054cc01000600dc1b48b5f17fa29dc0528bfb006600dc1a4801711262ba40bf817917462e0c6c78484814b000c1b08036800702945ff8c0101522fec02780e7092a2e8c08780a917f600dc001876506c63012001cb5f006e2ffc0548bfb01ce300424a8ba300060d2400b83b1079e019c6038bef06c60d946028a770d5a16b42dc880f015d039e0548bfb17fe00dc05280eb02562d7c07383ad17fa0d8c1b2808700ce2994424412b809e043e07b810e81cf03ac001c003180606940548bfb17fe00dc00b800106c60d941e38c0514ee1d9406880c104ae344407340eb81522fec01b836514ee2ffc5d18003180602a45fd8c01006e0d2400b813b15d205e45c1818b1bc617cc2ec812b01d504ee06a8017005a195c2d685b10b7217d40468e8b0c060e2c0a9412b800603be2128c02800730045ff80370002000c5af8d3d14ee04ac0778ba2825702940018b5f01ee02a45fd804f021f053408e40ef869242740d985f680072ffc60080370692005c0cd812b14ee043c69280ef1a822e8c001828e825702a45fd8365006d043e1a4810e81df005c077410f81a20ebc2478d9c815330045ff8037069200040958c03021e2e8c0548b5f1a7a0a4453b40a981aa0ebc24780a9170603d42e540a982f202a4574410f81ce04ac6018c0117fe043c5af83af091e005c0cb8d1d0bbe1a142398443088e32ec5fe410f800234f40878a76825704ac5d1815502562e8c2128b5f17fe005c53b89cf0b5603be69280ee82570a140c68bff1802005c6f185f10b7237a457481790f462e0a087c01702fe382c5744037806e053c5fd8c0114ee03e61a98332806f029402782f1066236f475c803716420004087908f004602940278dbd002e072c26484af14d2090c19c8dd11dde1ea201bc0a5009e36f4178833102f62e0c00080291c9a01c407c82bf0bba301c60081d5097600dc15f8bb31802000414b80bf04da09c47088beb17f2403c165887b0ff224740fa8826806f29dc5d9838b002e2fbc63687a1006e16d45748665073e36045ff40f998020bc40008103180a1dec53b835d01f22994416882f085615ec41a40f9852e02fc139860081c3013c07c81630239029600b80a517fe3004070813b0256045c3eb412b814a2ffc0e08a77180203840958b5f0276005c24a8ba302e62e0c68e8cb50b62195c05741c181c2053e0008846827700041a5835917f629dc02780708257038460080a517fe0004095834b06ae0d645fd8c0514ee104c0a7841a825730040528bff01c2102400b84251806123c3eb843d029a19c44b58ba281df3474073c1731705038607380e081d734745af40e786c63852070ce1506460d042bd90dd180902960528e1481bf0da453b40c380020ee41f740a5814a000430740af82fe2ba2052c0010776404a04bc14f1901023e68e8b82808334445af4017802e2e8c047804117fe0da4057406582aa2e8a020c041026635240208017174601940bf8b2e80cb019453b4041802e2e8c000813300822fec095808f94ee30040a28181165d018602d8332808304cc000804106920d3c03a8a7680832ba400b8ba30082018404780b71921023e00b8ba31bfe2fe40338a7700a6032c03c80011bd216dc32282971ae6095c13682730d1a025c5f58c07033206546018a6316be2e0c5fe80ff14e101860208a7717de2ba403083970b76197c3598f5d0d56091c5d987bf180d018653b8303026616bc3298c6d00ca2cbc0268061158a108c7904061965e03dc562404195d20184021804117662cbc0478c05097a0e5c01c80a50c960c4c2068c00815f04cc00540a58b7637a2047c13300020dac03a406182660182036c5e10295019e1d883af180e0f2c6014017826600041f48a77002e2d7c09a8d2b165d0186000806c80630e5c23a401787d229dc0008c01028634f4597400b80ea00060758ae901ba2fbc0008c0300622e8c06f8bff09260ebc077800b1a4e17da005c0eb15d2005c06e8bef0002300c0188ba301be2ffc00581c105ca0af45fc4031801602cc05780b11c76039c5748bef0062091c3678bea806300c42dd80af016202cc71d8ae901c229dc016806101be2ffc0618e2914fe023c5fd8bfd07163c32018c031165e02bc05880b31c762ba40708a7701de16bc32b8065828a3002018c0011806002c0b98b83032e019401881e103fd00c605780b1016638ec574807901c229dc01680e717de037c5ff800118060ebc07780c318da2ecc3298ac3049616b412f85b9180e29fc047803117f901960738bef015e02c40598e3b15d2038453b80ef01be2ffc026804f18da2ecc5fd86530496359c71440618886037c5ff80011806019c0328ae9000204ec05280608277030c06f8bff01de000460183af08e61a0433083d881530e5c82c8de880cb037c5ff800118060ebc00580dd01b62fbc5d184930322005c15e8bf905ca07042f7867d08e5005e06f8bff0002300c06d8ba3092603745f780d914ee03bc06180b316be04ec1d585f30bee16bc33287b300ca07445fd8e1109c6301a000c0df17fe00045fd85bf002e29dc4e785ab0b62) (ReplayFast.packedGroup 6 0x2fec2068c03003a2ff400b80010012301c6518dfb15d2020c1c88def018703cc5c140098006022c60181b1000200fc1de8e81036a00243b38db2801300745fe8beb0a322fec0008bef01860dcc6968bb30472184c32c8da70011030e6008bfb180a0d441b48332811700fc0468c030362000401f83bd1d022fac600801d17fa01fc0018b2f002e03340458817180e1094132907d16bd022e0018b2f005e300c0d88001007e0ef47408beb180212142d685b91b7e2ba40458bef04e2384a01fcc0100062cbc00b8bff092a00fc53b802f15c500fe0078ae918022ffc24a80d5180606d40338001010237ec60381b1003a2ff41e3803f01823a0412b827117d62fbc0e8866305ea1a0c5fd853105e20d946fc406780060d24032c0ef1e3900fe00e8001194606c47408eee8073110c1c4403181762ffc53b80d100a6000401c8bf9033200c40338da30bf62faa018c017006100e600b8e9f006329943d5401d800600e45748031007e00745fd839d06ca043a00ec2f9078200c40328b83003a300c0cb8003165e03cc01c8ae91802005c6eb85cd1a4a179c31d816d16be110c1c1839b17fe0a0c0614031803a300c01c8ae906ee00c453a8bfe818705445d1401d80722ba400e839d17f6030c070c1831745007600e8bfb05fe0f0c0018b2f00ca2e0c0798c01002e375c2e685e7070e0c04221816d032606545af8df317f1030e0018b2f180201945c180f3002e375c2e8818b05062ffc07581af0185007601c801d15d101960708bff180200e4574806518060f0c2298f1317f6000c597840d007604a45af8175174612543ae412980ca04ec601406581c22ffc01c8ae91802005c24781751746064406a81bf0bee19940948bfb00ca1b22094c0d5091e005c0c881bf0bee19941a586c8806329dc068803081c300e453a8ae8807330040018b2f002e00e45d18129001e300c0708b8308a631fc5fd840d02762d7c0788def071632f209dc45302e1038601c8ba30252300c0018b2f001e3004079818b018606bc07585d106fa03845fd85f118fe17a455e40eb8be603aa01cc377029a04ec6018a77180200e42c88b8280730be40628003165e09fc01c806517f505360078369029a32ea0a7c069087d04a61bb813b00062cbc01a8c01002e00040638191092237dc007838b06d204a20a6c0010782306c1f8413b94ee0314018412987820fb2018cc0117fa000c5978a77005e005c018897f17fd039e53b8c0117fe000c5978017005e25fa018cc0114ee00041dc803107de000c597802f002e0e2c1cd839915d22fec1a980e6806329dc000803106c217fa018c48d1802000c597802f002e2fec1a9840d2191003e0018b2f006a005c007803100ca04a453b80e702570e2c7f441298196003a087c2f31ece32f2018c00f002e000c597803517fe30045fe838f006229dc065c001193d00c61ac80e6801f2ffc5fd800f06963002007cbff17f6005c0018b2f180237a42dd85d1019610346eb800f006103be212815e8073021c0018b2f006a005c32b80e7071632f411a844300722e0a00ec0031cb6012c1ce82f3066e021c077801d20ca042e726908681df0e7485d406586920bcc00080ef00ca17fc5ff4065879a0d2400180651cb6011419840ef869200041cc877b00c900e60018b2f01e616ac2d685e70b7205b40008197032a300c5fc83c31dea3a7c01c40e596be004e0c68003165e03c402a80c7006a01fc00b8001145228ac09080e50bae176465a848d0b7233fc2f98f63021a042c1c5839108122fec022836f06620fac1768c0303e6004a071c12116bd03860018b2f01e6005c60080e11bae29dc0718bfa81d7000469483b900062cbc2f58db101d62fbc6d182710a6903ae0c5801701a606fc60080c3092203ba071c2f3008a0dbc7b440e180062cbc0c5837f17fe030c84e80ee8187062c0018b2f01e62d7c0618a77019a188c13f85eb17f605b42218c7e818706d4001815f16be2cbc079801719022fec6eb8dc30b9902a60698dac814f005c0d781a516be0eac5d140a5939e360c366409780661212047c353180100de1cf8036811b321453b4003800606145744003800605ec5c1403997d6022c5f7403786c23a62001c037174600e453b802d018a000c24680170002180c2f985f10b5e16e432b808d06920e2c56484a6806f00e453b802d006e2fec001801702e62e0c4a1808f17fe0bc403280e707160e3c6458bfc80cb2ffc0328a76811f07340628053091a005c24e8c7f18062ff41f3844704ae1b941dd81ce80cb0d64600403980ca00e400181b5094d00e6001803717f600e4000848d002e0dbc04b8c81196e2d7c08b8ba3075617cc2ec80e1011d00e606580c717fe2e8c0e68c80806f00dc06280c700ca29da01bcc01000200dc5af80a5014e00e4001801706a6039c449838b17fa250c65e40a79a7a29da052c173174600dc5af80390006123400b80a5071602342de85f5037e064407740a582e62e8c04180390006123400b8001014a02342db85bd0c8a17d40df80a70322063c6018bf9078e3b8c2e78dfb17fa3bbc6d440a5872e0e445ff80a517f900de01c8017006e16f46f4808d17fe0e2c1c88bfd197a110c0528b83032604a2052c3bb00023b8c0b98c0317460a4406f83ec806f000c2468017196a17d468e83ab01c62e0a001c017006e))) (q (q (ReplayFast.packedGroup 6 0x1c5d1801d000236ac77a8e9f1dde29944184031980a000c597800b14ee00bc00e8bfd002e0eb4068835b00be16d4332803116be109405583d88063005c0058a77180a0d6c0018b2f005e034402f85ab1a4a16bc1e68765000e2e8c000811f1eda34740cd8b8318060f1c27d81610061002e0658c0100162ffc00e8bfd00062cbc00b8bfb00760bbc1a5838d081a0c343268673006a0dac0a78c04806b000c5978bfb003a2ff40058bff071a3004206834b006a1d6c4b4403580063972005c0071746002c0e68c7c80170da40054013800e326c5d140078026003c574803717f60004003838b1d55001e009800f15d200d4003805314b9001e003801317fe124c06a801d17fa0ecc0c8807f002e3454009800f15d20204003846d0002095c01e8b5f008a301c12f803f17dd01161e480c1084604c201fc25700020a6201ec003165e001c0098bff0926035400e8bfd07660f5c831865e806f00d4009800f15d2001c5ff8493003a2ff400b80a514b900d6003801317fe124c06a801d17fa0ecc0018b2f069200d45fd803b05de0e341e9865f0c96426c60040358692004c0038bff092606440018b2f06ca30040048a768027300401a8bfb003a2ff40018b2f000e00f45c1805500fe0ecc0c88013007e29dc01b8045088605c202ac01d17fa01fc01a8bfb000e0ecc0c88013007e037a022c03517f6001c6008003165e10342488017008a19bc02a834908790156600801d17fa001c01a8bfb07660bbc00082930cfe19541bd83bb1b4d011600e8bfd000e19f4149403d81e6111c1be8f61213d004e04c8035002629dc01e8a7717f606d40018b2f002e30040b2840d06a610743ea403d80062cbc01a8bfb0076001c00b834900be16c43398c01092239fa009c36900262d7c003846d003a000c597803d01e62e0c7188170807b004c5af804517de32545d980a3013200d45fd8007032200745fe801700aa2fac13281d9180e00f42a185f5091a06fa02ac01316be01145f78257010a0154603826b17f206b46814055803a2ff400383b3024a150c0d3848d0ebe2e0a022c00104ba096412f8bf917d6301c0428daa802700745fe8003165e04840228a770026351c5744045996a16c42ec85f30132095c0018b2f006a2fec01d80070322005c000805f00ba0d241dd83f1091a01140e14035800e06440018b2f002e01545af81210bb232d42f985b1006a095c04c81bd190a29dc022805c806b001c02a8b5f00062cbc0788035069200745fe83b3032201fc00b8d0f1ee203345f7878d14ed01566428a7700aa2e0c04181a71802014c00e8bfd000e0ecc0c8807f002e000424883bb015e1512032c35d1801015653b80cd00062cbc029801d17fa001c1d9819100fe005c2238a33213e17b42f38db70bde095c0de80458512384c5f740359802001c0c88003165e12440468009805e09e2003c1b5003a2ff40018b2f1806300400383ad076a2ffc6038035001229dc01784850b56349421280e2801306d4601801d17fa001c1d68bff00060da40048bfb084a00de0018b2f180210340da801d17fa005c5af815f01e23c740878ae8806b300400180010692205c53b800917f60d446028f17084a006c0af806e801303bc64040079802300c0da8007180e002440b8a77006a003c0338ae8806b001c6038c010012205c53b8c03003a2ff40758ae9084a0392004c007180e00245fc818f1802300c00e8bfd00fe000c5978001006e29dc01780cd090a01942d882630bea27b401a80a703562ba424a8b8317fe09fc6df8bfa806f001c603800917f2300c000804500aa00dc12e826317de35cc4f64055980601541424045818e034c574829d17dd00de0038c0700122fe4600818f003a2ff403f868d0bde00d45748d390c96005c68a80a91bc612345f78bff0a8633a41b78c05012e2fea01ac18f002e003c05485db17dd001e0048bf9031e300400e8bfd00fe000c597826b000e2fec01b8ae9006a031c0078045011a0196029808a808b000c597803715d2031c0048bf904d6063c6008c03003a2ff403f804514ee014c69c8623050901161a48003000e2fec60181b500020114077806e806f001c5fd8c01180606d4032803700ce29da01bc00106b200dc5ff406580122fe4135818f180200745fe807f00062cbc0328a7700a600bc066808b99e61212032c00717f6300c0da800306ca0192003c00917f209ac0c78c01003a2ff403f8003165e005c181840d007e29dc0458007021e2ba4075810d071a2ffc72e83690ead043600e8bfd05de000c597803b002e0c3432685d30219043e1c88dee811700745fe807f180200245fc818f04d600fc53b8003165e022c0758ae9018e0e4487985c281d70d246a2408b803a2ff403f8c0100122fe40c7826b007e29dc0018b2f081a0c0c04580d5018e034c5ff8ae917de33a46028369192a2ecc26b841d1051025e00e8bfd05de000c597840d00760c4418684bd0716210c5d9408b803a2ff403f818f04d600fc53b82ef00062cbc206803b1a72192c186838b07220254574403f80a60d4c0668cf3012d00266008c03003a2ff40018b2f000206c401f83bd1d022fac0458bfb00761034177800914ee014c1a980cd012e16ac2d685af0c8a1924186839115d202046fd8c070fd20e040c5818d08862e0c0b88b5e8013000c5978c010116) (ReplayFast.packedGroup 6 0x354416b82cd0c49029e38087d2814b028c2b682c9039a029475d885a814b01a441f8b2d0b46118c36a88448147206c83580a3109a07dc2e4857709e22094282834c814715dc28685070e02270c70a4099860a0cca04bc57910b1023e2af87da811b01a46aa408b92ce216a042c79f0f5501be0fc828b08e226ba033ca2105ae2592032c46f1a0d018e85a84e31f3901763be87270ed21d04232862880ab15ac797405389621352022c5290b41010640a8851116607d448540178a02005a01fc3fb0e1900f60b48327074e279201ac069006200f401588f3006a23ec23185811aae13043178952807b00ac479803511f6118c2c089171222281c3e4403b86820cca01bc0690ae100d601588f3006a254c21986d50f8900d603485750d761a8431888cb122215fc01588f30062219411b803506ee14742a48553048a0b4c2cf8900806b24442bf802b215a38ac48b84670f9100b616b88ca805701a401a8907005a239c015890108d2217c46585831aae3f1c4c6403580d200ac4808cd30f8a10e42ba86bb0d2638541818efb122100ae01589071c2a389418189170ace24440348c74805700ac016872b001a12bc70a8e5b063a2aba015c90d005a239c395802b1cd60c0c2fc890706461b8a015c90d0ad200b42af88fb00563f1c46c84f7006a15c2015c02d11ce11942c0856d121a15a4167802b098100d635e88a8805b00b401a8916805b00dc47d8ed1006e23ec7fe8907122201a443288cb120200b42ba86bb0d42140c39140379ffa2444034857f1f6e3894480802d08c2355a01ac0691aaa1aec34989111ffa241c0fb8f488063281c488402f8ac2206a016c48d19c22632015c9b51229007616b86b6802f1edc3e181f50f4d004e100829500260cfc457884d120e07d40164013802e004c0fb801d10ca3b7463b401d8026005c00e81f704020a5401588cf0ac200b6287834103f900ae0098017209100760f7881a802f01a4009c295129e0804335850f03fa2f1416480130eca39bc5928a590056007400b402b8c522512009c2950402253c33581fd0a1e004c4a78295178a0b243cc891512ca00760e48a2111a22512009c2950402253c3358bc5059207f428780170026284200bc46708921aba009c2950402253c3358a27164a117c48a4011a0122802007c84b12b6280c455893904a2240a000c00f0016001c2bb8349054e0004009802f002201a46758031002e207400e8aeb146a33dc0168d19005216ac015804d00c6397c0028109108100c681f800a803b003c0038341002201a42bb88130002286426d801d15022a5419e824705762a1200ec011001e00042bb834100d2286426d8349003a308c19e82bb129e3062016c1e100590046017800f0002001c1a48a93002e0044580801d184100be007800b0026012467581ff189600b65738ca68023005c0038a93001e0d040058013000212ec1a481df1ade1b745808c57005a194c74b8f370b5616b461a8c591a32192412d820f002204ac1874017801e001c14a8a648027003c00080070106021403b8081010e1d945808a93184231645ca80c504c2005c0098b7118c2064c07a8620803b37543294017825a001c0078001010a1d9461082611526020458080c501062e540438c5900ae15dc009876d1f2210943768c5b18be10e41f34013817202dc1a0853e801f0d040058cef016e077436e84cf0016001c67780b703ba33c47578ead0aee0d242ac85571cae01240268e5f001e01a44f08915100622fc0848005166e091c59c400f96022a4c5a18eeb0d7e051462d400b85ba00342bb885906820a542bb82dd001a002c2c9852b000e25dc2cb82b5129e2a1461a822d1789002e003829512ee13b4005800f155a08a45f4400f845e08ac539400b989e2a3c1168bd4800f0d9426b8365000e010c763400780862c843f04003937e15a44cc400180060004601400380262fec00783610016039a000c0071746000c0098bfb001e0d845ff801d17fa0e3c5748017001629dc068817517060d8c6028765075a00040d283c70182109412b80408007005c0058a77001e0d240018b2f005e004c5fd836117fe034402f85b50cca007485c8bfc8027003c1a4800b14ee001c5d18017002616b432b818315d1004e0018b2f1802103400b800b14ee00745fe82ef001e00bc1a480071746192467f830d07222ba40ba80c31bad003e0058a77001e2fec047800f17f6001c5d1801d17fa000c59780170002300472e840d0faa004c1c581cd071a37845ff4013802e000c0078b2f17f63004206800b003a2ff40098c0305de29dc017800717460c34323864f0c8a16d413a8657170605d45744013801e2fec0058a7700062cbc00b8425083e05846008419081a0d4c3ea400f802600c40078ae88063001c070401380020eec1f68001077600745fe80310bba301c1da80071746000c597838b00262d7c2128c0307e212343ef81771705004e000803715d200d40098c02806b002c53b80c500062cbc017801703363db47a885d68063002c53b8001180a00c45ff803516be00dc574806500062cbc078800b14ee005c4308656806f0e7c74c403599120eec602876500062cbc0058a77005e001c5d1801d17fa01fc00b80010342109403285c71806095c1d9803517f206741ed812517de299406789c8806b0eec60287650016)) (q (ReplayFast.packedGroup 6 0x2442cc9091170e0b8403b80c100f601f431b8b891c76036406e82b7056a099a048c091012a2b2c65d4091804202545c38637204201dc0d884832046024425f4021970e02540be90210042114c0d584d0804301e403e85990b2a06a4295845500422bac15b82af159e1574254817b02ee001457081350dbe1f3437587c50a36030a04ac07b00fe01f404a8b87171502560be807f00f201f45c38aee804301e403e82c715d500260508097021a0084004817b012a04b41b98576812b306c0b840098d860d24246810f030a0254053809d00f601fc5cb8b1716fa002452d412d82ba1864377410f8f1601ec03c807d15a6113c1f98f9515a22b7426d836715b500861ef807700f601e403e849d030605dc0e7802115b22b4c22782770c7e2b542c68adc821b129c0c18177089e029e60d8cbc81431ca404b8ee107c22bcc03c818303021bbc18f800502121dca04bc7291e661bbc04b810900d61cd4218867918361cea04bc07b00fa028438880970e71028660d8e5b1c2a06040c2817b094e31fc2274097999a07d404b406b8c663ea202ec56d0025003e2b68069209202a2005c3630a5d001e0fb88ae8007087c5f0400180023ae481e80011d821e642908341014e1cf43b2800d03e213042b4805c8003043400084d5021a00042848003207a0b2400384b302c60282003c003021a0004284903d05aa002c27882c9001e3384233800700d61ad40ed406b87ea00443a386d2801f0a54006800f129e001c5e28469050d001e4a08295129e28bc0034003821a0004284800309aa04b42ac820280070cf408680010a1240f416f82e10a7e000c7be847f197627cc16a841f082a043c7e1800707420032003c9c1129e0542001c00106ce002a000c14505aa07c481e816508ce3f0c0a68019004e078c0ee9087052a0d040358ab1000e00044f989bf05920adc0a9816700d2000c6b58155155101ae0a68ca7084613c40a681dd06820514086801903c6009c84382a5207a05947e1846705c20b7c16a81f105860b2419e80c100d607141f1815d020e26fc4f981530b52101400188de81bf037c480414d829e40f40b2814d02cf051417082df025a0cf4060806b038a05720a7c04d04d2053c19d87a4829f053c0b2c10d1c2905160868e15028a053e81e814d83e202a4233814d029e058681489a307e9053e233862908f218720a6c467128227844e08629126e10043e74145828a12bc2598559123d0516086814d009a397400c906703e240f41a48341028a01a40b082c902ca08340a74165a1120b044ea859a82c30d2481e9067009a39741a0814500d211fc23381f113e6260c00189bf02aa355a0a2c295009a010c0248019129e051423f8161123d058e4ea859682c304b4099855b1caa05ac4f0816115162be45b68ab5172505860b18b59081a05820b1c005161e2c5455a8a4482c32e445438af716d206547938656828b0b246198c2f16722a1420681450fdd053e2ba86bb0c4e0a7c0a7414da07a0cec0a6415f855202a20a7c2a9006905368338c4b00520774844410da07a0c5c1928c4b021a053c265858f0299053e1b1800a821b0c9418b814f210e27cc1908fff052a312c47c82d5207a0c8c7e1846704120434006901b1176253c15a8c7b06f230c2086c325062e053c84389f305aa40f41918fc308ce0c840f88341021a22ec0a9c94f02a50436191846706420c0c034810d00d2119c480885f0b6613042b488f082ab023c46f41538da231ec30b851510ed054663d8964829f132c264800a829b1334164800082871ff427a87fa82771f141a687cc826f2c84743413183f21fea095cb19165604f4585412986b20cca092c4e309ce0a02090ca7d028603c208fc0ef14f904667cf8e86822f07e47f8410f882a119a086c9bf011d03ce0798a53151503ce55f813681df03c43dc80ef0272293a078cac1148208a41118b2281df1ee452940eb979a2fcc1108af081cf09cc3c940e592ee030a071c1a31b15038608c897881bf353c49b405b8516016c0dd82330b4e182206ac4ab0a81034e2a6803681a3234c00640cd8a4a11a424540cb8d2607e447e40c7886e10c44e940c5802e18a2061c825007f025c01f883b0186041c40d8583054242ac654403f9036030c08388250542160c04b803f08ce2cb4654403f818a2164061870102260fdc7fe8ce10aee00fc3088510818b209406181071036025c4248fbd00d220fc76f811708721eaa061ce5b012e119c06188591472216403485750d76206c4128b2d1011030e799809710921eac06181bb1055030e3d580c3107e206c04b88490fb220aa061c83f10361eac084885b103620ac79e8824815f0b1c4cd40ab8326434a054c0351229029e3b18466814b0c8c4e140a380a2228a04bc0a3012e029441f80a90f5620ac053885b0156123437f86fd086601a404686bb0c6215cc422894302ce209473087f50d72007413281b9036e25b2055c109103502a6053885b014615e442c8069103602a40838cdd104902a605181cd1335029622880a5066602a442c80a30f5610ec03480ab1c2a3ff462d84cd001902ae0548859014a0ccc3d5843b014601a483040a58152029442c40a9814615e2052c81b00d2396c70a8fc7020e0c0c42689b110ad028e41580a3107e204440d80a510b20b1c3d58109014e216c42b88250542) (ReplayFast.packedGroup 6 0x3d1c1818a22814b00ec0a2892e808b017401a8069001a07c481a8045137e01a42b3857d0ade1302022c03500d2017400681f1206a355435e857d0abe004c4948b7b008a21c204fc09f07c20174190819f08ee250c0ba84a4813f01742b6809f06363d1c19580a509923ad484340a580ba2a3455d409f87fe15b402e81f100d2355435d862715760294761401380ba0fe4068400180ba004c00080d103e2000401086bb0c4e389406f40138ada004c01086bd0002157c0a7800d137e0fe404f414f9ffa000204fc09f00b5053622b805a828b1024000844308c600da096c9052179048e270855c80c715dc6bd806306761d54711411182b23bfa087c15d0c320212086ced100b5040600c801b097103b676481ff0a2607847c040dd939a081a02dc95500b623ea06cc437066501f649980c280b7228402d89f900fa030c0fa88d11269016e06c858b00b5036647d88a1012a27dc01086bb0c4e353c49a40d386120cca066c6db0bd5031e03d868681830d2c19940bb900a04244f140af8446030a053c0a9018607dc07640a1845a030a046ca0f0a5a284a018ced91201003e35485850afe028448840018abe00c423380210d76000400780119dba1aa2007c4f3001e1d82000c6b50062157c23380210d761aa4018856d00421aec05480110c4e00ec6a781f1011a199c23f8001140a02ba01dc03b10e1023601880210d76119c2b6808d0152008435d866700d205846ab854f11fe10442a5408d88ce12dc008880908f100c601080691da200c401a808d0716029c06080bb12a90306010806908c6254405dc2a30185029e3658898811b029c018c0210d763b442af808d118e00c4354408d80421aec2af808d0b021aa475e87d2811b017404680210d76157c2438ed11c1a11ec6bd82df01761d0c816408d80421aec3138069001a07c404640bb87ba3c2425183c503060e92053ced10dcd0236053808c802300442159028815f40447bb9028814f217c6a787e6814b0a7c0af40a180d2023204fc5811c01027665485550a65025e64a878d09ad00ee291893e806f008435d80690abe1aa42d1858113f100ae04e88f6804301a401b85691aaa025c01d8e251c2a00843c788b7121e41240528a0c8043025c01d8e2500d235544608021012e00ec71280691aaa00ac8248a128043025c01d8e2500d235547fe8fc701a2084c0f889f9013e25cc44288dd08ca008204fc0970076389403485751aaa10ec050809f10d2048c046409f812e00ec712802b004300dc2a380691aaa157c010809e8143119466987e4813f01144e2403b80d2355404f8a09014201a42ba84350075028604f809707ee01a42ba80370ad235543c788b713fe003c21a8439141a263c3ff80d11cbe329c088409f80d215d402e800108b6334c04bc097013e01a42ba83411321027e04f80370c5e00dc2b48069131215d204bc097013f00dc2b480691aaa286c03485751aaa0d044f1842f0665027623189f8812f18bc01b408f88d6353c41280690552153401b8d4f1232353c15188708043331435e8020811b023c2a385510c3500260048f2a80ff00241df4077835206ac2cc405b92aa27e447d8845114207d479987f100ee0d2403189e92086016a031c5791c1a11ec6bd8577056e018c24f407d8536255203bc9f900ee27dc199807d0f021f4a03ec07d207a27ba03ec9e900fe272c4aa807d11f501fe2bb84f111f621140fc8955097633844d4829504020a6c51380cc80fb15e43ec82c70fe101de03b88fb126a0ccc03e81e9201a02344f7807f11f5023600681f1012d01f649a88fb011a062400681f100fa025e6a7862d0d8a00da046c9a913d211a431481f1001a27bc03fc4fd018501de03f88fb126a0ccc77489f100d215a42b886bb0c4e353c0f88077000101fe03488fb114241244f7407780ee00342ac84b10b823f54244407d83d2000203dc1090bf901e6512867680ef3f24006402588620cca010c0d305510026010800900d201ec03f87911c7e1a8c35386bd0d2a19ec04680370aea3bec1818e15004a01dc3bc844d086607a436a86f0804b01fc03e84670d49008600480250f36023435d86310041009601286bb0c2a1e4439480790e2d00960048069006e15d42b4878b00ee00942b6834108fe1f7410987f2804b002401b85690f16009405081ed012e0274004806900fe01f465d8807184d027600480370ad201fc03e809d02e232ec5b2809f17d9025e00480370ad21e2c03d807f00fa02ec16f8219080e025a050c3f30142029c05d82df080d029e0b883f3047e1b3c0118e39058902861f98241001200dc2b4878b00f601fc16f85390b3632ec5c2809f084a2d52012d03f0049027603d807f00fa025e65d8b8a804b002401b85690f1601ec03f807d05fa00945c58ceb071100960048069006e15a43c582fd00fe01f43608101004a100c65d83411966309a03bc0770fa501e603c807d0a46094c04ac1f50185024614580c2804301ec03e87451cc21d4a004c79700120082035c0c7066500fe08489d28043008403d8095007e1c243828de700d606d40838090812b1c2c399807b00fa025201fc021007e1d1204ac71f199a07d437b403f85ae00fa048c7130e1606ec05786de807f01ec03e82d10c6218f45de803e8043008438d874b00f601f43978f290e05008604a90210042)))) (q (q (ReplayFast.packedGroup 6 0x40f400e408d803a40f404b8b51149205a45a59085190d020e5a780f91c222d2a016c02d011a020c28f89dc8107020c016808d803a017416389d701861fb481e80610f5a0a5444c8a8903ea08545e64083803a017401680c301060b1c3f68951011a01840378898811b007436189d9132624ba041d043003901b63d680c2805b23cc00e805d058e1f14041806d085a319401688ce8107017415b801d011a01b4246858b00ba020c4a882c70f8a06ec5e080868107007402e82c7091a162c5e087c5085a021c0418b76811f3ccc00e408d803a0174046805d011e01b405382b7020e2ddc479814502f6027c5cc408f80da023c04a80a7885a23ca04ac08f020e01b42468467012a11bc0a2849712a21a3c0dd86432106231204fc19301ea03340554095811e05ec083806d091a119c6328b99012a06d424d86890bc6052407a80ab0bd617643ba4095973204cc8228bad0376061442e86b111862c1c5f182cb049630a46e5823e811f007402e808d858e1f12043cb57010e2eb2044c05d01123054116822b14f63814075408980ba088410f821d154e38146244087827204f458f4083826a2d3a036c06d1201020601280d302d901b600e88cf00da1b0c81e80c3120e243425381b50b4a2192036c8f3003a0174163806c80fb15dc00e406d8f8a00943ca810b1549019e000889880830d1c0008fde80170804020808b052a002c0334069840201040458295144d019e100804101160a545e7405d8af2007202dc001208900fe01f8900809f0e8c51d82db150629b412487b0808b042403d806c8077072c6e0402b8f8a005c3e3401d800201740228069015200ec01e802b0c5202a404a801c808b02a4044858b00ba019c03e801c807b119c231810c806f00042334021820a0812008ca49169e05945a8400b979a04a453340019c2a002c0088001207a141c1fe832d063a12044b840118aee002e005811b001600041968e5c80170fdc20b8113001600041fb8011074e279c076803c8023000401b81071c2a0c744b8808d008a37ac04f808e80173f1c000c3f71cb6041c0008f3300160044041801f010e1c9438a875102ba33240108e250f121bec37a8bbf0e7d00862c086e90ea21c9405a80ad01021e140e981bb08c2093437a8ade80230004821800b120e002c72d80011e66041c0108011052a0cfc027820117a5013e19f84f91032005c0dd824f01a100461fb80dd1cb6000470a8f33009e008400587610aca041c0bd80a7096a0bdc2888ce11f1e016c14a833f02ba02dc27c8819002e239423080110c7902de3e38b7f088a2f2a010ce5b000238542bb8021096a06041b685108043385472d804f07ee029a005c0010016410c25680211221029e2e2855c8043002c2a98e5b020e0aac3158697095a38541818edd03f6131a005c2011cb6000470a830307ee0a540108f33016e12d417b84b903ce002c77f851101c9002e0058e150606029c4648fb519c205840fb8b8c82c3240423488e6816f0fdc05b83150ab902de1fb855d054a0ca429740a79cb6385408380c3060607e410884c502d613d41a08a148043041c3b2872b04221724053400b800238542bb800b0002080472d81131c2a15dc2788e2508fa013c181810707ee338477e8295004202dc17181610f0e029a0b0c7070e421c743b58730814f084422586f280430c646258f828003385472d81070606008400080a9014e131202dc161206e016a032c4630ac616040b180648217018406140d58956042c06a4115822a103a0a6c1530299017e1a4805e82db0d7c199416b89fe0cca0b4c3550665059e1a8833282cb0d74199416388520cca0b0c4431915057e2218ce680b7116402d415d88ba016a0aac47700b5054e1ff805a82a3387c3e540e380c6038a0a7c063101505162318736822b12ec183410b8b0e112a080cc39171e111c61f40df82021572068c86d03ea2082052c3d1066500060008a1080cf0004033409f80021dda047c0010edd0236000872c811300044b240698002288202ec001128901160008748807700044f04037800222ea01ac1091bd500ae00089c08043000450e401d800222fa009c08d1415003e45a828b12bd00363e68d4f0f8900062b680c30002003405486d300760084362864300d22ef400e8cc70a2e22e2006c56d0152017403480010056168c007800d08ce07c481a80131245003e01584671ffa0172000c02b00421aec313856d00020174061855f202a003c05286a908ce3ae467083271e8e10741fb8ceb16421812007d01500421aec2af800d03e2003c00681f1008a236a015c05d013e00ac190819f011200d400080c30ada008435d86150152022c80a88c103ea0952015c09f00ba3ff40008035202a15b42af802b06563d1c49281f100421aec31386a920de023c48b402b8666027c02e8ffd000200d480a8069018615b40688f4706360c0c0158eb502de042a015c0210d76199c1c5805b006e288c015889d05462542068c0210d8a190c04f805d1ffa000401a9015018615b47648ceb164207fc7268c4b03ba421c02d9089028a0b5444e88f512a102962a8857f117a402c489409f806a000402e800d03e215b4054804580421aec3138d4f128d00d6022805d013e045402e8035013e016c7fe80a5066601a46aa86bb0cce189c02e80c30ada40d483c81f11132) (q (ReplayFast.packedGroup 6 0x9c03e801d0106010c2b280210002119c01a804f06e2352436b805b030e00ac04380c3007e274c4a888990f5a01e201fc0590212011458e836b018100d6027805d00fa020c1b88d490dae0ea44df402180ba010c03e808300420dc46a486d7075226fc02e8027010601f41b88e5d003a00d449b81bb123100d62338deb006a013401f402180ba009c00e808311c2019430c802b00c6061c01081210185008602e82b70b320acc010404380ee010a010c049025e1f040104077803a24040dd88ce8087017400e8901004e01f427880830186232c48685830086013c1b88d491cba061c1d488f30056239c04380a5061601ce04a8906809f01740138619056e10942cc404380ba009c032807d01061b5c027861904760adc0158599030e1084021402b80ba01dc15b80ff1e161662013c05d010601cc04a8001003a119c0838edd004e152c015402780ba01cc04a80010106025c096829500ca04640618a7d1dba0074233810700fa13c435a800700461f1c013407380ba020c0008fdf00e3017403e801112e9019602e82b500fa165c13e84e50d3d018e02e801d010614dc0738dbb030d016e0738f8c809f039c70940438092401a014c0830109001e29e8006801f003c06140059b723b246758b2100860014014404d83762542013c901085a23ba011cb3f091612ac486401b814200b4047801b00ea02cc1a3401f80fa0064013801f1896001403884b3004613c402f834701c22de419c80bd210a127c02d804f0aba082c0f2842302a601740af8083023a074c30c8cb90f8a18643e680c3124a119c08783f502021624314804d0c1a07d411888990f6a1eec094806480b70064013801f189603845168346809f0b14211855c809b1e7c3c187cc808f058c3f6402d810601ca002c0b3004e0d1c10b8019004e007c625807d005a00440029077058900b602f8c96800b108c3084003818629f400180c1025229ac51b8a87019229e2001c005005a1034001404194fa030a002c001000900ce1588122800b0014061401189c616542cb8345055e0542002c00500ba0044088808f0082016c03e80a105b2137c0e584e7006602a2020c05b0022023c002807d00c601740888001067201047ef9045017202fc1e39085100e2e0402680470482030c0198393000603e402740638022023c03e8005000200ea02dc011011e0014031805b0185018e0008fdf16f2127a01dc2d9099200ea02dc00101420b6402e80a1023201f408884e70006016c0318a7a8153030c02e81110232410400183a90229016e07c8a4317c5000e54d8003181900ce030806b15490046061800100220014019805d00b6020c53d80950232018e536821d052a2a2202dc36b00f90046002805d0022056468480b1000242f482280fd01f6447c10d4011800a00cc000801100ba018c02e82b10106014402d406384de086c0419044803b018c00e40a19f46007204fc0e30039025e361801c811b053c00e40899dfa0072041c2c70039017e283801c80a3142c00e404b8a1a0072008c09521da29b40088a888067001402c804b0066030c02f80510266025404190d480a3007481e805080bf02245db822717cd014600e805d00020d041638119028602245f34033803a012c0198059000a017402882c700be3dec041c85506e9017e025800500ba016400e82c70562016e1ba8855223d014600e8c49018608b45e6903d21d9012e00e8033000a0174286850b00960b1c02890ed0572016c5e6805f002d016e137805b0435017e623813f16d5014600e805d058e142c2868bf318223ac402f8051027e00045b08fdf208a03dc15980df0051017e00e8c1100ba0b1c42a8c0d08463dbc20f8dff18260a445d24051803a017416387c50186143486a8131176d012e01980050186017c10f801d0a1a017416387c5000204640288bcd0a6e012a02fc0c3043e00cc0028f430c7a020c02f8ff1003a142c4af850d09e221d4736405f803a001401980c300ba087c7a1863d0a160ab43158697011a0b1c3fe88e500be27f2046c083043e082c2788e6d09860c0c17582e705aa00740da850d00ba0b1c04b82c501f600040464097803a06d428680f7011a33847c7408d8232410402583a90fc5020e00e821f0a1a01744ae82c70ff623944fd805f8002014600e805d058e40f408c849f17c604fc2128b5c806702bc019404b97c6051c5cf4033800200cc02580c3045e08a41b18be68067012c02880c3003a033c02e822f04522f9c5db8be10a162ebc0198be317b60ae45ae813f03323c9c02f40518096001402e904502ae030c1148be3176e2f845cf829121f22f92025c01d207a0802002c01d000a01f42868295167a0cfc10081f71651004619f81f90ac213e2002c05100222d440468a49000a020c00081031652030c114908516790016000801d00222d442738b330a0e136402882f1066a3fd40258b29000a032414a8b3c811b00741788c9301663844283800109a5014600e805d169e2d2c07c8a4900a20b1c0394051852a2cf40088b51169e2d2c07c8a4905f62ccc0218b29043a030a008c011011a2d2a008c4f1012e2cf4008878d1492027c02880a11651027e0008dbc812f02345a580c3045e089452484eb166502360b38b4e80232d4404684af002213bc59982731f1a292411380c2802302546ae8010812b) (ReplayFast.packedGroup 6 0x7d4000807d09e202ec5098017055a025431580610c15001606180150026162c26c801900360254047800500aa0b5c3e68025003d001604a84d90f3e001401680610011006e00c8015001a1364005808f01120cfc00e81090035007600687fa803701f414a82010016001c1568bcf0c4e00fc31e814705d5006600c80150026162c005808f003604243e8401b80020a5404a84d9001600740f881f50f5e0094030801b000a009c5558a7d208a275200ec7d100020a5404a84d9004a018400d8005004e04dc5374019801a257200ac0c300160054000828d001500560008951002615ac667892e801b030c000800d12a20054009800b0ad607e4667857d000213d44a8886b011e00e43e64015801a002c06180110002227457d8930801b002c061801500220424047800d0f76023c29389930f990036009856b011e002c00a8109018607e43e6800d199e18ac7fc87ae802f023c40240158016030c27a81f91e8612ac00880171e92287c2b58014802f002c08b80c2802b1a6c00984dc8017030c005807d002e017c486400b802a01cc01a800b1202007426c8019122e004c04787c5003f018400dc01b191a1dc4555401b989a0e54545400b8016233c2b58013011e1f140dd83e51195006603e80170002012c04787eb0f89005e48380158002005c00a8fb5052a12ec10088cf005e01f42788007122e2f3c513801d007a2404011809702c5005e00080151f6a0a5425d8201119e00bc03e84f10afa001c5e780170006025c0698163195a2f244808463065e129c1cc81550299005e000807d119e00bc14a84bb0402001c5e788650afa00547da84f10a22243401185a508ce102c0da836d1791005600088f28017004448b40098a762aaa002c07d000a0dac0104005800a01f400b8051001e012c00a800b06e2041c06184f107c63e3c01d4005800a023c00080c3006a01b404281090012006410080070255006603e804b0035001603e802906d6000403680c300fa3514002808f003e021403a8019004a02c40208033165604244674033843a00cc11f8ae480831584172906c806700cc27c8b3500be086a014c029018601f409981d706e22eac58d8041175100c60dd842d00621c6403d846d02a6178446a842680570004035846700c201140a585e50c8200aa021c09d0a9e15443364041881a00043d6403f86d6299a01dc007067e39b434c862d055a00d62b088ce8027023c03e84f10a5a13642c5857d122200d402580c312c2200400988b9007301bc2d2814101a900d601a852d122201f427884d90b16258406188b900c20a2c0fa82330c0e189c15681070212396c5a94035811e34d2018c1bb085a031c79c402d812a009200dc01b00b900860ad805c803f00b402e40178222017200acd0900b9002e0ac805c80130adc02e400380020174001801500fa01440ad805f065e139c0058017003e002414a8a870252310a00fcc0d025229e2004c05d001601f4028815b002a017c001832f04b602bc54d80d7018608745358021148e002454b8345003d002602e807d00a2056c02f8003065e00540058a9b09c62a841d88057002e136403f8a9f083e32c41598a55033204e4004401f80fa0144001801f002d008602e807d00be055c08c401f811e00c402e82af02a2167200bc05d001601f4028815b00be000c19784e7153a303c14a80c304463112005c07d00be01440108003830600541d2805d0106000c178800100fa014401d80a302b605dc02e834509ce017c01a8083052a014476e80c300723aa453e842502a20554077829f08ce1ef400b8eec8007017403e829500020054028815b00be136427380110402002c001807d002a0d0c26f84e71546036c049907f0846007a00ac001002900861ea89b90132275a00ac01500fa017c76e401580ba01f414a805102b6017c01f8015040200845e780f914cd00860fb8040802b00fc03e829500be080400a80210083030c29e88ae804301f402880e919362f445e4809b17960534223817716fd005603e805f007e0804028829507763f5c64d81f717923ebc02e807d00a2017c6de801501d20eec1788a51052a3f5c0ad84f1038e07ac09282b70042140409d403f80fa017c036820100ba01f4028829509ce056c01f80298052017201fc025008100d6008857d00d100ce42e81090f5d00c603580470fed00ae4a8889901220baa013c0611496291401287ac8043009c2ad802109ce0b12010c05d00be080414a82b50041009e02e829500be08040198021823e030a00fc05d01063dbc20f849f1c4d004602e801f012e004403e401f80fa00d403e801f00960084044805300e1008603e801f009625f200fc05d003a00042338083003e1f343e28aff0189007e000805d0042020c04680e9003a14dc04f8065004e2404061801f014e0074233807d09e229f44ab839303e200c404a82cf0046241a00fc05d0042030c041808d01d2007429b809f00ca01f40158a7d04022c84025801f024d00ae02e8021036a009c061801d1202020c3de842d1132025447789510b4a23c2013c05d004206d4041809f003a14dc013806500fa00ac08480c301e200d61008ceb009601c2015c05d003a119c013806500fa13c44e9895101861eb401582eb056e18f432085990d1611b424c80d91132025423889d680571eb4079402180ba))) (q (q (ReplayFast.packedGroup 3 0xe04a8001811e000403e805f000a1ff4001800100fa017c061800500c2005c012879d001e0a545454003800201f402f800513fa0004047807d00be002c061800512be005c3fe8109037600aa000c011124a000c006877f018600040038201052a2f3c01280148007022406180010006002c03e84f101a6032c32881f90012161c01b834d094e0f34009808f0f99002603e84f11dba122a000c00900fa002c06184f1001a023c000806100de019a000c0010fd9005e00089d8802b023c3fd401380c20202006c00b12ba030c03e84f11232187c4b040098002275a002c011000a2304005800d000a030c04780110116) (ReplayFast.packedGroup 2 0x540da8f3d003201ec31e860911690066000846308d605547e58926802b00040018ee109423e3c0aa84630085004e0028017000a27f4001800d002600dc008800b021200c2009c0050011004600280111435003e001800d00160014001800100fa030c2788097141601bc45a4009811e1ff2003c8e31435)) (q (ReplayFast.packedGroup 1 0xc00280110b16003c005800d0212004c0a380150c7a001c17440158006002c0618627055a07e40fa88ac8027004400280130006003400581090186) (ReplayFast.packedGroup 0 0x2025c00280170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25148 : (runProg 6 (evenMask 217) (s25148,get4 s25148 0) p25148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h84 h90 h91 h94 h99 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s25148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7593 u28 28) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3503⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5255 u56 56) u86 86) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z6819 u28 28),Z1177,Z1177⟩,Z2437,Z3754⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z6999 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2686,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5684 u56 56) u120 120),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1897,Z7320,Z1897,Z1897⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5109 u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R (R Z5872 u56 56) u120 120),Z974,Z974⟩,⟨(R u107 Z2228 107),(R Z7650 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3550⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5289 u56 56) u86 86) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1242 57),Z6862,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3803⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5529 u56 56) u93 93) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1750,(R Z7078 u108 108),Z1750,Z1750⟩,(R u62 Z2780 62),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u71 Z736 71),Z5716,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7412,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3323,(R (R Z4754 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5155 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z6734,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R Z2267 u43 43),Z7703,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3618⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5311 u56 56) u86 86) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6893,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2582,Z3862⟩,⟨⟨Z557,(R (R Z5582 u93 93) u117 117),Z557,Z557⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z7128 u28 28),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R (R Z2875 u117 117) u120 120),(R Z4404 u93 93)⟩,⟨⟨(R Z782 u14 14),(R Z5748 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7508 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3382,(R Z4792 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5201 u86 86) u90 90),Z164,Z164⟩,⟨(R u7 Z1141 7),Z6782,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2351 62),(R Z7768 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3692⟩,⟨⟨(R u71 Z365 71),(R Z5365 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1598 91),Z6934,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2643,(R Z3997 u96 96)⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z5647 u56 56) u96 96) u117 117) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u99 Z1845 99),Z7222,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u62 (R u57 Z2970 57) 62),Z4508⟩,⟨⟨(R u65 Z845 65),(R (R Z5786 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2067,Z7541,Z2067,Z2067⟩,Z3433,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5851 u56 56) u120 120),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z2136,(R Z7601 u108 108),Z2136,Z2136⟩,Z3510⟩,⟨⟨Z247,(R Z5260 u86 86),Z247,Z247⟩,⟨Z1187,Z6834,Z1187,Z1187⟩,(R u107 Z2446 107),Z3760⟩,⟨⟨Z456,(R Z5406 u90 90),Z456,Z456⟩,⟨Z1726,Z7038,Z1726,Z1726⟩,Z2695,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨Z705,Z5691,Z705,Z705⟩,⟨(R Z1923 u117 117),(R Z7333 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5121 u84 84) u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z982,(R Z6409 u28 28),Z982,Z982⟩,⟨Z2253,(R Z7678 u108 108),Z2253,Z2253⟩,Z3566⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6879 u108 108),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2507,Z3818⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1756,Z7090,Z1756,Z1756⟩,(R u62 Z2792 62),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z5729 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7453,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3337,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z6743,Z1082,Z1082⟩,⟨Z2316,Z7725,Z2316,Z2316⟩,Z3633⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6898,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2589,Z3868⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5595 u56 56) u96 96) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1818,Z7143,Z1818,Z1818⟩,(R u57 Z2939 57),(R Z4416 u93 93)⟩,⟨⟨Z791,(R Z5764 u117 117),Z791,Z791⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7514,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3388,(R Z4819 u93 93)⟩⟩,⟨⟨⟨Z182,(R (R Z5207 u86 86) u90 90),Z182,Z182⟩,⟨(R u7 Z1148 7),(R Z6796 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2362 62),Z3710⟩,⟨⟨(R u71 Z369 71),(R Z5371 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u99 Z2651 99),Z4028⟩,⟨⟨Z615,Z5653,Z615,Z615⟩,⟨(R u99 Z1851 99),Z7240,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z3020 57),Z4536⟩,⟨⟨(R u65 Z853 65),(R (R Z5820 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2077 u120 120),Z7566,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3443,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5860 u56 56) u120 120),Z940,Z940⟩,⟨Z2159,(R Z7623 u108 108),Z2159,Z2159⟩,Z3519⟩,⟨⟨(R u78 Z288 78),(R Z5267 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1205 u56 56),(R (R Z6844 u28 28) u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2461,Z3775⟩,⟨⟨Z470,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z470,Z470⟩,⟨Z1736,Z7044,Z1736,Z1736⟩,(R (R Z2715 u84 84) u120 120),(R Z4215 u86 86)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1931,Z7345,Z1931,Z1931⟩,(R Z3234 u64 64),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5134 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z995 u28 28),(R Z6519 u108 108),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2257,(R Z7691 u28 28),Z2257,Z2257⟩,Z3591⟩,⟨⟨(R u71 Z321 71),(R Z5301 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1369 91),Z6885,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5550 u93 93),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1760,Z7098,Z1760,Z1760⟩,(R Z2848 u56 56),(R Z4312 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5734 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),Z7490,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355,(R Z4773 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5182 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),Z6751,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2334,(R Z7736 u28 28),Z2334,Z2334⟩,Z3653⟩,⟨⟨(R u7 Z341 7),(R Z5352 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1471 u30 30),Z6919,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2608 u118 118) u122 122),Z3876⟩,⟨⟨Z577,(R (R (R Z5614 u56 56) u96 96) u120 120),Z577,Z577⟩,⟨Z1832,Z7165,Z1832,Z1832⟩,(R u57 Z2944 57),(R Z4448 u96 96)⟩,⟨⟨Z802,(R Z5770 u117 117),Z802,Z802⟩,⟨Z2041,Z7519,Z2041,Z2041⟩,Z3415,(R (R (R Z4835 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z5232 u56 56) u86 86) u93 93) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),Z6804,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2417,Z3727⟩,⟨⟨(R u1 Z389 1),(R Z5377 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6978 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2666,Z4047⟩,⟨⟨(R Z651 u93 93),(R (R Z5660 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1860,(R Z7255 u28 28),Z1860,Z1860⟩,(R (R Z3093 u28 28) u64 64),Z4560⟩,⟨⟨Z864,(R (R Z5829 u56 56) u120 120),Z864,Z864⟩,⟨(R Z2081 u120 120),Z7579,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3470,(R (R Z4880 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5081 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z5866 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7633 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3545⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5274 u56 56) u86 86) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6857,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,(R Z2477 u64 64),Z3783⟩,⟨⟨Z481,(R (R (R (R Z5518 u56 56) u93 93) u96 96) u120 120),Z481,Z481⟩,⟨Z1743,Z7068,Z1743,Z1743⟩,Z2735,(R (R (R Z4244 u56 56) u86 86) u120 120)⟩,⟨⟨(R u7 Z722 7),Z5709,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1951,(R Z7388 u108 108),Z1951,Z1951⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5141 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z6725,Z1046,Z1046⟩,⟨Z2261,Z7699,Z2261,Z2261⟩,Z3611⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5307 u56 56) u86 86) u117 117) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1375 91),Z6889,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2556 u117 117),Z3858⟩,⟨⟨Z550,(R Z5570 u93 93),Z550,Z550⟩,⟨Z1764,(R Z7118 u28 28),Z1764,Z1764⟩,Z2869,(R Z4383 u93 93)⟩,⟨⟨Z775,(R (R Z5740 u56 56) u120 120),Z775,Z775⟩,⟨(R u71 Z2007 71),(R Z7497 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373,(R (R (R Z4781 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5190 u56 56) u84 84) u120 120),Z141,Z141⟩,⟨(R u7 Z1132 7),Z6767,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7757 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3670⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1563,Z6929,Z1563,Z1563⟩,Z2613,Z3880⟩,⟨⟨Z586,(R (R (R Z5635 u56 56) u96 96) u120 120),Z586,Z586⟩,⟨Z1836,(R Z7198 u108 108),Z1836,Z1836⟩,(R u121 Z2962 121),Z4485⟩,⟨⟨(R u1 Z817 1),(R (R Z5780 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2055 u56 56),(R Z7529 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425,Z4843⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5247 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z6810,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2430,Z3737⟩,⟨⟨(R u65 Z418 65),(R Z5390 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6988 u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2675,(R Z4161 u84 84)⟩,⟨⟨(R u78 Z683 78),(R Z5668 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1879,(R Z7288 u108 108),Z1879,Z1879⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z4587⟩,⟨⟨Z879,(R (R Z5836 u56 56) u120 120),Z879,Z879⟩,⟨(R u121 Z2115 121),(R Z7588 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3491,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4901 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5848 u117 117),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3505⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5256 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6824,Z1182,Z1182⟩,(R u107 Z2439 107),Z3756⟩,⟨⟨(R u65 Z431 65),(R Z5401 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,(R Z7005 u108 108),Z1712,Z1712⟩,(R Z2689 u56 56),(R Z4187 u84 84)⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z5687,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1919,(R Z7322 u28 28),Z1919,Z1919⟩,(R u62 (R u57 Z3131 57) 62),Z4644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z6015 u108 108),Z976,Z976⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z7651 u28 28),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3551⟩,⟨⟨(R u7 Z312 7),(R Z5292 u86 86),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1245 57),Z6869,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2504 u110 110) u128 128),Z3805⟩,⟨⟨(R Z515 u43 43),(R Z5534 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1752,Z7082,Z1752,Z1752⟩,(R u62 Z2781 62),(R Z4268 u90 90)⟩,⟨⟨(R u71 Z739 71),Z5725,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1973 u118 118),(R Z7413 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3326,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5165 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z6735,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2295,Z7707,Z2295,Z2295⟩,Z3619⟩,⟨⟨Z334,(R (R (R Z5327 u90 90) u93 93) u96 96),Z334,Z334⟩,⟨(R (R u91 Z1391 91) u123 123),Z6895,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2584,Z3863⟩,⟨⟨Z559,(R (R Z5583 u93 93) u117 117),Z559,Z559⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z7135 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R Z2876 u120 120),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z783,(R Z5749 u117 117),Z783,Z783⟩,⟨(R u71 Z2018 71),Z7510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384,(R Z4793 u90 90)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5204 u86 86) u90 90) u117 117),Z165,Z165⟩,⟨(R u7 Z1143 7),(R Z6789 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2354 62),(R Z7772 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3694⟩,⟨⟨(R u71 Z366 71),(R Z5366 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z6950,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R u99 Z2645 99),Z4004⟩,⟨⟨(R Z597 u108 108),(R (R Z5648 u96 96) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u99 Z1847 99),(R Z7223 u108 108),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u62 (R u57 Z2971 57) 62),Z4516⟩,⟨⟨(R u65 Z847 65),(R (R Z5787 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2069,(R Z7557 u108 108),Z2069,Z2069⟩,Z3434,(R (R Z4856 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5066 u84 84) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5854 u56 56) u120 120),Z917,Z917⟩,⟨Z2147,Z7603,Z2147,Z2147⟩,Z3512⟩,⟨⟨(R Z268 u14 14),(R Z5261 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,(R Z6835 u108 108),Z1193,Z1193⟩,Z2451,Z3762⟩,⟨⟨(R Z461 u14 14),(R Z5407 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1729,Z7039,Z1729,Z1729⟩,Z2700,(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z5695 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z7337,Z1924,Z1924⟩,Z3211,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120),Z35,Z35⟩,⟨Z983,(R Z6411 u28 28),Z983,Z983⟩,⟨Z2254,(R Z7682 u108 108),Z2254,Z2254⟩,Z3568⟩,⟨⟨(R u7 Z317 7),(R Z5296 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6880 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2509 57),Z3821⟩,⟨⟨(R u107 Z526 107),(R Z5544 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1757,(R Z7091 u108 108),Z1757,Z1757⟩,Z2825,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z746 71),Z5730,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R Z7457 u108 108),Z1977,Z1977⟩,Z3351,(R (R (R Z4765 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5176 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z6744 u108 108),Z1088,Z1088⟩,⟨Z2318,(R Z7728 u108 108),Z2318,Z2318⟩,Z3635⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z6899,Z1461,Z1461⟩,Z2596,Z3873⟩,⟨⟨(R Z572 u28 28),(R Z5600 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1829,Z7147,Z1829,Z1829⟩,(R u57 Z2940 57),(R Z4419 u93 93)⟩,⟨⟨(R u78 Z795 78),(R (R Z5765 u56 56) u120 120),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u71 Z2023 71),Z7516,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨Z185,(R (R Z5225 u86 86) u93 93),Z185,Z185⟩,⟨(R u7 Z1149 7),Z6798,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2365 62),Z3713⟩,⟨⟨(R u71 Z370 71),(R Z5372 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u99 Z2655 99),(R Z4035 u117 117)⟩,⟨⟨(R Z620 u14 14),Z5655,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u99 Z1854 99),Z7243,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u57 Z3029 57),(R Z4540 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5821,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2078,(R Z7568 u28 28),Z2078,Z2078⟩,Z3445,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5071 u84 84) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R (R Z5861 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2171,Z7624,Z2171,Z2171⟩,Z3525⟩,⟨⟨(R u78 Z291 78),(R Z5270 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1207 u56 56),(R Z6846 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2463,Z3776⟩,⟨⟨(R u78 Z473 78),(R (R Z5414 u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1738,(R Z7049 u108 108),Z1738,Z1738⟩,(R (R Z2717 u84 84) u120 120),(R Z4227 u86 86)⟩,⟨⟨(R u7 Z716 7),(R Z5704 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1933,(R Z7349 u108 108),Z1933,Z1933⟩,Z3257,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),Z6713,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2258,(R (R Z7693 u28 28) u108 108),Z2258,Z2258⟩,Z3593⟩,⟨⟨(R u71 Z322 71),(R Z5302 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1370 91),Z6886,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨Z546,(R Z5559 u93 93),Z546,Z546⟩,⟨Z1761,Z7102,Z1761,Z1761⟩,(R Z2849 u56 56),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z754,(R (R Z5735 u56 56) u120 120),Z754,Z754⟩,⟨(R u7 Z1992 7),(R Z7491 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357,(R Z4776 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z6753,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2336,(R (R Z7737 u28 28) u108 108),Z2336,Z2336⟩,Z3661⟩,⟨⟨(R u7 Z342 7),(R Z5353 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),Z6920,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2610 u122 122),Z3877⟩,⟨⟨Z580,(R Z5625 u96 96),Z580,Z580⟩,⟨Z1833,Z7176,Z1833,Z1833⟩,(R u57 Z2946 57),(R (R (R Z4459 u56 56) u96 96) u120 120)⟩,⟨⟨(R Z809 u96 96),(R (R Z5771 u56 56) u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2052,Z7520,Z2052,Z2052⟩,Z3417,Z4838⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5241 u86 86) u96 96),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1165 71),Z6805,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2423 u43 43),Z3729⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z6980,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,(R (R Z4124 u84 84) u86 86)⟩,⟨⟨(R u78 Z679 78),Z5662,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1863,(R Z7261 u108 108),Z1863,Z1863⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z869,(R (R (R Z5832 u56 56) u117 117) u120 120),Z869,Z869⟩,⟨(R Z2082 u120 120),Z7583,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3471,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5867 u56 56) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7634,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3546⟩,⟨⟨(R u7 Z306 7),(R Z5275 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6858,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R Z2480 u64 64),Z3786⟩,⟨⟨(R u78 Z484 78),(R (R Z5519 u93 93) u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1744,Z7073,Z1744,Z1744⟩,Z2741,(R Z4251 u86 86)⟩,⟨⟨(R u7 Z723 7),Z5710,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1954,Z7398,Z1954,Z1954⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4727 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z6726,Z1049,Z1049⟩,⟨Z2262,Z7700,Z2262,Z2262⟩,Z3613⟩,⟨⟨(R u71 Z330 71),(R (R Z5308 u86 86) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1378 91),Z6890,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2560,Z3859⟩,⟨⟨Z551,(R (R Z5573 u93 93) u117 117),Z551,Z551⟩,⟨(R u107 (R u99 Z1793 99) 107),Z7119,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R (R Z2872 u117 117) u120 120),(R Z4391 u93 93)⟩,⟨⟨Z777,(R (R Z5744 u56 56) u120 120),Z777,Z777⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7499,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3375,(R Z4783 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5191 u56 56) u84 84) u120 120),Z161,Z161⟩,⟨(R u7 Z1135 7),Z6773,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7764 u28 28) u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3689⟩,⟨⟨(R u71 Z362 71),(R Z5361 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1569,Z6930,Z1569,Z1569⟩,Z2620,Z3881⟩,⟨⟨Z589,(R Z5636 u96 96),Z589,Z589⟩,⟨Z1837,Z7206,Z1837,Z1837⟩,(R u121 Z2963 121),Z4488⟩,⟨⟨(R u1 Z823 1),Z5782,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2056 u56 56),Z7534,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3427,(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5248 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z6813,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2433 107),Z3739⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6990,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2680,(R Z4168 u84 84)⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5669 u56 56) u120 120),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1893,Z7295,Z1893,Z1893⟩,(R (R (R Z3121 u108 108) u122 122) u123 123),Z4624⟩,⟨⟨Z882,(R (R Z5840 u56 56) u120 120),Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z7589 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498,(R (R Z4891 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4902 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5849 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z7595 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3506⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5257 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1183,(R Z6829 u28 28),Z1183,Z1183⟩,(R u107 Z2440 107),Z3757⟩,⟨⟨Z436,(R Z5402 u90 90),Z436,Z436⟩,⟨Z1723,Z7007,Z1723,Z1723⟩,(R Z2691 u56 56),(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5689 u117 117),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1920 u117 117),Z7326,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 Z3181 62),Z4652⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z6307,Z977,Z977⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7674 u108 108),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3563⟩,⟨⟨(R u7 Z314 7),(R Z5293 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6874 u108 108),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2505 u108 108) u128 128),Z3806⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5535 u93 93),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1754,Z7084,Z1754,Z1754⟩,(R u62 Z2789 62),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z740 71),Z5727,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7418,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3328,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z6737,Z1077,Z1077⟩,⟨Z2304,(R Z7708 u108 108),Z2304,Z2304⟩,Z3620⟩,⟨⟨(R u7 Z335 7),(R (R Z5330 u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6896,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2585,Z3864⟩,⟨⟨Z561,(R (R (R Z5584 u56 56) u93 93) u120 120),Z561,Z561⟩,⟨(R u107 (R u99 Z1808 99) 107),Z7137,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R Z2877 u117 117),(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u78 Z785 78),(R (R Z5751 u56 56) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u71 Z2019 71),(R Z7512 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385,(R (R (R Z4796 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),Z166,Z166⟩,⟨(R u7 Z1145 7),Z6793,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2356 62),(R Z7787 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3696⟩,⟨⟨(R u71 Z367 71),(R (R Z5369 u90 90) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1614,(R Z6955 u108 108),Z1614,Z1614⟩,Z2646,Z4020⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5650 u56 56) u96 96) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u99 Z1848 99),Z7232,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u62 (R u57 Z2972 57) 62),Z4524⟩,⟨⟨(R u65 Z849 65),Z5818,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2071,Z7558,Z2071,Z2071⟩,Z3437,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5067 u84 84) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z5856,Z924,Z924⟩,⟨Z2151,Z7607,Z2151,Z2151⟩,Z3515⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5265 u56 56) u86 86) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1196,Z6837,Z1196,Z1196⟩,Z2454,Z3763⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1734,Z7040,Z1734,Z1734⟩,Z2706,(R Z4208 u86 86)⟩,⟨⟨(R u7 Z710 7),(R (R Z5699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1925,(R Z7339 u108 108),Z1925,Z1925⟩,Z3231,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5128 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z6435 u108 108),Z986,Z986⟩,⟨Z2255,(R Z7688 u28 28),Z2255,Z2255⟩,Z3570⟩,⟨⟨(R u71 Z318 71),(R Z5298 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6883,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2512 57),Z3822⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5547 u93 93) u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1758,Z7096,Z1758,Z1758⟩,Z2836,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5731,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),(R Z7479 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352,(R (R Z4768 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1092,Z6749,Z1092,Z1092⟩,⟨Z2320,(R Z7729 u108 108),Z2320,Z2320⟩,Z3637⟩,⟨⟨(R u7 Z339 7),(R (R Z5346 u90 90) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),Z6900,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2602,Z3874⟩,⟨⟨Z573,(R Z5601 u96 96),Z573,Z573⟩,⟨Z1830,Z7158,Z1830,Z1830⟩,(R u57 Z2941 57),(R Z4421 u96 96)⟩,⟨⟨(R u78 Z797 78),Z5767,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z2030,Z7517,Z2030,Z2030⟩,Z3412,(R (R (R Z4823 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5229 u86 86) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),Z6801,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3715⟩,⟨⟨Z386,(R Z5375 u90 90),Z386,Z386⟩,⟨Z1659,Z6973,Z1659,Z1659⟩,(R u99 Z2658 99),(R Z4036 u117 117)⟩,⟨⟨(R Z621 u14 14),Z5656,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1856,(R Z7244 u108 108),Z1856,Z1856⟩,Z3071,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z5822,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2079 u120 120),Z7572,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3446,(R (R Z4865 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5072 u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7625,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R Z296 u86 86),(R Z5272 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R Z6847 u28 28),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,Z2472,Z3778⟩,⟨⟨(R u78 Z477 78),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1740,Z7057,Z1740,Z1740⟩,(R (R Z2718 u84 84) u120 120),(R Z4232 u86 86)⟩,⟨⟨(R u7 Z719 7),(R (R Z5705 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1934,(R Z7360 u28 28),Z1934,Z1934⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5136 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R Z6721 u28 28),Z1024,Z1024⟩,⟨Z2259,(R Z7695 u28 28),Z2259,Z2259⟩,Z3606⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5304 u56 56) u86 86) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1372 91),Z6887,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 Z2547 121),Z3830⟩,⟨⟨Z547,(R (R (R Z5563 u56 56) u93 93) u120 120),Z547,Z547⟩,⟨Z1762,(R Z7103 u108 108),Z1762,Z1762⟩,(R Z2850 u56 56),(R Z4375 u93 93)⟩,⟨⟨Z758,Z5736,Z758,Z758⟩,⟨(R u7 Z1993 7),Z7492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3359,(R Z4777 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5186 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z6756,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2339,(R Z7738 u28 28),Z2339,Z2339⟩,Z3663⟩,⟨⟨(R u7 Z343 7),(R Z5356 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,(R (R Z2611 u118 118) u122 122),Z3878⟩,⟨⟨Z583,(R (R (R Z5629 u56 56) u96 96) u120 120),Z583,Z583⟩,⟨Z1834,Z7182,Z1834,Z1834⟩,(R u57 Z2947 57),Z4469⟩,⟨⟨Z811,Z5772,Z811,Z811⟩,⟨(R Z2053 u56 56),Z7521,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3422,Z4839⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R (R Z5244 u56 56) u86 86) u96 96) u120 120),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),Z6807,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2426 u43 43),Z3732⟩,⟨⟨(R u1 Z398 1),(R Z5380 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z6983,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2670,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u78 Z680 78),Z5665,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1870 u108 108),Z7263,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4580 u56 56) u120 120)⟩,⟨⟨Z875,(R Z5834 u117 117),Z875,Z875⟩,⟨(R u57 Z2089 57),(R Z7584 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3472,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5086 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z5869 u56 56) u117 117) u120 120),Z971,Z971⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7639 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3547⟩,⟨⟨(R u7 Z308 7),(R Z5276 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R Z6859 u108 108),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,Z2489,Z3800⟩,⟨⟨(R Z490 u90 90),(R Z5522 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1746,Z7074,Z1746,Z1746⟩,Z2744,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5713 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,Z7400,Z1957,Z1957⟩,Z3318,(R (R Z4751 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5146 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6731,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2264 u43 43),(R Z7701 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3615⟩,⟨⟨(R u71 Z331 71),(R (R Z5309 u86 86) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1379 91),(R Z6891 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2576,Z3860⟩,⟨⟨Z553,(R (R (R Z5578 u56 56) u93 93) u120 120),Z553,Z553⟩,⟨(R u107 (R u99 Z1796 99) 107),Z7123,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R (R Z2873 u117 117) u120 120),(R Z4392 u93 93)⟩,⟨⟨(R Z779 u14 14),Z5746,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u71 Z2012 71),(R Z7502 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3376,(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5195 u86 86) u90 90) u96 96),Z162,Z162⟩,⟨(R u7 Z1137 7),Z6779,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7765 u28 28) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3690⟩,⟨⟨(R u71 Z363 71),(R Z5362 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1578 u27 27),Z6931,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R Z2634 u35 35),Z3886⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5640 u56 56) u96 96) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1838,Z7210,Z1838,Z1838⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4492⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2058,(R Z7535 u108 108),Z2058,Z2058⟩,Z3428,Z4847⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5250 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6814 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2434 107),Z3750⟩,⟨⟨(R u65 Z422 65),(R Z5397 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6992 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2681,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z5670,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1894,Z7301,Z1894,Z1894⟩,(R u62 (R u57 Z3125 57) 62),Z4632⟩,⟨⟨Z887,(R (R Z5844 u56 56) u120 120),Z887,Z887⟩,⟨(R u121 Z2119 121),(R Z7591 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500,(R (R Z4895 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5850 u56 56) u120 120),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2128 121),(R Z7596 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3509⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5258 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z6831,Z1184,Z1184⟩,(R u107 Z2444 107),Z3759⟩,⟨⟨Z440,(R (R (R Z5405 u56 56) u90 90) u120 120),Z440,Z440⟩,⟨Z1724,(R Z7027 u108 108),Z1724,Z1724⟩,Z2694,(R (R Z4192 u86 86) u90 90)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5690 u56 56) u120 120),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1921 u117 117),Z7332,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 Z3191 62),(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5113 u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z6359,Z980,Z980⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7676,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3564⟩,⟨⟨(R u7 Z315 7),(R (R Z5294 u86 86) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6876,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3808⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5537 u93 93),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1755,Z7086,Z1755,Z1755⟩,(R u62 Z2790 62),(R Z4296 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5728 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7435,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3333,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z6740,Z1079,Z1079⟩,⟨Z2310,(R Z7723 u108 108),Z2310,Z2310⟩,Z3632⟩,⟨⟨(R u7 Z336 7),(R (R Z5332 u90 90) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1430 91),(R Z6897 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2586,Z3866⟩,⟨⟨Z564,(R (R (R Z5585 u56 56) u93 93) u120 120),Z564,Z564⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7141 u108 108),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z2938 57),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u78 Z788 78),Z5761,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7513,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3386,(R Z4816 u93 93)⟩⟩,⟨⟨⟨Z180,(R (R Z5206 u86 86) u90 90),Z180,Z180⟩,⟨(R u7 Z1146 7),Z6795,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2360 62),(R Z7792 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3708⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6957,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u99 Z2649 99),Z4024⟩,⟨⟨Z599,(R (R (R Z5651 u56 56) u96 96) u120 120),Z599,Z599⟩,⟨(R u99 Z1850 99),Z7239,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u57 Z3019 57),Z4528⟩,⟨⟨(R u65 Z851 65),(R Z5819 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2074,Z7559,Z2074,Z2074⟩,Z3441,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5069 u84 84) u86 86) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2157,(R Z7608 u108 108),Z2157,Z2157⟩,Z3517⟩,⟨⟨Z270,(R Z5266 u86 86),Z270,Z270⟩,⟨Z1203,Z6838,Z1203,Z1203⟩,Z2459,Z3764⟩,⟨⟨(R u78 Z467 78),(R Z5411 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1735,Z7042,Z1735,Z1735⟩,(R (R Z2714 u84 84) u120 120),(R Z4212 u86 86)⟩,⟨⟨(R u7 Z713 7),Z5701,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1928,Z7344,Z1928,Z1928⟩,(R Z3233 u64 64),Z4708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5131 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z6493 u28 28),Z989,Z989⟩,⟨Z2256,(R Z7689 u28 28),Z2256,Z2256⟩,Z3589⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1368 91),Z6884,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1759,(R Z7097 u28 28),Z1759,Z1759⟩,(R Z2847 u56 56),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z749 71),Z5733,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),(R Z7484 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353,(R (R Z4771 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5181 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6750,Z1095,Z1095⟩,⟨Z2332,Z7732,Z2332,Z2332⟩,Z3641⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),Z6905,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2607 u118 118) u122 122),Z3875⟩,⟨⟨Z574,(R Z5606 u96 96),Z574,Z574⟩,⟨Z1831,(R Z7163 u108 108),Z1831,Z1831⟩,(R u57 Z2943 57),(R Z4441 u96 96)⟩,⟨⟨(R u78 Z799 78),Z5769,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2032,(R Z7518 u108 108),Z2032,Z2032⟩,Z3413,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z5231 u86 86) u93 93) u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1161 71),(R Z6802 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2404,Z3725⟩,⟨⟨Z387,(R Z5376 u90 90),Z387,Z387⟩,⟨(R u1 Z1666 1),Z6976,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2661 u123 123),(R (R Z4039 u56 56) u120 120)⟩,⟨⟨(R u78 Z632 78),Z5657,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1857,(R Z7248 u28 28),Z1857,Z1857⟩,(R Z3092 u64 64),Z4548⟩,⟨⟨Z859,(R (R Z5825 u56 56) u120 120),Z859,Z859⟩,⟨(R Z2080 u120 120),(R Z7578 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3469,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R Z5865 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7628 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3531⟩,⟨⟨(R u7 Z304 7),(R (R Z5273 u86 86) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z6848,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,(R Z2475 u64 64),Z3780⟩,⟨⟨(R u78 Z479 78),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1741,Z7062,Z1741,Z1741⟩,Z2723,(R (R (R Z4243 u56 56) u86 86) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R Z5706 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z7384 u108 108),Z1937,Z1937⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5140 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z6723,Z1032,Z1032⟩,⟨Z2260,Z7697,Z2260,Z2260⟩,Z3609⟩,⟨⟨(R u71 Z325 71),(R Z5306 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1373 91),Z6888,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨Z548,(R (R (R Z5569 u56 56) u93 93) u120 120),Z548,Z548⟩,⟨Z1763,(R Z7108 u28 28),Z1763,Z1763⟩,Z2868,(R Z4380 u93 93)⟩,⟨⟨Z764,Z5737,Z764,Z764⟩,⟨(R u7 Z1997 7),Z7496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,(R Z4778 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z6760 u108 108),Z1129,Z1129⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7746 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3665⟩,⟨⟨(R u7 Z344 7),(R Z5358 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1557,Z6926,Z1557,Z1557⟩,(R (R Z2612 u118 118) u122 122),Z3879⟩,⟨⟨Z584,(R Z5630 u96 96),Z584,Z584⟩,⟨Z1835,Z7197,Z1835,Z1835⟩,(R u121 Z2961 121),Z4473⟩,⟨⟨(R u1 Z814 1),(R (R Z5776 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2054 u56 56),(R (R Z7527 u28 28) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3424,Z4842⟩⟩,⟨⟨⟨Z194,(R (R Z5245 u86 86) u96 96),Z194,Z194⟩,⟨(R u71 Z1169 71),(R Z6808 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2428 107),Z3733⟩,⟨⟨(R u65 Z415 65),(R Z5381 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),Z6984,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2674,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z5666,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1871,(R Z7283 u108 108),Z1871,Z1871⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z4584⟩,⟨⟨Z877,(R (R Z5835 u56 56) u120 120),Z877,Z877⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7586,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3475,(R (R Z4886 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5087 u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R (R Z5870 u56 56) u117 117) u120 120),Z973,Z973⟩,⟨(R u107 (R u99 Z2226 99) 107),Z7641,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3548⟩,⟨⟨(R u7 Z309 7),(R Z5285 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3801⟩,⟨⟨Z493,(R Z5525 u93 93),Z493,Z493⟩,⟨Z1749,Z7077,Z1749,Z1749⟩,(R u62 Z2777 62),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u71 Z733 71),(R (R Z5714 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1963,Z7406,Z1963,Z1963⟩,Z3322,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u86 86) u117 117),Z6733,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R Z2266 u43 43),Z7702,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3616⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5310 u56 56) u86 86) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6892,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2581,Z3861⟩,⟨⟨Z555,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z555,Z555⟩,⟨(R u99 Z1797 99),(R Z7124 u108 108),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R (R Z2874 u117 117) u120 120),(R Z4400 u93 93)⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2013 71),Z7503,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380,(R Z4789 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z5197 u86 86) u90 90),Z163,Z163⟩,⟨(R u7 Z1139 7),Z6780,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2347 u125 125),(R Z7766 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3691⟩,⟨⟨(R u71 Z364 71),(R Z5363 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1597 91),Z6932,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u99 Z2642 99),(R Z3983 u86 86)⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5644 u56 56) u96 96) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1844,(R Z7217 u28 28),Z1844,Z1844⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5785 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2061,Z7537,Z2061,Z2061⟩,Z3430,Z4849⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5251 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z6816,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2435,Z3752⟩,⟨⟨(R u65 Z424 65),(R Z5398 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R Z6996 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2682,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u78 Z689 78),(R Z5683 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1895,Z7309,Z1895,Z1895⟩,(R u62 (R u57 Z3129 57) 62),(R Z4636 u117 117)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5846,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3501,Z4897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25148 ok25148)
